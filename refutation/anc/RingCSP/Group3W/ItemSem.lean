module

public import RingCSP.Group3W.ItemDecode
public import RingCSP.Front.CNFShape

@[expose] public section

namespace RingCSP.Group3W

open RingCSP.Front RingCSP.Alg

private theorem ItemSem_prod_getD (f : List (ℕ × Bool) → ℤ) (H : RCNF) :
    ∏ c ∈ Finset.range H.length, f (H.getD c []) = (H.map f).prod := by
  induction H with
  | nil => simp
  | cons a H ih =>
    rw [List.length_cons, Finset.prod_range_succ', List.map_cons, List.prod_cons, mul_comm]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [ih]

theorem prod_wfn (H : RCNF) (β : ℕ → Bool) :
    ∏ c ∈ Finset.range H.length, wfn H c (yOf (scopeL H.scopes c) β) =
      (H.map fun it => itemVal it β).prod := by
  have : ∀ c, wfn H c (yOf (scopeL H.scopes c) β) = itemVal (H.getD c []) β := by
    intro c
    rw [RCNF.scopeL_scopes]; rfl
  simp only [this]
  exact ItemSem_prod_getD (fun it => itemVal it β) H

private theorem ItemSem_yOf_lt (s : List ℕ) (β : ℕ → Bool) : yOf s β < 2 ^ s.length := by
  unfold yOf
  have := Nat.ofDigits_lt_base_pow_length (b := 2) (l := s.map fun x => if β x then 1 else 0)
    (by norm_num) (by intro x hx; simp at hx; obtain ⟨a, _, rfl⟩ := hx; split <;> norm_num)
  simpa using this

private theorem ItemSem_testBit_yOf (s : List ℕ) (β : ℕ → Bool) (i : ℕ) (hi : i < s.length) :
    (yOf s β).testBit i = β (s.getD i 0) := by
  induction s generalizing i with
  | nil => simp at hi
  | cons a s ih =>
    unfold yOf at ih ⊢
    rw [List.map_cons, Nat.ofDigits_cons]
    cases i with
    | zero =>
      simp only [List.getD_cons_zero]
      cases β a <;> simp [Nat.testBit_zero]
    | succ i =>
      simp only [List.getD_cons_succ]
      rw [← ih i (by simpa using hi)]
      cases β a <;> simp [Nat.testBit_succ] <;> (congr 1; omega)

private theorem ItemSem_testBit_idxOf (s : List ℕ) (β : ℕ → Bool) (x : ℕ) (hx : x ∈ s) :
    (yOf s β).testBit (s.idxOf x) = β x := by
  have hlt : s.idxOf x < s.length := List.idxOf_lt_length_iff.2 hx
  rw [ItemSem_testBit_yOf s β _ hlt, List.getD_eq_getElem _ _ hlt, List.getElem_idxOf]

theorem itemVal_clauseItem (k : ℕ) (cl : List (ℕ × Bool)) (hne : cl ≠ [])
    (hk : (cl.map Prod.fst).dedup.length ≤ k) (β : ℕ → Bool) :
    itemVal (clauseItem k cl) β = if RCNF.clauseEval cl β then 1 else 0 := by
  set s := (cl.map Prod.fst).dedup with hs
  have hsne : s ≠ [] := by
    intro h
    obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil cl hne
    have : l.1 ∈ s := List.mem_dedup.2 (List.mem_map_of_mem hl)
    rw [h] at this; simp at this
  unfold clauseItem
  rw [← hs, itemVal_wEnc s _ hsne (List.nodup_dedup _)]
  have hy := ItemSem_yOf_lt s β
  unfold clauseTab
  rw [Nat.min_eq_left hk]
  rw [List.getD_eq_getElem _ _ (by simpa using hy)]
  simp only [List.getElem_map, List.getElem_range]
  have : RCNF.clauseVal cl s (yOf s β) = RCNF.clauseEval cl β := by
    unfold RCNF.clauseVal RCNF.clauseEval
    rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
    refine exists_congr fun l => and_congr_right fun hl => ?_
    rw [ItemSem_testBit_idxOf s β l.1 (List.mem_dedup.2 (List.mem_map_of_mem hl))]
  rw [this]

private theorem ItemSem_prod_clauses (k : ℕ) (G : RCNF) (hG : ∀ cl ∈ G, cl ≠ [] ∧ cl.length ≤ k)
    (β : ℕ → Bool) :
    ((G.map (clauseItem k)).map fun it => itemVal it β).prod = if G.eval β then 1 else 0 := by
  induction G with
  | nil => simp [RCNF.eval]
  | cons cl G ih =>
    have h1 := hG cl List.mem_cons_self
    rw [List.map_cons, List.map_cons, List.prod_cons,
      ih (fun c hc => hG c (List.mem_cons_of_mem _ hc)),
      itemVal_clauseItem k cl h1.1
        ((List.dedup_sublist _).length_le.trans ((List.length_map _).le.trans h1.2))]
    unfold RCNF.eval
    rw [List.all_cons]
    cases RCNF.clauseEval cl β <;> simp

theorem prod_wLeafH (k : ℕ) (G Ct : RCNF) (hG : ∀ cl ∈ G, cl ≠ [] ∧ cl.length ≤ k)
    (β : ℕ → Bool) :
    ((wLeafH k G Ct).map fun it => itemVal it β).prod =
      if G.eval β then (Ct.map fun it => itemVal it β).prod else 0 := by
  unfold wLeafH
  rw [List.map_append, List.prod_append, ItemSem_prod_clauses k G hG β]
  split <;> simp

end RingCSP.Group3W
