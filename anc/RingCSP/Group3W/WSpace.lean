module

public import RingCSP.Group3W.WShape
public import RingCSP.Group3W.WCorrect
public import RingCSP.Alg.NodeBits
public import RingCSP.Alg.EvalSpace

@[expose] public section

namespace RingCSP.Group3W

open Groundwork RingCSP.Front RingCSP.Alg

private theorem WSpace_bit_lt (bs : List Bool) : bs.foldr Nat.bit 0 < 2 ^ bs.length := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    simp only [List.foldr_cons, List.length_cons, pow_succ]
    rw [Nat.bit_val]
    cases b <;> simp <;> omega

private theorem WSpace_decStep_inv (st : List (List Bool) × List Bool × Bool) (x : Bool) (n : ℕ)
    (h1 : ∀ b ∈ st.1, b.length ≤ n) (h2 : st.2.1.length ≤ n) :
    (∀ b ∈ (RingCSP.Group3.decStep st x).1, b.length ≤ n + 1) ∧
      (RingCSP.Group3.decStep st x).2.1.length ≤ n + 1 := by
  obtain ⟨l, cur, e⟩ := st
  unfold RingCSP.Group3.decStep
  simp only at h1 h2 ⊢
  split_ifs
  · refine ⟨fun b hb => (h1 b hb).trans (by omega), by simp; omega⟩
  · refine ⟨fun b hb => (h1 b hb).trans (by omega), by simp; omega⟩
  · refine ⟨fun b hb => ?_, by simp⟩
    rcases List.mem_append.1 hb with hb | hb
    · exact (h1 b hb).trans (by omega)
    · simp at hb; subst hb; omega

private theorem WSpace_fold_inv (w : List Bool) : ∀ (st : List (List Bool) × List Bool × Bool) (n : ℕ),
    (∀ b ∈ st.1, b.length ≤ n) → st.2.1.length ≤ n →
    (∀ b ∈ (w.foldl RingCSP.Group3.decStep st).1, b.length ≤ n + w.length) := by
  induction w with
  | nil => intro st n h1 _; simpa using h1
  | cons x w ih =>
    intro st n h1 h2
    obtain ⟨k1, k2⟩ := WSpace_decStep_inv st x n h1 h2
    have := ih _ _ k1 k2
    simp only [List.foldl_cons, List.length_cons]
    intro b hb
    have := this b hb
    omega

private theorem WSpace_decNats (w : List Bool) : ∀ a ∈ RingCSP.Group3.decNats w, a.size ≤ w.length := by
  intro a ha
  unfold RingCSP.Group3.decNats at ha
  obtain ⟨bs, hbs, rfl⟩ := List.mem_map.1 ha
  have h := WSpace_fold_inv w ([], [], false) 0 (by simp) (by simp) bs hbs
  rw [Nat.size_le]
  exact lt_of_lt_of_le (WSpace_bit_lt bs) (Nat.pow_le_pow_right (by norm_num) (by omega))

private theorem WSpace_getD_size (l : List ℕ) (m i : ℕ) (h : ∀ a ∈ l, a.size ≤ m) :
    (l.getD i 0).size ≤ m := by
  rw [List.getD_eq_getElem?_getD]
  cases hx : l[i]? with
  | none => simp
  | some x => simpa using h x (List.mem_of_getElem? hx)

private theorem WSpace_pairsZ (l : List ℕ) (m y : ℕ) (h : ∀ a ∈ l, a.size ≤ m) :
    ((pairsZ l).getD y 0).natAbs.size ≤ m := by
  rw [List.getD_eq_getElem?_getD]
  cases hx : (pairsZ l)[y]? with
  | none => simp
  | some z =>
    have hz := List.mem_of_getElem? hx
    unfold pairsZ at hz
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hz
    simp only [Option.getD_some]
    have := WSpace_getD_size l m (2 * i + 1) h
    unfold zOf
    split_ifs <;> simpa using this

private theorem WSpace_size_list {α : Type} [HasSize α] (l : List α) :
    size l = (l.map fun x => size x + 1).sum + 1 := rfl

private theorem WSpace_len_le_size {α : Type} [HasSize α] (l : List α) : l.length ≤ size l := by
  rw [WSpace_size_list]
  induction l with
  | nil => simp
  | cons x l ih => simp at ih ⊢; omega

private theorem WSpace_mem_size {α : Type} [HasSize α] (l : List α) (x : α) (hx : x ∈ l) :
    size x ≤ size l := by
  rw [WSpace_size_list]
  induction l with
  | nil => simp at hx
  | cons y l ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · omega
    · have := ih hx; omega

private theorem WSpace_item_len (G : RCNF) (c : ℕ) : (G.getD c []).length ≤ size G := by
  rw [List.getD_eq_getElem?_getD]
  cases hx : G[c]? with
  | none => simp
  | some it =>
    simp only [Option.getD_some]
    exact (WSpace_len_le_size it).trans (WSpace_mem_size G it (List.mem_of_getElem? hx))

/-- The weighted leaf values have at most `size G` bits. -/
theorem wLeaf_size (G : RCNF) (c : ℕ) (w : List ℕ) (y : ℕ) :
    (wLeaf G c w y).natAbs.size ≤ size G := by
  unfold wLeaf
  split_ifs
  · unfold wfn itemTab
    apply WSpace_pairsZ
    intro a ha
    refine (WSpace_decNats _ a ha).trans ?_
    simp only [List.length_map, List.length_take]
    exact (min_le_right _ _).trans (WSpace_item_len G c)
  · simp

private theorem WSpace_size_inl {α β : Type} [HasSize α] [HasSize β] (a : α) :
    size (Sum.inl a : α ⊕ β) = size a + 1 := rfl
private theorem WSpace_size_inr {α β : Type} [HasSize α] [HasSize β] (b : β) :
    size (Sum.inr b : α ⊕ β) = size b + 1 := rfl
private theorem WSpace_size_prod {α β : Type} [HasSize α] [HasSize β] (p : α × β) :
    size p = size p.1 + size p.2 := rfl

set_option synthInstance.maxSize 2000 in
private theorem WSpace_size_leaf (v : ℤ) : size (Node.leaf v) = v.natAbs.size + 2 := by
  show size (Node.leaf v).rep = _
  simp only [Node.rep, WSpace_size_inl]
  rfl

set_option synthInstance.maxSize 2000 in
private theorem WSpace_size_rtSum (G : RCNF) (c : ℕ) (w : List ℕ) :
    size G ≤ size (Node.rtSum G c w) := by
  show _ ≤ size (Node.rtSum G c w).rep
  simp only [Node.rep, WSpace_size_inr, WSpace_size_prod]
  omega

private theorem WSpace_fold_le (X : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ∀ (l : List ℕ) (acc : ℕ), acc ≤ X → (∀ j ∈ l, j ≤ X) →
      l.foldl (fun acc j => if P j then j else acc) acc ≤ X := by
  intro l
  induction l with
  | nil => intro acc h _; simpa using h
  | cons x l ih =>
    intro acc h hl
    simp only [List.foldl_cons]
    apply ih
    · split_ifs
      · exact hl x (by simp)
      · exact h
    · intro j hj; exact hl j (by simp [hj])

private theorem WSpace_jOf_le (L B : ℕ) : jOf L B ≤ L := by
  unfold jOf
  apply WSpace_fold_le L _ _ 0 (Nat.zero_le _)
  intro j hj
  rw [List.mem_range] at hj
  have h1 : Nat.size (Nat.log 2 (L / B)) ≤ Nat.log 2 (L / B) :=
    Nat.size_le.2 (Nat.lt_two_pow_self)
  have h2 : Nat.log 2 (L / B) ≤ L / B := Nat.log_le_self _ _
  have h3 : L / B ≤ L := Nat.div_le_self _ _
  omega

private theorem WSpace_arith (c₁ d₁ h m X : ℕ) (hX : X ≤ c₁ * (h + 2) ^ d₁) (j : ℕ) (hj : j ≤ h)
    (s : ℕ) (hs : s ≤ X + 3) (sm : ℕ) (hsm : sm ≤ m + 1) :
    (7 * j + 9 + 2) * (X + 3 + 2 * s + 2 * sm + 2) ≤
      (18 * (3 * c₁ + 20)) * (h + m + 2) ^ (d₁ + 2) := by
  set Y := h + m + 2 with hY
  have hY1 : 1 ≤ Y := by omega
  have p1 : (h + 2) ^ d₁ ≤ Y ^ d₁ := Nat.pow_le_pow_left (by omega) _
  have p2 : Y ^ d₁ ≤ Y ^ (d₁ + 1) := Nat.pow_le_pow_right hY1 (by omega)
  have p3 : Y ≤ Y ^ (d₁ + 1) := Nat.le_self_pow (by omega) _
  have p4 : 1 ≤ Y ^ (d₁ + 1) := Nat.one_le_pow _ _ hY1
  have hX' : X ≤ c₁ * Y ^ (d₁ + 1) := hX.trans (Nat.mul_le_mul_left _ (p1.trans p2))
  calc (7 * j + 9 + 2) * (X + 3 + 2 * s + 2 * sm + 2)
      ≤ (18 * Y) * ((3 * c₁ + 20) * Y ^ (d₁ + 1)) := by
        apply Nat.mul_le_mul
        · omega
        · have : c₁ * Y ^ (d₁ + 1) * 3 = 3 * c₁ * Y ^ (d₁ + 1) := by ring
          have : (3 * c₁ + 20) * Y ^ (d₁ + 1) = 3 * c₁ * Y ^ (d₁ + 1) + 20 * Y ^ (d₁ + 1) := by ring
          omega
    _ = (18 * (3 * c₁ + 20)) * (Y ^ (d₁ + 1) * Y) := by ring
    _ = _ := by rw [← pow_succ]

/-- **States of the weighted evaluator.** -/
theorem wEvalM_size : ∃ c d : ℕ, ∀ (H : RCNF) (M i : ℕ), 0 < M →
    size ((wTree.evalM).step^[i] ((wTree.evalM).init (M, leafRoot H))) ≤
      c * (size H + size M + 2) ^ d := by
  obtain ⟨c₁, d₁, hcd⟩ := nodeBits_leafRoot
  refine ⟨18 * (3 * c₁ + 20), d₁ + 2, fun H M i hM => ?_⟩
  set X := c₁ * (size H + 2) ^ d₁ with hXdef
  have hS : ∀ m, wTree.Reach (leafRoot H) m → size m ≤ X + 3 := by
    intro m hm
    rcases wreach_cases _ _ hm with hg | ⟨G, c, w, y, hg, rfl⟩
    · exact (hcd H m hg).1.trans (by omega)
    · have h1 := (hcd H _ hg).1
      have h2 := WSpace_size_rtSum G c w
      have h3 := wLeaf_size G c w y
      rw [WSpace_size_leaf]
      omega
  have hA : ∀ m, wTree.Reach (leafRoot H) m → wTree.arity m ≤ 2 ^ X := by
    intro m hm
    rcases wreach_cases _ _ hm with hg | ⟨G, c, w, y, hg, rfl⟩
    · exact ((hcd H m hg).2).le
    · show Node.arity (Node.leaf (wLeaf G c w y)) ≤ _
      simp [Node.arity]
  have h := wTree.evalM_size_le M hM (leafRoot H) (fun m _ => wheightOK_all m) (X + 3) (2 ^ X)
    hS hA i
  have hh : wTree.height (leafRoot H) = 7 * jOf (totalLen H.scopes) (maxLen H.scopes) + 9 :=
    height_rootJ H _
  rw [hh] at h
  refine h.trans (WSpace_arith c₁ d₁ (size H) (size M) X le_rfl _ ?_ _ ?_ _ ?_)
  · exact (WSpace_jOf_le _ _).trans (totalLen_le_size H)
  · show (2 ^ X + 1).size + 1 ≤ X + 3
    have : (2 ^ X + 1).size ≤ X + 2 := Nat.size_le.2 (by
      have := Nat.one_le_two_pow (n := X)
      rw [pow_succ, pow_succ]; omega)
    omega
  · show M.size + 1 ≤ M.size + 1 + 1
    omega

end RingCSP.Group3W
