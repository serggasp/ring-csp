module

public import RingCSP.Group3W.OSem
public import RingCSP.Group3W.OCount
public import RingCSP.Group3W.ValueSum

@[expose] public section

namespace RingCSP.Group3W

open Groundwork Groundwork.Sparsify RingCSP.Front RingCSP.Main UniformInK

/-- Per-leaf identity. -/
private theorem OValue_leaf (k' s n : ℕ) (hk : 1 ≤ k') (hs : s0U k' ≤ s) (F Ct : RCNF) (M : ℕ)
    (hM : 0 < M) (hF : ∀ cl ∈ F, ∀ l ∈ cl, l.1 < n) (hC : CtOK k' (n + 1) Ct)
    (y : ONd) (hy : y ∈ oLeaves k' n F) :
    ((oLeafV k' s (y, (List.replicate (n + 1) (), (Ct, M))) : ℕ) : ZMod M) =
      ((∑ a : Fin (n + 1) → Bool,
        if RCNF.eval (oLeafF y) (extB a) then (Ct.map fun it => itemVal it (extB a)).prod
          else 0 : ℤ) : ZMod M) := by
  have : NeZero M := ⟨by omega⟩
  obtain ⟨-, hok, -⟩ := oLeafF_ok k' n hk F hF y hy
  unfold oLeafV
  split_ifs with he
  · have hev : ∀ a : Fin (n + 1) → Bool, RCNF.eval (oLeafF y) (extB a) = false := by
      intro a
      obtain ⟨cl, hcl, hcle⟩ := List.any_eq_true.mp he
      have : cl = [] := by simpa using hcle
      subst this
      unfold RCNF.eval
      rw [List.all_eq_false]
      exact ⟨[], hcl, by simp [RCNF.clauseEval]⟩
    simp [hev]
  · have hψ : ∀ cl ∈ oLeafF y, cl ≠ [] ∧ cl.length ≤ k' ∧ ∀ l ∈ cl, l.1 < n + 1 := by
      intro cl hcl
      refine ⟨?_, (hok cl hcl).1, fun l hl => by have := (hok cl hcl).2 l hl; omega⟩
      rintro rfl
      exact he (List.any_eq_true.mpr ⟨[], hcl, rfl⟩)
    have hw := wValue_sum k' s (n + 1) hk hs (oLeafF y) Ct hψ hC
    simp only [List.length_replicate]
    rw [← hw, Nat.cast_list_sum, Int.cast_list_sum, List.map_map, List.map_map]
    congr 1
    refine List.map_congr_left fun z _ => ?_
    simp

private theorem OValue_swap {α : Type} (L : List α) (g : α → (Fin (n + 1) → Bool) → ℤ) :
    (L.map fun y => ∑ a, g y a).sum = ∑ a, (L.map fun y => g y a).sum := by
  induction L with
  | nil => simp
  | cons x L ih => simp [ih, Finset.sum_add_distrib]

/-- **The outer leaf values add up to the weighted sum over the models of `F`** (modulo `M`). -/
theorem oValue_sum (k' s n : ℕ) (hk : 1 ≤ k') (hs : s0U k' ≤ s) (F Ct : RCNF) (M : ℕ)
    (hM : 0 < M) (hF : ∀ cl ∈ F, ∀ l ∈ cl, l.1 < n) (hC : CtOK k' (n + 1) Ct) :
    ((((oLeaves k' n F).map fun y =>
        oLeafV k' s (y, (List.replicate (n + 1) (), (Ct, M)))).sum : ℕ) : ZMod M) =
      ((∑ a : Fin (n + 1) → Bool,
        if RCNF.eval F (extB a) then (Ct.map fun it => itemVal it (extB a)).prod else 0 : ℤ) :
          ZMod M) := by
  rw [Nat.cast_list_sum, List.map_map]
  have h1 : ((oLeaves k' n F).map ((fun x : ℕ => (x : ZMod M)) ∘ fun y =>
        oLeafV k' s (y, (List.replicate (n + 1) (), (Ct, M))))) =
      (oLeaves k' n F).map fun y => (((∑ a : Fin (n + 1) → Bool,
        if RCNF.eval (oLeafF y) (extB a) then (Ct.map fun it => itemVal it (extB a)).prod
          else 0 : ℤ)) : ZMod M) :=
    List.map_congr_left fun y hy => OValue_leaf k' s n hk hs F Ct M hM hF hC y hy
  rw [h1]
  rw [show ∀ (L : List ONd) (h : ONd → ℤ), (L.map fun y => ((h y : ℤ) : ZMod M)) =
      (L.map h).map (fun x : ℤ => (x : ZMod M)) from fun L h => by simp]
  rw [← Int.cast_list_sum, OValue_swap]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  have hd := (oLeaves_spec k' n hk F hF).2.1
  have hs2 := oSum_leaves k' _ F (extB a) hd
  have hs3 := congrArg (fun x : ℕ => (x : ℤ)) hs2
  simp only [Nat.cast_list_sum, List.map_map] at hs3
  have : ((oLeaves k' n F).map fun y =>
      if RCNF.eval (oLeafF y) (extB a) then (Ct.map fun it => itemVal it (extB a)).prod
        else (0 : ℤ)) =
      ((oLeaves k' n F).map fun y => (if RCNF.eval (oLeafF y) (extB a) then (1 : ℤ) else 0) *
        (Ct.map fun it => itemVal it (extB a)).prod) := by
    refine List.map_congr_left fun y _ => ?_
    split_ifs <;> simp
  rw [this, List.sum_map_mul_right]
  unfold oLeaves
  have e : ((leaves (oStepN k') ((F.filter fun cl => decide (k' < cl.length)).length + n / k')
      (oSettle k' (F, [], []))).map fun y =>
        if RCNF.eval (oLeafF y) (extB a) then (1 : ℤ) else 0).sum =
      if RCNF.eval F (extB a) then 1 else 0 := by
    have hs4 : ((if RCNF.eval F (extB a) then 1 else 0 : ℕ) : ℤ) =
        if RCNF.eval F (extB a) then 1 else 0 := by split_ifs <;> simp
    rw [← hs4, ← hs3]; congr 1; refine List.map_congr_left fun y _ => ?_
    simp only [Function.comp_apply]; split_ifs <;> simp
  rw [e]
  split_ifs <;> simp

end RingCSP.Group3W
