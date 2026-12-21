module

public import RingCSP.Group3W.OStep

@[expose] public section

namespace RingCSP.Group3W

open Groundwork Groundwork.Sparsify RingCSP.Front

theorem leaves_oStep (k' d : ℕ) (y : ONd) (X : OX) :
    leaves (oStep k') d (y, X) = (leaves (oStepN k') d y).map fun z => (z, X) := by
  induction d generalizing y with
  | zero => simp [leaves]
  | succ d ih =>
    cases h : oStepN k' y with
    | none =>
      have : oStep k' (y, X) = none := by simp [oStep, h]
      simp [leaves, this, h]
    | some lh =>
      have : oStep k' (y, X) = some ((lh.1, X), (lh.2, X)) := by simp [oStep, h]
      simp [leaves, this, h, ih, List.map_append]

theorem round_oStep_iterate (k' i : ℕ) (X : OX) (st out : List ONd) :
    (round (oStep k'))^[i] (st.map (·, X), out.map (·, X)) =
      Prod.map (List.map (·, X)) (List.map (·, X)) ((round (oStepN k'))^[i] (st, out)) := by
  induction i generalizing st out with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    cases st with
    | nil => simpa [Sparsify.round] using ih [] out
    | cons x r =>
      cases h : oStepN k' x with
      | none =>
        have : oStep k' (x, X) = none := by simp [oStep, h]
        simpa [Sparsify.round, this, h] using ih r (x :: out)
      | some lh =>
        have : oStep k' (x, X) = some ((lh.1, X), (lh.2, X)) := by simp [oStep, h]
        simpa [Sparsify.round, this, h] using ih (lh.1 :: lh.2 :: r) out

/-- The outer leaves: their number, they are true leaves, and they satisfy the invariant. -/
theorem oLeaves_spec (k' n : ℕ) (hk : 1 ≤ k') (F : RCNF) (hF : ∀ cl ∈ F, ∀ l ∈ cl, l.1 < n) :
    (oLeaves k' n F).length ≤ ∑ j ∈ Finset.range (n / k' + 1),
        ((F.filter fun cl => decide (k' < cl.length)).length + n / k').choose j ∧
      (∀ y ∈ oLeaves k' n F, oStepN k' y = none) ∧
      ∀ y ∈ oLeaves k' n F, ∃ p t,
        OInv k' n F (F.filter fun cl => decide (k' < cl.length)).length y p t := by
  set m := (F.filter fun cl => decide (k' < cl.length)).length with hm
  have hb : ∀ (s : ONd) (p t : ℕ), OInv k' n F m s p t → p ≤ m + n / k' ∧ t ≤ n :=
    fun s p t h => oInv_bound k' n hk F m s p t h
  have hs : ∀ (s : ONd) (p t : ℕ) (l h : ONd), OInv k' n F m s p t → oStepN k' s = some (l, h) →
      OInv k' n F m l (p + 1) t ∧ OInv k' n F m h (p + 1) (t + k') :=
    fun s p t l h hG h0 => oInv_step k' n hk F hF m s l h p t hG h0
  have hG0 : OInv k' n F m (oSettle k' (F, [], [])) 0 0 := oInv_root k' n hk F
  have hh : n < 0 + (n / k' + 1) * k' := by
    have h1 := Nat.div_add_mod n k'
    have h2 := Nat.mod_lt n (show k' > 0 by omega)
    rw [Nat.zero_add, Nat.add_mul, Nat.one_mul]
    nlinarith
  have hL := length_leaves_le (step := oStepN k') (G := OInv k' n F m) (D := m + n / k')
    (T := n) (q := k') hb hs (m + n / k') (m + n / k') (n / k') (oSettle k' (F, [], []))
    0 0 hG0 (by simp) hh
  refine ⟨hL, ?_, ?_⟩
  · intro y hy
    exact step_eq_none_of_mem_leaves (step := oStepN k') (G := OInv k' n F m) (D := m + n / k')
      (T := n) (q := k') hb hs (m + n / k') (oSettle k' (F, [], [])) 0 0 hG0 (by simp) y hy
  · intro y hy
    exact exists_of_mem_leaves (step := oStepN k') (G := OInv k' n F m) (q := k')
      hs (m + n / k') (oSettle k' (F, [], [])) 0 0 hG0 y hy

/-- The stack of the outer walk: at most `m + n / k' + 1` nodes, each satisfying the invariant. -/
theorem oStack_spec (k' n : ℕ) (hk : 1 ≤ k') (F : RCNF) (hF : ∀ cl ∈ F, ∀ l ∈ cl, l.1 < n)
    (i : ℕ) :
    ((round (oStepN k'))^[i] ([oSettle k' (F, [], [])], [])).1.length ≤
        (F.filter fun cl => decide (k' < cl.length)).length + n / k' + 1 ∧
      ∀ y ∈ ((round (oStepN k'))^[i] ([oSettle k' (F, [], [])], [])).1, ∃ p t,
        OInv k' n F (F.filter fun cl => decide (k' < cl.length)).length y p t := by
  set m := (F.filter fun cl => decide (k' < cl.length)).length with hm
  have hb : ∀ (s : ONd) (p t : ℕ), OInv k' n F m s p t → p ≤ m + n / k' ∧ t ≤ n :=
    fun s p t h => oInv_bound k' n hk F m s p t h
  have hs : ∀ (s : ONd) (p t : ℕ) (l h : ONd), OInv k' n F m s p t → oStepN k' s = some (l, h) →
      OInv k' n F m l (p + 1) t ∧ OInv k' n F m h (p + 1) (t + k') :=
    fun s p t l h hG h0 => oInv_step k' n hk F hF m s l h p t hG h0
  have hG0 : OInv k' n F m (oSettle k' (F, [], [])) 0 0 := oInv_root k' n hk F
  exact stack_bound (step := oStepN k') (G := OInv k' n F m) (D := m + n / k') (T := n)
    (q := k') hb hs (oSettle k' (F, [], [])) 0 0 hG0 i

/-- The leaf formulas: no long clause left, width `≤ k'`, variables `< n`, at most `n + |F|`
clauses. -/
theorem oLeafF_ok (k' n : ℕ) (hk : 1 ≤ k') (F : RCNF) (hF : ∀ cl ∈ F, ∀ l ∈ cl, l.1 < n)
    (y : ONd) (hy : y ∈ oLeaves k' n F) :
    y.1 = [] ∧ (∀ cl ∈ oLeafF y, cl.length ≤ k' ∧ ∀ l ∈ cl, l.1 < n) ∧
      (oLeafF y).length ≤ n + F.length := by
  have hnone : oStepN k' y = none := (oLeaves_spec k' n hk F hF).2.1 y hy
  have hy1 : y.1 = [] := (oStepN_eq_none k' y).1 hnone
  obtain ⟨p, t, hI⟩ := (oLeaves_spec k' n hk F hF).2.2 y hy
  have htn : t ≤ n := (oInv_bound k' n hk F _ y p t hI).2
  have hI' := hI
  unfold OInv at hI'
  obtain ⟨hlen, -, hvar, -, hsh, hsub, hcnt, -⟩ := hI'
  refine ⟨hy1, ?_, ?_⟩
  · intro cl hcl
    unfold oLeafF at hcl
    rcases List.mem_append.1 hcl with hc | hc
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hc
      refine ⟨by simpa using hk, ?_⟩
      intro l hl
      have : l = a := by simpa using hl
      subst this
      exact hvar l ha
    · refine ⟨hsh cl hc, ?_⟩
      intro l hl
      obtain ⟨cl', hF', hsl⟩ := hsub cl (List.mem_append_right _ hc)
      exact hF cl' hF' l (hsl.subset hl)
  · unfold oLeafF
    rw [List.length_append, List.length_map]
    rw [hy1] at hcnt
    simp at hcnt
    omega

end RingCSP.Group3W
