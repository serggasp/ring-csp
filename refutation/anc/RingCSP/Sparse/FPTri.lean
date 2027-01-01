module

public import RingCSP.Sparse.Defs

@[expose] public section

namespace RingCSP.Sparse

open Finset RingCSPSpecSparsify

theorem FPTri_le_rank {P K F : Type} [Fintype P] [Fintype K] [Field F] (M : Matrix P K F)
    (t : ℕ) (rp : Fin t → P) (kc : Fin t → K) (hdiag : ∀ i, M (rp i) (kc i) = 1)
    (hlow : ∀ i j, i < j → M (rp i) (kc j) = 0) : t ≤ M.rank := by
  classical
  have hli : LinearIndependent F (fun i : Fin t => M (rp i)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hzero : ∀ n : ℕ, ∀ j : Fin t, t - j.val ≤ n → g j = 0 := by
      intro n
      induction n with
      | zero =>
        intro j hj
        have := j.isLt
        omega
      | succ n ih =>
        intro j hj
        have hcol := congrFun hg (kc j)
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hcol
        rw [Finset.sum_eq_single j] at hcol
        · rw [hdiag j, mul_one] at hcol
          exact hcol
        · intro i _ hij
          rcases lt_or_gt_of_ne hij with h | h
          · rw [hlow i j h, mul_zero]
          · have h' : j.val < i.val := h
            have hi : t - i.val ≤ n := by
              have := i.isLt
              omega
            rw [ih i hi, zero_mul]
        · intro h
          exact absurd (Finset.mem_univ j) h
    intro j
    exact hzero (t - j.val) j le_rfl
  rw [Matrix.rank_eq_finrank_span_row]
  have hsub : ∀ i : Fin t, M.row (rp i) ∈ Submodule.span F (Set.range M.row) :=
    fun i => Submodule.subset_span ⟨rp i, rfl⟩
  have hli2 : LinearIndependent F
      (fun i : Fin t => (⟨M.row (rp i), hsub i⟩ : Submodule.span F (Set.range M.row))) :=
    LinearIndependent.of_comp (Submodule.span F (Set.range M.row)).subtype hli
  have hcard := hli2.fintype_card_le_finrank
  simpa using hcard

end RingCSP.Sparse
