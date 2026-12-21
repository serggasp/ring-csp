module

public import RingCSP.Unif.UNodeMean
public import RingCSP.Unif.UNRtZ
public import RingCSP.Unif.UNBrute

@[expose] public section

namespace RingCSP.Unif

open RingCSPSpec RingCSP.Rcsp RingCSP.Alg

variable {R : Type} [CommRing R]

private theorem UNTop_Khat_pos (x0 : ℕ) : ∀ j, 0 < Khat x0 j
  | 0 => by
    show 0 < 2 ^ x0
    exact pow_pos (by norm_num) x0
  | j + 1 => by
    show 0 < (2 ^ (3 * j + x0) * Khat x0 j) ^ 2
    exact pow_pos (Nat.mul_pos (pow_pos (by norm_num) _) (UNTop_Khat_pos x0 j)) 2

private theorem UNTop_ksU_head (x0 j : ℕ) :
    ksU x0 j = (Khat x0 j, ghat x0 j) :: (List.range j).reverse.map fun i => (Khat x0 i, ghat x0 i) := by
  simp [ksU, List.range_succ, List.reverse_append]

/-- **N14.** -/
theorem mean_top (x0 : ℕ) (S : Shape) (hS : S.Reduced) (f : Fns S R) :
    UNode.mean (envS S f) (top x0 (sdata S)) = partitionFn S R f := by
  cases hj : jSel x0 (sdata S) with
  | none =>
    simp only [top, hj]
    exact mean_bfAll S f
  | some j =>
    have hok : rootOKU (ksU x0 j) = true := by
      rw [UNTop_ksU_head]
      exact decide_eq_true (UNTop_Khat_pos x0 j)
    simp only [top, hj, UNode.mean, hok, ite_true]
    exact CG_rtS_Z S hS f

end RingCSP.Unif
