module

public import RingCSP.Rcsp.PiecesDefs
public import RingCSP.Rcsp.PcA1Int
public import RingCSP.Rcsp.PcA1Mem
public import RingCSP.Rcsp.PcL7Lemma9
public import RingCSP.Rcsp.PcB3Lam
public import RingCSP.Rcsp.PcO1Vop

@[expose] public section

namespace RingCSP.Rcsp.Pc

open MvPolynomial

/-- The summand indexed by `j = (i, σ)`. -/
private noncomputable def PcA3Row_G (lam θ x y u v : ℕ) (j : RowIdx (hch lam) (sθ lam θ)) : ℚ :=
  (-1 : ℚ) ^ (j.1 : ℕ) *
    coordE _ j.2.1 (vop (abr (ax lam x) (hch lam) (j.1 : ℕ)) (sθ lam θ - hch lam + (j.1 : ℕ))
      (bv lam y)) *
    coordE (hch lam) (muP lam u)
      (vop (bv lam v) ((hch lam : ℤ) - sθ lam θ - (j.1 : ℕ)) (eP j.2.1))

private theorem PcA3Row_term (lam θ x y u v ℓ : ℕ) (hx : x < 2 ^ lam) (hy : y < 2 ^ lam)
    (hu : u < 2 ^ lam) (hv : v < 2 ^ lam)
    (hℓ : ℓ < Fintype.card (RowIdx (hch lam) (sθ lam θ))) :
    ((frP lam θ x y ℓ * hrP lam θ u v ℓ : ℤ) : ℚ) =
      PcA3Row_G lam θ x y u v ((Fintype.equivFin _).symm ⟨ℓ, hℓ⟩) := by
  unfold frP hrP
  rw [dif_pos hℓ, dif_pos hℓ, if_pos ⟨hx, hy⟩, if_pos ⟨hu, hv⟩]
  push_cast
  rw [toZ_coordE (claim1 (abr_mem_Lam (ax_mem_Lam lam x) _ _) _ (bv_mem_Lam lam y)),
    toZ_coordE (claim1 (bv_mem_Lam lam v) _ (show eP _ ∈ Lam from eM_mem_Lam _))]
  rfl

private theorem PcA3Row_swap (lam θ x y u v : ℕ) :
    coordE (hch lam) (muP lam u)
        (QsSwap (ax lam x) (bv lam v) (hch lam) (sθ lam θ) (bv lam y)) =
      ∑ j, PcA3Row_G lam θ x y u v j := by
  unfold QsSwap
  rw [LinearMap.sum_apply, map_sum, Finset.sum_range, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.smul_apply, LinearMap.comp_apply, map_smul, smul_eq_mul]
  set w := vop (abr (ax lam x) (hch lam) (i : ℕ)) (sθ lam θ - hch lam + (i : ℕ)) (bv lam y)
    with hw
  by_cases hsi : 0 ≤ sθ lam θ + ((i : ℕ) : ℤ)
  · have hwm : w ∈ VE (sθ lam θ + ((i : ℕ) : ℤ)).toNat := by
      have := vop_mem_VE (abr (ax lam x) (hch lam) (i : ℕ)) (sθ lam θ - hch lam + (i : ℕ))
        (hch lam) (bv lam y) (bv_mem_VE lam y) (by omega)
      have e : (hch lam : ℤ) + (sθ lam θ - hch lam + (i : ℕ)) = sθ lam θ + ((i : ℕ) : ℤ) := by
        ring
      rwa [e] at this
    conv_lhs => rw [coordE_expand _ w hwm]
    rw [map_sum, map_sum, Finset.mul_sum]
    refine (Fintype.sum_equiv (Equiv.subtypeUnivEquiv (fun _ => hsi)).symm _ _ ?_)
    intro σ
    rw [map_smul, map_smul, smul_eq_mul]
    simp only [PcA3Row_G, Equiv.subtypeUnivEquiv_symm_apply]
    ring
  · rw [not_le] at hsi
    have hw0 : w = 0 := vop_eq_zero _ _ (hch lam) _ (bv_mem_VE lam y) (by omega)
    rw [hw0, map_zero, map_zero, mul_zero]
    exact (Fintype.sum_eq_zero _ fun σ => absurd σ.2 (by omega)).symm

theorem Apc_row (lam θ x y u v : ℕ) (hx : x < 2 ^ lam) (hy : y < 2 ^ lam) (hu : u < 2 ^ lam)
    (hv : v < 2 ^ lam) :
    Apc lam θ x y u v = ∑ ℓ ∈ Finset.range (2 ^ crP lam θ), frP lam θ x y ℓ * hrP lam θ u v ℓ := by
  have hc : Fintype.card (RowIdx (hch lam) (sθ lam θ)) ≤ 2 ^ crP lam θ := Nat.le_pow_clog
    (by norm_num) _
  have key : ((Apc lam θ x y u v : ℤ) : ℚ) =
      ((∑ ℓ ∈ Finset.range (2 ^ crP lam θ), frP lam θ x y ℓ * hrP lam θ u v ℓ : ℤ) : ℚ) := by
    unfold Apc
    rw [if_pos ⟨hx, hy, hu, hv⟩,
      toZ_coordE (Qs_mem_Lam (ax_mem_Lam lam x) (bv_mem_Lam lam v) (bv_mem_Lam lam y) _ _),
      ((lemma9 (ax lam x) (bv lam v) (hch lam) (bv_mem_VE lam v) (ax_WtLe lam x) (hch lam)
        (bv lam y) (bv_mem_VE lam y)).1 _), PcA3Row_swap, Int.cast_sum]
    rw [← Finset.sum_subset (Finset.range_subset_range.mpr hc), Finset.sum_range]
    · rw [← Equiv.sum_comp (Fintype.equivFin _).symm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [PcA3Row_term lam θ x y u v k hx hy hu hv k.2]
    · intro ℓ _ hℓ
      rw [Finset.mem_range, not_lt] at hℓ
      have : frP lam θ x y ℓ = 0 := by
        unfold frP
        rw [dif_neg (by omega)]
      rw [this, zero_mul, Int.cast_zero]
  exact_mod_cast key

end RingCSP.Rcsp.Pc
