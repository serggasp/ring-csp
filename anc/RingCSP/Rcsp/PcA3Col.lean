module

public import RingCSP.Rcsp.PiecesDefs
public import RingCSP.Rcsp.PcA1Int
public import RingCSP.Rcsp.PcA1Mem
public import RingCSP.Rcsp.PcB3Lam
public import RingCSP.Rcsp.PcO1Vop

@[expose] public section

namespace RingCSP.Rcsp.Pc

open MvPolynomial

private theorem PcA3Col_inner (A b ey : V) (h : ℕ) (hey : ey ∈ VE h) (s : ℤ) (i : ℕ) (r : ℤ)
    (ν : Nat.Partition h) :
    coordE h ν (vop A r (vop b ((h : ℤ) - s - i) ey)) =
      ∑ σ : PZ (2 * (h : ℤ) - s - i),
        coordE h ν (vop A r (eP σ.1)) * coordE _ σ.1 (vop b ((h : ℤ) - s - i) ey) := by
  by_cases hz : 0 ≤ 2 * (h : ℤ) - s - i
  · have hmem : vop b ((h : ℤ) - s - i) ey ∈ VE (2 * (h : ℤ) - s - i).toNat := by
      have := vop_mem_VE b ((h : ℤ) - s - i) h ey hey (by omega)
      have e : (h : ℤ) + ((h : ℤ) - s - i) = 2 * (h : ℤ) - s - i := by ring
      rwa [e] at this
    conv_lhs => rw [coordE_expand _ _ hmem]
    rw [map_sum, map_sum]
    rw [← Fintype.sum_equiv (Equiv.subtypeUnivEquiv (fun _ => hz)) _ _ (fun _ => rfl)]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [map_smul, map_smul, smul_eq_mul, mul_comm]
    rfl
  · have h0 : vop b ((h : ℤ) - s - i) ey = 0 := vop_eq_zero b _ h ey hey (by omega)
    rw [h0, map_zero, map_zero]
    exact (Finset.sum_eq_zero fun σ _ => absurd σ.2 hz).symm

private theorem PcA3Col_expand (a b ey : V) (h : ℕ) (hey : ey ∈ VE h) (s : ℤ)
    (ν : Nat.Partition h) :
    coordE h ν (Qs a b h s ey) = ∑ c : ColIdx h s,
      ((-1 : ℚ) ^ (c.1 : ℕ) * coordE h ν (vop (abr a h c.1) (s - h + (c.1 : ℕ)) (eP c.2.1))) *
        coordE _ c.2.1 (vop b ((h : ℤ) - s - (c.1 : ℕ)) ey) := by
  unfold Qs
  rw [LinearMap.sum_apply, map_sum, Finset.sum_range, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.smul_apply, LinearMap.comp_apply, map_smul, smul_eq_mul,
    PcA3Col_inner _ _ _ h hey s i, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  ring

theorem Apc_col (lam θ x y u v : ℕ) (hx : x < 2 ^ lam) (hy : y < 2 ^ lam) (hu : u < 2 ^ lam)
    (hv : v < 2 ^ lam) :
    Apc lam θ x y u v = ∑ ℓ ∈ Finset.range (2 ^ ccP lam θ), fcP lam θ x u ℓ * hcP lam θ y v ℓ := by
  have hcard : Fintype.card (ColIdx (hch lam) (sθ lam θ)) ≤ 2 ^ ccP lam θ :=
    Nat.le_pow_clog one_lt_two _
  have hsub : ∑ ℓ ∈ Finset.range (2 ^ ccP lam θ), fcP lam θ x u ℓ * hcP lam θ y v ℓ =
      ∑ ℓ ∈ Finset.range (Fintype.card (ColIdx (hch lam) (sθ lam θ))),
        fcP lam θ x u ℓ * hcP lam θ y v ℓ := by
    refine (Finset.sum_subset (Finset.range_subset_range.2 hcard) fun ℓ _ hℓ => ?_).symm
    have : ¬ ℓ < Fintype.card (ColIdx (hch lam) (sθ lam θ)) := by simpa using hℓ
    unfold fcP
    rw [dif_neg this, zero_mul]
  rw [hsub, Finset.sum_range]
  apply Int.cast_injective (α := ℚ)
  rw [Int.cast_sum]
  have hF : ∀ ℓ : Fin (Fintype.card (ColIdx (hch lam) (sθ lam θ))),
      ((fcP lam θ x u ℓ : ℤ) : ℚ) =
        (-1 : ℚ) ^ (((Fintype.equivFin _).symm ℓ : ColIdx (hch lam) (sθ lam θ)).1 : ℕ) *
          coordE (hch lam) (muP lam u)
          (vop (abr (ax lam x) (hch lam) ((Fintype.equivFin _).symm ℓ).1)
            (sθ lam θ - hch lam + (((Fintype.equivFin _).symm ℓ).1 : ℕ))
            (eP ((Fintype.equivFin _).symm ℓ).2.1)) := by
    rintro ⟨ℓ, hℓ⟩
    unfold fcP
    rw [dif_pos hℓ, if_pos ⟨hx, hu⟩]
    push_cast
    rw [toZ_coordE (claim1 (abr_mem_Lam (ax_mem_Lam lam x) _ _) _
      (show eP _ ∈ Lam from eM_mem_Lam _))]
  have hH : ∀ ℓ : Fin (Fintype.card (ColIdx (hch lam) (sθ lam θ))),
      ((hcP lam θ y v ℓ : ℤ) : ℚ) =
        coordE _ ((Fintype.equivFin _).symm ℓ : ColIdx (hch lam) (sθ lam θ)).2.1
          (vop (bv lam v) ((hch lam : ℤ) - sθ lam θ - (((Fintype.equivFin _).symm ℓ).1 : ℕ))
            (bv lam y)) := by
    rintro ⟨ℓ, hℓ⟩
    unfold hcP
    rw [dif_pos hℓ, if_pos ⟨hy, hv⟩]
    rw [toZ_coordE (claim1 (bv_mem_Lam lam v) _ (bv_mem_Lam lam y))]
  simp only [Int.cast_mul, hF, hH]
  rw [Equiv.sum_comp (Fintype.equivFin (ColIdx (hch lam) (sθ lam θ))).symm
    (fun c : ColIdx (hch lam) (sθ lam θ) => ((-1 : ℚ) ^ (c.1 : ℕ) * coordE (hch lam) (muP lam u)
          (vop (abr (ax lam x) (hch lam) c.1) (sθ lam θ - hch lam + (c.1 : ℕ)) (eP c.2.1))) *
        coordE _ c.2.1 (vop (bv lam v) ((hch lam : ℤ) - sθ lam θ - (c.1 : ℕ)) (bv lam y)))]
  unfold Apc
  rw [if_pos ⟨hx, hy, hu, hv⟩,
    toZ_coordE (Qs_mem_Lam (ax_mem_Lam lam x) (bv_mem_Lam lam v) (bv_mem_Lam lam y) _ _),
    PcA3Col_expand _ _ _ _ (bv_mem_VE lam y)]

end RingCSP.Rcsp.Pc
