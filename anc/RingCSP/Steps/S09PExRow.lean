module

public import RingCSP.SpecSteps
public import RingCSP.Rcsp.PcA3Row
public import RingCSP.Rcsp.PcA4Card
public import RingCSP.Rcsp.PcA1Int
public import RingCSP.Rcsp.PcA1Mem
public import RingCSP.Rcsp.PcB3Coord
public import RingCSP.Rcsp.PcC1Claim
public import RingCSP.Rcsp.PcC2Phi
public import RingCSP.Rcsp.PcD6Dual
public import RingCSP.Rcsp.PcL7Lemma9
public import RingCSP.Rcsp.PcN1Homog
public import RingCSP.Rcsp.PcN3Lam
public import RingCSP.Rcsp.PcO1Vop
public import RingCSP.Rcsp.PcT1Lemma10

@[expose] public section

namespace RingCSP.Steps

open Finset MvPolynomial RingCSPSpecSteps RingCSP.Rcsp RingCSP.Rcsp.Pc

private theorem S09_eP_mem (h : ℕ) (ν : Nat.Partition h) : eP ν ∈ VE h := by
  have hm := eM_mem_VE ν.parts
  rw [Nat.Partition.parts_sum] at hm
  exact hm

private theorem S09_eP_Lam {n : ℕ} (ν : Nat.Partition n) : eP ν ∈ Lam :=
  eM_mem_Lam _

private theorem S09_hall_eq (E : ℕ) (ν : Nat.Partition E) (w : V) (hw : w ∈ VE E) :
    hall (dualF E ν) w = coordE E ν w := by
  have hwc : wcomp E w = w := by
    unfold wcomp
    rw [weightedHomogeneousComponent_of_mem hw, if_pos rfl]
  rw [coordE_eq_hall, hwc]

private theorem S09_qsw_mem (a b : V) (h : ℕ) (s : ℤ) (c : V) (hc : c ∈ VE h) :
    QsSwap a b h s c ∈ VE h := by
  unfold QsSwap
  rw [LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [LinearMap.smul_apply, LinearMap.comp_apply]
  refine Submodule.smul_mem _ _ ?_
  by_cases hsi : 0 ≤ s + (i : ℤ)
  · have h1 : vop (abr a h i) (s - h + i) c ∈ VE (s + (i : ℤ)).toNat := by
      have h0 := vop_mem_VE (abr a h i) (s - h + i) h c hc (by omega)
      have e : (h : ℤ) + (s - h + i) = s + i := by ring
      rwa [e] at h0
    have h2 := vop_mem_VE b ((h : ℤ) - s - i) _ _ h1 (by rw [Int.toNat_of_nonneg hsi]; omega)
    have e2 : ((s + (i : ℤ)).toNat : ℤ) + ((h : ℤ) - s - i) = h := by
      rw [Int.toNat_of_nonneg hsi]; ring
    rwa [e2, Int.toNat_natCast] at h2
  · have h0 : vop (abr a h i) (s - h + i) c = 0 := vop_eq_zero _ _ h c hc (by omega)
    rw [h0, map_zero]
    exact Submodule.zero_mem _

private theorem S09_term (h : ℕ) (s : ℤ) (i : ℕ) (a b c : V) (hc : c ∈ VE h)
    (ν : Nat.Partition h) :
    coordE h ν (vop b ((h : ℤ) - s - i) (vop (abr a h i) (s - h + i) c)) =
      ∑ β : PZ (s + (i : ℤ)), coordE _ β.1 (vop (abr a h i) (s - h + i) c) *
        coordE h ν (vop b ((h : ℤ) - s - i) (eP β.1)) := by
  by_cases hsi : 0 ≤ s + (i : ℤ)
  · have hwm : vop (abr a h i) (s - h + i) c ∈ VE (s + (i : ℤ)).toNat := by
      have h0 := vop_mem_VE (abr a h i) (s - h + i) h c hc (by omega)
      have e : (h : ℤ) + (s - h + i) = s + i := by ring
      rwa [e] at h0
    conv_lhs => rw [coordE_expand _ _ hwm]
    simp only [map_sum, map_smul, smul_eq_mul]
    refine Fintype.sum_equiv (Equiv.subtypeUnivEquiv (fun _ => hsi)).symm _ _ fun σ => ?_
    simp [Equiv.subtypeUnivEquiv_symm_apply]
  · have hw0 : vop (abr a h i) (s - h + i) c = 0 := vop_eq_zero _ _ h c hc (by omega)
    simp only [hw0, map_zero, zero_mul]
    exact (Fintype.sum_eq_zero _ fun β => absurd β.2 hsi).symm

theorem pex_row (lam h : ℕ) (hl : 1 ≤ lam) (hh : 1 ≤ h) (hp : 2 ^ lam ≤ pcount h)
    (μ : ℕ → Nat.Partition h) (hμ : ∀ x y, x < 2 ^ lam → y < 2 ^ lam → μ x = μ y → x = y)
    (θ : ℤ) (hθ : |θ| ≤ 2 * (h : ℤ)) :
    ∃ (ι : Type) (_ : Fintype ι), Fintype.card ι ≤ (2 * h + 1) * pcount (2 * (h : ℤ) + θ).toNat ∧
      ∃ F G : ℕ → ℕ → ι → ℤ, ∀ x y u v, x < 2 ^ lam → y < 2 ^ lam → u < 2 ^ lam →
        v < 2 ^ lam → Aex h μ θ x y u v = ∑ l, ((F x y l * G u v l : ℤ) : ℚ) := by
  have hs1 : -(2 * (h : ℤ)) ≤ θ := (abs_le.mp hθ).1
  have hs2 : θ ≤ 2 * (h : ℤ) := (abs_le.mp hθ).2
  refine ⟨RowIdx h θ, inferInstance, card_RowIdx_le h θ hs1 hs2,
    fun x y l => (-1 : ℤ) ^ (l.1 : ℕ) * toZ (coordE _ l.2.1
      (vop (abr (Phi (dualF h (μ x))) h (l.1 : ℕ)) (θ - h + (l.1 : ℕ)) (eP (μ y)))),
    fun u v l => toZ (coordE h (μ u) (vop (eP (μ v)) ((h : ℤ) - θ - ((l.1 : ℕ) : ℤ)) (eP l.2.1))),
    ?_⟩
  intro x y u v _ _ _ _
  have haL : Phi (dualF h (μ x)) ∈ Lam := Phi_Lam (dualF_mem_Lam h (μ x))
  have haW : WtLe (Phi (dualF h (μ x))) h := Phi_WtLe _ _ (dualF_mem_VE h (μ x))
  have hbV : eP (μ v) ∈ VE h := S09_eP_mem h (μ v)
  have hcV : eP (μ y) ∈ VE h := S09_eP_mem h (μ y)
  have hcL : eP (μ y) ∈ Lam := S09_eP_Lam (μ y)
  have hbL : eP (μ v) ∈ Lam := S09_eP_Lam (μ v)
  have hAex : Aex h μ θ x y u v =
      coordE h (μ u) (QsSwap (Phi (dualF h (μ x))) (eP (μ v)) h θ (eP (μ y))) := by
    unfold Aex
    rw [(lemma9 _ _ h hbV haW h _ hcV).1 θ,
      S09_hall_eq h (μ u) _ (S09_qsw_mem (Phi (dualF h (μ x))) (eP (μ v)) h θ _ hcV)]
  rw [hAex]
  unfold QsSwap
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, map_sum, map_smul,
    smul_eq_mul]
  rw [Finset.sum_range, Fintype.sum_sigma]
  refine Fintype.sum_congr _ _ fun i => ?_
  rw [S09_term h θ (i : ℕ) _ _ _ hcV (μ u), Finset.mul_sum]
  refine Fintype.sum_congr _ _ fun β => ?_
  have hwL : vop (abr (Phi (dualF h (μ x))) h (i : ℕ)) (θ - h + (i : ℕ)) (eP (μ y)) ∈ Lam :=
    claim1 (abr_mem_Lam haL h (i : ℕ)) _ hcL
  have hgL : vop (eP (μ v)) ((h : ℤ) - θ - ((i : ℕ) : ℤ)) (eP β.1) ∈ Lam :=
    claim1 hbL _ (S09_eP_Lam β.1)
  push_cast
  rw [toZ_coordE hwL _ _, toZ_coordE hgL _ _]
  ring

end RingCSP.Steps
