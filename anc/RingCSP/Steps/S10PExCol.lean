module

public import RingCSP.SpecSteps
public import RingCSP.Rcsp.PcA3Col
public import RingCSP.Rcsp.PcA4Card
public import RingCSP.Rcsp.PcD6Dual
public import RingCSP.Rcsp.PcC2Phi
public import RingCSP.Rcsp.PcC1Claim
public import RingCSP.Rcsp.PcN1Homog
public import RingCSP.Rcsp.PcN3Lam
public import RingCSP.Rcsp.PcB3Coord
public import RingCSP.Rcsp.PcA1Int
public import RingCSP.Rcsp.PcA1Mem
public import RingCSP.Rcsp.PcO1Vop

@[expose] public section

namespace RingCSP.Steps

open Finset MvPolynomial RingCSPSpecSteps RingCSP.Rcsp RingCSP.Rcsp.Pc

private theorem S10_inner (A b ey : V) (h : ℕ) (hey : ey ∈ VE h) (s : ℤ) (i : ℕ) (r : ℤ)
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

private theorem S10_expand (a b ey : V) (h : ℕ) (hey : ey ∈ VE h) (s : ℤ)
    (ν : Nat.Partition h) :
    coordE h ν (Qs a b h s ey) = ∑ c : ColIdx h s,
      ((-1 : ℚ) ^ (c.1 : ℕ) * coordE h ν (vop (abr a h c.1) (s - h + (c.1 : ℕ)) (eP c.2.1))) *
        coordE _ c.2.1 (vop b ((h : ℤ) - s - (c.1 : ℕ)) ey) := by
  unfold Qs
  rw [LinearMap.sum_apply, map_sum, Finset.sum_range, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.smul_apply, LinearMap.comp_apply, map_smul, smul_eq_mul,
    S10_inner _ _ _ h hey s i, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  ring

private theorem S10_comp_mem (a b : V) (r1 r2 : ℤ) (E : ℕ) (g : V) (hg : g ∈ VE E)
    (hr : r1 + r2 = 0) : vop a r1 (vop b r2 g) ∈ VE E := by
  by_cases h2 : 0 ≤ (E : ℤ) + r2
  · have h1 := vop_mem_VE b r2 E g hg h2
    have h3 := vop_mem_VE a r1 _ _ h1 (by omega)
    have h4 : (((((E : ℤ) + r2).toNat : ℕ) : ℤ) + r1).toNat = E := by omega
    rwa [h4] at h3
  · rw [vop_eq_zero b r2 E g hg (by omega), map_zero]
    exact Submodule.zero_mem _

private theorem S10_Qs_mem (a b : V) (h : ℕ) (s : ℤ) (E : ℕ) (g : V) (hg : g ∈ VE E) :
    Qs a b h s g ∈ VE E := by
  simp only [Qs, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (S10_comp_mem _ _ _ _ E g hg (by ring))

private theorem S10_hall (E : ℕ) (ν : Nat.Partition E) (w : V) (hw : w ∈ VE E) :
    hall (dualF E ν) w = coordE E ν w := by
  rw [coordE_eq_hall]
  have hc : wcomp E w = w := by
    unfold wcomp
    rw [weightedHomogeneousComponent_of_mem hw, if_pos rfl]
  rw [hc]

private theorem S10_eP_Lam {E : ℕ} (ν : Nat.Partition E) : eP ν ∈ Lam := eM_mem_Lam _

theorem pex_col (lam h : ℕ) (hl : 1 ≤ lam) (hh : 1 ≤ h) (hp : 2 ^ lam ≤ pcount h)
    (μ : ℕ → Nat.Partition h) (hμ : ∀ x y, x < 2 ^ lam → y < 2 ^ lam → μ x = μ y → x = y)
    (θ : ℤ) (hθ : |θ| ≤ 2 * (h : ℤ)) :
    ∃ (ι : Type) (_ : Fintype ι), Fintype.card ι ≤ (2 * h + 1) * pcount (2 * (h : ℤ) - θ).toNat ∧
      ∃ F G : ℕ → ℕ → ι → ℤ, ∀ x y u v, x < 2 ^ lam → y < 2 ^ lam → u < 2 ^ lam →
        v < 2 ^ lam → Aex h μ θ x y u v = ∑ l, ((F x u l * G y v l : ℤ) : ℚ) := by
  obtain ⟨hs1, hs2⟩ := abs_le.mp hθ
  refine ⟨ColIdx h θ, inferInstance, card_ColIdx_le h θ hs1 hs2,
    fun x u c => (-1 : ℤ) ^ (c.1 : ℕ) * toZ (coordE h (μ u)
      (vop (abr (Phi (dualF h (μ x))) h (c.1 : ℕ)) (θ - h + (c.1 : ℕ)) (eP c.2.1))),
    fun y v c => toZ (coordE _ c.2.1
      (vop (eP (μ v)) ((h : ℤ) - θ - (c.1 : ℕ)) (eP (μ y)))), ?_⟩
  intro x y u v _ _ _ _
  dsimp only
  have hA : Phi (dualF h (μ x)) ∈ Lam := Phi_Lam (dualF_mem_Lam _ _)
  have hf : eP (μ y) ∈ VE h := by
    have h0 := eM_mem_VE (μ y).parts
    rw [Nat.Partition.parts_sum] at h0
    exact h0
  unfold Aex
  rw [S10_hall h (μ u) _ (S10_Qs_mem _ _ h θ h _ hf), S10_expand _ _ _ h hf θ (μ u)]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hX : vop (abr (Phi (dualF h (μ x))) h (c.1 : ℕ)) (θ - h + (c.1 : ℕ)) (eP c.2.1) ∈ Lam :=
    claim1 (abr_mem_Lam hA h _) _ (S10_eP_Lam _)
  have hY : vop (eP (μ v)) ((h : ℤ) - θ - (c.1 : ℕ)) (eP (μ y)) ∈ Lam :=
    claim1 (S10_eP_Lam _) _ (S10_eP_Lam _)
  push_cast
  rw [toZ_coordE hX, toZ_coordE hY]

end RingCSP.Steps
