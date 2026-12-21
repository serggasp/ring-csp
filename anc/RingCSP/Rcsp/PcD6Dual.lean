module

public import RingCSP.Rcsp.PiecesDefs
public import RingCSP.Rcsp.PcD5Det
public import RingCSP.Rcsp.PcD3PerpLam
public import RingCSP.Rcsp.PcB3Lam
public import RingCSP.Rcsp.PcN3LamH
public import RingCSP.Rcsp.PcD0Hall

@[expose] public section

namespace RingCSP.Rcsp.Pc

open MvPolynomial

private lemma PcD6Dual_hall_zero_right (f : V) : hall f 0 = 0 := by
  simpa using hall_smul_right 0 f 0

private lemma PcD6Dual_hall_zero_left (g : V) : hall 0 g = 0 := by
  simpa using hall_smul_left 0 0 g

private lemma PcD6Dual_hall_sum_right {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : V)
    (g : ι → V) : hall f (∑ i ∈ s, g i) = ∑ i ∈ s, hall f (g i) := by
  induction s using Finset.induction_on with
  | empty => simpa using PcD6Dual_hall_zero_right f
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hall_add_right, ih]

private lemma PcD6Dual_hall_sum_left {ι : Type*} [DecidableEq ι] (s : Finset ι) (g : V)
    (f : ι → V) : hall (∑ i ∈ s, f i) g = ∑ i ∈ s, hall (f i) g := by
  induction s using Finset.induction_on with
  | empty => simpa using PcD6Dual_hall_zero_left g
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hall_add_left, ih]

private lemma PcD6Dual_hP_mem_VE {E : ℕ} (μ : Nat.Partition E) : hP μ ∈ VE E := by
  have h := hM_mem_VE μ.parts
  rw [μ.parts_sum] at h
  exact h

private lemma PcD6Dual_eP_mem_VE {E : ℕ} (ν : Nat.Partition E) : eP ν ∈ VE E := by
  have h := eM_mem_VE ν.parts
  rw [ν.parts_sum] at h
  exact h

private lemma PcD6Dual_hP_mem_Lam {E : ℕ} (μ : Nat.Partition E) : hP μ ∈ Lam :=
  hM_mem_Lam μ.parts

private lemma PcD6Dual_eP_mem_Lam {E : ℕ} (ν : Nat.Partition E) : eP ν ∈ Lam :=
  eM_mem_Lam ν.parts

private lemma PcD6Dual_hall_int {E : ℕ} (μ ν : Nat.Partition E) :
    ∃ z : ℤ, hall (hP μ) (eP ν) = z := by
  have h1 := perp_mem_Lam (PcD6Dual_hP_mem_Lam μ) (PcD6Dual_eP_mem_Lam ν)
  rw [perp_eq_C_hall (PcD6Dual_hP_mem_VE μ) (PcD6Dual_eP_mem_VE ν)] at h1
  obtain ⟨z, hz⟩ := coeff_zero_int h1
  exact ⟨z, by rw [← hz, coeff_C]; simp⟩

theorem gram_int (E : ℕ) (μ ν : Nat.Partition E) : ∃ z : ℤ, gram E μ ν = z :=
  PcD6Dual_hall_int μ ν

theorem gramInv_int (E : ℕ) (μ ν : Nat.Partition E) : ∃ z : ℤ, (gram E)⁻¹ μ ν = z := by
  choose Z hZ using gram_int E
  let Zm : Matrix (Nat.Partition E) (Nat.Partition E) ℤ := Matrix.of fun μ ν => Z μ ν
  have hgram : gram E = (Int.castRingHom ℚ).mapMatrix Zm := by
    ext μ ν
    simp [Zm, hZ]
  have hdet : (gram E).det = ((Zm.det : ℤ) : ℚ) := by
    rw [hgram, ← RingHom.map_det]
    simp
  have hdetZ : Zm.det = 1 ∨ Zm.det = -1 := by
    rcases gram_det E with h | h
    · left
      rw [hdet] at h
      exact_mod_cast h
    · right
      rw [hdet] at h
      exact_mod_cast h
  refine ⟨Zm.det * Zm.adjugate μ ν, ?_⟩
  rw [Matrix.inv_def, hgram, ← RingHom.map_adjugate, ← RingHom.map_det]
  rw [Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  rcases hdetZ with h | h <;> simp [h, RingHom.mapMatrix_apply]

theorem hall_dualF (E : ℕ) (ν ρ : Nat.Partition E) :
    hall (dualF E ν) (eP ρ) = if ν = ρ then 1 else 0 := by
  have hunit : IsUnit (gram E).det := by
    rcases gram_det E with h | h <;> rw [h]
    exacts [isUnit_one, isUnit_one.neg]
  unfold dualF
  rw [PcD6Dual_hall_sum_left]
  simp only [hall_smul_left]
  show ∑ σ, (gram E)⁻¹ ν σ * gram E σ ρ = _
  rw [← Matrix.mul_apply, Matrix.nonsing_inv_mul _ hunit, Matrix.one_apply]

theorem dualF_mem_Lam (E : ℕ) (ν : Nat.Partition E) : dualF E ν ∈ Lam := by
  choose Z hZ using gramInv_int E
  unfold dualF
  simp only [hZ]
  refine Submodule.sum_mem _ fun ρ _ => ?_
  rw [Int.cast_smul_eq_zsmul ℚ]
  exact Submodule.smul_mem _ _ (PcD6Dual_hP_mem_Lam ρ)

theorem dualF_mem_VE (E : ℕ) (ν : Nat.Partition E) : dualF E ν ∈ VE E := by
  unfold dualF
  refine Submodule.sum_mem _ fun ρ _ => ?_
  exact Submodule.smul_mem _ _ (PcD6Dual_hP_mem_VE ρ)

theorem coordE_eq_hall (E : ℕ) (ν : Nat.Partition E) (v : V) :
    coordE E ν v = hall (dualF E ν) (wcomp E v) := by
  have hw : wcomp E v ∈ VE E := by
    unfold wcomp VE
    rw [mem_weightedHomogeneousSubmodule]
    exact weightedHomogeneousComponent_isWeightedHomogeneous E v
  rw [← coordE_wcomp E ν v]
  generalize wcomp E v = w at hw ⊢
  have key := coordE_expand E w hw
  symm
  calc hall (dualF E ν) w = hall (dualF E ν) (∑ ρ, coordE E ρ w • eP ρ) :=
        congrArg (hall (dualF E ν)) key
    _ = ∑ ρ, coordE E ρ w * hall (dualF E ν) (eP ρ) := by
        rw [PcD6Dual_hall_sum_right]
        simp only [hall_smul_right]
    _ = coordE E ν w := by simp [hall_dualF]

end RingCSP.Rcsp.Pc
