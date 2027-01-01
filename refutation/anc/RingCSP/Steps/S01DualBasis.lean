module

public import RingCSP.SpecSteps
public import RingCSP.Rcsp.PcB2Basis
public import RingCSP.Rcsp.PcB3Lam
public import RingCSP.Rcsp.PcB3Coord
public import RingCSP.Rcsp.PcD3PerpLam
public import RingCSP.Rcsp.PcD6Dual
public import RingCSP.Rcsp.PcD0Hall

@[expose] public section

namespace RingCSP.Steps

open Finset MvPolynomial RingCSPSpecSteps RingCSP.Rcsp RingCSP.Rcsp.Pc

theorem S01_wcomp_of_mem (E : ℕ) {v : V} (hv : v ∈ VE E) : wcomp E v = v := by
  unfold wcomp
  rw [weightedHomogeneousComponent_of_mem hv]
  simp

theorem S01_coordE_dual (E : ℕ) (ν : Nat.Partition E) {v : V} (hv : v ∈ VE E) :
    coordE E ν v = hall (dualF E ν) v := by
  rw [coordE_eq_hall, S01_wcomp_of_mem E hv]

theorem S01_hall_sum_right {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : V) (g : ι → V) :
    hall f (∑ i ∈ s, g i) = ∑ i ∈ s, hall f (g i) := by
  induction s using Finset.induction_on with
  | empty => simpa using hall_smul_right 0 f 0
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hall_add_right, ih]

theorem lemDualBasis : LemDualBasis := by
  intro E
  refine ⟨⟨ebasis_cond E, fun q hq hqL => ⟨coordE_expand E q hq, fun ν => coordE_int E ν hqL⟩⟩,
    fun q hq f hf => perp_mem_Lam hq hf, ⟨dualF E, dualF_mem_VE E, hall_dualF E⟩, ?_⟩
  intro f hfV hfD γ
  -- the identity `hall (f β) q = coordE β q` on `VE E`
  have hS1 : ∀ β, ∀ q ∈ VE E, hall (f β) q = coordE E β q := by
    intro β q hq
    calc hall (f β) q = hall (f β) (∑ ν, coordE E ν q • eP ν) :=
          congrArg (hall (f β)) (coordE_expand E q hq)
      _ = ∑ ν, coordE E ν q * hall (f β) (eP ν) := by
          rw [S01_hall_sum_right]
          simp only [hall_smul_right]
      _ = coordE E β q := by simp [hfD]
  have hkey : ∀ β' : Nat.Partition E, coordE E β' (f γ) = coordE E β' (dualF E γ) := by
    intro β'
    rw [S01_coordE_dual E β' (hfV γ), hall_symm, hS1 γ (dualF E β') (dualF_mem_VE E β'),
      S01_coordE_dual E γ (dualF_mem_VE E β'), S01_coordE_dual E β' (dualF_mem_VE E γ),
      hall_symm]
  have hfeq : f γ = dualF E γ := by
    calc f γ = ∑ ν, coordE E ν (f γ) • eP ν := coordE_expand E _ (hfV γ)
      _ = ∑ ν, coordE E ν (dualF E γ) • eP ν := Finset.sum_congr rfl fun ν _ => by rw [hkey ν]
      _ = dualF E γ := (coordE_expand E _ (dualF_mem_VE E γ)).symm
  refine ⟨?_, fun q hq => (hS1 γ q hq).symm⟩
  rw [hfeq]
  exact dualF_mem_Lam E γ

end RingCSP.Steps
