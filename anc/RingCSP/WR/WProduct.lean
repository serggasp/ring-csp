module

public import RingCSP.WR.WRDefs
public import VariableBound.StepParity

@[expose] public section

namespace RingCSP.WR

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecWRate Finset
open Groundwork Groundwork.Prog PaddedDescent.F VariableBound VariableBound.Net
open ClauseBound.ParityChecks (LD Vof)
open PaddedDescent.F.Mark (qv WfL occ)

variable {X E R : Type} [Fintype X] [Fintype E] [DecidableEq E] [CommRing R]

theorem wprod (V : X → Finset E) (nb : ℕ) (L : List (Finset E)) (φ : X → R)
    (h : AppVariables.Xsum V nb L = 0) :
    ∑ ξ, φ ξ * ((ParityChecks.eta V nb ξ * AppVariables.allEven V L ξ : ℤ) : R) =
      ∑ ξ, if V ξ = ∅ then φ ξ else 0 := by
  refine Finset.sum_congr rfl fun ξ _ => ?_
  rw [VariableBound.StepParity.eta_mul_allEven h ξ]
  split_ifs <;> simp

theorem wcutoff (V : X → Finset E) (L : List (Finset E)) {ν M' : ℕ} (hν : 1 ≤ ν)
    (h2 : (2 : R) ^ ν = 0) (hM : ν - 1 + L.length ≤ M') (ξ : X) :
    ((AppVariables.allEven V L ξ : ℤ) : R) =
      ((∑ S ∈ AppVariables.tup V L M' ξ, ∏ j, ParityChecks.sig (S j).card : ℤ) : R) := by
  have hc : AppVariables.allEven V L ξ ≡
      ∑ S ∈ AppVariables.tup V L M' ξ, ∏ j, ParityChecks.sig (S j).card [ZMOD 2 ^ ν] := by
    have h := VariableBound.StepParity.cutoff (X := Unit) (fun _ => V ξ) L (fun _ => (1 : ℤ)) hν hM
    simp only [one_mul, Fintype.sum_unique] at h
    exact h
  obtain ⟨c, hc'⟩ := Int.ModEq.dvd hc
  have hz : ((∑ S ∈ AppVariables.tup V L M' ξ, ∏ j, ParityChecks.sig (S j).card -
      AppVariables.allEven V L ξ : ℤ) : R) = 0 := by
    rw [show (∑ S ∈ AppVariables.tup V L M' ξ, ∏ j, ParityChecks.sig (S j).card -
      AppVariables.allEven V L ξ : ℤ) = 2 ^ ν * c from by linarith]
    push_cast
    rw [h2, zero_mul]
  rw [Int.cast_sub] at hz
  exact (sub_eq_zero.mp hz).symm

end RingCSP.WR
