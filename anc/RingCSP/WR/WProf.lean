module

public import RingCSP.WR.WRDefs
public import VariableBound.Net.Main

@[expose] public section

namespace RingCSP.WR

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecWRate Finset
open Groundwork Groundwork.Prog PaddedDescent.F VariableBound VariableBound.Net
open ClauseBound.ParityChecks (LD Vof)
open PaddedDescent.F.Mark (qv WfL occ)

variable {R : Type} [CommRing R]

private theorem WRM10_sum_list {R : Type} [AddCommMonoid R] (G : ℕ → R) (p : ℕ → Bool) (N : ℕ) :
    (((List.range N).filter p).map G).sum =
      ∑ y ∈ Finset.range N, if p y = true then G y else 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.filter_append, List.map_append, List.sum_append, ih,
      Finset.sum_range_succ]
    by_cases h : p N = true <;> simp [h]

theorem sum_prof {k g n : ℕ} {D : Dat} (hg : 0 < g) (hW : WfD k n D) (nb M : ℕ)
    (u : (Fin n → Bool) → R) :
    ∑ σ : Fin n → Bool, u σ *
        ((∑ P ∈ (vset (Mark.ext σ) D).powerset,
          by classical exact if Lim nb M D true P then wt D true P else 0 : ℤ) : R) =
      ((admList k g n nb M D).map fun y => ∑ σ : Fin n → Bool, u σ *
        ((∑ P ∈ (vset (Mark.ext σ) D).powerset,
          by classical exact if Match g n D y P then wt D true P else 0 : ℤ) : R)).sum := by
  classical
  -- per set P: the indicator of the limits is the sum over the profiles of the matching ones
  have hP : ∀ σ : Fin n → Bool, ∀ P ∈ (vset (Mark.ext σ) D).powerset,
      (if Lim nb M D true P then wt D true P else 0 : ℤ) =
        ∑ y ∈ Finset.range (nPr g D),
          if admD k g n nb M D true y = true ∧ Match g n D y P then wt D true P else 0 := by
    intro σ P hPm
    have hsub : P ⊆ Finset.range (objs D).length :=
      (Finset.mem_powerset.1 hPm).trans (Finset.filter_subset _ _)
    have h := VariableBound.Net.Main.prof k g n nb M D true P hg hW hsub
    have e : ∑ y ∈ Finset.range (nPr g D),
        (if admD k g n nb M D true y = true ∧ Match g n D y P then wt D true P else 0 : ℤ) =
        wt D true P * ∑ y ∈ Finset.range (nPr g D),
          (if admD k g n nb M D true y = true ∧ Match g n D y P then (1 : ℤ) else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      split_ifs <;> simp
    rw [e, h]
    split_ifs <;> simp
  -- the sum over the sets P, for one σ, as a sum over the admissible profiles
  have hS : ∀ σ : Fin n → Bool,
      (∑ P ∈ (vset (Mark.ext σ) D).powerset,
          (if Lim nb M D true P then wt D true P else 0 : ℤ)) =
        ∑ y ∈ Finset.range (nPr g D), if admD k g n nb M D true y = true then
          (∑ P ∈ (vset (Mark.ext σ) D).powerset,
            (if Match g n D y P then wt D true P else 0 : ℤ)) else 0 := by
    intro σ
    rw [Finset.sum_congr rfl (fun P hPm => hP σ P hPm), Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hA : admD k g n nb M D true y = true <;> simp [hA]
  have hL : ∀ σ : Fin n → Bool, u σ *
      Int.cast (∑ P ∈ (vset (Mark.ext σ) D).powerset,
          (if Lim nb M D true P then wt D true P else 0 : ℤ)) =
        ∑ y ∈ Finset.range (nPr g D), if admD k g n nb M D true y = true then
          u σ * Int.cast (∑ P ∈ (vset (Mark.ext σ) D).powerset,
            (if Match g n D y P then wt D true P else 0 : ℤ)) else 0 := by
    intro σ
    rw [hS σ, Int.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hA : admD k g n nb M D true y = true <;> simp [hA]
  rw [Finset.sum_congr rfl fun σ _ => hL σ, Finset.sum_comm]
  unfold admList
  rw [WRM10_sum_list (fun y => ∑ σ : Fin n → Bool, u σ *
        Int.cast (∑ P ∈ (vset (Mark.ext σ) D).powerset,
          (if Match g n D y P then wt D true P else 0 : ℤ)))
      (fun y => admD k g n nb M D true y) (nPr g D)]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hA : admD k g n nb M D true y = true <;> simp [hA, Finset.mul_sum]

end RingCSP.WR
