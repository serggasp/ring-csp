module

public import RingCSP.Par.ParDefs

@[expose] public section

namespace RingCSP.Par

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecWRate RingCSPSpecParity

theorem ordT_le {D : ℕ} (z : PRing D) {i : ℕ} (hi : i ≤ D) (h : coefT z i ≠ 0) :
    ordT z ≤ (i : WithTop ℕ) := by
  classical
  rw [Nat.cast_withTop]
  unfold ordT
  apply Finset.min_le
  rw [Finset.mem_filter, Finset.mem_range]
  exact ⟨by omega, h⟩

theorem ordT_eq_coe {D : ℕ} {z : PRing D} {i : ℕ} (h : ordT z = (i : WithTop ℕ)) :
    i ≤ D ∧ coefT z i ≠ 0 ∧ ∀ j < i, coefT z j = 0 := by
  classical
  rw [Nat.cast_withTop] at h
  unfold ordT at h
  have hmem := Finset.mem_of_min h
  rw [Finset.mem_filter, Finset.mem_range] at hmem
  refine ⟨by omega, hmem.2, fun j hj => ?_⟩
  by_contra hne
  have hle : ((Finset.range (D + 1)).filter (fun i => coefT z i ≠ 0)).min ≤ WithTop.some j := by
    apply Finset.min_le
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hne⟩
  rw [h] at hle
  exact absurd (WithTop.coe_le_coe.mp hle) (by omega)

theorem ordT_eq_top {D : ℕ} {z : PRing D} (h : ordT z = ⊤) : ∀ i ≤ D, coefT z i = 0 := by
  classical
  unfold ordT at h
  rw [Finset.min_eq_top, Finset.eq_empty_iff_forall_notMem] at h
  intro i hi
  by_contra hne
  exact h i (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hne⟩)

end RingCSP.Par
