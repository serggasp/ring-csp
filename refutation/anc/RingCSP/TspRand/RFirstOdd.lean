module

public import RingCSP.TspRand.RDefs

@[expose] public section

namespace RingCSP.TspRand

open Finset RingCSPSpecCont RingCSP.Cont RingCSP.ContSp

theorem firstOddSpec_some (P : Digraph) (j : ℕ) (h : firstOddSpec P = some j) :
    j ≤ P.n * P.W ∧ rCoef P j % 2 = 1 ∧ ∀ i < j, rCoef P i % 2 = 0 := by
  unfold firstOddSpec at h
  rw [List.find?_eq_some_iff_getElem] at h
  obtain ⟨hp, k, hk, hget, hmin⟩ := h
  have hkj : k = j := by
    rw [List.getElem_range] at hget
    exact hget
  subst hkj
  have hjN : k < P.n * P.W + 1 := by simpa using hk
  refine ⟨by omega, by simpa using hp, ?_⟩
  intro i hi
  have hi' := hmin i hi
  rw [List.getElem_range] at hi'
  have hnot : ¬ (rCoef P i % 2 = 1) := by
    intro h1
    simp [h1] at hi'
  omega

theorem firstOddSpec_of_odd (P : Digraph) (j : ℕ) (hj : j ≤ P.n * P.W)
    (hodd : rCoef P j % 2 = 1) : ∃ i, firstOddSpec P = some i ∧ i ≤ j := by
  unfold firstOddSpec
  cases hf : (List.range (P.n * P.W + 1)).find? (fun j => rCoef P j % 2 == 1) with
  | none =>
    exfalso
    rw [List.find?_eq_none] at hf
    have hjmem : j ∈ List.range (P.n * P.W + 1) := by
      rw [List.mem_range]; omega
    exact hf j hjmem (by simp [hodd])
  | some i =>
    refine ⟨i, rfl, ?_⟩
    rw [List.find?_eq_some_iff_getElem] at hf
    obtain ⟨_, k, hk, hget, hmin⟩ := hf
    rw [List.getElem_range] at hget
    subst hget
    by_contra hlt
    have hjk : j < k := by omega
    have hjlen : j < (List.range (P.n * P.W + 1)).length := by
      simp only [List.length_range]; omega
    have hmj := hmin j hjk
    rw [List.getElem_range] at hmj
    simp [hodd] at hmj

end RingCSP.TspRand
