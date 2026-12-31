module

public import RingCSP.Sparse3.HLDefs

@[expose] public section

namespace RingCSP.Sparse3

open Finset RingCSPSpecSparsify RingCSP.Sparse

theorem HRuleDeg_main (N Δ : ℕ) : IsDegRule Δ (degRuleC N Δ) := by
  intro S G
  unfold degRuleC
  split_ifs with h
  · have hmem := Finset.min'_mem _ h
    rw [Finset.mem_filter] at hmem
    refine ⟨⟨fun h' => ?_, fun hall => ?_⟩, ?_⟩
    · cases h'
    · exact absurd (hall _ hmem.2.1) (not_le.mpr hmem.2.2)
    · intro Q F hQF
      simp only [Option.some.injEq, Prod.mk.injEq] at hQF
      obtain ⟨rfl, rfl⟩ := hQF
      exact ⟨_, hmem.2.1, hmem.2.2, rfl, rfl⟩
  · rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
    refine ⟨⟨fun _ => ?_, fun _ => rfl⟩, fun Q F hQF => ?_⟩
    · intro v hv
      by_contra hlt
      exact h (Finset.mem_univ v) ⟨hv, not_le.mp hlt⟩
    · cases hQF

end RingCSP.Sparse3
