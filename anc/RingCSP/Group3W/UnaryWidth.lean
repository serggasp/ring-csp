module

public import RingCSP.SpecGroup3

@[expose] public section

namespace RingCSP.Group3W

open RingCSPSpecGroup3

theorem totalWidth_le_n (I : WInst) (hI : I.WellFormed) (h1 : ∀ c ∈ I.C, c.scope.length = 1)
    (hnd : (I.C.map fun c => c.scope).Nodup) : I.totalWidth ≤ I.n := by
  have hw : (I.C.map fun c => c.scope.length) = I.C.map fun _ => 1 :=
    List.map_congr_left (fun c hc => h1 c hc)
  have hsum : I.totalWidth = I.C.length := by
    unfold WInst.totalWidth
    rw [hw]
    simp
  have hsub : (I.C.map fun c => c.scope) ⊆ (List.range I.n).map (fun x => [x]) := by
    intro s hs
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hs
    obtain ⟨hx, -, -⟩ := hI.2 c hc
    obtain ⟨x, hx'⟩ := List.length_eq_one_iff.1 (h1 c hc)
    refine List.mem_map.2 ⟨x, List.mem_range.2 (hx x ?_), ?_⟩
    · rw [hx']; exact List.mem_singleton_self x
    · exact hx'.symm
  have hle := (hnd.subperm hsub).length_le
  simp only [List.length_map, List.length_range] at hle
  rw [hsum]
  exact hle
end RingCSP.Group3W
