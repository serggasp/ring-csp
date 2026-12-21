module

public import RingCSP.Sparse.QRRun

@[expose] public section

namespace RingCSP.Sparse

open Finset RingCSPSpecSparsify

variable {V : Type} [Fintype V] [DecidableEq V]

theorem QRIndep_run (R : QueryRule V) (hR : R.Valid) (H : Hyp V) (I : Finset V)
    (hI : IsIndep H I) : ∀ t, (runN R H I t).1 ⊆ I ∧ IsIndep (runN R H I t).2 I := by
  intro t
  induction t with
  | zero => exact ⟨by simp [runN], by simpa [runN] using hI⟩
  | succ n ih =>
    obtain ⟨hS, hH⟩ := ih
    rw [QRRun_succ]
    unfold runStep
    rcases hcase : R (runN R H I n).1 (runN R H I n).2 with _ | ⟨Q, F⟩
    · dsimp only
      exact ⟨hS, hH⟩
    · dsimp only
      have hvalid := hR _ _ _ _ hcase
      split_ifs with hQ
      · refine ⟨Finset.union_subset hS hQ, ?_⟩
        intro E hE hEsub
        rcases Finset.mem_union.1 (Finset.filter_subset _ _ hE) with h1 | h2
        · exact hH E h1 hEsub
        · obtain ⟨E', hE'mem, hE'eq⟩ := Finset.mem_image.1 (hvalid.2 h2)
          obtain ⟨hE'H, -, -⟩ := Finset.mem_filter.1 hE'mem
          have hsub : E' ⊆ I := by
            intro x hx
            by_cases hxQ : x ∈ Q
            · exact hQ hxQ
            · have hx' : x ∈ E' \ Q := Finset.mem_sdiff.2 ⟨hx, hxQ⟩
              rw [hE'eq] at hx'
              exact hEsub hx'
          exact hH E' hE'H hsub
      · refine ⟨hS, ?_⟩
        intro E hE hEsub
        rcases Finset.mem_union.1 (Finset.filter_subset _ _ hE) with h1 | h2
        · exact hH E h1 hEsub
        · rw [Finset.mem_singleton.1 h2] at hEsub
          exact hQ hEsub

end RingCSP.Sparse
