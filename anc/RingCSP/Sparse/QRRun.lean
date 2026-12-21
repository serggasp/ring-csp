module

public import RingCSP.Sparse.Defs

@[expose] public section

namespace RingCSP.Sparse

open Finset RingCSPSpecSparsify

variable {V : Type} [Fintype V] [DecidableEq V]

theorem QRRun_succ (R : QueryRule V) (H : Hyp V) (X : Finset V) (t : ℕ) :
    runN R H X (t + 1) = runStep R X (runN R H X t) := by
  unfold runN
  exact Function.iterate_succ_apply' _ _ _

theorem QRRun_stop (R : QueryRule V) (H : Hyp V) (X : Finset V) (t : ℕ)
    (h : R (runN R H X t).1 (runN R H X t).2 = none) :
    ∀ t', t ≤ t' → runN R H X t' = runN R H X t := by
  intro t' ht'
  induction t', ht' using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rw [QRRun_succ, ih]
    unfold runStep
    simp only [h]

theorem QRRun_fp_sub (R : QueryRule V) (H : Hyp V) (X : Finset V) (t : ℕ) :
    (runN R H X t).1 ⊆ X := by
  induction t with
  | zero => simp [runN]
  | succ n ih =>
    rw [QRRun_succ]
    unfold runStep
    rcases hR : R (runN R H X n).1 (runN R H X n).2 with _ | ⟨Q, F⟩
    · simp only [hR]
      exact ih
    · simp only [hR]
      split_ifs with hQ
      · exact Finset.union_subset ih hQ
      · exact ih

theorem QRRun_minH_up (H : Hyp V) : ∀ E ∈ H, InUp (minH H) E := by
  intro E hE
  have hne : (H.filter fun E' => E' ⊆ E).Nonempty :=
    ⟨E, Finset.mem_filter.2 ⟨hE, subset_rfl⟩⟩
  obtain ⟨E0, hE0, hmin⟩ := Finset.exists_min_image _ Finset.card hne
  rw [Finset.mem_filter] at hE0
  refine ⟨E0, ?_, hE0.2⟩
  rw [minH, Finset.mem_filter]
  refine ⟨hE0.1, fun E' hE' hsub => ?_⟩
  have hc : E0.card ≤ E'.card := hmin E' (Finset.mem_filter.2 ⟨hE', hsub.trans hE0.2⟩)
  exact Finset.eq_of_subset_of_card_le hsub hc

/-- Transitivity of the up-set: if every edge of `H` has an edge of `K` below it, then the
up-set of `H` is inside the up-set of `K`. -/
theorem QRRun_InUp_trans (H K : Hyp V) (hHK : ∀ E ∈ H, InUp K E) (F : Finset V)
    (hF : InUp H F) : InUp K F := by
  obtain ⟨E, hE, hEF⟩ := hF
  obtain ⟨E', hE', hE'E⟩ := hHK E hE
  exact ⟨E', hE', hE'E.trans hEF⟩

/-- One step of a run keeps every edge of the current hypergraph in the up-set. -/
theorem QRRun_step_up (R : QueryRule V) (X : Finset V) (st : Finset V × Hyp V)
    (E : Finset V) (hE : E ∈ st.2) : InUp (runStep R X st).2 E := by
  unfold runStep
  rcases hR : R st.1 st.2 with _ | ⟨Q, F⟩
  · simp only [hR]
    exact ⟨E, hE, subset_rfl⟩
  · simp only [hR]
    split_ifs
    · exact QRRun_minH_up _ E (Finset.mem_union_left _ hE)
    · exact QRRun_minH_up _ E (Finset.mem_union_left _ hE)

theorem QRRun_up (R : QueryRule V) (H : Hyp V) (X : Finset V) :
    ∀ t t', t ≤ t' → ∀ E ∈ (runN R H X t).2, InUp (runN R H X t').2 E := by
  intro t t' htt' E hE
  induction t', htt' using Nat.le_induction with
  | base => exact ⟨E, hE, subset_rfl⟩
  | succ n hn ih =>
    refine QRRun_InUp_trans _ _ (fun E' hE' => ?_) E ih
    rw [QRRun_succ]
    exact QRRun_step_up R X _ E' hE'

theorem QRRun_noQ (R : QueryRule V) (H : Hyp V) (X : Finset V) (t : ℕ) (Q : Finset V)
    (F : Hyp V) (h : R (runN R H X t).1 (runN R H X t).2 = some (Q, F)) (hQ : ¬ Q ⊆ X) :
    ∀ t', t < t' → InUp (runN R H X t').2 Q := by
  intro t' ht'
  have h1 : InUp (runN R H X (t + 1)).2 Q := by
    rw [QRRun_succ]
    unfold runStep
    simp only [h]
    rw [if_neg hQ]
    exact QRRun_minH_up _ Q (Finset.mem_union_right _ (Finset.mem_singleton_self Q))
  exact QRRun_InUp_trans _ _ (fun E hE => QRRun_up R H X (t + 1) t' ht' E hE) Q h1

end RingCSP.Sparse
