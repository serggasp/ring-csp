module

public import RingCSP.Sparse.QRRun

@[expose] public section

namespace RingCSP.Sparse

open Finset RingCSPSpecSparsify

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The fingerprint does not decrease along a run. -/
theorem QRSame_fp_mono (R : QueryRule V) (H : Hyp V) (X : Finset V) :
    ∀ t t', t ≤ t' → (runN R H X t).1 ⊆ (runN R H X t').1 := by
  intro t t' htt'
  induction t', htt' using Nat.le_induction with
  | base => exact subset_rfl
  | succ n hn ih =>
    refine ih.trans ?_
    rw [QRRun_succ]
    unfold runStep
    rcases hR : R (runN R H X n).1 (runN R H X n).2 with _ | ⟨Q, F⟩
    · simp only [hR]
      exact subset_rfl
    · simp only [hR]
      split_ifs
      · exact Finset.subset_union_left
      · exact subset_rfl

/-- A query answered yes on `X` at time `t` puts the query into the fingerprint at time `t + 1`. -/
theorem QRSame_yes (R : QueryRule V) (H : Hyp V) (X : Finset V) (t : ℕ) (Q : Finset V)
    (F : Hyp V) (h : R (runN R H X t).1 (runN R H X t).2 = some (Q, F)) (hQ : Q ⊆ X) :
    Q ⊆ (runN R H X (t + 1)).1 := by
  rw [QRRun_succ]
  unfold runStep
  simp only [h, if_pos hQ]
  exact Finset.subset_union_right

theorem QRSame_fp (R : QueryRule V) (H : Hyp V) (T : ℕ) (hT : StopsWithin R H T)
    (X : Finset V) : ∀ t, runN R H (runN R H X T).1 t = runN R H X t := by
  have hSX : (runN R H X T).1 ⊆ X := QRRun_fp_sub R H X T
  have key : ∀ t, t ≤ T → runN R H (runN R H X T).1 t = runN R H X t := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ n ih =>
      intro hn
      have ih' := ih (by omega)
      rw [QRRun_succ, QRRun_succ, ih']
      unfold runStep
      rcases hR : R (runN R H X n).1 (runN R H X n).2 with _ | ⟨Q, F⟩
      · simp only [hR]
      · simp only [hR]
        by_cases hQX : Q ⊆ X
        · have hQS : Q ⊆ (runN R H X T).1 :=
            (QRSame_yes R H X n Q F hR hQX).trans (QRSame_fp_mono R H X (n + 1) T hn)
          rw [if_pos hQS, if_pos hQX]
        · rw [if_neg hQX]
          by_cases hQS : Q ⊆ (runN R H X T).1
          · exact (hQX (hQS.trans hSX)).elim
          · rw [if_neg hQS]
  intro t
  rcases le_total t T with htT | hTt
  · exact key t htT
  · rw [QRRun_stop R H (runN R H X T).1 T (hT (runN R H X T).1) t hTt, key T le_rfl,
      QRRun_stop R H X T (hT X) t hTt]

theorem QRSame_closed (R : QueryRule V) (H : Hyp V) (T : ℕ) (hT : StopsWithin R H T)
    (S I : Finset V) (hS : (runN R H S T).1 = S) (hSI : S ⊆ I)
    (hI : IsIndep (runN R H S T).2 I) : ∀ t, runN R H I t = runN R H S t := by
  have key : ∀ t, t ≤ T → runN R H I t = runN R H S t := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ n ih =>
      intro hn
      have ih' := ih (by omega)
      rw [QRRun_succ, QRRun_succ, ih']
      unfold runStep
      rcases hR : R (runN R H S n).1 (runN R H S n).2 with _ | ⟨Q, F⟩
      · simp only [hR]
      · simp only [hR]
        by_cases hQS : Q ⊆ S
        · rw [if_pos hQS, if_pos (hQS.trans hSI)]
        · rw [if_neg hQS]
          by_cases hQI : Q ⊆ I
          · exfalso
            obtain ⟨E, hE, hEQ⟩ := QRRun_noQ R H S n Q F hR hQS T (by omega)
            exact hI E hE (hEQ.trans hQI)
          · rw [if_neg hQI]
  intro t
  rcases le_total t T with htT | hTt
  · exact key t htT
  · rw [QRRun_stop R H I T (hT I) t hTt, QRRun_stop R H S T (hT S) t hTt, key T le_rfl]

end RingCSP.Sparse
