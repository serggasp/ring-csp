module

public import RingCSP.Cont.KRunInv

@[expose] public section

namespace RingCSP.Cont

open Finset

private theorem fgStep_F_sub (u ℓ d : ℕ) (mem : Finset ℕ → Bool) (S : Finset ℕ) (st : FGState) :
    st.F ⊆ (fgStep u ℓ d mem S st).F := by
  unfold fgStep
  split_ifs
  · cases chooseV u ℓ mem st with
    | none => exact subset_rfl
    | some v =>
      dsimp only
      split_ifs
      · exact subset_insert _ _
      · exact subset_rfl
  · exact subset_rfl

private theorem iter_F_mono (u ℓ d : ℕ) (mem : Finset ℕ → Bool) (S : Finset ℕ) (j k : ℕ) :
    ((fgStep u ℓ d mem S)^[j] ⟨∅, ∅⟩).F ⊆ ((fgStep u ℓ d mem S)^[j + k] ⟨∅, ∅⟩).F := by
  induction k with
  | zero => exact subset_rfl
  | succ k ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply']
    exact ih.trans (fgStep_F_sub _ _ _ _ _ _)

private theorem fgStep_eq (u ℓ d : ℕ) (mem : Finset ℕ → Bool) (S T : Finset ℕ) (st : FGState)
    (hTS : T ⊆ S) (h : (fgStep u ℓ d mem S st).F ⊆ T) :
    fgStep u ℓ d mem T st = fgStep u ℓ d mem S st := by
  unfold fgStep at h ⊢
  split_ifs at h ⊢
  swap
  · rfl
  cases hc : chooseV u ℓ mem st with
  | none => rfl
  | some v =>
    rw [hc] at h
    dsimp only at h ⊢
    by_cases hv : v ∈ S
    · simp only [hv, ↓reduceIte] at h
      have hvT : v ∈ T := h (mem_insert_self _ _)
      simp only [hv, hvT, ↓reduceIte]
    · have hvT : v ∉ T := fun hT => hv (hTS hT)
      simp only [hv, hvT, ↓reduceIte]

theorem fgRun_fprint (u ℓ d : ℕ) (mem : Finset ℕ → Bool) (S : Finset ℕ) :
    fgRun u ℓ d mem (fprint u ℓ d mem S) = fgRun u ℓ d mem S := by
  have hTS : fprint u ℓ d mem S ⊆ S := (fgRun_inv u ℓ d mem S).1
  have key : ∀ j, j ≤ u → (fgStep u ℓ d mem (fprint u ℓ d mem S))^[j] ⟨∅, ∅⟩ =
      (fgStep u ℓ d mem S)^[j] ⟨∅, ∅⟩ := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega)]
      apply fgStep_eq _ _ _ _ _ _ _ hTS
      rw [← Function.iterate_succ_apply' (fgStep u ℓ d mem S)]
      have := iter_F_mono u ℓ d mem S (j + 1) (u - (j + 1))
      rw [show j + 1 + (u - (j + 1)) = u by omega] at this
      exact this
  exact key u le_rfl

theorem contOf_fprint (u ℓ d : ℕ) (mem : Finset ℕ → Bool) (S : Finset ℕ) :
    contOf u ℓ d mem (fprint u ℓ d mem S) = contOf u ℓ d mem S := by
  unfold contOf
  rw [fgRun_fprint]

end RingCSP.Cont
