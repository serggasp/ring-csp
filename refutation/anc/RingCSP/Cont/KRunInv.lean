module

public import RingCSP.Cont.KDefs

@[expose] public section

namespace RingCSP.Cont

open Finset

private theorem chooseV_mem {u ℓ : ℕ} {mem : Finset ℕ → Bool} {st : FGState} {v : ℕ}
    (h : chooseV u ℓ mem st = some v) : v ∈ active u mem st := by
  unfold chooseV at h
  have := List.find?_some h
  simp only [decide_eq_true_eq] at this
  exact this.1

private theorem chooseV_some {u ℓ : ℕ} {mem : Finset ℕ → Bool} {st : FGState}
    (hne : (active u mem st).Nonempty) : ∃ v, chooseV u ℓ mem st = some v := by
  obtain ⟨v, hv, hmin⟩ := Finset.exists_min_image (active u mem st) (degFR u ℓ mem st) hne
  unfold chooseV
  cases hf : (List.range u).find? (fun v => decide (v ∈ active u mem st ∧
      ∀ x ∈ active u mem st, degFR u ℓ mem st v ≤ degFR u ℓ mem st x)) with
  | some w => exact ⟨w, rfl⟩
  | none =>
    exfalso
    rw [List.find?_eq_none] at hf
    have hvu : v ∈ List.range u := by
      have := (Finset.mem_filter.1 hv).1
      simpa using this
    have := hf v hvu
    simp only [decide_eq_true_eq, not_and, not_forall, not_le] at this
    obtain ⟨x, hx, hlt⟩ := this hv
    exact absurd (hmin x hx) (not_le.2 hlt)

private theorem active_sub {u : ℕ} {mem : Finset ℕ → Bool} {st : FGState} {v : ℕ}
    (h : v ∈ active u mem st) : v < u ∧ v ∉ st.F ∧ v ∉ st.R := by
  simp only [active, Finset.mem_filter, Finset.mem_range] at h
  exact ⟨h.1, h.2.1, h.2.2.1⟩

private def Inv (u : ℕ) (S : Finset ℕ) (st : FGState) : Prop :=
  st.F ⊆ S ∧ Disjoint st.R S ∧ st.F ⊆ range u ∧ st.R ⊆ range u ∧ Disjoint st.F st.R

private theorem inv_step (u ℓ d : ℕ) (mem : Finset ℕ → Bool) (S : Finset ℕ) (st : FGState)
    (h : Inv u S st) : Inv u S (fgStep u ℓ d mem S st) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  unfold fgStep
  split_ifs with hc
  · cases hv : chooseV u ℓ mem st with
    | none => exact ⟨h1, h2, h3, h4, h5⟩
    | some v =>
      obtain ⟨hvu, hvF, hvR⟩ := active_sub (chooseV_mem hv)
      simp only
      split_ifs with hvS
      · refine ⟨Finset.insert_subset hvS h1, h2, Finset.insert_subset (by simpa using hvu) h3,
          h4, ?_⟩
        exact Finset.disjoint_insert_left.2 ⟨hvR, h5⟩
      · refine ⟨h1, Finset.disjoint_insert_left.2 ⟨hvS, h2⟩, h3,
          Finset.insert_subset (by simpa using hvu) h4, ?_⟩
        exact Finset.disjoint_insert_right.2 ⟨hvF, h5⟩
  · exact ⟨h1, h2, h3, h4, h5⟩

private theorem inv_iter (u ℓ d : ℕ) (mem : Finset ℕ → Bool) (S : Finset ℕ) (n : ℕ) :
    Inv u S ((fgStep u ℓ d mem S)^[n] ⟨∅, ∅⟩) := by
  induction n with
  | zero => simp [Inv]
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact inv_step u ℓ d mem S _ ih

private theorem progress (u ℓ d : ℕ) (mem : Finset ℕ → Bool) (S : Finset ℕ) (n : ℕ) :
    (active u mem ((fgStep u ℓ d mem S)^[n] ⟨∅, ∅⟩)).card ≤ ℓ * d ∨
      n ≤ (((fgStep u ℓ d mem S)^[n] ⟨∅, ∅⟩).F ∪ ((fgStep u ℓ d mem S)^[n] ⟨∅, ∅⟩).R).card := by
  induction n with
  | zero => right; simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    set st := (fgStep u ℓ d mem S)^[n] ⟨∅, ∅⟩
    by_cases hc : ℓ * d < (active u mem st).card
    · have hne : (active u mem st).Nonempty := by
        rw [← Finset.card_pos]; omega
      obtain ⟨v, hv⟩ := chooseV_some (ℓ := ℓ) hne
      obtain ⟨-, hvF, hvR⟩ := active_sub (chooseV_mem hv)
      have hn : n ≤ (st.F ∪ st.R).card := by omega
      right
      have hvFR : v ∉ st.F ∪ st.R := by simp [hvF, hvR]
      have hstep : fgStep u ℓ d mem S st =
          if v ∈ S then ⟨insert v st.F, st.R⟩ else ⟨st.F, insert v st.R⟩ := by
        simp only [fgStep, hc, hv, ↓reduceIte]
      rw [hstep]
      split_ifs
      · simp only
        rw [Finset.insert_union, Finset.card_insert_of_notMem hvFR]; omega
      · simp only
        rw [Finset.union_insert, Finset.card_insert_of_notMem hvFR]; omega
    · left
      have : fgStep u ℓ d mem S st = st := by simp [fgStep, hc]
      rw [this]; omega

theorem fgRun_inv (u ℓ d : ℕ) (mem : Finset ℕ → Bool) (S : Finset ℕ) :
    (fgRun u ℓ d mem S).F ⊆ S ∧ Disjoint (fgRun u ℓ d mem S).R S ∧
      (fgRun u ℓ d mem S).F ⊆ range u ∧ (fgRun u ℓ d mem S).R ⊆ range u ∧
      Disjoint (fgRun u ℓ d mem S).F (fgRun u ℓ d mem S).R :=
  inv_iter u ℓ d mem S u

theorem fgRun_stop (u ℓ d : ℕ) (mem : Finset ℕ → Bool) (S : Finset ℕ) :
    (active u mem (fgRun u ℓ d mem S)).card ≤ ℓ * d := by
  rcases progress u ℓ d mem S u with h | h
  · exact h
  · have hinv := inv_iter u ℓ d mem S u
    obtain ⟨-, -, h3, h4, -⟩ := hinv
    have hsub : (fgRun u ℓ d mem S).F ∪ (fgRun u ℓ d mem S).R ⊆ range u :=
      Finset.union_subset h3 h4
    have heq : (fgRun u ℓ d mem S).F ∪ (fgRun u ℓ d mem S).R = range u :=
      Finset.eq_of_subset_of_card_le hsub (by simpa [fgRun] using h)
    have : active u mem (fgRun u ℓ d mem S) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      obtain ⟨hxu, hxF, hxR⟩ := active_sub hx
      have : x ∈ range u := Finset.mem_range.2 hxu
      rw [← heq] at this
      simp [hxF, hxR] at this
    rw [this]; simp

end RingCSP.Cont
