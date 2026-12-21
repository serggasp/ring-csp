module

public import RingCSP.Cont.KRunInv

@[expose] public section

namespace RingCSP.Cont

open Finset

/-- The invariant of `clm:con`. -/
private def ConInv (u ℓ d : ℕ) (mem : Finset ℕ → Bool) (st : FGState) : Prop :=
  Disjoint st.F st.R ∧ st.F ⊆ range u ∧ st.F.card < ℓ ∧
    (candidates u ℓ mem st).card * d ^ st.F.card < d ^ ℓ

private theorem chooseV_spec {u ℓ : ℕ} {mem : Finset ℕ → Bool} {st : FGState} {v : ℕ}
    (h : chooseV u ℓ mem st = some v) :
    v ∈ active u mem st ∧ ∀ x ∈ active u mem st, degFR u ℓ mem st v ≤ degFR u ℓ mem st x := by
  unfold chooseV at h
  have := List.find?_some h
  simpa using this

private theorem degFR_eq (u ℓ : ℕ) (mem : Finset ℕ → Bool) (st : FGState) (x : ℕ) :
    degFR u ℓ mem st x = ((candidates u ℓ mem st).filter fun T => x ∈ T).card := by
  unfold degFR candidates
  rw [Finset.filter_filter]
  congr 1
  apply Finset.filter_congr
  intro T _
  simp only [Finset.insert_subset_iff]
  tauto

private theorem sum_degFR_le (u ℓ : ℕ) (mem : Finset ℕ → Bool) (st : FGState) :
    ∑ x ∈ active u mem st, degFR u ℓ mem st x ≤ ℓ * (candidates u ℓ mem st).card := by
  simp_rw [degFR_eq, Finset.card_filter]
  rw [Finset.sum_comm, mul_comm, ← smul_eq_mul]
  apply Finset.sum_le_card_nsmul
  intro T hT
  rw [← Finset.card_filter]
  have hTl : T.card ≤ ℓ := by
    unfold candidates famLe at hT
    simp only [Finset.mem_filter] at hT
    exact hT.1.2.1
  exact le_trans (Finset.card_le_card (fun x hx => (Finset.mem_filter.1 hx).2)) hTl

private theorem degFR_mul_le (u ℓ d : ℕ) (mem : Finset ℕ → Bool) (st : FGState) (v : ℕ)
    (hℓ : 1 ≤ ℓ) (hA : ℓ * d < (active u mem st).card)
    (hmin : ∀ x ∈ active u mem st, degFR u ℓ mem st v ≤ degFR u ℓ mem st x) :
    d * degFR u ℓ mem st v ≤ (candidates u ℓ mem st).card := by
  have h1 : (active u mem st).card • degFR u ℓ mem st v ≤
      ∑ x ∈ active u mem st, degFR u ℓ mem st x := Finset.card_nsmul_le_sum _ _ _ hmin
  have h2 := sum_degFR_le u ℓ mem st
  rw [smul_eq_mul] at h1
  have h3 : ℓ * (d * degFR u ℓ mem st v) ≤ ℓ * (candidates u ℓ mem st).card := by
    calc ℓ * (d * degFR u ℓ mem st v) = (ℓ * d) * degFR u ℓ mem st v := by ring
      _ ≤ (active u mem st).card * degFR u ℓ mem st v := Nat.mul_le_mul_right _ hA.le
      _ ≤ _ := h1.trans h2
  exact Nat.le_of_mul_le_mul_left h3 (by omega)

private theorem conInv_step (u ℓ d : ℕ) (mem : Finset ℕ → Bool) (S : Finset ℕ) (hℓ : 1 ≤ ℓ)
    (st : FGState) (h : ConInv u ℓ d mem st) : ConInv u ℓ d mem (fgStep u ℓ d mem S st) := by
  obtain ⟨hdisj, hFu, hFl, hcnt⟩ := h
  unfold fgStep
  split_ifs with hA
  swap
  · exact ⟨hdisj, hFu, hFl, hcnt⟩
  cases hc : chooseV u ℓ mem st with
  | none => exact ⟨hdisj, hFu, hFl, hcnt⟩
  | some v =>
    obtain ⟨hvA, hmin⟩ := chooseV_spec hc
    have hv := hvA
    unfold active at hv
    simp only [Finset.mem_filter, Finset.mem_range] at hv
    obtain ⟨hvu, hvF, hvR, hvm⟩ := hv
    have hdeg := degFR_mul_le u ℓ d mem st v hℓ hA hmin
    simp only
    split_ifs with hvS
    · -- accept
      have hcard : (insert v st.F).card = st.F.card + 1 := Finset.card_insert_of_notMem hvF
      have hcand : (candidates u ℓ mem ⟨insert v st.F, st.R⟩).card = degFR u ℓ mem st v := rfl
      have hnew : (candidates u ℓ mem ⟨insert v st.F, st.R⟩).card * d ^ (insert v st.F).card
          < d ^ ℓ := by
        rw [hcand, hcard, pow_succ]
        calc degFR u ℓ mem st v * (d ^ st.F.card * d)
            = (d * degFR u ℓ mem st v) * d ^ st.F.card := by ring
          _ ≤ (candidates u ℓ mem st).card * d ^ st.F.card := Nat.mul_le_mul_right _ hdeg
          _ < d ^ ℓ := hcnt
      have hdisj' : Disjoint (insert v st.F) st.R := by
        rw [Finset.disjoint_insert_left]; exact ⟨hvR, hdisj⟩
      have hFu' : insert v st.F ⊆ range u :=
        Finset.insert_subset (Finset.mem_range.2 hvu) hFu
      refine ⟨hdisj', hFu', ?_, hnew⟩
      rw [hcard]
      by_contra hge
      have heq : st.F.card + 1 = ℓ := by omega
      have hmemc : insert v st.F ∈ candidates u ℓ mem ⟨insert v st.F, st.R⟩ := by
        unfold candidates famLe
        simp only [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨⟨hFu', by omega, hvm⟩, subset_rfl, hdisj'⟩
      have hpos : 1 ≤ (candidates u ℓ mem ⟨insert v st.F, st.R⟩).card :=
        Finset.card_pos.2 ⟨_, hmemc⟩
      rw [hcard, heq] at hnew
      have := Nat.mul_le_mul_right (d ^ ℓ) hpos
      omega
    · -- reject
      have hsub : candidates u ℓ mem ⟨st.F, insert v st.R⟩ ⊆ candidates u ℓ mem st := by
        intro T hT
        unfold candidates at hT ⊢
        simp only [Finset.mem_filter, Finset.disjoint_insert_right] at hT ⊢
        exact ⟨hT.1, hT.2.1, hT.2.2.2⟩
      refine ⟨?_, hFu, hFl, ?_⟩
      · rw [Finset.disjoint_insert_right]; exact ⟨hvF, hdisj⟩
      · exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Finset.card_le_card hsub)) hcnt

private theorem conInv_iter (u ℓ d : ℕ) (mem : Finset ℕ → Bool) (S : Finset ℕ) (hℓ : 1 ≤ ℓ)
    (hsmall : (famLe u ℓ mem).card < d ^ ℓ) (n : ℕ) :
    ConInv u ℓ d mem ((fgStep u ℓ d mem S)^[n] ⟨∅, ∅⟩) := by
  induction n with
  | zero =>
    refine ⟨Finset.disjoint_empty_left _, Finset.empty_subset _, by simp; omega, ?_⟩
    have : candidates u ℓ mem ⟨∅, ∅⟩ = famLe u ℓ mem := by
      unfold candidates
      apply Finset.filter_true_of_mem
      intro T _
      exact ⟨Finset.empty_subset _, Finset.disjoint_empty_right _⟩
    simpa [this] using hsmall
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact conInv_step u ℓ d mem S hℓ _ ih

theorem card_fprint_lt (u ℓ d : ℕ) (mem : Finset ℕ → Bool) (hdc : DownClosed u mem) (hℓ : 1 ≤ ℓ)
    (hsmall : (famLe u ℓ mem).card < d ^ ℓ) (S : Finset ℕ) (hS : S ⊆ range u)
    (hm : mem S = true) : (fprint u ℓ d mem S).card < ℓ :=
  (conInv_iter u ℓ d mem S hℓ hsmall u).2.2.1

end RingCSP.Cont
