module

public import RingCSP.Steps.F5Data

@[expose] public section

namespace RingCSP.Steps

open Finset RingCSPSpecSteps RingCSPSpecCont RingCSP.Cont RingCSP.Cont.TM

private theorem F9_dat (G : Digraph) (hwf : G.WellFormed) : datG G.nats = G := by
  simpa [datG] using (parse_nats G hwf []).1

private theorem F9_mem_allLists (k B : ℕ) : ∀ r : List ℕ,
    r ∈ allLists k B ↔ r.length = k ∧ ∀ a ∈ r, a ≤ B := by
  induction k with
  | zero => intro r; cases r <;> simp [allLists]
  | succ k ih =>
    intro r
    cases r with
    | nil => simp [allLists]
    | cons a s =>
      simp only [allLists, List.mem_flatMap, List.mem_range, List.mem_map, ih]
      constructor
      · rintro ⟨x, hx, t, ⟨ht1, ht2⟩, h⟩
        simp only [List.cons.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp only [List.length_cons, List.mem_cons, forall_eq_or_imp]
        exact ⟨by omega, ⟨by omega, ht2⟩⟩
      · rintro ⟨hl, hB⟩
        simp only [List.length_cons, List.mem_cons, forall_eq_or_imp] at hl hB
        exact ⟨a, by omega, s, ⟨by omega, hB.2⟩, rfl⟩

private theorem F9_scope (N : ℕ) (l : List ℕ) :
    (l.filterMap fun x => if hx : x < N then some (⟨x, hx⟩ : Fin N) else none).map Fin.val
      = l.filter (· < N) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    by_cases hx : x < N <;> simp [hx, ih]

private theorem F9_getD (N : ℕ) (φ : Fin N → Bool) (x : ℕ) :
    ((List.ofFn φ).getD x false).toNat = bitsFn N φ x := by
  unfold bitsFn
  split_ifs with h
  · simp [List.getD_eq_getElem?_getD, h]
  · simp [List.getD_eq_getElem?_getD, h]

theorem ham_fns (G : Digraph) (hwf : G.WellFormed) (harcs : G.n ≤ G.arcs.length) :
    zF G.nats = tZ G.n ∧ (∀ v, grpN (G.nats, v) = grpF G v) ∧
    (∀ r, inKF (G.nats, r) = true ↔ r ∈ tGuesses G) ∧
    ∀ r ∈ tGuesses G, nvF (G.nats, r) = tNv G r ∧ nconF (G.nats, r) = tZ G.n ∧
      (∀ h, scopeL (G.nats, r, h) = (scopeF G r h).map Fin.val) ∧
      ∀ b (φ : Fin (tNv G r) → Bool),
        (decL (G.nats, r, b, List.ofFn φ)).map List.toFinset = decF G r b φ := by
  have hdat := F9_dat G hwf
  have hiff : datOK G.nats ↔ G.n ≤ G.arcs.length := by
    unfold datOK; rw [hdat]
  have hokT : datOK G.nats := hiff.mpr harcs
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold zF; rw [if_pos hokT, hdat]
  · intro v
    unfold grpN grpF; dsimp only; rw [if_pos hokT, hdat]
  · intro r
    unfold inKF; dsimp only; rw [if_pos hokT, hdat, tGuesses, List.mem_filter, F9_mem_allLists]
    simp [and_assoc]
  · intro r hr
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold nvF; dsimp only; rw [if_pos hokT, hdat]
    · unfold nconF; dsimp only; rw [if_pos hokT, hdat]
    · intro h
      unfold scopeL scopeF; dsimp only; rw [if_pos hokT, hdat, F9_scope]
    · intro b φ
      unfold decL decF; dsimp only; rw [if_pos hokT, hdat]
      by_cases hb : b ∈ bList (tDelta G.n) (tZ G.n)
      · simp only [hb, if_true, F9_getD]
      · simp [hb]

theorem ham_fns_bad (G : Digraph) (hwf : G.WellFormed) (harcs : G.arcs.length < G.n) :
    zF G.nats = 1 ∧ (∀ v, grpN (G.nats, v) = 0) ∧ ∀ r, inKF (G.nats, r) = false := by
  have hdat := F9_dat G hwf
  have hiff : datOK G.nats ↔ G.n ≤ G.arcs.length := by
    unfold datOK; rw [hdat]
  have hbad : ¬ datOK G.nats := by
    rw [hiff]; omega
  refine ⟨?_, ?_, ?_⟩
  · unfold zF; rw [if_neg hbad]
  · intro v
    unfold grpN; dsimp only; rw [if_neg hbad]
  · intro r
    unfold inKF; dsimp only; rw [if_neg hbad]

end RingCSP.Steps
