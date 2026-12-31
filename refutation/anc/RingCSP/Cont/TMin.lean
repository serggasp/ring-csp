module

public import RingCSP.Cont.TCount
public import RingCSP.Cont.HMember
public import RingCSP.Cont.KMConts
public import RingCSP.Cont.EExtract

@[expose] public section

namespace RingCSP.Cont

open Finset RingCSPSpecCont

/-- The fold of `optMin`: the usual minimum of the present values, `none` if all are absent. -/
private lemma t11_optMin_facts (acc x : Option ℕ) :
    (optMin acc x = none ↔ acc = none ∧ x = none) ∧
    (∀ w, optMin acc x = some w → acc = some w ∨ x = some w) ∧
    (∀ v, x = some v → ∃ w, optMin acc x = some w ∧ w ≤ v) ∧
    (∀ w, acc = some w → ∃ w', optMin acc x = some w' ∧ w' ≤ w) := by
  rcases acc with _ | a <;> rcases x with _ | b
  · simp [optMin]
  · simp [optMin]
  · simp [optMin]
  · simp only [optMin]
    refine ⟨by simp, ?_, ?_, ?_⟩
    · intro w hw
      have hwm : w = min a b := (Option.some.inj hw).symm
      rcases min_choice a b with h | h
      · exact Or.inl (by rw [hwm, h])
      · exact Or.inr (by rw [hwm, h])
    · intro v hv
      have hv' : b = v := Option.some.inj hv
      exact ⟨min a b, rfl, by rw [hv']; exact min_le_right _ _⟩
    · intro w hw
      have hw' : a = w := Option.some.inj hw
      exact ⟨min a b, rfl, by rw [← hw']; exact min_le_left _ _⟩

private lemma t11_fold (V : List (Option ℕ)) : ∀ acc : Option ℕ,
    (V.foldl optMin acc = none ↔ acc = none ∧ ∀ y ∈ V, y = none) ∧
    (∀ w, V.foldl optMin acc = some w → acc = some w ∨ ∃ y ∈ V, y = some w) ∧
    (∀ y ∈ V, ∀ v, y = some v → ∃ w, V.foldl optMin acc = some w ∧ w ≤ v) ∧
    (∀ w, acc = some w → ∃ w', V.foldl optMin acc = some w' ∧ w' ≤ w) := by
  induction V with
  | nil =>
    intro acc
    refine ⟨by simp, ?_, ?_, ?_⟩
    · intro w hw
      left
      simpa using hw
    · intro y hy; simp at hy
    · intro w hw
      exact ⟨w, by simpa using hw, le_rfl⟩
  | cons x V ih =>
    intro acc
    obtain ⟨f1, f2, f3, f4⟩ := t11_optMin_facts acc x
    obtain ⟨g1, g2, g3, g4⟩ := ih (optMin acc x)
    simp only [List.foldl_cons]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [g1, f1]
      simp only [List.mem_cons, forall_eq_or_imp]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨h1, h2, h3⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨⟨h1, h2⟩, h3⟩
    · intro w hw
      rcases g2 w hw with h | ⟨y, hy, hy'⟩
      · rcases f2 w h with h' | h'
        · exact Or.inl h'
        · exact Or.inr ⟨x, List.mem_cons_self, h'⟩
      · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, hy'⟩
    · intro y hy v hyv
      rcases List.mem_cons.1 hy with rfl | hy'
      · obtain ⟨w, hw, hwv⟩ := f3 v hyv
        obtain ⟨w', hw', hw'w⟩ := g4 w hw
        exact ⟨w', hw', le_trans hw'w hwv⟩
      · exact g3 y hy' v hyv
    · intro w hw
      obtain ⟨w', hw', hw'w⟩ := f4 w hw
      obtain ⟨w'', hw'', hw''w⟩ := g4 w' hw'
      exact ⟨w'', hw'', le_trans hw''w hw'w⟩

private lemma t11_arcWt_le (G : Digraph) (hwf : G.WellFormed) (u v : ℕ) : G.arcWt u v ≤ G.W := by
  unfold Digraph.arcWt
  cases h : G.arcs.find? (fun a => a.1 = u ∧ a.2.1 = v) with
  | none => simp
  | some a =>
    have hmem := List.mem_of_find?_eq_some h
    have := (hwf.1 a hmem).2.2.2
    simpa using this

private lemma t11_hamWt_le (G : Digraph) (hwf : G.WellFormed) (s : Fin G.n → Fin G.n) :
    G.hamWt s ≤ G.n * G.W := by
  unfold Digraph.hamWt
  calc ∑ v : Fin G.n, G.arcWt (v : ℕ) (s v : ℕ) ≤ ∑ _v : Fin G.n, G.W :=
        Finset.sum_le_sum fun v _ => t11_arcWt_le G hwf _ _
    _ = G.n * G.W := by simp [Finset.sum_const, Finset.card_univ]

private lemma t11_hamCounts_getD (R : Digraph) (v : ℕ) (hv : v < R.n * R.W + 1) :
    R.hamCounts.getD v 0 = R.hamCount v := by
  unfold Digraph.hamCounts
  rw [List.getD_eq_getElem _ _ (by simpa using hv)]
  simp

/-- Facts about one restriction: the first nonzero count is the least weight of its
Hamiltonian cycles (both directions needed by `tspMinL_isOptMin`). -/
private lemma t11_first_ham (R : Digraph) (hR : R.WellFormed) (hn : 2 ≤ R.n) (v : ℕ)
    (hv : firstNZ (tspCountL R) = some v) : ∃ s, R.IsHam s ∧ R.hamWt s = v := by
  rw [tspCountL_eq R hR hn] at hv
  obtain ⟨hlt, hne, _⟩ := (firstNZ_eq_some _ v).1 hv
  have hlt' : v < R.n * R.W + 1 := by
    unfold Digraph.hamCounts at hlt
    simpa using hlt
  rw [t11_hamCounts_getD R v hlt'] at hne
  have hpos : 0 < R.hamCount v := Nat.pos_of_ne_zero hne
  unfold Digraph.hamCount at hpos
  obtain ⟨s, hs⟩ := Finset.card_pos.1 hpos
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
  exact ⟨s, hs.1, hs.2⟩

private lemma t11_ham_first (R : Digraph) (hR : R.WellFormed) (hn : 2 ≤ R.n)
    (s : Fin R.n → Fin R.n) (hs : R.IsHam s) :
    ∃ v, firstNZ (tspCountL R) = some v ∧ v ≤ R.hamWt s := by
  rw [tspCountL_eq R hR hn]
  have hw : R.hamWt s < R.n * R.W + 1 := by
    have := t11_hamWt_le R hR s
    omega
  have hpos : 0 < R.hamCount (R.hamWt s) := by
    unfold Digraph.hamCount
    apply Finset.card_pos.2
    exact ⟨s, by simp [hs]⟩
  have hne : R.hamCounts.getD (R.hamWt s) 0 ≠ 0 := by
    rw [t11_hamCounts_getD R _ hw]
    omega
  have hex : firstNZ R.hamCounts ≠ none := by
    intro h
    rw [firstNZ_eq_none] at h
    exact hne (h _)
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 hex
  refine ⟨v, hv, ?_⟩
  obtain ⟨_, _, hmin⟩ := (firstNZ_eq_some _ v).1 hv
  by_contra hc
  exact hne (hmin _ (by omega))

theorem tspMinL_isOptMin (G : Digraph) (hwf : G.WellFormed) (hn : 2 ≤ G.n) :
    IsOptMin (tspMinL G) G.IsHam G.hamWt := by
  have hmem : memHOracle G = memH G := funext (memHOracle_eq G)
  have hdc : DownClosed G.arcs.length (memHOracle G) := by
    rw [hmem]
    exact memH_downClosed G hwf
  have hℓ : 1 ≤ hEll G.n := (hEll_pos_le G.n (by omega)).1
  have hCs : ∀ C ∈ hConts G,
      C ∈ contsSpec G.arcs.length (hEll G.n) (hD G.n) (memHOracle G) := by
    intro C hC
    have h1 := contsSpec_toFinset G.arcs.length (hEll G.n) (hD G.n) (memHOracle G) hdc hℓ
    have h2 : C ∈ (contsSpec G.arcs.length (hEll G.n) (hD G.n) (memHOracle G)).toFinset := by
      rw [h1, hmem]
      exact hC
    exact List.mem_toFinset.1 h2
  set V := (contsSpec G.arcs.length (hEll G.n) (hD G.n) (memHOracle G)).flatMap fun C =>
    (List.range G.arcs.length).map fun i => firstNZ (tspCountL (restrictG G (insert i C))) with hVdef
  have hV : tspMinL G = V.foldl optMin none := rfl
  have hVmem : ∀ C ∈ contsSpec G.arcs.length (hEll G.n) (hD G.n) (memHOracle G),
      ∀ i < G.arcs.length, firstNZ (tspCountL (restrictG G (insert i C))) ∈ V := by
    intro C hC i hi
    exact List.mem_flatMap.2 ⟨C, hC, List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩⟩
  have hVsome : ∀ y ∈ V, ∀ v, y = some v → ∃ s, G.IsHam s ∧ G.hamWt s = v := by
    intro y hy v hyv
    obtain ⟨C, hC, hy'⟩ := List.mem_flatMap.1 hy
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy'
    have hRwf := (restrictG_wellFormed G hwf (insert i C)).1
    obtain ⟨s, hs, hsw⟩ := t11_first_ham (restrictG G (insert i C)) hRwf hn v hyv
    have h := isHam_restrict G hwf (insert i C) s hs
    exact ⟨s, h.1, by rw [← h.2]; exact hsw⟩
  have hCont : ∀ s, G.IsHam s → ∃ C ∈ contsSpec G.arcs.length (hEll G.n) (hD G.n) (memHOracle G),
      ∃ i < G.arcs.length, ∃ s' : Fin G.n → Fin G.n,
        (restrictG G (insert i C)).IsHam s' ∧ (restrictG G (insert i C)).hamWt s' ≤ G.hamWt s := by
    intro s hs
    obtain ⟨C, hC, i, hi, s', hs', hw⟩ := ham_in_container G hwf hn s hs
    exact ⟨C, hCs C hC, i, hi, s', hs', hw⟩
  have hFirst : ∀ C ∈ contsSpec G.arcs.length (hEll G.n) (hD G.n) (memHOracle G),
      ∀ i < G.arcs.length, ∀ s' : Fin G.n → Fin G.n, (restrictG G (insert i C)).IsHam s' →
        ∃ v, firstNZ (tspCountL (restrictG G (insert i C))) = some v ∧
          v ≤ (restrictG G (insert i C)).hamWt s' := by
    intro C _ i _ s' hs'
    exact t11_ham_first (restrictG G (insert i C)) (restrictG_wellFormed G hwf (insert i C)).1 hn
      s' hs'
  obtain ⟨f1, f2, f3, _⟩ := t11_fold V none
  rw [hV]
  unfold IsOptMin
  constructor
  · constructor
    · intro ho s hs
      obtain ⟨C, hC, i, hi, s', hs', _⟩ := hCont s hs
      obtain ⟨v, hv, _⟩ := hFirst C hC i hi s' hs'
      have hy := (f1.1 ho).2 _ (hVmem C hC i hi)
      exact (Option.some_ne_none v) (hv.symm.trans hy)
    · intro hno
      refine f1.2 ⟨rfl, ?_⟩
      intro y hy
      by_contra hne
      obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 hne
      obtain ⟨s, hs, _⟩ := hVsome y hy v hv
      exact hno s hs
  · intro w hw
    constructor
    · rcases f2 w hw with h | ⟨y, hy, hyw⟩
      · exact absurd h (by simp)
      · exact hVsome y hy w hyw
    · intro s hs
      obtain ⟨C, hC, i, hi, s', hs', hw'⟩ := hCont s hs
      obtain ⟨v, hv, hvle⟩ := hFirst C hC i hi s' hs'
      obtain ⟨w', hw'', hw'v⟩ := f3 _ (hVmem C hC i hi) v hv
      have hww : w = w' := Option.some.inj (hw.symm.trans hw'')
      omega

end RingCSP.Cont
