module

public import RingCSP.TSPA.MaskProps
public import RingCSP.Cont.EExtract

@[expose] public section

namespace RingCSP.TSPA

open RingCSPSpecCont RingCSPSpecHamSparse RingCSP.Cont

/-- The fold of `optMin`: the usual minimum of the present values, `none` if all are absent. -/
private lemma MinRef_optMin_facts (acc x : Option ℕ) :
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

private lemma MinRef_fold (V : List (Option ℕ)) : ∀ acc : Option ℕ,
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
    obtain ⟨f1, f2, f3, f4⟩ := MinRef_optMin_facts acc x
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

private lemma MinRef_arcWt_le (G : Digraph) (hwf : G.WellFormed) (u v : ℕ) : G.arcWt u v ≤ G.W := by
  unfold Digraph.arcWt
  cases h : G.arcs.find? (fun a => a.1 = u ∧ a.2.1 = v) with
  | none => simp
  | some a =>
    have hmem := List.mem_of_find?_eq_some h
    have := (hwf.1 a hmem).2.2.2
    simpa using this

private lemma MinRef_hamWt_le (G : Digraph) (hwf : G.WellFormed) (s : Fin G.n → Fin G.n) :
    G.hamWt s ≤ G.n * G.W := by
  unfold Digraph.hamWt
  calc ∑ v : Fin G.n, G.arcWt (v : ℕ) (s v : ℕ) ≤ ∑ _v : Fin G.n, G.W :=
        Finset.sum_le_sum fun v _ => MinRef_arcWt_le G hwf _ _
    _ = G.n * G.W := by simp [Finset.sum_const, Finset.card_univ]

private lemma MinRef_hamCounts_getD (R : Digraph) (v : ℕ) (hv : v < R.n * R.W + 1) :
    R.hamCounts.getD v 0 = R.hamCount v := by
  unfold Digraph.hamCounts
  rw [List.getD_eq_getElem _ _ (by simpa using hv)]
  simp

/-- A nonzero first count of the Hamiltonian counts is the least weight of a Hamiltonian cycle. -/
private lemma MinRef_first_ham (R : Digraph) (v : ℕ) (hv : firstNZ R.hamCounts = some v) :
    ∃ s, R.IsHam s ∧ R.hamWt s = v := by
  obtain ⟨hlt, hne, _⟩ := (firstNZ_eq_some _ v).1 hv
  have hlt' : v < R.n * R.W + 1 := by
    unfold Digraph.hamCounts at hlt
    simpa using hlt
  rw [MinRef_hamCounts_getD R v hlt'] at hne
  have hpos : 0 < R.hamCount v := Nat.pos_of_ne_zero hne
  unfold Digraph.hamCount at hpos
  obtain ⟨s, hs⟩ := Finset.card_pos.1 hpos
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
  exact ⟨s, hs.1, hs.2⟩

/-- A Hamiltonian cycle gives a nonzero count at its weight, so the first nonzero count is at most it. -/
private lemma MinRef_ham_first (R : Digraph) (hR : R.WellFormed)
    (s : Fin R.n → Fin R.n) (hs : R.IsHam s) :
    ∃ v, firstNZ R.hamCounts = some v ∧ v ≤ R.hamWt s := by
  have hw : R.hamWt s < R.n * R.W + 1 := by
    have := MinRef_hamWt_le R hR s
    omega
  have hpos : 0 < R.hamCount (R.hamWt s) := by
    unfold Digraph.hamCount
    apply Finset.card_pos.2
    exact ⟨s, by simp [hs]⟩
  have hne : R.hamCounts.getD (R.hamWt s) 0 ≠ 0 := by
    rw [MinRef_hamCounts_getD R _ hw]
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

theorem minRefA_isOptMin (G : Digraph) (hwf : G.WellFormed) (h2 : 2 ≤ G.n) :
    IsOptMin (minRefA G) G.IsHam G.hamWt := by
  have hV : minRefA G = ((List.range ((G.n * G.n) ^ rA G.n)).map (aVal G)).foldl optMin none := rfl
  rw [hV]
  obtain ⟨f1, f2, f3, _⟩ := MinRef_fold ((List.range ((G.n * G.n) ^ rA G.n)).map (aVal G)) none
  have hVmem : ∀ i < (G.n * G.n) ^ rA G.n,
      aVal G i ∈ (List.range ((G.n * G.n) ^ rA G.n)).map (aVal G) :=
    fun i hi => List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩
  have hVsome : ∀ y ∈ (List.range ((G.n * G.n) ^ rA G.n)).map (aVal G), ∀ v, y = some v →
      ∃ s, G.IsHam s ∧ G.hamWt s = v := by
    intro y hy v hyv
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 hy
    cases hm : alsxMask G i with
    | none => simp [aVal, hm] at hyv
    | some mask =>
      have hyv' : firstNZ (subDig G mask).hamCounts = some v := by
        unfold aVal at hyv
        rw [hm] at hyv
        exact hyv
      obtain ⟨s, hs, hsw⟩ := MinRef_first_ham (subDig G mask) v hyv'
      obtain ⟨h1, h2'⟩ := subDig_ham hwf mask s hs
      exact ⟨s, h1, by rw [← h2']; exact hsw⟩
  have hCont : ∀ s, G.IsHam s → ∃ i < (G.n * G.n) ^ rA G.n, ∃ v, aVal G i = some v ∧
      v ≤ G.hamWt s := by
    intro s hs
    obtain ⟨i, hi, mask, hm, s', hs', hw⟩ := alsxMask_complete hwf h2 hs
    obtain ⟨v, hv, hvle⟩ := MinRef_ham_first (subDig G mask) (subDig_wf hwf mask) s' hs'
    refine ⟨i, hi, v, ?_, by omega⟩
    unfold aVal
    rw [hm]
    exact hv
  unfold IsOptMin
  constructor
  · constructor
    · intro ho s hs
      obtain ⟨i, hi, v, hv, _⟩ := hCont s hs
      have hy := (f1.1 ho).2 _ (hVmem i hi)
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
      obtain ⟨i, hi, v, hv, hvle⟩ := hCont s hs
      obtain ⟨w', hw'', hw'v⟩ := f3 _ (hVmem i hi) v hv
      have hww : w = w' := Option.some.inj (hw.symm.trans hw'')
      omega

end RingCSP.TSPA
