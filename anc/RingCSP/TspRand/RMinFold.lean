module

public import RingCSP.TspRand.RDefs

@[expose] public section

namespace RingCSP.TspRand

open Finset RingCSPSpecCont RingCSP.Cont RingCSP.ContSp

/-- The fold of `optMin` with the new value on the right (copy of the facts of `t11_optMin_facts`). -/
private lemma RMinFold_optMin_facts (acc x : Option ℕ) :
    (∀ w, optMin acc x = some w → acc = some w ∨ x = some w) ∧
    (∀ v, x = some v → ∃ w, optMin acc x = some w ∧ w ≤ v) ∧
    (∀ w, acc = some w → ∃ w', optMin acc x = some w' ∧ w' ≤ w) := by
  rcases acc with _ | a <;> rcases x with _ | b
  · simp [optMin]
  · refine ⟨?_, ?_, ?_⟩
    · intro w hw
      have hw' : some b = some w := hw
      exact Or.inr hw'
    · intro v hv
      have hv' : b = v := Option.some.inj hv
      exact ⟨b, rfl, hv'.le⟩
    · intro w hw
      simp at hw
  · refine ⟨?_, ?_, ?_⟩
    · intro w hw
      have hw' : some a = some w := hw
      exact Or.inl hw'
    · intro v hv
      simp at hv
    · intro w hw
      have hw' : a = w := Option.some.inj hw
      exact ⟨a, rfl, hw'.le⟩
  · simp only [optMin]
    refine ⟨?_, ?_, ?_⟩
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

/-- The fold of `optMin` over `l` (copy of `t11_fold`, with the values `g a` for `a ∈ l`). -/
private lemma RMinFold_fold {α : Type*} (g : α → Option ℕ) (l : List α) : ∀ acc : Option ℕ,
    (∀ w, l.foldl (fun acc a => optMin acc (g a)) acc = some w →
      acc = some w ∨ ∃ a ∈ l, g a = some w) ∧
    (∀ a ∈ l, ∀ v, g a = some v →
      ∃ w, l.foldl (fun acc a => optMin acc (g a)) acc = some w ∧ w ≤ v) ∧
    (∀ w, acc = some w → ∃ w', l.foldl (fun acc a => optMin acc (g a)) acc = some w' ∧ w' ≤ w) := by
  induction l with
  | nil =>
    intro acc
    refine ⟨?_, ?_, ?_⟩
    · intro w hw
      left
      simpa using hw
    · intro a ha; simp at ha
    · intro w hw
      exact ⟨w, by simpa using hw, le_rfl⟩
  | cons x l ih =>
    intro acc
    obtain ⟨f2, f3, f4⟩ := RMinFold_optMin_facts acc (g x)
    obtain ⟨g2, g3, g4⟩ := ih (optMin acc (g x))
    refine ⟨?_, ?_, ?_⟩
    · intro w hw
      simp only [List.foldl_cons] at hw
      rcases g2 w hw with h | ⟨a, ha, hga⟩
      · rcases f2 w h with h' | h'
        · exact Or.inl h'
        · exact Or.inr ⟨x, by simp, h'⟩
      · exact Or.inr ⟨a, List.mem_cons_of_mem _ ha, hga⟩
    · intro a ha v hv
      simp only [List.foldl_cons]
      rcases List.mem_cons.1 ha with rfl | ha
      · obtain ⟨w, hw, hwv⟩ := f3 v hv
        obtain ⟨w', hw', hw'w⟩ := g4 w hw
        exact ⟨w', hw', le_trans hw'w hwv⟩
      · exact g3 a ha v hv
    · intro w hw
      simp only [List.foldl_cons]
      obtain ⟨w1, hw1, hw1w⟩ := f4 w hw
      obtain ⟨w2, hw2, hw2w⟩ := g4 w1 hw1
      exact ⟨w2, hw2, le_trans hw2w hw1w⟩

/-- A value of the body on `K` comes from an arc. -/
private lemma RMinFold_body_some (G' : Digraph) (K : Finset ℕ) (j : ℕ)
    (h : rBodySpec G' K = some j) :
    ∃ i < G'.arcs.length, firstOddSpec (restrictG G' (insert i K)) = some j := by
  have hf := (RMinFold_fold (fun i => firstOddSpec (restrictG G' (insert i K)))
    (List.range G'.arcs.length) none).1 j h
  rcases hf with h1 | ⟨a, ha, hga⟩
  · simp at h1
  · exact ⟨a, List.mem_range.1 ha, hga⟩

/-- The body on `K` is at most any value of an arc. -/
private lemma RMinFold_body_le (G' : Digraph) (K : Finset ℕ) (i : ℕ) (hi : i < G'.arcs.length)
    (v : ℕ) (hv : firstOddSpec (restrictG G' (insert i K)) = some v) :
    ∃ w, rBodySpec G' K = some w ∧ w ≤ v :=
  (RMinFold_fold (fun i => firstOddSpec (restrictG G' (insert i K)))
    (List.range G'.arcs.length) none).2.1 i (List.mem_range.2 hi) v hv

theorem rMinSpec_some (G' : Digraph) (j : ℕ) (h : rMinSpec G' = some j) :
    ∃ K ∈ contsSpec G'.arcs.length (hEll G'.n) (hD G'.n) (memH G'), ∃ i < G'.arcs.length,
      firstOddSpec (restrictG G' (insert i K)) = some j := by
  have hf := (RMinFold_fold (rBodySpec G')
    (contsSpec G'.arcs.length (hEll G'.n) (hD G'.n) (memH G')) none).1 j h
  rcases hf with h1 | ⟨K, hK, hbK⟩
  · simp at h1
  · obtain ⟨i, hi, hfo⟩ := RMinFold_body_some G' K j hbK
    exact ⟨K, hK, i, hi, hfo⟩

theorem rMinSpec_le (G' : Digraph) (K : Finset ℕ)
    (hK : K ∈ contsSpec G'.arcs.length (hEll G'.n) (hD G'.n) (memH G')) (i : ℕ)
    (hi : i < G'.arcs.length) (v : ℕ) (hv : firstOddSpec (restrictG G' (insert i K)) = some v) :
    ∃ w, rMinSpec G' = some w ∧ w ≤ v := by
  obtain ⟨w, hw, hwv⟩ := RMinFold_body_le G' K i hi v hv
  obtain ⟨w', hw', hw'w⟩ := (RMinFold_fold (rBodySpec G')
    (contsSpec G'.arcs.length (hEll G'.n) (hD G'.n) (memH G')) none).2.1 K hK w hw
  exact ⟨w', hw', le_trans hw'w hwv⟩

end RingCSP.TspRand
