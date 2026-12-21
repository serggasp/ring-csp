module

public import RingCSP.Cont.KMDefs

@[expose] public section

namespace RingCSP.Cont

open Finset

private theorem all_contains_iff (T t : List ℕ) :
    (T.all fun y => t.contains y) = true ↔ T.toFinset ⊆ t.toFinset := by
  simp [List.all_eq_true, Finset.subset_iff]

private theorem memL_iff (L : List (List ℕ)) (t : List ℕ) :
    memL L t = true ↔ ∃ T ∈ L, T.toFinset = t.toFinset := by
  simp only [memL, List.any_eq_true, Bool.and_eq_true, all_contains_iff]
  constructor
  · rintro ⟨T, hT, h1, h2⟩; exact ⟨T, hT, Finset.Subset.antisymm h1 h2⟩
  · rintro ⟨T, hT, h⟩; exact ⟨T, hT, h.le, h.ge⟩

private theorem card_filter_toFinset (L : List (List ℕ)) (hnd : (L.map List.toFinset).Nodup)
    (q : Finset ℕ → Prop) [DecidablePred q] :
    ((L.map List.toFinset).toFinset.filter q).card =
      (L.filter fun T => decide (q T.toFinset)).length := by
  have e : (L.map List.toFinset).toFinset.filter q =
      ((L.map List.toFinset).filter fun T => decide (q T)).toFinset := by
    ext x; simp
  rw [e, List.toFinset_card_of_nodup (hnd.filter _), List.filter_map, List.length_map]
  rfl

section Sim

variable {u ℓ d : ℕ} {mem : Finset ℕ → Bool} {L : List (List ℕ)}
  (hL : ∀ T : Finset ℕ, T ∈ famLe u ℓ mem ↔ ∃ t ∈ L, t.toFinset = T)
  (hnd : (L.map List.toFinset).Nodup) (hℓ : 1 ≤ ℓ) {S : List ℕ}
  (hS : S.toFinset.card ≤ ℓ - 1)
include hL

private theorem famLe_eq : famLe u ℓ mem = (L.map List.toFinset).toFinset := by
  ext T; rw [hL T]; simp

private theorem memL_eq_mem (t : List ℕ) (h1 : t.toFinset ⊆ range u) (h2 : t.toFinset.card ≤ ℓ) :
    memL L t = mem t.toFinset := by
  have : memL L t = true ↔ mem t.toFinset = true := by
    rw [memL_iff, ← hL]
    simp [famLe, Finset.mem_powerset, h1, h2]
  cases h : mem t.toFinset <;> cases h' : memL L t <;> simp_all

/-- The simulation relation: list state `st`, set state `σ`. -/
private def Rel (S : List ℕ) (u : ℕ) (st : List ℕ × List ℕ) (σ : FGState) : Prop :=
  st.1.toFinset = σ.F ∧ st.2.toFinset = σ.R ∧ σ.F ⊆ S.toFinset ∧ σ.F ⊆ range u

include hℓ hS

private theorem cond_eq {st : List ℕ × List ℕ} {σ : FGState} (h : Rel S u st σ) {x : ℕ}
    (hx : x < u) :
    (!st.1.contains x && !st.2.contains x && memL L (x :: st.1)) =
      decide (x ∉ σ.F ∧ x ∉ σ.R ∧ mem (insert x σ.F) = true) := by
  obtain ⟨hF, hR, hFS, hFu⟩ := h
  have ht : (x :: st.1).toFinset = insert x σ.F := by rw [List.toFinset_cons, hF]
  have hcF : σ.F.card ≤ ℓ - 1 := (Finset.card_le_card hFS).trans hS
  rw [memL_eq_mem hL _ (by
      rw [ht]; exact Finset.insert_subset (Finset.mem_range.2 hx) hFu)
    (by rw [ht]; exact (Finset.card_insert_le _ _).trans (by omega)), ht]
  have e1 : st.1.contains x = decide (x ∈ σ.F) := by
    rw [← hF]; simp
  have e2 : st.2.contains x = decide (x ∈ σ.R) := by
    rw [← hR]; simp
  rw [e1, e2]
  cases mem (insert x σ.F) <;> by_cases a : x ∈ σ.F <;> by_cases b : x ∈ σ.R <;> simp [a, b]

private theorem activeL_eq {st : List ℕ × List ℕ} {σ : FGState} (h : Rel S u st σ) :
    (activeL u L st.1 st.2).toFinset = active u mem σ := by
  ext x
  simp only [activeL, active, List.mem_toFinset, List.mem_filter, List.mem_range,
    Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hx, hc⟩
    rw [cond_eq hL hℓ hS h hx] at hc
    exact ⟨hx, of_decide_eq_true hc⟩
  · rintro ⟨hx, hc⟩
    exact ⟨hx, by rw [cond_eq hL hℓ hS h hx]; exact decide_eq_true hc⟩

private theorem activeL_length {st : List ℕ × List ℕ} {σ : FGState} (h : Rel S u st σ) :
    (activeL u L st.1 st.2).length = (active u mem σ).card := by
  rw [← activeL_eq hL hℓ hS h, List.toFinset_card_of_nodup]
  exact (List.nodup_range).filter _

omit hℓ hS in
include hnd in
private theorem degL_eq {st : List ℕ × List ℕ} {σ : FGState} (h : Rel S u st σ) (v : ℕ) :
    degL L st.1 st.2 v = degFR u ℓ mem σ v := by
  obtain ⟨hF, hR, -, -⟩ := h
  rw [degFR, famLe_eq hL, card_filter_toFinset L hnd, degL]
  congr 1
  apply List.filter_congr
  intro T _
  have e1 : ((v :: st.1).all fun y => T.contains y) = decide (insert v σ.F ⊆ T.toFinset) := by
    rw [Bool.eq_iff_iff, all_contains_iff, List.toFinset_cons, hF]; simp
  have e2 : (T.any fun y => st.2.contains y) = decide (¬ Disjoint T.toFinset σ.R) := by
    rw [← hR]
    rw [Bool.eq_iff_iff]
    simp only [List.any_eq_true, List.contains_iff_mem, Finset.disjoint_left, List.mem_toFinset,
      decide_eq_true_eq]
    constructor
    · rintro ⟨x, h1, h2⟩ hd; exact hd h1 h2
    · intro hn; by_contra hc; push Not at hc; exact hn fun a h1 h2 => hc a h1 h2
  rw [e1, e2]
  by_cases a : insert v σ.F ⊆ T.toFinset <;> by_cases b : Disjoint T.toFinset σ.R <;> simp [a, b]

include hnd in
private theorem chooseL_eq {st : List ℕ × List ℕ} {σ : FGState} (h : Rel S u st σ) :
    chooseL u L st.1 st.2 = chooseV u ℓ mem σ := by
  rw [chooseL, chooseV]
  congr 1
  funext v
  have hA := activeL_eq hL hℓ hS h
  have hmem : ∀ x, x ∈ activeL u L st.1 st.2 ↔ x ∈ active u mem σ := fun x => by
    rw [← hA, List.mem_toFinset]
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, List.contains_iff_mem, List.all_eq_true, decide_eq_true_eq,
    hmem, degL_eq hL hnd h]

include hnd in
private theorem step_rel {st : List ℕ × List ℕ} {σ : FGState} (h : Rel S u st σ) :
    Rel S u (fgStepL u ℓ d L S st) (fgStep u ℓ d mem S.toFinset σ) := by
  have hlen := activeL_length hL hℓ hS h
  have hch := chooseL_eq hL hnd hℓ hS h
  rw [fgStepL, fgStep, hlen, hch]
  split_ifs with hlt
  · cases hc : chooseV u ℓ mem σ with
    | none => exact h
    | some v =>
      obtain ⟨hF, hR, hFS, hFu⟩ := h
      have hvu : v < u := by
        have := List.mem_of_find?_eq_some hc
        exact List.mem_range.1 this
      simp only
      by_cases hv : v ∈ S.toFinset
      · have hv' : S.contains v = true := by simpa using hv
        simp only [hv', hv, ↓reduceIte]
        refine ⟨by simp [hF], hR, Finset.insert_subset hv hFS,
          Finset.insert_subset (Finset.mem_range.2 hvu) hFu⟩
      · have hv' : ¬ S.contains v = true := by simpa using hv
        simp only [hv', hv, Bool.false_eq_true, ↓reduceIte]
        exact ⟨hF, by simp [hR], hFS, hFu⟩
  · exact h

include hnd in
private theorem run_rel (n : ℕ) :
    Rel S u ((List.range n).foldl (fun st _ => fgStepL u ℓ d L S st) ([], []))
      ((fgStep u ℓ d mem S.toFinset)^[n] ⟨∅, ∅⟩) := by
  induction n with
  | zero => exact ⟨rfl, rfl, Finset.empty_subset _, Finset.empty_subset _⟩
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, Function.iterate_succ_apply']
    exact step_rel hL hnd hℓ hS ih

end Sim

theorem contOfL_toFinset (u ℓ d : ℕ) (mem : Finset ℕ → Bool) (L : List (List ℕ))
    (hL : ∀ T : Finset ℕ, T ∈ famLe u ℓ mem ↔ ∃ t ∈ L, t.toFinset = T)
    (hnd : (L.map List.toFinset).Nodup) (hℓ : 1 ≤ ℓ) (S : List ℕ)
    (hS : S.toFinset.card ≤ ℓ - 1) :
    (contOfL u ℓ d L S).toFinset = contOf u ℓ d mem S.toFinset := by
  have h := run_rel (d := d) hL hnd hℓ hS u
  rw [contOfL, contOf, List.toFinset_append, fgRunL, fgRun, activeL_eq hL hℓ hS h, h.1]

end RingCSP.Cont
