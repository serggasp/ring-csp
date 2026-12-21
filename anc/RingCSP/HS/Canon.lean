module

public import RingCSP.HS.Exchange

@[expose] public section

namespace RingCSPSpecHamSparse.ZDigraph

open Classical

variable {G : ZDigraph}

/-- The list of values of `f` on `Fin n`, as a list over `range n`. -/
theorem A03_ofFn_range (n : ℕ) (f : Fin n → Fin n) :
    List.ofFn (fun v => ((f v : Fin n) : ℕ)) =
      (List.range n).map (fun v => if h : v < n then ((f ⟨v, h⟩ : Fin n) : ℕ) else 0) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    have hi : i < n := by simpa using h1
    simp [hi]

/-- The elements of `T` in increasing order, as a filter of `range n`. -/
theorem A03_filter_sort {n : ℕ} {T : Finset ℕ} (hT : ∀ v ∈ T, v < n) :
    (List.range n).filter (fun v => v ∈ T) = T.sort (· ≤ ·) := by
  apply List.Perm.eq_of_pairwise' (List.Pairwise.filter _ List.pairwise_le_range)
    (Finset.pairwise_sort _ _)
  refine (List.perm_ext_iff_of_nodup ((List.nodup_range).filter _) (Finset.sort_nodup _ _)).2 ?_
  intro a
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq, Finset.mem_sort]
  constructor
  · exact fun h => h.2
  · exact fun h => ⟨hT a h, h⟩

theorem A03_lex_cons_eq {a : ℕ} {l1 l2 : List ℕ} :
    List.Lex (· < ·) (a :: l1) (a :: l2) ↔ List.Lex (· < ·) l1 l2 := by
  constructor
  · intro hl
    cases hl with
    | cons h => exact h
    | rel hr => exact absurd hr (lt_irrefl _)
  · exact List.Lex.cons

theorem A03_lex_cons_ne {x y : ℕ} {l1 l2 : List ℕ} (hxy : x ≠ y) :
    List.Lex (· < ·) (x :: l1) (y :: l2) ↔ x < y := by
  constructor
  · intro hl
    cases hl with
    | cons h => exact absurd rfl hxy
    | rel hr => exact hr
  · exact List.Lex.rel

/-- Lex comparison of two maps only sees the positions in `T`, when the maps agree off `T`. -/
theorem A03_lex_filter {f g : ℕ → ℕ} {T : Finset ℕ} (hfg : ∀ v, v ∉ T → f v = g v)
    (I : List ℕ) :
    List.Lex (· < ·) (I.map f) (I.map g) ↔
      List.Lex (· < ·) ((I.filter (fun v => v ∈ T)).map f) ((I.filter (fun v => v ∈ T)).map g) := by
  induction I with
  | nil => exact Iff.rfl
  | cons a I ih =>
    by_cases ha : a ∈ T
    · rw [List.filter_cons_of_pos (by simpa using ha)]
      by_cases hfa : f a = g a
      · simp only [List.map_cons, hfa, A03_lex_cons_eq]
        exact ih
      · simp only [List.map_cons]
        rw [A03_lex_cons_ne hfa, A03_lex_cons_ne hfa]
    · rw [List.filter_cons_of_neg (by simpa using ha)]
      simp only [List.map_cons, hfg a ha, A03_lex_cons_eq]
      exact ih

/-- Exchanging `M` for `N'` changes the cost by `cost N' - cost M`. -/
theorem A03_cost_split (hG : G.WellFormed) {s s' : Fin G.n → Fin G.n}
    {M N' : Finset ℕ} {r : ℕ} (hM : M ⊆ G.hamArcs s) (hSE : G.SameEnds r N' M)
    (hA : G.hamArcs s' = (G.hamArcs s \ M) ∪ N') :
    G.cost (G.hamArcs s') + G.cost M = G.cost (G.hamArcs s) + G.cost N' := by
  have hdisj : Disjoint (G.hamArcs s \ M) N' := by
    rw [Finset.disjoint_right]
    intro j hj hjS
    obtain ⟨hjS1, hjnM⟩ := Finset.mem_sdiff.1 hjS
    have ht : G.tl j ∈ G.tails M := by
      rw [← hSE.2.1]
      exact Finset.mem_image_of_mem G.tl hj
    obtain ⟨j2, hj2, ht2⟩ := Finset.mem_image.1 ht
    have e : j2 = j := A01_tl_inj hG (hM hj2) hjS1 ht2
    exact hjnM (by rw [← e]; exact hj2)
  have hsum : G.cost (G.hamArcs s') = G.cost (G.hamArcs s \ M) + G.cost N' := by
    rw [hA]
    unfold RingCSPSpecHamSparse.ZDigraph.cost
    exact Finset.sum_union hdisj
  have hsplit : G.cost (G.hamArcs s \ M) + G.cost M = G.cost (G.hamArcs s) := by
    unfold RingCSPSpecHamSparse.ZDigraph.cost
    exact Finset.sum_sdiff hM
  rw [hsum]
  linarith

/-- The lexicographic part of the comparison of the exchanged cycle with `s`. -/
theorem A03_lex (hG : G.WellFormed) {s s' : Fin G.n → Fin G.n} (hs : G.IsHam s)
    {M N' : Finset ℕ} (hM : M ⊆ G.hamArcs s) {r : ℕ} (hMc : G.IsConn r M)
    (hSE : G.SameEnds r N' M)
    (hoff : ∀ v : Fin G.n, (v : ℕ) ∉ G.tails M → s' v = s v)
    (hon : ∀ v : Fin G.n, (v : ℕ) ∈ G.tails M → (s' v : ℕ) = G.headOf N' v)
    (hlex : List.Lex (· < ·) (G.headList N') (G.headList M)) :
    List.Lex (· < ·) (List.ofFn fun v => (s' v : ℕ)) (List.ofFn fun v => (s v : ℕ)) := by
  have hMm : ∀ j ∈ M, j < G.m := fun j hj => ((mem_hamArcs hG).1 (hM hj)).1
  have hTn : ∀ v ∈ G.tails M, v < G.n := fun v hv => A02_tails_lt hG hMm hv
  set F : ℕ → ℕ := fun v => if h : v < G.n then ((s' ⟨v, h⟩ : Fin G.n) : ℕ) else 0 with hF
  set H : ℕ → ℕ := fun v => if h : v < G.n then ((s ⟨v, h⟩ : Fin G.n) : ℕ) else 0 with hH
  have e1 : List.ofFn (fun v => (s' v : ℕ)) = (List.range G.n).map F :=
    A03_ofFn_range G.n s'
  have e2 : List.ofFn (fun v => (s v : ℕ)) = (List.range G.n).map H :=
    A03_ofFn_range G.n s
  have hfg : ∀ v, v ∉ G.tails M → F v = H v := by
    intro v hv
    by_cases h : v < G.n
    · simp only [hF, hH, dif_pos h]
      exact congrArg Fin.val (hoff ⟨v, h⟩ hv)
    · simp only [hF, hH, dif_neg h]
  rw [e1, e2]
  refine (A03_lex_filter hfg (List.range G.n)).2 ?_
  rw [A03_filter_sort hTn]
  have hF' : ∀ v ∈ (G.tails M).sort (· ≤ ·), F v = G.headOf N' v := by
    intro v hv
    have hvT : v ∈ G.tails M := by simpa using hv
    have hvn := hTn v hvT
    have hvF : F v = ((s' ⟨v, hvn⟩ : Fin G.n) : ℕ) := by
      simp only [hF, dif_pos hvn]
    rw [hvF]
    exact hon ⟨v, hvn⟩ hvT
  have hH' : ∀ v ∈ (G.tails M).sort (· ≤ ·), H v = G.headOf M v := by
    intro v hv
    have hvT : v ∈ G.tails M := by simpa using hv
    have hvn := hTn v hvT
    have hvH : H v = ((s ⟨v, hvn⟩ : Fin G.n) : ℕ) := by
      simp only [hH, dif_pos hvn]
    rw [hvH, A02_headOf_t hG hs hM hMc hvT, A02_t_def s hvn]
  rw [List.map_congr_left hF', List.map_congr_left hH']
  unfold RingCSPSpecHamSparse.ZDigraph.headList at hlex
  rw [hSE.2.1] at hlex
  exact hlex

theorem mem_Fam_of_canon (hG : G.WellFormed) {s : Fin G.n → Fin G.n} (hs : G.IsCanon s)
    {M : Finset ℕ} (hM : M ⊆ G.hamArcs s) (hr : 1 ≤ M.card) : M ∈ G.Fam M.card := by
  have hMm : M ⊆ Finset.range G.m := fun j hj => Finset.mem_range.2 ((mem_hamArcs hG).1 (hM hj)).1
  have hMc : G.IsConn M.card M := isConn_of_subset hG hs.1 hM
  obtain ⟨ρ, hρ, hcomp, hnot⟩ := exchange hG hs.1 hM hr
  unfold Fam
  rw [Finset.mem_filter, Finset.mem_powersetCard]
  refine ⟨⟨hMm, rfl⟩, ?_⟩
  unfold InF
  refine ⟨hMc, ρ, hρ, hcomp, ?_⟩
  intro N' hSE hPrec hNc
  obtain ⟨s', hs'Ham, hs'arcs, hoff, hon⟩ := hnot N' hSE hNc
  apply hs.2 s' hs'Ham
  have hsplit := A03_cost_split hG hM hSE hs'arcs
  have hc1 := hamCost_eq hG hs'Ham
  have hc2 := hamCost_eq hG hs.1
  unfold HamPrec
  rcases hPrec with hlt | ⟨heq, hlex⟩
  · left
    rw [hc1, hc2]
    linarith
  · right
    refine ⟨?_, A03_lex hG hs.1 hM hMc hSE hoff hon hlex⟩
    rw [hc1, hc2]
    linarith

end RingCSPSpecHamSparse.ZDigraph
