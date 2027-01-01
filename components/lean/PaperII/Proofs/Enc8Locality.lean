/-
Paper II, Appendix A, Part G, `enc:locality` (i): balls in the undirected graph underlying
`G_0^𝔟` and the colourings `col_i`.
-/
import PaperII.Proofs.Enc8Strip

namespace PaperII.Batch8

namespace G

namespace Enc8Locality

open Finset

/-! ### Balls in a graph of bounded degree -/

section Balls

variable {n : ℕ} (G : SimpleGraph (Fin n))

lemma edist_succ {u w : Fin n} {R : ℕ} (h : G.edist u w ≤ (R + 1 : ℕ)) :
    G.edist u w ≤ R ∨ ∃ v, G.edist u v ≤ R ∧ G.Adj v w := by
  by_cases hR : G.edist u w ≤ R
  · exact Or.inl hR
  · right
    have hne : G.edist u w ≠ ⊤ := ne_top_of_le_ne_top (ENat.coe_ne_top _) h
    obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top hne
    have hk : p.length = R + 1 := by
      have h1 : (p.length : ℕ∞) ≤ (R + 1 : ℕ) := hp ▸ h
      have h2 : ¬ (p.length : ℕ∞) ≤ R := hp ▸ hR
      have h1' : p.length ≤ R + 1 := by exact_mod_cast h1
      have h2' : ¬ p.length ≤ R := by exact_mod_cast h2
      omega
    have hk' : p.reverse.length = R + 1 := by rw [SimpleGraph.Walk.length_reverse, hk]
    cases hq : p.reverse with
    | nil => rw [hq] at hk'; simp at hk'
    | cons ha q =>
      rw [hq, SimpleGraph.Walk.length_cons] at hk'
      refine ⟨_, ?_, ha.symm⟩
      rw [SimpleGraph.edist_comm]
      exact (SimpleGraph.edist_le q).trans (by exact_mod_cast (by omega : q.length ≤ R))

/-- The ball of radius `R` as a finset. -/
noncomputable def fball (R : ℕ) (u : Fin n) : Finset (Fin n) := by
  classical
  exact univ.filter fun v => G.edist u v ≤ R

/-- The neighbours as a finset. -/
noncomputable def nbr (v : Fin n) : Finset (Fin n) := by
  classical
  exact univ.filter fun w => G.Adj v w

lemma card_fball_le (d : ℕ) (hd : ∀ v, (nbr G v).card ≤ d) :
    ∀ (R : ℕ) (u : Fin n), (fball G R u).card ≤ (d + 1) ^ R := by
  classical
  intro R u
  induction R with
  | zero =>
    have : fball G 0 u ⊆ {u} := by
      intro v hv
      simp only [fball, mem_filter, mem_univ, true_and, Nat.cast_zero, nonpos_iff_eq_zero,
        SimpleGraph.edist_eq_zero_iff] at hv
      simp [hv]
    simpa using card_le_card this
  | succ R ih =>
    have hsub : fball G (R + 1) u ⊆ fball G R u ∪ (fball G R u).biUnion (nbr G) := by
      intro w hw
      simp only [fball, mem_filter, mem_univ, true_and] at hw
      rcases edist_succ G hw with h | ⟨v, hv, hadj⟩
      · exact mem_union_left _ (by simp [fball, h])
      · exact mem_union_right _ (mem_biUnion.2 ⟨v, by simp [fball, hv], by simp [nbr, hadj]⟩)
    calc (fball G (R + 1) u).card ≤ (fball G R u).card + (fball G R u).card * d := by
          refine (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
          exact card_biUnion_le.trans (by simpa using sum_le_sum fun v _ => hd v)
      _ = (fball G R u).card * (d + 1) := by ring
      _ ≤ (d + 1) ^ R * (d + 1) := Nat.mul_le_mul_right _ ih
      _ = (d + 1) ^ (R + 1) := by ring

end Balls

/-! ### The graph underlying `G_0^𝔟` -/

section G0

variable {K : KeyData} {P : GParams}

lemma G0_of_ext {b : ExtBranch K} (hb : b ∈ extBranches K P) :
    ∃ st, stripRun K P.Δs b.1 = some st ∧ G0 P b = st.E := by
  classical
  unfold extBranches at hb
  obtain ⟨st, h1, -, -⟩ := (mem_filter.1 hb).2
  refine ⟨st, h1, ?_⟩
  simp only [G0, endState, h1, Option.map_some]

lemma final_deg {Δs : ℕ} {cs : List (Choice K)} {st : StripState K} (h : stripRun K Δs cs = some st)
    (v : Fin K.n) : (st.outN v).card ≤ Δs ∧ (st.inN v).card ≤ Δs := by
  unfold stripRun at h; split_ifs at h
  obtain ⟨-, -, hB, hF, -⟩ := Enc8Strip.runF_spec cs _ _ h
  constructor
  · by_contra hc; exact hF ⟨v, mem_filter.2 ⟨mem_univ _, by omega⟩⟩
  · by_contra hc; exact hB ⟨v, mem_filter.2 ⟨mem_univ _, by omega⟩⟩

lemma nbr_G0_card {b : ExtBranch K} (hb : b ∈ extBranches K P) (v : Fin K.n) :
    (nbr (undir (G0 P b)) v).card ≤ 2 * P.Δs := by
  classical
  obtain ⟨st, h1, h2⟩ := G0_of_ext hb
  have hsub : nbr (undir (G0 P b)) v ⊆ st.outN v ∪ st.inN v := by
    intro w hw
    simp only [nbr, mem_filter, mem_univ, true_and, undir, SimpleGraph.fromRel_adj, h2] at hw
    rcases hw.2 with h | h
    · exact mem_union_left _ (Enc8Strip.mem_outN.2 h)
    · exact mem_union_right _ (Enc8Strip.mem_inN.2 h)
  have := final_deg h1 v
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (by omega))

lemma ball_eq (b : ExtBranch K) (R : ℕ) (u : Fin K.n) : ball P b R u = fball (undir (G0 P b)) R u := rfl

/-- `|Ball_R(u)| ≤ (2Δ_s+1)^R`. -/
theorem card_ball_le {b : ExtBranch K} (hb : b ∈ extBranches K P) (R : ℕ) (u : Fin K.n) :
    (ball P b R u).card ≤ (2 * P.Δs + 1) ^ R := by
  rw [ball_eq]; exact card_fball_le _ _ (nbr_G0_card hb) R u

end G0

/-! ### The greedy colouring -/

section Greedy

variable (n : ℕ) (adj : Fin n → Fin n → Bool)

/-- The colours forbidden at `v` after the colouring `acc` of the first tasks. -/
def forbL (acc : List ℕ) (v : Fin n) : List ℕ :=
  (List.finRange n).filterMap fun (w : Fin n) =>
    if (w : ℕ) < acc.length ∧ adj v w = true then acc[(w : ℕ)]? else none

/-- The colour given to `v`. -/
def newc (acc : List ℕ) (v : Fin n) : ℕ :=
  ((List.range (acc.length + 1)).find? fun c => decide (c ∉ forbL n adj acc v)).getD 0

/-- One step of the greedy colouring. -/
def gstep (acc : List ℕ) (v : Fin n) : List ℕ := acc ++ [newc n adj acc v]

lemma greedy_eq : greedyCols n adj = (List.finRange n).foldl (gstep n adj) [] := rfl

lemma foldl_prefix : ∀ (vs : List (Fin n)) (acc : List ℕ),
    ∃ t, vs.foldl (gstep n adj) acc = acc ++ t ∧ t.length = vs.length
  | [], acc => ⟨[], by simp⟩
  | v :: vs, acc => by
    obtain ⟨t, h1, h2⟩ := foldl_prefix vs (gstep n adj acc v)
    refine ⟨newc n adj acc v :: t, ?_, by simp [h2]⟩
    rw [List.foldl_cons, h1]; simp [gstep]

lemma foldl_get : ∀ (vs : List (Fin n)) (acc : List ℕ) (j k : ℕ), k = acc.length + j →
    ∀ hj : j < vs.length, ∃ h : k < (vs.foldl (gstep n adj) acc).length,
      (vs.foldl (gstep n adj) acc)[k] = newc n adj ((vs.foldl (gstep n adj) acc).take k) vs[j]
  | [], _, _, _, _, hj => absurd hj (by simp)
  | v :: vs, acc, 0, k, hk, _ => by
    obtain ⟨t, h1, h2⟩ := foldl_prefix n adj vs (gstep n adj acc v)
    have hL : (v :: vs).foldl (gstep n adj) acc = acc ++ (newc n adj acc v :: t) := by
      rw [List.foldl_cons, h1]; simp [gstep]
    subst hk
    simp only [hL]
    refine ⟨by simp, ?_⟩
    simp
  | v :: vs, acc, j + 1, k, hk, hj => by
    have hj' : j < vs.length := by simp at hj; omega
    have hl : (gstep n adj acc v).length = acc.length + 1 := by simp [gstep]
    obtain ⟨h, e⟩ := foldl_get vs (gstep n adj acc v) j k (by rw [hl]; omega) hj'
    simp only [List.foldl_cons, List.getElem_cons_succ]
    exact ⟨h, e⟩

lemma greedy_length : (greedyCols n adj).length = n := by
  obtain ⟨t, h1, h2⟩ := foldl_prefix n adj (List.finRange n) []
  rw [greedy_eq, h1]; simp [h2]

lemma greedy_get (k : ℕ) (hk : k < n) :
    ∃ h : k < (greedyCols n adj).length,
      (greedyCols n adj)[k] = newc n adj ((greedyCols n adj).take k) ⟨k, hk⟩ := by
  obtain ⟨h, e⟩ := foldl_get n adj (List.finRange n) [] k k (by simp) (by simpa using hk)
  simp only [List.getElem_finRange] at e
  rw [greedy_eq]; exact ⟨h, e⟩

lemma forbL_sub (acc : List ℕ) (v : Fin n) : ∀ c ∈ forbL n adj acc v, c ∈ acc := by
  intro c hc
  simp only [forbL, List.mem_filterMap] at hc
  obtain ⟨w, -, hw⟩ := hc
  split_ifs at hw with h
  exact List.mem_of_getElem? hw

lemma newc_spec (acc : List ℕ) (v : Fin n) :
    newc n adj acc v ∉ forbL n adj acc v ∧ ∀ c < newc n adj acc v, c ∈ forbL n adj acc v := by
  classical
  set F := forbL n adj acc v
  have hex : ∃ c ∈ List.range (acc.length + 1), c ∉ F := by
    by_contra hall
    push Not at hall
    have h1 : (range (acc.length + 1)) ⊆ acc.toFinset := by
      intro c hc
      exact List.mem_toFinset.2 (forbL_sub n adj acc v c (hall c (List.mem_range.2 (mem_range.1 hc))))
    have := card_le_card h1
    rw [card_range] at this
    have := List.toFinset_card_le acc
    omega
  have hs : ((List.range (acc.length + 1)).find? fun c => decide (c ∉ F)).isSome := by
    rw [List.find?_isSome]; obtain ⟨c, h1, h2⟩ := hex; exact ⟨c, h1, by simpa using h2⟩
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hs
  have hnc : newc n adj acc v = c := by simp only [newc]; rw [show forbL n adj acc v = F from rfl, hc]; rfl
  rw [hnc]
  obtain ⟨hp, i, hi, hic, hj⟩ := List.find?_eq_some_iff_getElem.1 hc
  simp only [List.getElem_range] at hic
  subst hic
  refine ⟨by simpa using hp, fun c' hc' => ?_⟩
  have := hj c' hc'
  simpa using this

/-- Colours of adjacent tasks differ (the earlier task coloured first). -/
lemma greedy_ne (v w : Fin n) (hwv : (w : ℕ) < v) (hadj : adj v w = true) :
    (greedyCols n adj)[(v : ℕ)]? ≠ (greedyCols n adj)[(w : ℕ)]? := by
  obtain ⟨h, e⟩ := greedy_get n adj v v.2
  have hw : (w : ℕ) < (greedyCols n adj).length := by omega
  rw [List.getElem?_eq_getElem h, List.getElem?_eq_getElem hw, e]
  intro heq
  have hmem : (greedyCols n adj)[(w : ℕ)] ∈ forbL n adj ((greedyCols n adj).take v) ⟨v, v.2⟩ := by
    simp only [forbL, List.mem_filterMap]
    refine ⟨w, List.mem_finRange _, ?_⟩
    have hlt : (w : ℕ) < ((greedyCols n adj).take v).length := by simp; omega
    simp only [Fin.eta, hadj, and_true, List.length_take]
    rw [if_pos (by simp; omega)]
    simp [List.getElem?_take, hwv]
  have := (newc_spec n adj ((greedyCols n adj).take v) ⟨v, v.2⟩).1
  rw [Option.some.injEq] at heq
  rw [heq] at this
  exact this hmem

/-- The colour of `v` is at most the number of tasks adjacent to `v`. -/
lemma greedy_le (v : Fin n) :
    (greedyCols n adj)[(v : ℕ)]?.getD 0 ≤ (univ.filter fun w => adj v w = true).card := by
  classical
  obtain ⟨h, e⟩ := greedy_get n adj v v.2
  rw [List.getElem?_eq_getElem h, Option.getD_some, e]
  set a := (greedyCols n adj).take v
  set c := newc n adj a ⟨v, v.2⟩
  have hsub : range c ⊆ (univ.filter fun w => adj v w = true).image
      (fun w : Fin n => (greedyCols n adj)[(w : ℕ)]?.getD 0) := by
    intro c' hc'
    have hm := (newc_spec n adj a ⟨v, v.2⟩).2 c' (mem_range.1 hc')
    simp only [forbL, List.mem_filterMap] at hm
    obtain ⟨w, -, hw⟩ := hm
    split_ifs at hw with hh
    refine mem_image.2 ⟨w, mem_filter.2 ⟨mem_univ _, by simpa using hh.2⟩, ?_⟩
    have hwl : (w : ℕ) < a.length := hh.1
    simp only [a, List.getElem?_take] at hw
    split_ifs at hw with h3
    rw [hw]; rfl
  have := card_le_card hsub
  rw [card_range] at this
  exact this.trans card_image_le

end Greedy

/-! ### The colourings `col_i` -/

section Col

variable {K : KeyData} {P : GParams}

/-- The adjacency of the graph coloured by `col_i`. -/
noncomputable def adjC (P : GParams) (b : ExtBranch K) (i : ℕ) (x y : Fin K.n) : Bool := by
  classical
  exact decide (x ≠ y ∧ (undir (G0 P b)).edist x y ≤ 32 * 4 ^ i)

lemma col_eq (b : ExtBranch K) (i : ℕ) (v : Fin K.n) :
    col P b i v = (greedyCols K.n (adjC P b i))[(v : ℕ)]?.getD 0 := rfl

lemma col_some (b : ExtBranch K) (i : ℕ) (v : Fin K.n) :
    (greedyCols K.n (adjC P b i))[(v : ℕ)]? = some (col P b i v) := by
  rw [col_eq]
  have : (v : ℕ) < (greedyCols K.n (adjC P b i)).length := by rw [greedy_length]; exact v.2
  rw [List.getElem?_eq_getElem this]; rfl

lemma adjC_of_ball {b : ExtBranch K} {i : ℕ} {u v w : Fin K.n} (hv : v ∈ ball P b (16 * 4 ^ i) u)
    (hw : w ∈ ball P b (16 * 4 ^ i) u) (hne : v ≠ w) : adjC P b i v w = true := by
  classical
  simp only [ball, mem_filter, mem_univ, true_and] at hv hw
  simp only [adjC, decide_eq_true_eq]
  refine ⟨hne, ?_⟩
  calc (undir (G0 P b)).edist v w ≤ (undir (G0 P b)).edist v u + (undir (G0 P b)).edist u w :=
        SimpleGraph.edist_triangle
    _ = (undir (G0 P b)).edist u v + (undir (G0 P b)).edist u w := by rw [SimpleGraph.edist_comm]
    _ ≤ ((16 * 4 ^ i : ℕ) : ℕ∞) + ((16 * 4 ^ i : ℕ) : ℕ∞) := add_le_add hv hw
    _ = ((32 * 4 ^ i : ℕ) : ℕ∞) := by push_cast; ring

lemma adjC_symm (b : ExtBranch K) (i : ℕ) (x y : Fin K.n) : adjC P b i x y = adjC P b i y x := by
  classical
  simp only [adjC, SimpleGraph.edist_comm (u := x), ne_comm]

theorem col_injOn (b : ExtBranch K) (i : ℕ) (u : Fin K.n) :
    Set.InjOn (col P b i) (ball P b (16 * 4 ^ i) u) := by
  intro v hv w hw hvw
  by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
  · have := greedy_ne K.n (adjC P b i) w v h (adjC_of_ball hw hv (Ne.symm hne))
    rw [col_some, col_some, hvw] at this; exact this rfl
  · have := greedy_ne K.n (adjC P b i) v w h (adjC_of_ball hv hw hne)
    rw [col_some, col_some, hvw] at this; exact this rfl

theorem col_order (b : ExtBranch K) (i : ℕ) (u : Fin K.n) :
    ∀ v ∈ ball P b (16 * 4 ^ i) u, ∀ w ∈ ball P b (16 * 4 ^ i) u,
      (col P b i v < col P b i w ↔ ordT P b i v < ordT P b i w) := by
  intro v hv w hw
  unfold ordT
  have hv2 := v.2; have hw2 := w.2
  constructor
  · intro h
    have : col P b i v * K.n + K.n ≤ col P b i w * K.n := by nlinarith
    omega
  · intro h
    by_contra hc
    push Not at hc
    rcases hc.lt_or_eq with hc | hc
    · have : col P b i w * K.n + K.n ≤ col P b i v * K.n := by nlinarith
      omega
    · have := col_injOn b i u hw hv hc
      subst this; omega

theorem col_lt (hP : P.Pos) {b : ExtBranch K} (hb : b ∈ extBranches K P) (i : ℕ) (u : Fin K.n) :
    col P b i u < 2 ^ (wcol P i - 1) := by
  classical
  have h1 := greedy_le K.n (adjC P b i) u
  rw [← col_eq] at h1
  have hsub : (univ.filter fun w => adjC P b i u w = true) ⊆ (ball P b (32 * 4 ^ i) u).erase u := by
    intro w hw
    simp only [mem_filter, mem_univ, true_and, adjC, decide_eq_true_eq] at hw
    exact mem_erase.2 ⟨Ne.symm hw.1, by simp [ball, hw.2]⟩
  have hu : u ∈ ball P b (32 * 4 ^ i) u := by simp [ball, SimpleGraph.edist_self]
  have h2 := card_le_card hsub
  rw [card_erase_of_mem hu] at h2
  have h3 := card_ball_le hb (32 * 4 ^ i) u
  have h4 : col P b i u < (2 * P.Δs + 1) ^ (32 * 4 ^ i) := by
    have : 0 < (ball P b (32 * 4 ^ i) u).card := card_pos.2 ⟨u, hu⟩
    omega
  refine lt_of_lt_of_le h4 ?_
  have hw : wcol P i - 1 = ⌈32 * 4 ^ i * Real.logb 2 (2 * P.Δs + 1)⌉₊ := by unfold wcol; omega
  rw [hw]
  have hb0 : (0 : ℝ) ≤ P.Δs := by positivity
  have hb1 : (1 : ℝ) ≤ 2 * P.Δs + 1 := by linarith
  have : ((2 * P.Δs + 1 : ℕ) : ℝ) ^ (32 * 4 ^ i) ≤ (2 : ℝ) ^ (⌈32 * 4 ^ i * Real.logb 2 (2 * P.Δs + 1)⌉₊) := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast (2 : ℝ)]
    calc ((2 * P.Δs + 1 : ℕ) : ℝ) ^ (((32 * 4 ^ i : ℕ)) : ℝ)
        = (2 : ℝ) ^ (Real.logb 2 (2 * P.Δs + 1) * ((32 * 4 ^ i : ℕ) : ℝ)) := by
          rw [Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (by linarith)]
          push_cast; ring_nf
      _ ≤ _ := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          have := Nat.le_ceil (32 * 4 ^ i * Real.logb 2 (2 * P.Δs + 1))
          push_cast at this ⊢; linarith
  exact_mod_cast this

end Col

end Enc8Locality

end G

end PaperII.Batch8

#print axioms PaperII.Batch8.G.Enc8Locality.card_ball_le
#print axioms PaperII.Batch8.G.Enc8Locality.col_injOn
#print axioms PaperII.Batch8.G.Enc8Locality.col_order
#print axioms PaperII.Batch8.G.Enc8Locality.col_lt
