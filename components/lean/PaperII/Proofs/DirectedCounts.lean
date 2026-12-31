/-
Paper II, `cor:directed-counts` (i), (ii), reduction form: proof of
`PaperII.Batch4.CorDirectedCountsR`. Does not depend on `TandonHyp`.

Informal proof (main.tex, tab:enc-directed): variables `x_v, x'_v` with the clauses `x_v ∨ x'_v`,
`¬x_v ∨ ¬x'_v` (so `x'_v = 1 - x_v`), `H` with the variables `x_v`, `Y = {v : x'_v = 1}`, so
`D_φ = H - Y`; lem:size-cost with `W = {x'_v}`, `θ = 1`. (i): clauses `x_v ∨ x_v` for `v ∈ W ∪ T`
and thm:directed (v). (ii): `t = 1`, `G_1 = G` with the variables `x'_v` and the coefficient of
`y_1^1`, or `t = 0` and the clauses `¬x'_u ∨ ¬x'_v` for the edges of `G`. `S ≤ 5n`.
-/
import PaperII.Proofs.DirSizeCost

namespace PaperII.Batch4.Proofs.DirectedCounts

open PaperII PaperII.Batch1 PaperII.Batch2 PaperII.Batch3 PaperII.Batch4 PaperII.Batch4.DirSC Finset

variable (X : DGraph)

/-- The assignment of a set `Y`: `x_v = 1[v ∉ Y]`, `x'_v = 1[v ∈ Y]`. -/
def ι (Y : Finset (Fin X.n)) : Fin (X.n + X.n) → Bool :=
  Fin.append (fun v => decide (v ∉ Y)) (fun v => decide (v ∈ Y))

lemma ι_vx (Y : Finset (Fin X.n)) (v : Fin X.n) : ι X Y (DCounts.vx X v) = decide (v ∉ Y) := by
  unfold ι DCounts.vx; exact Fin.append_left _ _ v

lemma ι_vx' (Y : Finset (Fin X.n)) (v : Fin X.n) : ι X Y (DCounts.vx' X v) = decide (v ∈ Y) := by
  unfold ι DCounts.vx'; exact Fin.append_right _ _ v

lemma ι_inj : Function.Injective (ι X) := by
  intro Y Y' h
  ext v
  have := congrFun h (DCounts.vx' X v)
  rw [ι_vx', ι_vx'] at this
  simpa using this

lemma pair_iff (φ : Fin (X.n + X.n) → Bool) :
    (∀ c ∈ DCounts.pairClauses X, c.holds φ) ↔ ∀ v, φ (DCounts.vx' X v) = !φ (DCounts.vx X v) := by
  simp only [DCounts.pairClauses, List.mem_flatMap, List.mem_finRange, true_and,
    forall_exists_index, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · intro h v
    have h1 := h _ v (Or.inl rfl)
    have h2 := h _ v (Or.inr rfl)
    simp only [Clause.holds] at h1 h2
    cases a : φ (DCounts.vx X v) <;> cases b : φ (DCounts.vx' X v) <;> simp_all
  · intro h c v hc
    have := h v
    rcases hc with rfl | rfl <;> simp only [Clause.holds] <;>
      cases a : φ (DCounts.vx X v) <;> simp_all

lemma eq_ι (φ : Fin (X.n + X.n) → Bool) (h : ∀ v, φ (DCounts.vx' X v) = !φ (DCounts.vx X v)) :
    φ = ι X (univ.filter fun v => φ (DCounts.vx' X v) = true) := by
  funext a
  refine Fin.addCases (fun v => ?_) (fun v => ?_) a
  · show φ (DCounts.vx X v) = ι X _ (DCounts.vx X v)
    rw [ι_vx]
    have := h v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [this]
    cases φ (DCounts.vx X v) <;> simp
  · show φ (DCounts.vx' X v) = ι X _ (DCounts.vx' X v)
    rw [ι_vx']
    simp

/-- The pair clauses hold at `ι Y`. -/
lemma pair_ι (Y : Finset (Fin X.n)) : ∀ c ∈ DCounts.pairClauses X, c.holds (ι X Y) :=
  (pair_iff X _).2 fun v => by rw [ι_vx, ι_vx']; simp

lemma keep_iff (K Y : Finset (Fin X.n)) :
    (∀ c ∈ DCounts.keepClauses X K, c.holds (ι X Y)) ↔ Disjoint Y K := by
  simp only [DCounts.keepClauses, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
    decide_eq_true_eq, forall_exists_index, and_imp]
  constructor
  · intro h
    rw [Finset.disjoint_right]
    intro v hv
    have := h _ v hv rfl
    simp only [Clause.holds, or_self, ι_vx] at this
    simpa using this
  · rintro h c v hv rfl
    simp only [Clause.holds, or_self, ι_vx]
    simpa using Finset.disjoint_right.1 h hv

lemma indep_iff (Y : Finset (Fin X.n)) :
    (∀ c ∈ DCounts.indepClauses X, c.holds (ι X Y)) ↔ ∀ u ∈ Y, ∀ v ∈ Y, ¬ X.und.Adj u v := by
  simp only [DCounts.indepClauses, List.mem_map, forall_exists_index, and_imp]
  have key : (∀ e ∈ edgeList X.und, (⟨DCounts.vx' X e.1, false, DCounts.vx' X e.2, false⟩ :
      Clause (X.n + X.n)).holds (ι X Y)) ↔ ∀ u v, X.und.Adj u v → ¬ (u ∈ Y ∧ v ∈ Y) := by
    rw [ConnCommon.forall_edgeList X.und (fun u v =>
      (⟨DCounts.vx' X u, false, DCounts.vx' X v, false⟩ : Clause (X.n + X.n)).holds (ι X Y))
      (fun u v h => by simp only [Clause.holds] at h ⊢; tauto)]
    simp only [Clause.holds, ι_vx']
    constructor
    · intro h u v huv ⟨hu, hv⟩
      rcases h u v huv with h | h <;> simp_all
    · intro h u v huv
      by_cases hu : u ∈ Y
      · right; have := h u v huv; simp_all
      · left; simp [hu]
  constructor
  · intro h u hu v hv huv
    exact (key.1 (fun e he => h _ e he rfl)) u v huv ⟨hu, hv⟩
  · rintro h c e he rfl
    exact key.2 (fun u v huv ⟨hu, hv⟩ => h u hu v hv huv) e he

/-! ### The readings at `ι Y` -/

section readings

variable (r : Fin X.n)

lemma sel_ι1 (W T Y : Finset (Fin X.n)) : (DCounts.base1 X W T r).sel (ι X Y) = (↑Yᶜ : Set (Fin X.n)) := by
  ext v; simp only [DirData.sel, Set.mem_setOf_eq, Finset.coe_compl, Set.mem_compl_iff, Finset.mem_coe]
  exact (Eq.congr_left (ι_vx X Y v)).trans (by simp; exact Iff.rfl)

lemma sel_ι2c (Y : Finset (Fin X.n)) : (DCounts.base2c X r).sel (ι X Y) = (↑Yᶜ : Set (Fin X.n)) := by
  ext v; simp only [DirData.sel, Set.mem_setOf_eq, Finset.coe_compl, Set.mem_compl_iff, Finset.mem_coe]
  exact (Eq.congr_left (ι_vx X Y v)).trans (by simp; exact Iff.rfl)

lemma sel_ι2i (Y : Finset (Fin X.n)) : (DCounts.base2i X r).sel (ι X Y) = (↑Yᶜ : Set (Fin X.n)) := by
  ext v; simp only [DirData.sel, Set.mem_setOf_eq, Finset.coe_compl, Set.mem_compl_iff, Finset.mem_coe]
  exact (Eq.congr_left (ι_vx X Y v)).trans (by simp; exact Iff.rfl)

lemma W_ι1 (W T Y : Finset (Fin X.n)) :
    Wset (DCounts.base1 X W T r) (fun v => Fin.cast rfl (DCounts.vx' X v)) true (ι X Y) = Y := by
  ext v; simp only [Wset, Finset.mem_filter, Finset.mem_univ, true_and]
  exact (Eq.congr_left (ι_vx' X Y v)).trans (by simp)

lemma W_ι2c (Y : Finset (Fin X.n)) :
    Wset (DCounts.base2c X r) (fun v => Fin.cast rfl (DCounts.vx' X v)) true (ι X Y) = Y := by
  ext v; simp only [Wset, Finset.mem_filter, Finset.mem_univ, true_and]
  exact (Eq.congr_left (ι_vx' X Y v)).trans (by simp)

lemma W_ι2i (Y : Finset (Fin X.n)) :
    Wset (DCounts.base2i X r) (fun v => Fin.cast rfl (DCounts.vx' X v)) true (ι X Y) = Y := by
  ext v; simp only [Wset, Finset.mem_filter, Finset.mem_univ, true_and]
  exact (Eq.congr_left (ι_vx' X Y v)).trans (by simp)

lemma weight1 (W T Y : Finset (Fin X.n)) :
    (DCounts.base1 X W T r).D.weight (ι X Y) = if Disjoint Y (W ∪ T) then 1 else 0 := by
  have e := weight_nil (DCounts.base1 X W T r).D rfl (ι X Y)
  rw [e]
  have hi : (∀ c ∈ DCounts.pairClauses X ++ DCounts.keepClauses X (W ∪ T), c.holds (ι X Y)) ↔
      Disjoint Y (W ∪ T) := by
    rw [List.forall_mem_append, keep_iff]
    exact ⟨fun h => h.2, fun h => ⟨pair_ι X Y, h⟩⟩
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (hi.1 h1) h2
  · exact absurd (hi.2 h2) h1
  · rfl

lemma weight2c (Y : Finset (Fin X.n)) : (DCounts.base2c X r).D.weight (ι X Y) = 1 := by
  have e := weight_nil (DCounts.base2c X r).D rfl (ι X Y)
  rw [e]
  exact if_pos (pair_ι X Y)

lemma weight2i (Y : Finset (Fin X.n)) :
    (DCounts.base2i X r).D.weight (ι X Y) = if ∀ u ∈ Y, ∀ v ∈ Y, ¬ X.und.Adj u v then 1 else 0 := by
  have e := weight_nil (DCounts.base2i X r).D rfl (ι X Y)
  rw [e]
  have hi : (∀ c ∈ DCounts.pairClauses X ++ DCounts.indepClauses X, c.holds (ι X Y)) ↔
      ∀ u ∈ Y, ∀ v ∈ Y, ¬ X.und.Adj u v := by
    rw [List.forall_mem_append, indep_iff]
    exact ⟨fun h => h.2, fun h => ⟨pair_ι X Y, h⟩⟩
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (hi.1 h1) h2
  · exact absurd (hi.2 h2) h1
  · rfl

/-- Off the image of `ι`, the pair clauses fail. -/
lemma pair_fail (φ : Fin (X.n + X.n) → Bool) (hφ : ∀ Y, ι X Y ≠ φ) :
    ¬ ∀ c ∈ DCounts.pairClauses X, c.holds φ := fun h =>
  hφ _ (eq_ι X φ ((pair_iff X φ).1 h)).symm

end readings

lemma coeff_sum1 {n : ℕ} (a : (Fin n → Bool) → ℚ) (e : (Fin n → Bool) → Fin 1 → ℕ) :
    (∑ φ : Fin n → Bool, MvPolynomial.C (a φ) *
      ∏ i : Fin 1, (MvPolynomial.X i : MvPolynomial (Fin 1) ℚ) ^ e φ i).coeff (Finsupp.single 0 1) =
      ∑ φ, if e φ 0 = 1 then a φ else 0 := by
  rw [MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [Fin.prod_univ_one, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial,
    MvPolynomial.coeff_monomial, mul_one]
  refine if_congr ?_ rfl rfl
  rw [Finsupp.single_eq_single_iff]
  simp

lemma sep_iff (W T Y : Finset (Fin X.n)) (hd : Disjoint Y (W ∪ T)) :
    SeparatedOn X.H (↑Yᶜ : Set (Fin X.n)) ↑W ↑T ↔ ∀ w ∈ W, ∀ u ∈ T, ¬ ReachIn X.H (↑Yᶜ : Set (Fin X.n)) w u := by
  have hW : ∀ w ∈ W, w ∈ (↑Yᶜ : Set (Fin X.n)) := fun w hw => by
    simpa using Finset.disjoint_right.1 hd (Finset.mem_union_left _ hw)
  have hT : ∀ u ∈ T, u ∈ (↑Yᶜ : Set (Fin X.n)) := fun u hu => by
    simpa using Finset.disjoint_right.1 hd (Finset.mem_union_right _ hu)
  constructor
  · intro h w hw u hu
    exact h w ⟨hw, hW w hw⟩ u ⟨hu, hT u hu⟩
  · intro h w hw u hu
    exact h w hw.1 u hu.1

lemma hn_of (r : Fin X.n) : 1 ≤ X.n := Nat.one_le_iff_ne_zero.2 fun h0 => by have := r.isLt; omega

lemma pair_length : (DCounts.pairClauses X).length = 2 * X.n := by
  simp [DCounts.pairClauses]; ring

lemma keep_length (K : Finset (Fin X.n)) : (DCounts.keepClauses X K).length ≤ X.n := by
  simp only [DCounts.keepClauses, List.length_map]
  exact (List.length_filter_le _ _).trans (by simp)

lemma indep_length : (DCounts.indepClauses X).length ≤ X.n ^ 2 := by
  simp only [DCounts.indepClauses, List.length_map]
  exact ConnCommon.length_edgeList_le _

open Classical in
lemma fb_true (s h : ℤ) : DCounts.fbCount X true s h = (univ.filter fun Y : Finset (Fin X.n) =>
    (Y.card : ℤ) = s ∧ (costOf X.κ Y : ℤ) = h ∧ AcyclicOn X.H (↑Yᶜ : Set (Fin X.n)) ∧
      (X.und.induce (↑Y : Set (Fin X.n))).Connected).card := by
  classical
  unfold DCounts.fbCount
  exact congrArg Finset.card (Finset.filter_congr fun Y _ => by simp)

open Classical in
lemma fb_false (s h : ℤ) : DCounts.fbCount X false s h = (univ.filter fun Y : Finset (Fin X.n) =>
    (Y.card : ℤ) = s ∧ (costOf X.κ Y : ℤ) = h ∧ AcyclicOn X.H (↑Yᶜ : Set (Fin X.n)) ∧
      ∀ u ∈ Y, ∀ v ∈ Y, ¬ X.und.Adj u v).card := by
  classical
  unfold DCounts.fbCount
  exact congrArg Finset.card (Finset.filter_congr fun Y _ => by simp)

lemma kSel_ι (r : Fin X.n) (Y : Finset (Fin X.n)) :
    (DCounts.base2c X r).D.kSel (ι X Y) 0 = kInd X.und (↑Y : Set (Fin X.n)) := by
  show kInd X.und {v | ι X Y (DCounts.vx' X v) = true} = _
  congr 1; ext v; simp [ι_vx']

/-- **cor:directed-counts** (i), (ii), reduction. -/
theorem corDirectedCountsR : CorDirectedCountsR := by
  intro C hC
  refine ⟨2 * C + 3 + 40, fun X r hκ => ⟨fun W T hWT => ⟨fun s h => ?_, fun j j' hj => ?_⟩,
    fun s h => ⟨?_, ?_⟩, fun j j' hj => ?_⟩⟩
  · -- (i)
    classical
    rw [show DCounts.withSC X (DCounts.base1 X W T r) rfl = fun j j' =>
        scDir (DCounts.base1 X W T r) (fun v => Fin.cast rfl (DCounts.vx' X v)) true X.κ j j' from rfl,
      scSum_scDir _ _ _ _ X.n C (Wset_card_le _ _ _ X.n le_rfl)
        (Wset_cost_le _ _ _ _ X.n C le_rfl hκ), constantCoeff_sum0]
    unfold DCounts.cutCount
    rw [ConnTools.card_filter_eq_sum]
    symm
    refine ConnTools.sum_eq_of_section (ι X) (ι_inj X) _ _ (fun φ hφ => ?_) (fun Y => ?_)
    · have hw : (DCounts.base1 X W T r).D.weight φ = 0 := by
        have e := weight_nil (DCounts.base1 X W T r).D rfl φ
        rw [e]
        split_ifs with h1
        · exact absurd (fun c hc => h1 c (List.mem_append_left _ hc)) (pair_fail X φ hφ)
        · rfl
      simp [hw]
    · rw [W_ι1, sel_ι1, weight1]
      by_cases hd : Disjoint Y (W ∪ T)
      · simp only [hd, if_true, true_and]
        have := sep_iff X W T Y hd
        split_ifs with h1 h2 h2
        · rfl
        · exact absurd ⟨h1.2.1, h1.2.2, this.1 h1.1⟩ h2
        · exact absurd ⟨this.2 h2.2.2, h2.1, h2.2.1⟩ h1
        · rfl
      · simp [hd]
  · obtain ⟨hj1, hj2, hj3, hj4⟩ := hj
    have hn := hn_of X r
    have hS : (DCounts.withSC X (DCounts.base1 X W T r) rfl j j').S = 4 * X.n := by
      have := scDir_S (DCounts.base1 X W T r) (k := X.n) (fun v => Fin.cast rfl (DCounts.vx' X v))
        true X.κ j j'
      rw [S_base0 (DCounts.base1 X W T r) rfl] at this
      exact this.trans (by simp [DCounts.base1, cd0]; ring)
    refine ⟨⟨scDir_arity _ _ _ _ 1 le_rfl (arity_nil _ rfl 1) j j', ?_⟩, by rw [hS]; omega⟩
    rw [hS]
    have hcl : (DCounts.base1 X W T r).D.clauses.length ≤ (4 * X.n) ^ 2 := by
      show (DCounts.pairClauses X ++ DCounts.keepClauses X (W ∪ T)).length ≤ _
      rw [List.length_append, pair_length]
      have := keep_length X (W ∪ T)
      nlinarith
    exact encLen_scDir0 (DCounts.base1 X W T r) rfl _ true X.κ X.n C (4 * X.n) hn le_rfl hκ j j'
      hj2 hj4 (by omega) (by omega) (by simp [DCounts.base1, cd0]; omega)
      (by simp [DCounts.base1]; omega) hcl
  · -- (ii), connected
    classical
    rw [show DCounts.withSC X (DCounts.base2c X r) rfl = fun j j' =>
        scDir (DCounts.base2c X r) (fun v => Fin.cast rfl (DCounts.vx' X v)) true X.κ j j' from rfl,
      scSum_scDir _ _ _ _ X.n C (Wset_card_le _ _ _ X.n le_rfl)
        (Wset_cost_le _ _ _ _ X.n C le_rfl hκ), coeff_sum1, fb_true]
    rw [ConnTools.card_filter_eq_sum]
    symm
    refine ConnTools.sum_eq_of_section (ι X) (ι_inj X) _ _ (fun φ hφ => ?_) (fun Y => ?_)
    · have hw : (DCounts.base2c X r).D.weight φ = 0 := by
        have e := weight_nil (DCounts.base2c X r).D rfl φ
        rw [e]
        split_ifs with h1
        · exact absurd h1 (pair_fail X φ hφ)
        · rfl
      simp [hw]
    · rw [W_ι2c, sel_ι2c, weight2c, kSel_ι]
      simp only [ConnCommon.kInd_eq_one_iff]
      by_cases hc : (X.und.induce (↑Y : Set (Fin X.n))).Connected
      · simp only [hc, if_true, and_true]
        exact if_congr ⟨fun ⟨a, b, c⟩ => ⟨b, c, a⟩, fun ⟨a, b, c⟩ => ⟨c, a, b⟩⟩ rfl rfl
      · simp only [hc, if_false, and_false]
  · -- (ii), independent
    classical
    rw [show DCounts.withSC X (DCounts.base2i X r) rfl = fun j j' =>
        scDir (DCounts.base2i X r) (fun v => Fin.cast rfl (DCounts.vx' X v)) true X.κ j j' from rfl,
      scSum_scDir _ _ _ _ X.n C (Wset_card_le _ _ _ X.n le_rfl)
        (Wset_cost_le _ _ _ _ X.n C le_rfl hκ), constantCoeff_sum0, fb_false]
    rw [ConnTools.card_filter_eq_sum]
    symm
    refine ConnTools.sum_eq_of_section (ι X) (ι_inj X) _ _ (fun φ hφ => ?_) (fun Y => ?_)
    · have hw : (DCounts.base2i X r).D.weight φ = 0 := by
        have e := weight_nil (DCounts.base2i X r).D rfl φ
        rw [e]
        split_ifs with h1
        · exact absurd (fun c hc => h1 c (List.mem_append_left _ hc)) (pair_fail X φ hφ)
        · rfl
      simp [hw]
    · rw [W_ι2i, sel_ι2i, weight2i]
      by_cases hc : ∀ u ∈ Y, ∀ v ∈ Y, ¬ X.und.Adj u v
      · rw [if_pos hc]
        exact if_congr ⟨fun ⟨a, b, c⟩ => ⟨b, c, a, hc⟩, fun ⟨a, b, c, _⟩ => ⟨c, a, b⟩⟩ rfl rfl
      · rw [if_neg hc, ite_self, if_neg (fun h => hc h.2.2.2)]
  · -- bounds for (ii)
    obtain ⟨hj1, hj2, hj3, hj4⟩ := hj
    have hn := hn_of X r
    have hSc : (DCounts.withSC X (DCounts.base2c X r) rfl j j').S = 5 * X.n := by
      have := scDir_S (DCounts.base2c X r) (k := X.n) (fun v => Fin.cast rfl (DCounts.vx' X v))
        true X.κ j j'
      refine this.trans ?_
      simp [DCounts.base2c, DirData.S, ComponentRCSPInstance.S, BoolInst.totalWidth, ComponentRCSPInstance.n]; ring
    have hSi : (DCounts.withSC X (DCounts.base2i X r) rfl j j').S = 4 * X.n := by
      have := scDir_S (DCounts.base2i X r) (k := X.n) (fun v => Fin.cast rfl (DCounts.vx' X v))
        true X.κ j j'
      rw [S_base0 (DCounts.base2i X r) rfl] at this
      exact this.trans (by simp [DCounts.base2i, cd0]; ring)
    refine ⟨⟨scDir_arity _ _ _ _ 1 le_rfl (arity_nil _ rfl 1) j j', ?_⟩, hSc.le,
      ⟨scDir_arity _ _ _ _ 1 le_rfl (arity_nil _ rfl 1) j j', ?_⟩, by rw [hSi]; omega⟩
    · rw [hSc]
      have hE : (DCounts.base2c X r).encLen ≤ 2 * (5 * X.n) ^ 2 := by
        have s1 := ConnTools.size_le_self (X.n + X.n)
        have s2 := ConnTools.size_le_self X.n
        have e : (DCounts.base2c X r).encLen = 1 + (X.n + X.n) + 0 +
            (2 * X.n) * (2 * Nat.size (X.n + X.n) + 4) +
            (X.n + X.n ^ 2 + X.n * (Nat.size (X.n + X.n) + 1)) +
            X.n + X.n ^ 2 + X.n * (Nat.size (X.n + X.n) + 1) + Nat.size X.n + 2 * X.n := by
          simp [DCounts.base2c, DirData.encLen, ComponentRCSPInstance.encLen, pair_length]
        rw [e]
        nlinarith
      have := encLen_scDir_gen (DCounts.base2c X r) (fun v => Fin.cast rfl (DCounts.vx' X v)) true
        X.κ X.n C (5 * X.n) 2 hn le_rfl hκ j j' hj2 hj4 (by omega) (by omega)
        (by simp [DCounts.base2c]; omega) hE
      exact this.trans (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [hSi]
      have hcl : (DCounts.base2i X r).D.clauses.length ≤ (4 * X.n) ^ 2 := by
        show (DCounts.pairClauses X ++ DCounts.indepClauses X).length ≤ _
        rw [List.length_append, pair_length]
        have := indep_length X
        nlinarith
      exact encLen_scDir0 (DCounts.base2i X r) rfl _ true X.κ X.n C (4 * X.n) hn le_rfl hκ j j'
        hj2 hj4 (by omega) (by omega) (by simp [DCounts.base2i, cd0]; omega)
        (by simp [DCounts.base2i]; omega) hcl

end PaperII.Batch4.Proofs.DirectedCounts

#print axioms PaperII.Batch4.Proofs.DirectedCounts.corDirectedCountsR
