import PaperII.Proofs.Enc7Basic

/-! `enc:parameters-fixed`, the number of outer indices: candidates of bounded format (at most
`8|V(Γ)|/B_e + 1` hosts, compressed trees of at most `2t - 1` vertices) and admissible outer data,
counted in closed form. -/

namespace PaperII.Batch7.Proofs

open PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6 PaperII.Batch7 PaperII.Batch7.PF

open Classical

noncomputable section

/-- `Finset.mem_filter` with the decidability instance found by unification. -/
theorem mem_filter_any {α : Type} {p : α → Prop} {inst : DecidablePred p} {s : Finset α} {a : α} :
    a ∈ @Finset.filter α p inst s ↔ a ∈ s ∧ p a := @Finset.mem_filter α p inst s a

/-- The finite sets of at most `h` elements: at most `(|α| + 1)^h`. -/
lemma card_small_finsets (α : Type) [Fintype α] [DecidableEq α] (h : ℕ) (S : Finset (Finset α))
    (hS : ∀ s ∈ S, s.card ≤ h) : S.card ≤ (Fintype.card α + 1) ^ h := by
  let F : (Fin h → Option α) → Finset α := fun f => Finset.univ.biUnion fun i => (f i).toFinset
  have hsub : S ⊆ Finset.univ.image F := by
    intro s hs
    have hc := hS s hs
    let e := s.equivFin
    refine Finset.mem_image.2 ⟨fun i => if hi : (i : ℕ) < s.card then
      some (e.symm ⟨i, hi⟩).1 else none, Finset.mem_univ _, ?_⟩
    ext a
    simp only [F, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi⟩
      by_cases h' : (i : ℕ) < s.card
      · simp only [h', dite_true, Option.mem_toFinset, Option.mem_def, Option.some.injEq] at hi
        rw [← hi]; exact (e.symm _).2
      · simp [h'] at hi
    · intro ha
      refine ⟨⟨(e ⟨a, ha⟩ : ℕ), lt_of_lt_of_le (e ⟨a, ha⟩).2 hc⟩, ?_⟩
      have h' : ((e ⟨a, ha⟩ : Fin s.card) : ℕ) < s.card := (e ⟨a, ha⟩).2
      simp only [h', dite_true, Option.mem_toFinset, Option.mem_def, Option.some.injEq]
      simp
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  simp [Finset.card_univ, Fintype.card_option]

variable {x : RedInput} {C : ℕ}

/-! ### Compressed edges of a candidate of bounded format -/

lemma termsAt_card (X : Expo.Cand (nV x)) (h : Fin (nV x)) :
    (termsAt X h).card ≤ (X.cuts.filter fun e => e.hu = h).card +
      (X.cuts.filter fun e => e.hv = h).card := by
  unfold termsAt
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)

lemma comps_host_card (X : Expo.Cand (nV x)) (hX : BoundedFmt X) (h : Fin (nV x))
    (hh : h ∈ X.hosts) :
    (X.comps.filter fun cr => cr.host = h).card ≤ 2 * (termsAt X h).card := by
  have H := hX.2.2.2.2.2 h hh
  simp only at H
  by_cases hT : termsAt X h = ∅
  · rw [H.1 hT]; simp
  · have hne : (termsAt X h).Nonempty := Finset.nonempty_iff_ne_empty.2 hT
    have ⟨htree, hV⟩ := H.2 hne
    have hle : (X.comps.filter fun cr => cr.host = h).card + 1 ≤
        (termsAt X h ∪ (X.comps.filter fun cr => cr.host = h).image Expo.CompRec.u ∪
          (X.comps.filter fun cr => cr.host = h).image Expo.CompRec.v).card := by
      rw [← htree.2]
      apply Nat.succ_le_succ
      refine Finset.card_le_card_of_injOn (fun cr => (cr.u, cr.v)) ?_ ?_
      · intro cr hcr
        have hcr' := Finset.mem_filter.1 hcr
        have hlt := (hX.2.2.2.1 cr hcr'.1).2
        have hu : cr.u ∈ termsAt X h ∪ (X.comps.filter fun cr => cr.host = h).image Expo.CompRec.u ∪
            (X.comps.filter fun cr => cr.host = h).image Expo.CompRec.v := by
          simp only [Finset.mem_union, Finset.mem_image]
          exact Or.inl (Or.inr ⟨cr, hcr, rfl⟩)
        have hv : cr.v ∈ termsAt X h ∪ (X.comps.filter fun cr => cr.host = h).image Expo.CompRec.u ∪
            (X.comps.filter fun cr => cr.host = h).image Expo.CompRec.v := by
          simp only [Finset.mem_union, Finset.mem_image]
          exact Or.inr ⟨cr, hcr, rfl⟩
        have hadj : (SimpleGraph.fromRel fun a b => ∃ cr ∈ X.comps.filter (fun cr => cr.host = h),
            cr.u = a ∧ cr.v = b).Adj cr.u cr.v := by
          rw [SimpleGraph.fromRel_adj]
          exact ⟨ne_of_lt hlt, Or.inl ⟨cr, hcr, rfl, rfl⟩⟩
        exact Finset.mem_coe.2 (mem_filter_any.2 ⟨Finset.mem_product.2 ⟨hu, hv⟩, hlt, hadj⟩)
      · intro a ha b hb hab
        have ha' := Finset.mem_filter.1 ha
        have hb' := Finset.mem_filter.1 hb
        simp only [Prod.mk.injEq] at hab
        exact hX.2.2.2.2.1 a ha'.1 b hb'.1 (ha'.2.trans hb'.2.symm) hab.1 hab.2
    have := hne.card_pos
    omega

lemma comps_card (X : Expo.Cand (nV x)) (hX : BoundedFmt X) :
    X.comps.card ≤ 4 * X.cuts.card := by
  have hfib := Finset.card_eq_sum_card_fiberwise (f := Expo.CompRec.host) (s := X.comps)
    (t := X.hosts) (fun cr hcr => (hX.2.2.2.1 cr hcr).1)
  rw [hfib]
  have h1 : ∀ h ∈ X.hosts, (X.comps.filter fun cr => cr.host = h).card ≤
      2 * ((X.cuts.filter fun e => e.hu = h).card + (X.cuts.filter fun e => e.hv = h).card) :=
    fun h hh => (comps_host_card X hX h hh).trans (Nat.mul_le_mul_left _ (termsAt_card X h))
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  have hu := Finset.card_eq_sum_card_fiberwise (f := Expo.CutRec.hu) (s := X.cuts)
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
  have hv := Finset.card_eq_sum_card_fiberwise (f := Expo.CutRec.hv) (s := X.cuts)
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
  have hu' := Finset.sum_le_sum_of_subset (f := fun h => (X.cuts.filter fun e => e.hu = h).card)
    (Finset.subset_univ X.hosts)
  have hv' := Finset.sum_le_sum_of_subset (f := fun h => (X.cuts.filter fun e => e.hv = h).card)
    (Finset.subset_univ X.hosts)
  omega

/-! ### Candidates of bounded format -/

variable (x C) in
/-- Raw cut edges and raw compressed edges. -/
abbrev RCut := Fin (D x C + 2) × Fin (M1 x) × Fin (nV x) × Fin (nV x) × Fin (nV x) × Fin (nV x)

variable (x C) in
abbrev RComp := Fin (nV x) × Fin (nV x) × Fin (nV x) × Fin (D x C + 2) × Fin (M1 x)

variable (x C) in
/-- The code of a raw candidate: hosts with masses and flags, raw cut and compressed edges, and
the statuses of the terminals. -/
abbrev CodeT := Finset (Fin (nV x) × Fin (nV x + 1) × Bool) × Finset (RCut x C) ×
  Finset (RComp x C) × Finset (Fin (nV x) × (Fin (D x C) → Fin 4))

variable (x C) in
def codeOf (r : RawCand x C) : CodeT x C :=
  (r.1.image fun h => (h, r.2.1 h, r.2.2.1 h), r.2.2.2.1, r.2.2.2.2.1,
    (toCand x C r).terms.image fun t => (t, r.2.2.2.2.2 t))

lemma toCand_eq_of_code {r r' : RawCand x C} (h : codeOf x C r = codeOf x C r') :
    toCand x C r = toCand x C r' := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := r
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := r'
  simp only [codeOf, Prod.mk.injEq] at h
  obtain ⟨h1, h4, h5, h6⟩ := h
  have e1 : a1 = b1 := by
    have := congrArg (Finset.image Prod.fst) h1
    simpa [Finset.image_image, Function.comp_def] using this
  subst e1 h4 h5
  have em : ∀ v ∈ a1, a2 v = b2 v ∧ a3 v = b3 v := by
    intro v hv
    have : (v, a2 v, a3 v) ∈ a1.image fun h => (h, b2 h, b3 h) := by
      rw [← h1]; exact Finset.mem_image.2 ⟨v, hv, rfl⟩
    obtain ⟨w, -, hw⟩ := Finset.mem_image.1 this
    simp only [Prod.mk.injEq] at hw
    obtain ⟨rfl, h2, h3⟩ := hw
    exact ⟨h2.symm, h3.symm⟩
  have hterms : (toCand x C (a1, a2, a3, a4, a5, a6)).terms =
      (toCand x C (a1, b2, b3, a4, a5, b6)).terms := rfl
  have es : ∀ t ∈ (toCand x C (a1, a2, a3, a4, a5, a6)).terms, a6 t = b6 t := by
    intro t ht
    have : (t, a6 t) ∈ (toCand x C (a1, b2, b3, a4, a5, b6)).terms.image fun t => (t, b6 t) := by
      rw [← h6]; exact Finset.mem_image.2 ⟨t, ht, rfl⟩
    obtain ⟨w, -, hw⟩ := Finset.mem_image.1 this
    simp only [Prod.mk.injEq] at hw
    obtain ⟨rfl, h2⟩ := hw
    exact h2.symm
  simp only [toCand, Expo.Cand.mk.injEq, true_and]
  refine ⟨funext fun v => ?_, funext fun v => ?_, funext fun t => funext fun j => ?_⟩
  · split_ifs with hv
    · rw [(em v hv).1]
    · rfl
  · by_cases hv : v ∈ a1
    · simp [hv, (em v hv).2]
    · simp [hv]
  · split_ifs with ht
    · rw [es t ht.1]
    · rfl

variable (x C) in
/-- A raw candidate of a candidate. -/
def rawOf (X : Expo.Cand (nV x)) : RawCand x C :=
  Classical.epsilon fun r => toCand x C r = X

lemma toCand_rawOf {X : Expo.Cand (nV x)} (hX : X ∈ candSet x C) :
    toCand x C (rawOf x C X) = X := by
  have := (Finset.mem_filter.1 hX).1
  obtain ⟨r, -, hr⟩ := Finset.mem_image.1 this
  exact Classical.epsilon_spec (p := fun r => toCand x C r = X) ⟨r, hr⟩

lemma toCand_cuts_card (r : RawCand x C) : (toCand x C r).cuts.card = r.2.2.2.1.card := by
  simp only [toCand]
  refine Finset.card_image_of_injective _ ?_
  intro c c' h
  simp only [Expo.CutRec.mk.injEq, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h
  obtain ⟨⟨h1, h2⟩, h3, h4, h5, h6⟩ := h
  ext <;> simp_all [Fin.ext_iff]

lemma toCand_comps_card (r : RawCand x C) : (toCand x C r).comps.card = r.2.2.2.2.1.card := by
  simp only [toCand]
  refine Finset.card_image_of_injective _ ?_
  intro c c' h
  simp only [Expo.CompRec.mk.injEq, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  ext <;> simp_all [Fin.ext_iff]

variable (x) in
/-- The bound `⌊(8|V(Γ)| + B_e)/B_e⌋` on the number of hosts. -/
def h0 : ℕ := (8 * nV x + Be x) / Be x

lemma hosts_le {X : Expo.Cand (nV x)} (hX : BoundedFmt X) (hBe : 0 < Be x) :
    X.hosts.card ≤ h0 x :=
  (Nat.le_div_iff_mul_le hBe).2 hX.1

theorem candSet_card (hBe : 0 < Be x) :
    (candSet x C).card ≤
      (Fintype.card (Fin (nV x) × Fin (nV x + 1) × Bool) + 1) ^ h0 x *
      ((Fintype.card (RCut x C) + 1) ^ h0 x * ((Fintype.card (RComp x C) + 1) ^ (4 * h0 x) *
      (Fintype.card (Fin (nV x) × (Fin (D x C) → Fin 4)) + 1) ^ (2 * h0 x))) := by
  let S1 := (Finset.univ : Finset (Finset (Fin (nV x) × Fin (nV x + 1) × Bool))).filter
    fun s => s.card ≤ h0 x
  let S2 := (Finset.univ : Finset (Finset (RCut x C))).filter fun s => s.card ≤ h0 x
  let S3 := (Finset.univ : Finset (Finset (RComp x C))).filter fun s => s.card ≤ 4 * h0 x
  let S4 := (Finset.univ : Finset (Finset (Fin (nV x) × (Fin (D x C) → Fin 4)))).filter
    fun s => s.card ≤ 2 * h0 x
  have hmaps : ∀ X ∈ candSet x C, codeOf x C (rawOf x C X) ∈ S1 ×ˢ S2 ×ˢ S3 ×ˢ S4 := by
    intro X hX
    have hB := (Finset.mem_filter.1 hX).2
    have hr := toCand_rawOf hX
    set r := rawOf x C X
    have hh : r.1.card ≤ h0 x := by
      have := hosts_le hB hBe; rw [← hr] at this; exact this
    have hc : r.2.2.2.1.card ≤ h0 x := by
      have h1 := hB.2.1
      rw [← hr, toCand_cuts_card] at h1
      have : (toCand x C r).hosts = r.1 := rfl
      rw [this] at h1; omega
    have hp : r.2.2.2.2.1.card ≤ 4 * h0 x := by
      have h1 := comps_card X hB
      rw [← hr, toCand_cuts_card, toCand_comps_card] at h1; omega
    have ht : (toCand x C r).terms.card ≤ 2 * h0 x := by
      unfold Expo.Cand.terms
      have := (Finset.card_union_le _ _).trans
        (Nat.add_le_add (Finset.card_image_le (s := (toCand x C r).cuts) (f := Expo.CutRec.u))
          (Finset.card_image_le (s := (toCand x C r).cuts) (f := Expo.CutRec.v)))
      rw [toCand_cuts_card] at this; omega
    simp only [codeOf, Finset.mem_product, S1, S2, S3, S4, Finset.mem_filter, Finset.mem_univ,
      true_and]
    exact ⟨Finset.card_image_le.trans hh, hc, hp, Finset.card_image_le.trans ht⟩
  have hinj : Set.InjOn (fun X => codeOf x C (rawOf x C X)) (candSet x C) := by
    intro X hX X' hX' h
    have := toCand_eq_of_code h
    rwa [toCand_rawOf hX, toCand_rawOf hX'] at this
  refine (Finset.card_le_card_of_injOn _ hmaps hinj).trans ?_
  simp only [Finset.card_product]
  exact Nat.mul_le_mul
    (card_small_finsets (Fin (nV x) × Fin (nV x + 1) × Bool) (h0 x) S1
      fun s hs => (mem_filter_any.1 hs).2)
    (Nat.mul_le_mul
    (card_small_finsets (RCut x C) (h0 x) S2 fun s hs => (mem_filter_any.1 hs).2)
    (Nat.mul_le_mul
    (card_small_finsets (RComp x C) (4 * h0 x) S3 fun s hs => (mem_filter_any.1 hs).2)
    (card_small_finsets (Fin (nV x) × (Fin (D x C) → Fin 4)) (2 * h0 x) S4
      fun s hs => (mem_filter_any.1 hs).2)))

/-! ### Admissible outer data -/

variable (x) in
/-- The bound on the number of channels. -/
def CH : ℕ := if J x = 1 then 0 else J x * J x * (Kmax x + 3)

lemma chan_card (X : Expo.Cand (nV x)) : Fintype.card (Lsys x C X).Chan ≤ CH x := by
  unfold CH
  split_ifs with hJ
  · refine le_of_eq (Fintype.card_eq_zero_iff.2 ⟨fun γ => γ.2 ?_⟩)
    have h1 := γ.1.1.2; have h2 := γ.1.2.1.2
    change (γ.1.1 : ℕ) < J x at h1; change (γ.1.2.1 : ℕ) < J x at h2
    exact Fin.ext (by omega)
  · refine (Fintype.card_subtype_le _).trans (le_of_eq ?_)
    show Fintype.card (Fin (J x) × Fin (J x) × Option (Option (Fin (Kmax x + 1)))) = _
    simp [Fintype.card_prod, Fintype.card_option, mul_assoc]

variable (x C) in
/-- The bound on the number of admissible outer data of one candidate. -/
def AB : ℕ := (subB x C + 1) ^ (J x * 4) *
  ((cntMax x 0 + cntMax x 1 + cntMax x 2 + 1) * (lenMax x C 0 + lenMax x C 1 + lenMax x C 2 + 1)) ^
    CH x

lemma admSet_card (B : ℕ) (X : Expo.Cand (nV x)) : (admSet x C B X).card ≤ AB x C := by
  unfold admSet AB
  refine (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans ?_)
  rw [Finset.card_univ]
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  rw [← mul_pow, ← pow_mul]
  refine Nat.mul_le_mul (le_of_eq (by rw [mul_comm])) (Nat.pow_le_pow_right (by positivity) (chan_card X))

theorem outerSet_card (B : ℕ) : (outerSet x C B).card ≤ (candSet x C).card * AB x C := by
  unfold outerSet
  rw [Finset.card_sigma]
  calc ∑ X ∈ candSet x C, (admSet x C B X).card ≤ ∑ _X ∈ candSet x C, AB x C :=
        Finset.sum_le_sum fun X _ => admSet_card B X
    _ = _ := by rw [Finset.sum_const, smul_eq_mul]

end

end PaperII.Batch7.Proofs

#print axioms PaperII.Batch7.Proofs.outerSet_card
