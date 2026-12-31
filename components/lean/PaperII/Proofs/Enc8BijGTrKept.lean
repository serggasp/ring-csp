import PaperII.Proofs.Enc8BijGTrEnc

/-! `enc:bijection` (Part G): **the subtotals of an encoded trial term.** The totals over the blocks
of the additive quantities of `encT τ` are those of `τ`: the number of marks `|𝓜|`, the total
grade, exponent and number of negative signs of the prefix codes, `Σ|Y_ς|` and `Σ(|Y_ς| - 1)_+`.
So the kept trial outer indices are those of the trial caps, `|𝓜| = k_*` and the case of `τ`. -/

set_option linter.unusedSimpArgs false

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6

open Classical

noncomputable section

variable {x : RedInput} {C B : ℕ} {b : ExtBranch (keyData x C)} {S : List (Row (keyData x C))}

/-- The total over the blocks of a subtotal is the sum over all cells. -/
lemma subtot_eq {nU : ℕ} (L : Loc.LocalSystem nU) (t : L.Term) (i : Fin L.k) :
    ∑ g, (L.outer t).sub g i = ∑ δ, L.add δ (t δ) i :=
  Finset.sum_fiberwise univ L.blk _

/-- The totals of a trial term: rows and positions. -/
lemma subtotT (t : (Ltr b S).Term) (i : Fin 11) :
    ∑ g, ((Ltr b S).outer t).sub g i =
      ∑ ς : Fin S.length, rowAdd (t (.inr (.inr (.inr (.inr (.inl ς)))))) i +
        ∑ q : Fin (M0 (params x) b), posAdd (posvOf t q) i := by
  refine (subtot_eq (Ltr b S) t i).trans ?_
  change ∑ δ : GCell x C b S.length, addT b S.length δ (t δ) i = _
  simp only [Fintype.sum_sum_type]
  simp only [addT, Finset.sum_const_zero, zero_add]
  rfl

/-- The codes of a position value with their widths. -/
def zc (o : Option (List TItem × List Codes.Code)) : List (ℕ × Codes.Code) :=
  match o with
  | some pc => (prefLs x C pc.1).zip pc.2
  | none => []

lemma posAdd_eq (pv : PosV x C) :
    posAdd pv 4 = (if pv.1 then 1 else 0) ∧
    posAdd pv 5 = ((zc (x := x) (C := C) (pv.2.map Subtype.val)).map fun e => (e.2.ρ : ℤ)).sum ∧
    posAdd pv 6 = ((zc (x := x) (C := C) (pv.2.map Subtype.val)).map fun e => (codeExpo e.1 e.2 : ℤ)).sum ∧
    posAdd pv 7 = ((zc (x := x) (C := C) (pv.2.map Subtype.val)).map
      fun e => if e.2.plus then (0 : ℤ) else 1).sum := by
  obtain ⟨m, o⟩ := pv
  rcases o with _ | pc <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- Sums over the position cells of the requested positions. -/
lemma sum_pos {R : Finset (Fin (keyData x C).n × Fin (keyData x C).n)} (hR : R ⊆ G0 (params x) b)
    (F : (p : Fin (keyData x C).n × Fin (keyData x C).n) → p ∈ R → ℤ) :
    ∑ q : Fin (M0 (params x) b), (if h : posOf b q ∈ R then F _ h else 0) = ∑ p ∈ R.attach, F p.1 p.2 := by
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun q => posOf b q ∈ R)]
  rw [Finset.sum_congr rfl (fun q hq => dif_neg (mem_filter.1 hq).2), Finset.sum_const_zero, add_zero]
  refine Finset.sum_bij (fun q hq => ⟨posOf b q, (mem_filter.1 hq).2⟩) (fun _ _ => mem_attach _ _)
    (fun q hq q' hq' e => Enc8PayloadG.posOf_inj (congrArg Subtype.val e)) (fun p _ => ?_) ?_
  · obtain ⟨q, hq⟩ := Enc8Rows.pos_surj (hR p.2)
    rw [← Enc8PayloadG.posOf_eq] at hq
    exact ⟨q, mem_filter.2 ⟨mem_univ _, hq ▸ p.2⟩, Subtype.ext hq⟩
  · intro q hq
    rw [dif_pos (mem_filter.1 hq).2]

lemma pvT_map (hH : x.Hyp B C) {τ : TrialTerm (keyData x C) (params x) S}
    (hc : CondD b τ) (q : Fin (M0 (params x) b)) :
    (pvT b τ q).2.map Subtype.val =
      if h : posOf b q ∈ τ.Req then some ((τ.req _ h).tr, (τ.req _ h).codes) else none := by
  split_ifs with h
  · obtain ⟨_, e⟩ := pvT_some hH hc h
    rw [e]; rfl
  · simp [pvT, dif_neg h]

/-- The codes with their widths at a requested position are the tests of `τ` with their codes. -/
lemma zc_req {τ : TrialTerm (keyData x C) (params x) S} (hc : CondD b τ)
    {p : Fin (keyData x C).n × Fin (keyData x C).n} (h : p ∈ τ.Req) :
    zc (x := x) (C := C) (some ((τ.req p h).tr, (τ.req p h).codes)) =
      (τ.tests p h).map fun e => (e.1.2.2, e.2) := by
  obtain ⟨obs, bits, hr, -, -, -⟩ := hc.2.2.2.2.1 p h
  unfold zc TrialTerm.tests
  simp only [hr, prefLs_eq hr, List.zip_map_left, List.map_map]
  rfl

lemma tests_snd {τ : TrialTerm (keyData x C) (params x) S} (hc : CondD b τ)
    {p : Fin (keyData x C).n × Fin (keyData x C).n} (h : p ∈ τ.Req) :
    (τ.tests p h).map Prod.snd = (τ.req p h).codes := by
  obtain ⟨obs, bits, hr, -, hl, -⟩ := hc.2.2.2.2.1 p h
  unfold TrialTerm.tests
  simp only [hr]
  exact List.map_snd_zip (by omega)

lemma req_sub {τ : TrialTerm (keyData x C) (params x) S} (hc : CondD b τ)
    (hS : RowHyp (P := params x) b S) : τ.Req ⊆ G0 (params x) b := by
  intro p hp
  simp only [TrialTerm.Req, mem_union, mem_biUnion, mem_univ, true_and] at hp
  rcases hp with hp | ⟨k, hk⟩
  · exact hc.2.2.1 hp
  · exact (hS.2.1 _ (List.get_mem S k)).1 (hc.2.2.2.1 k hk)

lemma neg_one_pow_sgnPar (n : ℕ) : (-1 : ℤ) ^ n = sgnPar (n : ℤ) := by
  unfold sgnPar
  rcases Nat.even_or_odd n with h | h
  · rw [h.neg_one_pow, if_pos]
    obtain ⟨k, rfl⟩ := h; push_cast; omega
  · rw [h.neg_one_pow, if_neg]
    obtain ⟨k, rfl⟩ := h; push_cast; omega

lemma prod_sign (l : List ((Opnd × Opnd × ℕ) × Codes.Code)) :
    (l.map fun e => if e.2.plus then (1 : ℤ) else -1).prod =
      (-1) ^ ((l.map fun e => if e.2.plus then 0 else 1).sum) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, ih, pow_add]
    split_ifs <;> simp

/-- **The totals of an encoded trial term.** -/
theorem totals_encT (hH : x.Hyp B C) (hb : b ∈ extBranches (keyData x C) (params x))
    (hS : RowHyp (P := params x) b S) {τ : TrialTerm (keyData x C) (params x) S}
    (hc : CondD b τ) :
    let T : Fin 11 → ℤ := fun i => ∑ g : Fin (JG x), ((Ltr b S).outer (encT b hb τ)).sub g i
    T 4 = τ.M.card ∧ T 5 = ∑ p ∈ τ.Req.attach, (((τ.req p.1 p.2).codes.map Codes.Code.ρ).sum : ℤ) ∧
      T 8 = ∑ k, ((τ.Y k).card : ℤ) ∧ τ.case = (sgnPar (T 8 + T 7), T 6 - T 9) := by
  intro T
  have hR := req_sub hc hS
  have hrow : ∀ i : Fin 11, (i : ℕ) ≠ 8 → (i : ℕ) ≠ 9 → (i : ℕ) ≠ 10 →
      ∑ ς : Fin S.length, rowAdd (τ.Y ς) i = 0 := by
    intro i h8 h9 h10
    refine Finset.sum_eq_zero fun ς _ => ?_
    unfold rowAdd
    split <;> simp_all
  have hpos : ∀ i : Fin 11, (i : ℕ) = 8 ∨ (i : ℕ) = 9 → ∑ q : Fin (M0 (params x) b), posAdd (pvT b τ q) i = 0 := by
    intro i hi
    refine Finset.sum_eq_zero fun q _ => ?_
    unfold posAdd
    rcases hi with h | h <;> simp [h]
  have hT : ∀ i, T i = ∑ ς : Fin S.length, rowAdd (τ.Y ς) i + ∑ q, posAdd (pvT b τ q) i :=
    fun i => subtotT (encT b hb τ) i
  -- the position sums through `sum_pos`
  have hsum : ∀ G : List (ℕ × Codes.Code) → ℤ,
      ∑ q : Fin (M0 (params x) b), G (zc (x := x) (C := C) ((pvT b τ q).2.map Subtype.val)) =
        ∑ p ∈ τ.Req.attach, G ((τ.tests p.1 p.2).map fun e => (e.1.2.2, e.2)) +
          ∑ q : Fin (M0 (params x) b), if posOf b q ∈ τ.Req then 0 else G [] := by
    intro G
    have e : ∀ q, G (zc (x := x) (C := C) ((pvT b τ q).2.map Subtype.val)) =
        (if h : posOf b q ∈ τ.Req then G ((τ.tests _ h).map fun e => (e.1.2.2, e.2)) else 0) +
          (if posOf b q ∈ τ.Req then 0 else G []) := by
      intro q
      rw [pvT_map hH hc q]
      split_ifs with h
      · rw [zc_req hc h, add_zero]
      · show G [] = 0 + G []; ring
    simp only [e, Finset.sum_add_distrib]
    rw [sum_pos hR (fun p h => G ((τ.tests p h).map fun e => (e.1.2.2, e.2)))]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hT, hrow 4 (by decide) (by decide) (by decide), zero_add]
    simp only [(posAdd_eq _).1, pvT, decide_eq_true_eq]
    rw [Finset.sum_boole]
    norm_cast
    refine Finset.card_bij (fun q hq => posOf b q) (fun q hq => (mem_filter.1 hq).2)
      (fun q _ q' _ e => Enc8PayloadG.posOf_inj e) (fun p hp => ?_)
    obtain ⟨q, hq⟩ := Enc8Rows.pos_surj (hc.2.2.1 hp)
    rw [← Enc8PayloadG.posOf_eq] at hq
    exact ⟨q, mem_filter.2 ⟨mem_univ _, hq ▸ hp⟩, hq⟩
  · rw [hT, hrow 5 (by decide) (by decide) (by decide), zero_add]
    simp only [(posAdd_eq _).2.1]
    rw [hsum (fun l => (l.map fun e => (e.2.ρ : ℤ)).sum)]
    simp only [List.map_nil, List.sum_nil, ite_self, Finset.sum_const_zero, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [List.map_map, ← tests_snd hc p.2, Nat.cast_list_sum, List.map_map, List.map_map]
    rfl
  · rw [hT, hpos 8 (Or.inl rfl), add_zero]
    simp only [rowAdd]
    rfl
  · have h7 : T 7 = ∑ p ∈ τ.Req.attach,
        (((τ.tests p.1 p.2).map fun e => if e.2.plus then 0 else 1).sum : ℕ) := by
      rw [hT, hrow 7 (by decide) (by decide) (by decide), zero_add]
      simp only [(posAdd_eq _).2.2.2]
      rw [hsum (fun l => (l.map fun e => if e.2.plus then (0 : ℤ) else 1).sum)]
      simp only [List.map_nil, List.sum_nil, ite_self, Finset.sum_const_zero, mul_zero, add_zero]
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [List.map_map, Nat.cast_list_sum, List.map_map]
      congr 1
      apply List.map_congr_left
      intro e _
      simp only [Function.comp]
      split_ifs <;> simp
    have h6 : T 6 = ∑ p ∈ τ.Req.attach,
        (((τ.tests p.1 p.2).map fun e => codeExpo e.1.2.2 e.2).sum : ℕ) := by
      rw [hT, hrow 6 (by decide) (by decide) (by decide), zero_add]
      simp only [(posAdd_eq _).2.2.1]
      rw [hsum (fun l => (l.map fun e => (codeExpo e.1 e.2 : ℤ)).sum)]
      simp only [List.map_nil, List.sum_nil, ite_self, Finset.sum_const_zero, mul_zero, add_zero]
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [List.map_map, Nat.cast_list_sum, List.map_map]
      rfl
    have h8 : T 8 = ∑ k, ((τ.Y k).card : ℤ) := by
      rw [hT, hpos 8 (Or.inl rfl), add_zero]; simp only [rowAdd]; rfl
    have h9 : T 9 = ∑ k, (((τ.Y k).card - 1 : ℕ) : ℤ) := by
      rw [hT, hpos 9 (Or.inr rfl), add_zero]; simp only [rowAdd]; rfl
    unfold TrialTerm.case
    simp only [h6, h7, h8, h9, prod_sign]
    refine Prod.ext ?_ ?_
    · simp only
      rw [Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, ← pow_add]
      rw [neg_one_pow_sgnPar]
      push_cast
      rfl
    · simp only
      push_cast
      rfl

end

end PaperII.Batch8.G.BijG

#print axioms PaperII.Batch8.G.BijG.totals_encT
