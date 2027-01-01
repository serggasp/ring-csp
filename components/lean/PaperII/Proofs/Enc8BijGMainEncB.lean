import PaperII.Proofs.Enc8BijGMainEncA
import PaperII.Proofs.Enc8PayloadG20
import PaperII.Proofs.Enc8ParamsG3

/-! `enc:bijection` (Part G): **a final term as a trial term and a vertex datum.** A final term
`τ` is its trial term (record, marks, rows, data at the requested positions; `trOfF`) and its
*vertex datum* (record, fields, tree, tree codes; `vertOf`), and it is determined by the two. The
trial term of a final term meeting the conditions meets the conditions `CondD` read by the trial
encoding and is valid if the final term is; the trial encoding of such a term is a locally valid
trial term (`validT_encT'`, without the mark count of the trial caps). For a term of `ℒ_{𝔟,F,𝔛}`
with the trial encoding of `τ'` as trial term and a vertex part whose totals are the tree grade,
tree exponent, number of negative tree codes and `F(𝔣,T) - F_ext(𝔛)` of a vertex datum `d` with
the record of `τ'`, the outer index is kept exactly if `𝔛` passes (E), the caps (K1)-(K3) and
`|𝓜| < k_*` hold, `F(𝔣,T) = F` and the case of the final term of `d` and `τ'` is `(σ, E)`
(`keptG_asm_iff`). -/

set_option linter.unusedSimpArgs false

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6

open Classical

noncomputable section

variable {x : RedInput} {C B : ℕ} {b : ExtBranch (keyData x C)}

/-- The rows `𝒮_𝔟` meet `RowHyp`. -/
lemma rowHyp_rowsOf (hH : x.Hyp B C) (hb : b ∈ extBranches (keyData x C) (params x)) :
    RowHyp (P := params x) b (rowsOf (P := params x) b) :=
  ⟨Enc8ParamsG.rowsOf_length_le, Enc8PayloadG.rowsOf_spec _ _ b,
    Enc8PayloadG.load_rowsOf_le hH hb⟩

/-! ### Trial terms and vertex data of final terms -/

/-- The trial term of a final term. -/
def trOfF (τ : FinalTerm x C b) : TrialTerm (keyData x C) (params x) (rowsOf (P := params x) b) :=
  ⟨τ.r, τ.M, τ.Y, τ.req⟩

variable (x C b) in
set_option maxHeartbeats 2000000 in
/-- **A vertex datum**: a record, fields and a tree of its copy graph, and a code for every edge
outside the tree. -/
structure VertD where
  /-- `𝔯`. -/
  r : ORec (keyData x C) (params x)
  /-- `𝔣`. -/
  f : (copyData x C b r).Fields
  /-- `T`. -/
  T : Finset (Fin (copyData x C b r).M1)
  /-- The tree codes. -/
  tc : (e : Fin (copyData x C b r).M1) → e ∉ T → Codes.Code

/-- The vertex datum of a final term. -/
def vertOf (τ : FinalTerm x C b) : VertD x C b := ⟨τ.r, τ.f, τ.T, τ.tc⟩

/-- The final term of a vertex datum and a trial term (the record of the vertex datum). -/
def mkF (d : VertD x C b) (τ' : TrialTerm (keyData x C) (params x) (rowsOf (P := params x) b)) :
    FinalTerm x C b :=
  ⟨d.r, d.f, d.T, τ'.M, τ'.Y, d.tc, τ'.req⟩

lemma vertOf_mkF (d : VertD x C b) (τ' : TrialTerm (keyData x C) (params x) (rowsOf (P := params x) b)) :
    vertOf (mkF d τ') = d := rfl

lemma trOfF_mkF (d : VertD x C b) {τ' : TrialTerm (keyData x C) (params x) (rowsOf (P := params x) b)}
    (h : d.r = τ'.r) : trOfF (mkF d τ') = τ' := by
  obtain ⟨r, M, Y, req⟩ := τ'
  simp only at h
  subst h
  rfl

/-- **A final term is determined by its vertex datum and its trial term.** -/
theorem final_ext {τ τ' : FinalTerm x C b} (h1 : vertOf τ = vertOf τ') (h2 : trOfF τ = trOfF τ') :
    τ = τ' := by
  obtain ⟨r, f, T, M, Y, tc, req⟩ := τ
  obtain ⟨r', f', T', M', Y', tc', req'⟩ := τ'
  simp only [vertOf, trOfF, VertD.mk.injEq, TrialTerm.mk.injEq] at h1 h2
  obtain ⟨rfl, hf, hT, htc⟩ := h1
  cases hf; cases hT; cases htc
  obtain ⟨-, rfl, rfl, hreq⟩ := h2
  cases hreq
  rfl

/-! ### Conditions and validity of vertex data -/

/-- The conditions of a final term on its vertex datum: `𝔯 ∈ 𝓡_𝔟`, `𝔣` allowed and passing the
direction checks, `T` a spanning tree containing the copy edges, pin-consistent, tree codes of
width `w_ν^G`. -/
def VCond (d : VertD x C b) : Prop :=
  d.r ∈ recs (P := params x) b ∧ d.f.Allowed ∧ d.f.Dir ∧ d.T ∈ CopyData.STC (copyData x C b d.r) ∧
  CopyData.PinCons d.f d.T ∧ ∀ e h, (d.tc e h).Valid (wNu (keyData x C) (params x))

/-- The validity of a vertex datum: `ϖ(𝔣) = 1` and the evaluation checks of the tree codes with
the names `ν_{T,e}` of `nuPot`. -/
def VValid (d : VertD x C b) : Prop :=
  varpiG x C b d.r d.f = 1 ∧
  ∀ e (h : e ∉ d.T),
    (d.tc e h).check (wNu (keyData x C) (params x))
      (nuPot x C b d.r d.f d.T e ((copyData x C b d.r).ends e).1) ∧
    (d.tc e h).check (wNu (keyData x C) (params x))
      (nuPot x C b d.r d.f d.T e ((copyData x C b d.r).ends e).2)

/-- The total grade of the tree codes. -/
def tgrade (d : VertD x C b) : ℕ :=
  ∑ e ∈ univ.filter (fun e => e ∉ d.T), (if h : e ∉ d.T then (d.tc e h).ρ else 0)

/-- The total exponent of the tree codes. -/
def texp (d : VertD x C b) : ℤ :=
  ∑ e ∈ (univ.filter fun e => e ∉ d.T).attach,
    if h : e.1 ∉ d.T then (codeExpo (wNu (keyData x C) (params x)) (d.tc e.1 h) : ℤ) else 0

/-- The number of negative tree codes. -/
def tneg (d : VertD x C b) : ℕ :=
  ∑ e ∈ (univ.filter fun e => e ∉ d.T).attach,
    if h : e.1 ∉ d.T then (if (d.tc e.1 h).plus then 0 else 1) else 0

/-! ### The trial part -/

lemma condD_trOfF {nm : Nums} {F : ℕ} {τ : FinalTerm x C b} (hc : τ.Cond nm F) : CondD b (trOfF τ) :=
  ⟨trivial, trivial, hc.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2.1, trivial⟩

/-- The prefix tests of a final term are those of its trial term. -/
lemma tests_mkF (d : VertD x C b) (τ' : TrialTerm (keyData x C) (params x) (rowsOf (P := params x) b))
    (p) (h : p ∈ (mkF d τ').Req) : (mkF d τ').tests p h = τ'.tests p h := rfl

lemma valid_trOfF {nm : Nums} {F : ℕ} {ν : NamingG x C b} {τ : FinalTerm x C b} (hc : τ.Cond nm F)
    (hv : τ.ValidNu ν) : (trOfF τ).Valid b := by
  intro p h obs bits hr j κ hκ
  change (τ.req p h).codes[(j : ℕ)]? = some κ at hκ
  have hl : (τ.req p h).codes.length = (prefTests obs).length := by
    obtain ⟨obs', bits', hr', -, hl, -⟩ := hc.2.2.2.2.2.2.2.2.2.2.1 p h
    change replay (params x) (keyData x C) (checkProg (params x)) (τ.req p h).tr = _ at hr
    rw [hr] at hr'; cases hr'; exact hl
  have hmem : ((prefTests obs).get j, κ) ∈ τ.tests p h := by
    unfold FinalTerm.tests
    change replay (params x) (keyData x C) (checkProg (params x)) (τ.req p h).tr = _ at hr
    rw [hr]
    have hj : (j : ℕ) < (τ.req p h).codes.length := by rw [hl]; exact j.2
    have e : (τ.req p h).codes[(j : ℕ)] = κ := by
      rw [List.getElem?_eq_getElem hj] at hκ; exact Option.some.inj hκ
    rw [List.mem_iff_getElem]
    refine ⟨j, by simp [List.length_zip, hl], ?_⟩
    simp only [List.getElem_zip, List.get_eq_getElem, e]
  exact hv.2.2 p h _ hmem

lemma validNu_tests {τ' : TrialTerm (keyData x C) (params x) (rowsOf (P := params x) b)}
    (hv : τ'.Valid b) (d : VertD x C b) (hd : d.r = τ'.r) :
    ∀ p (h : p ∈ (mkF d τ').Req), ∀ el ∈ (mkF d τ').tests p h, codeChecks b (mkF d τ').r p el.1 el.2 := by
  intro p h el hel
  rw [tests_mkF] at hel
  unfold TrialTerm.tests at hel
  split at hel
  · rename_i obs bits hr
    rw [List.mem_iff_getElem] at hel
    obtain ⟨j, hj, rfl⟩ := hel
    simp only [List.length_zip, lt_min_iff] at hj
    simp only [List.getElem_zip]
    change codeChecks b d.r p _ _
    rw [hd]
    exact hv p h obs bits hr ⟨j, hj.1⟩ _ (List.getElem?_eq_getElem hj.2)
  · simp at hel

/-- **The trial encoding of a trial term meeting `CondD` with record in `𝓡_𝔟` is locally valid**
(as `validT_encT`, without the mark count). -/
theorem validT_encT' (hH : x.Hyp B C) (hb : b ∈ extBranches (keyData x C) (params x))
    {S : List (Row (keyData x C))} {τ : TrialTerm (keyData x C) (params x) S}
    (hr : τ.r ∈ recs (P := params x) b) (hc : CondD b τ) (hv : τ.Valid b) :
    (Ltr b S).Valid (encT b hb τ) := by
  rw [validT_iff]
  have hpv := posGood_pvT hc hv
  rintro (v | p | c | u | ς | q)
  · show CoreChk b S.length v (coreC b hb τ.r (pvT b τ) v) (rcvT (encT b hb τ) (.inl v))
    rw [coreChk_iff]
    refine ⟨?_, restChk_coreC hb hr hpv v (rdRest_rcvT (encT b hb τ) v)⟩
    exact recChk_of_recs (coresOf (encT b hb τ)) (fun v => rcvT (encT b hb τ) (.inl v))
      (fun v => rdRec_rcvT (encT b hb τ) v) hr v
  · trivial
  · trivial
  · trivial
  · exact hc.2.2.2.1 ς
  · show PosChk b S.length q (pvT b τ q) (rcvT (encT b hb τ) _)
    refine ⟨?_, fun pc e => ?_⟩
    · rw [pvT_isSome hH hc q]
      have hreq : ∀ ς : Fin S.length, (rcvT (encT b hb τ) (.inr (.inr (.inr (.inr (.inr q)))))
          (.request ς q)).isSome ↔ posOf b q ∈ τ.Y ς := by
        intro ς
        unfold rcvT
        constructor
        · intro hs
          split_ifs at hs with hh
          · change (payRow q (τ.Y ς)).isSome at hs
            unfold payRow at hs
            by_contra hy
            rw [if_neg hy] at hs
            exact absurd hs (by simp)
          · simp at hs
        · intro hy
          rw [dif_pos ⟨⟨⟨hc.2.2.2.1 ς hy, fun e => by cases e⟩, trivial⟩, rfl⟩]
          change (payRow q (τ.Y ς)).isSome
          unfold payRow
          rw [if_pos hy]; rfl
      simp only [hreq, pvT, decide_eq_true_eq, TrialTerm.Req, mem_union, mem_biUnion, mem_univ,
        true_and]
    · obtain ⟨h, hpc⟩ := pvT_eq e
      obtain ⟨obs, bits, hr, hfin, hlen, -⟩ := req_data hc hv h
      rw [hpc]
      simp only [hr]
      exact ((checks_iff τ.r (posOf b q) obs _ hlen).2 hfin).2

/-! ### The case of a final term -/

lemma sgnPar_add (a c : ℤ) : sgnPar (a + c) = sgnPar a * sgnPar c := by
  unfold sgnPar
  split_ifs <;> omega

lemma prod_neg_pow {ι : Type*} (s : Finset ι) (P : ι → Prop) [DecidablePred P] (Q : ι → Prop)
    [DecidablePred Q] :
    ∏ i ∈ s, (if P i then (if Q i then (1 : ℤ) else -1) else 1) =
      (-1) ^ (∑ i ∈ s, if P i then (if Q i then 0 else 1) else 0) := by
  rw [← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs <;> simp

/-- **The case of the final term of a vertex datum and a trial term.** -/
lemma case_mkF (d : VertD x C b) (τ' : TrialTerm (keyData x C) (params x) (rowsOf (P := params x) b)) :
    (mkF d τ').case = ((-1) ^ τ'.M.card * (-1) ^ (tneg d) * τ'.case.1, texp d + τ'.case.2) := by
  have hT : (∏ e ∈ (univ.filter fun e => e ∉ d.T).attach,
      if h : e.1 ∉ d.T then (if (d.tc e.1 h).plus then (1 : ℤ) else -1) else 1) = (-1) ^ (tneg d) := by
    unfold tneg
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun e _ => ?_
    split_ifs <;> simp
  show ((-1 : ℤ) ^ τ'.M.card * (∏ k, (-1 : ℤ) ^ (τ'.Y k).card) *
      (∏ e ∈ (univ.filter fun e => e ∉ d.T).attach,
        if h : e.1 ∉ d.T then (if (d.tc e.1 h).plus then (1 : ℤ) else -1) else 1) *
      (∏ p ∈ τ'.Req.attach, ((τ'.tests p.1 p.2).map fun e => if e.2.plus then (1 : ℤ) else -1).prod),
    texp d + (∑ p ∈ τ'.Req.attach, ((τ'.tests p.1 p.2).map fun e => codeExpo e.1.2.2 e.2).sum : ℤ) -
      ∑ k, (((τ'.Y k).card - 1 : ℕ) : ℤ)) = _
  rw [hT]
  unfold TrialTerm.case
  refine Prod.ext ?_ ?_
  · simp only; ring
  · simp only; ring

end

end PaperII.Batch8.G.BijG

#print axioms PaperII.Batch8.G.BijG.final_ext
#print axioms PaperII.Batch8.G.BijG.valid_trOfF
#print axioms PaperII.Batch8.G.BijG.validNu_tests
#print axioms PaperII.Batch8.G.BijG.validT_encT'
#print axioms PaperII.Batch8.G.BijG.case_mkF
