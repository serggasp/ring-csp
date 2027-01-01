/-
Paper II, Appendix A, Part G, `enc:final-sum` (support): the final terms as flat data. A final
term satisfying the conditions is the same as a record, fields, a tree, a tuple of tree codes, an
inner index `(𝓜, (Y_k), (transcripts))` (`Enc8FinalSumIdx`) and a tuple of prefix codes; its
validity, case and coefficient in these terms.
-/
import PaperII.Proofs.Enc8FinalSumIdx

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.deprecated false

namespace PaperII.Batch8.G.Enc8Final

open PaperII.Batch8.G Finset PaperII.Batch6 PaperII.Batch1 Enc8Trial

open Classical

/-! ### Lists -/

lemma forall_mem_zip_ofFn {α β : Type} (l : List α) {N : ℕ} (hN : l.length = N) (g : Fin N → β)
    (Q : α × β → Prop) :
    (∀ el ∈ l.zip (List.ofFn g), Q el) ↔ ∀ j : Fin N, Q (l.get ⟨j, by omega⟩, g j) := by
  subst hN
  constructor
  · intro h j
    apply h
    rw [List.mem_iff_getElem]
    refine ⟨j, by simp, ?_⟩
    simp
  · intro h el hel
    rw [List.mem_iff_getElem] at hel
    obtain ⟨m, hm, rfl⟩ := hel
    simp only [List.length_zip, List.length_ofFn, min_self] at hm
    have := h ⟨m, hm⟩
    simpa using this

section Terms

variable {x : PaperII.Batch5.Enc.RedInput} {C : ℕ} {b : ExtBranch (keyData x C)}

/-- The naming `nuG` of `FinalTerm.Valid`, as a family of namings. -/
noncomputable def nuFam (x : PaperII.Batch5.Enc.RedInput) (C : ℕ) (b : ExtBranch (keyData x C)) : NamingG x C b :=
  fun r f T e y => nuG x C b r (wNu (keyData x C) (params x)) f T e y

lemma valid_iff_nu (τ : FinalTerm x C b) : τ.Valid ↔ τ.ValidNu (nuFam x C b) := Iff.rfl

/-- The allowed fields passing the direction checks. -/
noncomputable def FS (r : ORec (keyData x C) (params x)) : Finset (copyData x C b r).Fields :=
  univ.filter fun f => f.Allowed ∧ f.Dir

variable (b) in
/-- The mark sets: `𝓜 ⊆ G_0^𝔟` with `|𝓜| < k_*`. -/
noncomputable def Mk : Finset (Finset (Ps (keyData x C))) :=
  (G0 (params x) b).powerset.filter fun M => M.card < (params x).kstar

/-- The tuples of tree codes (width `w_ν^G`) for the edges outside `T`, with the cap (K1) `R`. -/
noncomputable def KT (r : ORec (keyData x C) (params x)) (T : Finset (Fin (copyData x C b r).M1))
    (R : ℕ) : Finset ({e // e ∉ T} → Codes.Code) :=
  (Fintype.piFinset fun _ => codesAll (wNu (keyData x C) (params x))).filter fun tc =>
    ∑ e, (tc e).ρ ≤ R

/-- The final term of a record, fields, tree, tree codes, inner index and prefix codes. -/
noncomputable abbrev mkF (r : ORec (keyData x C) (params x)) (f : (copyData x C b r).Fields)
    (T : Finset (Fin (copyData x C b r).M1)) (tc : {e // e ∉ T} → Codes.Code)
    (i : Idx (keyData x C) (params x) (rowsOf (P := params x) b).length) (κ : i.ι → Codes.Code) :
    FinalTerm x C b :=
  ⟨r, f, T, i.1.2.1, i.1.2.2, fun e h => tc ⟨e, h⟩,
    fun p h => ⟨i.2 p, List.ofFn fun j => κ ⟨⟨p, h⟩, j⟩⟩⟩

variable (b) in
/-- The final terms with the conditions, as a finite set. -/
noncomputable def termsF (ctr : ℕ) (nm : Nums) (F : ℕ) : Finset (FinalTerm x C b) :=
  (recs (P := params x) b).biUnion fun r =>
    (FS (b := b) r).biUnion fun f =>
      ((CopyData.STC (copyData x C b r)).filter fun T =>
          CopyData.PinCons f T ∧ CopyData.Fcount f T = F).biUnion fun T =>
        (Mk b).biUnion fun M =>
          (KT r T nm.Rtr).biUnion fun tc =>
            (idxsF (params x) ctr b (rowsOf (P := params x) b) nm.Ymax r M).biUnion fun i =>
              (KS nm.Rpf i).image (mkF r f T tc i)

/-! ### Recovering the data of a final term -/

/-- The inner index of a final term. -/
noncomputable def idxOfF (τ : FinalTerm x C b) :
    Idx (keyData x C) (params x) (rowsOf (P := params x) b).length :=
  ⟨(τ.r, τ.M, τ.Y), fun p => if h : p ∈ τ.Req then (τ.req p h).tr else []⟩

lemma idxOfF_T (τ : FinalTerm x C b) {p : Ps (keyData x C)} (h : p ∈ τ.Req) :
    (idxOfF τ).2 p = (τ.req p h).tr := by
  simp [idxOfF, h]

lemma idxOfF_mk {r : ORec (keyData x C) (params x)} {f : (copyData x C b r).Fields}
    {T : Finset (Fin (copyData x C b r).M1)} {tc : {e // e ∉ T} → Codes.Code}
    {i : Idx (keyData x C) (params x) (rowsOf (P := params x) b).length}
    (hr : i.1.1 = r) (hi : ∀ p ∉ i.req, i.2 p = []) (κ : i.ι → Codes.Code) :
    idxOfF (mkF r f T tc i κ) = i := by
  obtain ⟨⟨r', M, Y⟩, T'⟩ := i
  simp only at hr
  subst hr
  simp only [idxOfF, mkF]
  congr 1
  funext p
  by_cases h : p ∈ reqOf M Y
  · have h' : p ∈ M ∪ univ.biUnion Y := h
    exact dif_pos h'
  · have h' : p ∉ M ∪ univ.biUnion Y := h
    exact (dif_neg h').trans (hi p h).symm

lemma mkF_inj_κ {r : ORec (keyData x C) (params x)} {f : (copyData x C b r).Fields}
    {T : Finset (Fin (copyData x C b r).M1)} {tc : {e // e ∉ T} → Codes.Code}
    {i : Idx (keyData x C) (params x) (rowsOf (P := params x) b).length}
    {κ κ' : i.ι → Codes.Code} (h : mkF r f T tc i κ = mkF r f T tc i κ') : κ = κ' := by
  funext y
  obtain ⟨⟨p, hp⟩, j⟩ := y
  simp only [mkF, FinalTerm.mk.injEq, heq_eq_eq, true_and] at h
  have h2 := congrFun (congrFun h p) hp
  simp only [ReqData.mk.injEq, true_and] at h2
  have := congrArg (fun l => l[(j : ℕ)]?) h2
  simpa using this

lemma mkF_r {r : ORec (keyData x C) (params x)} {f : (copyData x C b r).Fields}
    {T : Finset (Fin (copyData x C b r).M1)} {tc : {e // e ∉ T} → Codes.Code}
    {i : Idx (keyData x C) (params x) (rowsOf (P := params x) b).length} {κ : i.ι → Codes.Code} :
    (mkF r f T tc i κ).r = r := rfl

lemma mkF_M {r : ORec (keyData x C) (params x)} {f : (copyData x C b r).Fields}
    {T : Finset (Fin (copyData x C b r).M1)} {tc : {e // e ∉ T} → Codes.Code}
    {i : Idx (keyData x C) (params x) (rowsOf (P := params x) b).length} {κ : i.ι → Codes.Code} :
    (mkF r f T tc i κ).M = i.1.2.1 := rfl

lemma mkF_inj_f {r : ORec (keyData x C) (params x)} {f f' : (copyData x C b r).Fields}
    {T : Finset (Fin (copyData x C b r).M1)} {T' : Finset (Fin (copyData x C b r).M1)}
    {tc : {e // e ∉ T} → Codes.Code} {tc' : {e // e ∉ T'} → Codes.Code}
    {i i' : Idx (keyData x C) (params x) (rowsOf (P := params x) b).length} {κ : i.ι → Codes.Code}
    {κ' : i'.ι → Codes.Code} (h : mkF r f T tc i κ = mkF r f' T' tc' i' κ') : f = f' ∧ T = T' := by
  simp only [mkF, FinalTerm.mk.injEq, heq_eq_eq, true_and] at h
  exact ⟨h.1, h.2.1⟩

lemma mkF_inj_tc {r : ORec (keyData x C) (params x)} {f f' : (copyData x C b r).Fields}
    {T : Finset (Fin (copyData x C b r).M1)}
    {tc tc' : {e // e ∉ T} → Codes.Code}
    {i i' : Idx (keyData x C) (params x) (rowsOf (P := params x) b).length} {κ : i.ι → Codes.Code}
    {κ' : i'.ι → Codes.Code} (h : mkF r f T tc i κ = mkF r f' T tc' i' κ') : tc = tc' := by
  simp only [mkF, FinalTerm.mk.injEq, heq_eq_eq, true_and] at h
  funext e
  exact congrFun (congrFun h.2.2.2.1 e.1) e.2

/-! ### The conditions -/

/-- The prefix code tuple of a final term satisfying the conditions. -/
noncomputable def codesOfF (τ : FinalTerm x C b) (hc : ∀ p (h : p ∈ τ.Req),
    (τ.req p h).codes.length = (idxOfF τ).ell p) : (idxOfF τ).ι → Codes.Code :=
  fun y => (τ.req y.1.1 y.1.2).codes.get ⟨y.2, lt_of_lt_of_eq y.2.2 (hc _ _).symm⟩

lemma ell_eqF {τ : FinalTerm x C b} {p : Ps (keyData x C)} (h : p ∈ τ.Req) {obs : List Oblig}
    {bits : ℕ} (hr : replay (params x) (keyData x C) (checkProg (params x)) (τ.req p h).tr =
      some (obs, bits)) :
    (idxOfF τ).ell p = (prefTests obs).length := by
  simp only [Idx.ell, idxOfF_T τ h, obsOf_eq hr]

lemma sum_attach_filter {α M : Type} [Fintype α] [AddCommMonoid M] (Q : α → Prop) [DecidablePred Q]
    (g : {a // Q a} → M) :
    ∑ e ∈ (univ.filter Q).attach, (if h : Q e.1 then g ⟨e.1, h⟩ else 0) = ∑ e, g e := by
  rw [Finset.sum_attach (univ.filter Q) (fun e => if h : Q e then g ⟨e, h⟩ else 0)]
  rw [Finset.sum_subtype (univ.filter Q) (p := Q) (fun a => by simp)]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [dif_pos e.2]

lemma prod_attach_filter {α M : Type} [Fintype α] [CommMonoid M] (Q : α → Prop) [DecidablePred Q]
    (g : {a // Q a} → M) :
    ∏ e ∈ (univ.filter Q).attach, (if h : Q e.1 then g ⟨e.1, h⟩ else 1) = ∏ e, g e := by
  rw [Finset.prod_attach (univ.filter Q) (fun e => if h : Q e then g ⟨e, h⟩ else 1)]
  rw [Finset.prod_subtype (univ.filter Q) (p := Q) (fun a => by simp)]
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [dif_pos e.2]

lemma sum_filter_dif {α : Type} [Fintype α] (Q : α → Prop) [DecidablePred Q] (g : {a // Q a} → ℕ) :
    ∑ e ∈ univ.filter Q, (if h : Q e then g ⟨e, h⟩ else 0) = ∑ e, g e := by
  rw [Finset.sum_subtype (univ.filter Q) (p := Q) (fun a => by simp)]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [dif_pos e.2]

set_option maxHeartbeats 4000000 in
/-- **The conditions of a final term** are membership in `termsF`. -/
theorem cond_iffF {ctr : ℕ} (hTr : TrBound (keyData x C) (params x) ctr) (nm : Nums) (F : ℕ)
    (τ : FinalTerm x C b) : τ.Cond nm F ↔ τ ∈ termsF b ctr nm F := by
  constructor
  · rintro ⟨hr, hA, hDir, hT, hPin, hF, hMk, hMG, hY, htc, hreq, hK1, hK2, hK3⟩
    choose obs bits hrep hloc hlen hval using hreq
    have hc : ∀ p (h : p ∈ τ.Req), (τ.req p h).codes.length = (idxOfF τ).ell p := fun p h => by
      rw [hlen p h, ell_eqF h (hrep p h)]
    unfold termsF
    simp only [mem_biUnion]
    refine ⟨τ.r, hr, τ.f, ?_, τ.T, ?_, τ.M, ?_, fun e => τ.tc e.1 e.2, ?_, idxOfF τ, ?_, ?_⟩
    · simp only [FS, mem_filter, mem_univ, true_and]; exact ⟨hA, hDir⟩
    · simp only [mem_filter]; exact ⟨hT, hPin, hF⟩
    · simp only [Mk, mem_filter, mem_powerset]; exact ⟨hMG, hMk⟩
    · simp only [KT, mem_filter, Fintype.mem_piFinset]
      refine ⟨fun e => ?_, ?_⟩
      · rw [← valid_iff_mem]
        exact htc e.1 e.2
      refine le_trans (le_of_eq ?_) hK1
      exact (sum_filter_dif (fun e => e ∉ τ.T) (fun e => (τ.tc e.1 e.2).ρ)).symm
    · rw [mem_idxsF hTr]
      refine ⟨rfl, rfl, hY, hK2, ?_, ?_⟩
      · intro p hp
        refine ⟨obs p hp, bits p hp, ?_, hloc p hp⟩
        rw [idxOfF_T τ hp]
        exact hrep p hp
      · intro p hp
        simp only [idxOfF]
        exact dif_neg hp
    · rw [mem_image]
      refine ⟨codesOfF τ hc, ?_, ?_⟩
      · simp only [KS, mem_filter, Fintype.mem_piFinset]
        constructor
        · intro y
          obtain ⟨⟨p, hp⟩, j⟩ := y
          rw [← valid_iff_mem]
          have hj : (j : ℕ) < (prefTests (obs p hp)).length := by
            rw [← ell_eqF hp (hrep p hp)]; exact j.2
          have := hval p hp ⟨j, hj⟩ ((τ.req p hp).codes.get ⟨j, lt_of_lt_of_eq j.2 (hc _ _).symm⟩)
            (by simp)
          have hO : obsOf (params x) (keyData x C) ((idxOfF τ).2 p) = obs p hp := by
            rw [idxOfF_T τ hp, obsOf_eq (hrep p hp)]
          have e : ((idxOfF τ).test ⟨⟨p, hp⟩, j⟩).2.2 =
              ((prefTests (obs p hp)).get ⟨j, hj⟩).2.2 := by
            simp only [Idx.test]
            rw [List.get_of_eq (congrArg prefTests hO) j]
          rw [e]
          exact this
        · refine le_trans (le_of_eq ?_) hK3
          rw [Fintype.sum_sigma]
          refine Finset.sum_congr rfl fun p _ => ?_
          exact sum_get_cast _ (hc p.1 p.2) _
      · obtain ⟨r, f, T, M, Y, tc, req⟩ := τ
        simp only [mkF, idxOfF, codesOfF]
        congr
        funext p h
        refine ReqData.ext' (dif_pos h) ?_
        apply List.ext_get
        · simp only [List.length_ofFn]; exact (hc p h).symm
        · intro n h1 h2; simp
  · intro hτ
    unfold termsF at hτ
    simp only [mem_biUnion] at hτ
    obtain ⟨r, hr, f, hf, T, hT, M, hM, tc, htc, i, hi, hτ⟩ := hτ
    obtain ⟨κ, hκ, rfl⟩ := mem_image.1 hτ
    obtain ⟨hir, hiM, hY, hK2, hG, -⟩ := (mem_idxsF hTr).1 hi
    simp only [FS, mem_filter, mem_univ, true_and] at hf
    simp only [mem_filter] at hT
    simp only [Mk, mem_filter, mem_powerset] at hM
    simp only [KT, mem_filter, Fintype.mem_piFinset] at htc
    simp only [KS, mem_filter, Fintype.mem_piFinset] at hκ
    subst hiM
    refine ⟨hr, hf.1, hf.2, hT.1, hT.2.1, hT.2.2, hM.2, hM.1, hY, fun e h => ?_, fun p h => ?_,
      ?_, hK2, ?_⟩
    · exact (valid_iff_mem (w := wNu (keyData x C) (params x))).2 (htc.1 ⟨e, h⟩)
    · obtain ⟨obs, bits, hrep, hloc⟩ := hG p h
      have hO : obsOf (params x) (keyData x C) (i.2 p) = obs := obsOf_eq hrep
      refine ⟨obs, bits, hrep, by show LocCons b r p obs; rw [← hir]; exact hloc, ?_, fun j κ' hj => ?_⟩
      · simp only [mkF, List.length_ofFn, Idx.ell, hO]
      · simp only [mkF, List.getElem?_ofFn] at hj
        have hj' : (j : ℕ) < i.ell p := by simp only [Idx.ell, hO]; exact j.2
        rw [dif_pos hj'] at hj
        cases hj
        rw [valid_iff_mem]
        have := hκ.1 ⟨⟨p, h⟩, ⟨j, hj'⟩⟩
        have e : (i.test ⟨⟨p, h⟩, ⟨j, hj'⟩⟩).2.2 = ((prefTests obs).get j).2.2 :=
          congrArg (fun e => e.2.2) (get_eq_of_eq (congrArg prefTests hO) rfl)
        rwa [e] at this
    · refine le_trans (le_of_eq ?_) htc.2
      exact sum_filter_dif (fun e => e ∉ T) (fun e => (tc e).ρ)
    · refine le_trans (le_of_eq ?_) hκ.2
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [mkF]
      rw [List.map_ofFn, List.sum_ofFn]; rfl

/-! ### Validity, case and coefficient -/

variable {r : ORec (keyData x C) (params x)} {f : (copyData x C b r).Fields}
  {T : Finset (Fin (copyData x C b r).M1)} {tc : {e // e ∉ T} → Codes.Code}
  {i : Idx (keyData x C) (params x) (rowsOf (P := params x) b).length}

lemma tests_mkF (hi : Gd b i) (κ : i.ι → Codes.Code) {p : Ps (keyData x C)}
    (h : p ∈ (mkF r f T tc i κ).Req) :
    (mkF r f T tc i κ).tests p h =
      (prefTests (obsOf (params x) (keyData x C) (i.2 p))).zip (List.ofFn fun j => κ ⟨⟨p, h⟩, j⟩) := by
  obtain ⟨obs, bits, hrep, -⟩ := hi p h
  unfold FinalTerm.tests
  simp only [mkF]
  rw [hrep]
  dsimp only
  rw [obsOf_eq hrep]

/-- The tree checks of a tuple of tree codes for the naming `ν`. -/
def TreeOK (ν : NamingG x C b) (r : ORec (keyData x C) (params x)) (f : (copyData x C b r).Fields)
    (T : Finset (Fin (copyData x C b r).M1)) (tc : {e // e ∉ T} → Codes.Code) : Prop :=
  ∀ e : {e // e ∉ T},
    (tc e).check (wNu (keyData x C) (params x)) (ν r f T e.1 ((copyData x C b r).ends e.1).1) ∧
    (tc e).check (wNu (keyData x C) (params x)) (ν r f T e.1 ((copyData x C b r).ends e.1).2)

lemma validNu_mkF (ν : NamingG x C b) (hir : i.1.1 = r) (hi : Gd b i) (κ : i.ι → Codes.Code) :
    (mkF r f T tc i κ).ValidNu ν ↔ varpiG x C b r f = 1 ∧ TreeOK ν r f T tc ∧
      ∀ y : i.ι, codeChecks b i.1.1 y.1.1 (i.test y) (κ y) := by
  unfold FinalTerm.ValidNu
  have hpref : (∀ p (h : p ∈ (mkF r f T tc i κ).Req), ∀ el ∈ (mkF r f T tc i κ).tests p h,
      codeChecks b (mkF r f T tc i κ).r p el.1 el.2) ↔
      ∀ y : i.ι, codeChecks b i.1.1 y.1.1 (i.test y) (κ y) := by
    have key : ∀ p (h : p ∈ (mkF r f T tc i κ).Req), (∀ el ∈ (mkF r f T tc i κ).tests p h,
        codeChecks b (mkF r f T tc i κ).r p el.1 el.2) ↔
        ∀ j : Fin (i.ell p), codeChecks b i.1.1 p (i.test ⟨⟨p, h⟩, j⟩) (κ ⟨⟨p, h⟩, j⟩) := by
      intro p h
      rw [tests_mkF hi κ h, mkF_r, ← hir]
      exact forall_mem_zip_ofFn (prefTests (obsOf (params x) (keyData x C) (i.2 p))) (N := i.ell p)
        rfl (fun j => κ ⟨⟨p, h⟩, j⟩) (fun el => codeChecks b i.1.1 p el.1 el.2)
    constructor
    · intro hv y
      obtain ⟨⟨p, h⟩, j⟩ := y
      exact (key p h).1 (hv p h) j
    · intro hv p h
      exact (key p h).2 fun j => hv ⟨⟨p, h⟩, j⟩
  rw [hpref]
  simp only [mkF, TreeOK]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, fun e => h2 e.1 e.2, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, fun e h => h2 ⟨e, h⟩, h3⟩

lemma case_mkF (hi : Gd b i) (κ : i.ι → Codes.Code) :
    (mkF r f T tc i κ).case =
      ((-1 : ℤ) ^ i.1.2.1.card * (∏ k, (-1 : ℤ) ^ (i.1.2.2 k).card) * (∏ e, sgnC (tc e)) *
          ∏ y, sgnC (κ y),
        ((∑ e, PaperII.Batch7.PF.cexp (wNu (keyData x C) (params x)) (tc e) : ℕ) : ℤ) +
          ((∑ y, PaperII.Batch7.PF.cexp (i.test y).2.2 (κ y) : ℕ) : ℤ) -
          ∑ k, (((i.1.2.2 k).card - 1 : ℕ) : ℤ)) := by
  unfold FinalTerm.case
  simp only [Prod.mk.injEq]
  constructor
  · congr 1
    · congr 1
      exact prod_attach_filter (fun e => e ∉ T) (fun e => if (tc e).plus then (1 : ℤ) else -1)
    · rw [Fintype.prod_sigma]
      refine Finset.prod_congr rfl fun p _ => ?_
      simp only [tests_mkF hi κ p.2]
      exact (list_prod_ofFn_zip' _ rfl _ _).trans rfl
  · congr 1
    congr 1
    · refine (sum_attach_filter (fun e => e ∉ T)
        (fun e => (codeExpo (wNu (keyData x C) (params x)) (tc e) : ℤ))).trans ?_
      push_cast
      rfl
    · rw [Nat.cast_sum, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [tests_mkF hi κ p.2]
      exact (congrArg (Nat.cast : ℕ → ℤ) ((list_sum_ofFn_zip' _ rfl _ _).trans rfl)).trans
        (Nat.cast_sum _ _)

/-- The coefficient `σ 2^{-E}` of the case of `mkF r f T tc i κ`: the sign of the mark set, the
parity coefficient, the tree code coefficients and the prefix code coefficients. -/
lemma coef_caseF (hi : Gd b i) (κ : i.ι → Codes.Code) :
    ((mkF r f T tc i κ).case.1 : ℚ) * (2 : ℚ) ^ (-(mkF r f T tc i κ).case.2) =
      (-1 : ℚ) ^ i.1.2.1.card * (cY i.1.2.2 : ℚ) *
        (∏ e, (tc e).coef (wNu (keyData x C) (params x))) *
        ∏ y, (κ y).coef (i.test y).2.2 := by
  rw [case_mkF hi κ]
  dsimp only
  rw [neg_sub, zpow_sub₀ (by norm_num), zpow_add₀ (by norm_num), ← Nat.cast_sum,
    zpow_natCast, zpow_natCast, zpow_natCast,
    ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum]
  simp only [PaperII.Batch7.Proofs.coef_eq, cY, Finset.prod_mul_distrib]
  push_cast
  simp only [parC_eq, Finset.prod_mul_distrib]
  have h1 : ∀ c : Codes.Code, ((sgnC c : ℤ) : ℚ) = if c.plus then 1 else -1 := fun c => by
    unfold sgnC; split_ifs <;> simp
  simp only [h1, one_div, inv_pow, Finset.prod_inv_distrib]
  have hp : (∏ y, (2 : ℚ) ^ PaperII.Batch7.PF.cexp (i.test y).2.2 (κ y)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun _ _ => by positivity
  have hq : (∏ e, (2 : ℚ) ^ PaperII.Batch7.PF.cexp (wNu (keyData x C) (params x)) (tc e)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun _ _ => by positivity
  field_simp

end Terms

end PaperII.Batch8.G.Enc8Final
