import PaperII.Proofs.Enc8BijGTrKept

/-! `enc:bijection` (Part G): **decoding trial terms.** The encoding of trial terms is injective
(the record, the rows, the marks and the data at the requested positions are read off the cells),
and every locally valid trial term with kept outer data is the encoding of a valid trial term of
its case: its record lies in `𝓡_𝔟` (`rec_iff`), its array fields are those of the paths
(`enc:paths` (i)), its lists the canonical ones (`lists_unique`), every instruction passes its check
at its home (`insOK_all`), so the transcripts are locally consistent and the codes pass their
evaluation checks (`checks_iff`). -/

set_option linter.unusedSimpArgs false

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6

open Classical

noncomputable section

variable {x : RedInput} {C B : ℕ} {b : ExtBranch (keyData x C)} {S : List (Row (keyData x C))}

/-! ### Injectivity -/

/-- **The encoding of trial terms is injective.** -/
theorem encT_inj (hH : x.Hyp B C) (hb : b ∈ extBranches (keyData x C) (params x))
    (hS : RowHyp (P := params x) b S) {τ τ' : TrialTerm (keyData x C) (params x) S}
    (hc : CondD b τ) (hc' : CondD b τ') (e : encT b hb τ = encT b hb τ') : τ = τ' := by
  have hr : τ.r = τ'.r := by
    funext i v
    have := congrFun e (.inl v)
    change coreC b hb τ.r (pvT b τ) v = coreC b hb τ'.r (pvT b τ') v at this
    exact congrArg (fun c : TaskCore x C => c.sl i) this
  have hY : τ.Y = τ'.Y := funext fun ς => congrFun e (.inr (.inr (.inr (.inr (.inl ς)))))
  have hpv : ∀ q, pvT b τ q = pvT b τ' q := fun q => congrFun e (.inr (.inr (.inr (.inr (.inr q)))))
  have hM : τ.M = τ'.M := by
    have key : ∀ (τ τ' : TrialTerm (keyData x C) (params x) S), CondD b τ →
        (∀ q, pvT b τ q = pvT b τ' q) → τ.M ⊆ τ'.M := by
      intro τ τ' hc hpv p hp
      obtain ⟨q, hq⟩ := Enc8Rows.pos_surj (hc.2.2.1 hp)
      rw [← Enc8PayloadG.posOf_eq] at hq
      subst hq
      have := congrArg Prod.fst (hpv q)
      simp only [pvT, decide_eq_decide] at this
      exact this.1 hp
    exact Finset.Subset.antisymm (key τ τ' hc hpv) (key τ' τ hc' fun q => (hpv q).symm)
  obtain ⟨r, M, Y, req⟩ := τ
  obtain ⟨r', M', Y', req'⟩ := τ'
  simp only at hr hY hM
  subst hr hY hM
  congr
  funext p h
  obtain ⟨q, hq⟩ := Enc8Rows.pos_surj (req_sub hc hS h)
  rw [← Enc8PayloadG.posOf_eq] at hq
  subst hq
  obtain ⟨_, e1⟩ := pvT_some hH hc h
  obtain ⟨_, e2⟩ := pvT_some hH hc' h
  have := hpv q
  rw [Prod.ext_iff] at this
  rw [e1, e2] at this
  have h2 := this.2
  simp only [Option.some.injEq, Subtype.mk.injEq, Prod.mk.injEq] at h2
  have hd : ∀ d d' : ReqData, d.tr = d'.tr → d.codes = d'.codes → d = d' := by
    rintro ⟨⟩ ⟨⟩ h1 h2; simp_all
  exact hd _ _ h2.1 h2.2

/-! ### Decoding -/

/-- The data at a position read off a trial system term. -/
def reqOf (t : (Ltr b S).Term) (p : Fin (keyData x C).n × Fin (keyData x C).n) : ReqData :=
  if h : ∃ q, posOf b q = p then
    match (posvOf t h.choose).2 with
    | some pc => ⟨pc.1.1, pc.1.2⟩
    | none => ⟨[], []⟩
  else ⟨[], []⟩

/-- **The decoding** of a trial system term. -/
def decT (t : (Ltr b S).Term) : TrialTerm (keyData x C) (params x) S where
  r := recOf (coresOf t)
  M := (univ.filter fun q => (posvOf t q).1 = true).image (posOf b)
  Y := fun ς => t (.inr (.inr (.inr (.inr (.inl ς)))))
  req := fun p _ => reqOf t p

lemma reqOf_eq (t : (Ltr b S).Term) {q : Fin (M0 (params x) b)} {pc : {pc // pc ∈ trCodeSet x C}}
    (hpc : (posvOf t q).2 = some pc) : reqOf t (posOf b q) = ⟨pc.1.1, pc.1.2⟩ := by
  have hex : ∃ q', posOf b q' = posOf b q := ⟨q, rfl⟩
  unfold reqOf
  rw [dif_pos hex]
  have : hex.choose = q := Enc8PayloadG.posOf_inj hex.choose_spec
  rw [this, hpc]

lemma mem_M_decT (t : (Ltr b S).Term) (q : Fin (M0 (params x) b)) :
    posOf b q ∈ (decT t).M ↔ (posvOf t q).1 = true := by
  simp only [decT, mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨q', h1, h2⟩; rwa [← Enc8PayloadG.posOf_inj h2]
  · intro h; exact ⟨q, h, rfl⟩

section Valid

variable (hH : x.Hyp B C) (hb : b ∈ extBranches (keyData x C) (params x))
  (hS : RowHyp (P := params x) b S) {t : (Ltr b S).Term} (ht : (Ltr b S).Valid t)

include ht in
lemma coreChk_of_valid (v : Fin (keyData x C).n) :
    CoreChk b S.length v (coresOf t v) (rcvT t (.inl v)) := (validT_iff t).1 ht (.inl v)

include ht in
lemma recs_decT : (decT t).r ∈ recs (P := params x) b :=
  (rec_iff (coresOf t) (fun v => rcvT t (.inl v)) (rdRec_rcvT t)).1
    fun v => ((coreChk_iff _ _ _ _).1 (coreChk_of_valid ht v)).1

include ht in
lemma rest_of_valid (v : Fin (keyData x C).n) : RestChk b S.length v (coresOf t v) (rcvT t (.inl v)) :=
  ((coreChk_iff _ _ _ _).1 (coreChk_of_valid ht v)).2

include ht in
lemma posChk_of_valid (q : Fin (M0 (params x) b)) :
    PosChk b S.length q (posvOf t q) (rcvT t (.inr (.inr (.inr (.inr (.inr q)))))) :=
  (validT_iff t).1 ht (.inr (.inr (.inr (.inr (.inr q)))))

include ht in
lemma rows_of_valid (ς : Fin S.length) : (decT t).Y ς ⊆ S.get ς :=
  (validT_iff t).1 ht (.inr (.inr (.inr (.inr (.inl ς)))))

include hH ht in
/-- The position values of a valid term are good. -/
lemma posGood_of_valid : PosGood b (decT t).r (posvOf t) := by
  intro q pc hpc
  obtain ⟨obs, bits, hr, hlen, -⟩ := (mem_trCodeSet_iff hH).1 pc.2
  refine ⟨obs, bits, hr, ?_, hlen⟩
  have hins := insOK_all (rdv := fun v => rcvT t (.inl v)) (rdRest_rcvT t) (rest_of_valid ht) q hpc
  have hmem : insOf (x := x) (C := C) pc.1 = instrsC obs pc.1.2 := by unfold insOf; rw [hr]
  rw [hmem] at hins
  have hnh : NoHomeOK b (posOf b q) obs pc.1.2 := by
    have := (posChk_of_valid ht q).2 pc hpc
    rw [hr] at this
    exact this
  exact (checks_iff _ (posOf b q) obs pc.1.2 hlen).1 ⟨hins, hnh⟩

include ht in
lemma request_isSome (q : Fin (M0 (params x) b)) (ς : Fin S.length) :
    (rcvT t (.inr (.inr (.inr (.inr (.inr q))))) (.request ς q)).isSome ↔ posOf b q ∈ (decT t).Y ς := by
  unfold rcvT
  constructor
  · intro hs
    split_ifs at hs with hh
    · change (payRow q (t (.inr (.inr (.inr (.inr (.inl ς))))))).isSome at hs
      unfold payRow at hs
      split_ifs at hs with hy'
      · exact hy'
      · simp at hs
    · simp at hs
  · intro hy
    rw [dif_pos ⟨⟨⟨rows_of_valid ht ς hy, fun e => by cases e⟩, trivial⟩, rfl⟩]
    change (payRow q (t (.inr (.inr (.inr (.inr (.inl ς))))))).isSome
    unfold payRow
    split_ifs with hy'
    · rfl
    · exact absurd hy hy'

include ht in
lemma posv_isSome_iff (q : Fin (M0 (params x) b)) :
    (posvOf t q).2.isSome ↔ posOf b q ∈ (decT t).Req := by
  rw [(posChk_of_valid ht q).1]
  simp only [request_isSome ht, TrialTerm.Req, mem_union, mem_biUnion, mem_univ, true_and,
    mem_M_decT]

include hS ht in
lemma req_pos {p : Fin (keyData x C).n × Fin (keyData x C).n} (h : p ∈ (decT t).Req) :
    ∃ q pc, posOf b q = p ∧ (posvOf t q).2 = some pc := by
  have hG : p ∈ G0 (params x) b := by
    simp only [TrialTerm.Req, mem_union, mem_biUnion, mem_univ, true_and] at h
    rcases h with h | ⟨k, hk⟩
    · simp only [decT, mem_image] at h
      obtain ⟨q, -, rfl⟩ := h
      rw [Enc8PayloadG.posOf_eq]; exact Enc8Rows.pos_mem q
    · exact (hS.2.1 _ (List.get_mem S k)).1 (rows_of_valid ht k hk)
  obtain ⟨q, hq⟩ := Enc8Rows.pos_surj hG
  rw [← Enc8PayloadG.posOf_eq] at hq
  subst hq
  obtain ⟨pc, hpc⟩ := Option.isSome_iff_exists.1 ((posv_isSome_iff ht q).2 h)
  exact ⟨q, pc, rfl, hpc⟩

include hH hS ht in
lemma condD_decT : CondD b (decT t) := by
  refine ⟨trivial, trivial, ?_, rows_of_valid ht, fun p h => ?_, trivial⟩
  · intro p hp
    simp only [decT, mem_image] at hp
    obtain ⟨q, -, rfl⟩ := hp
    rw [Enc8PayloadG.posOf_eq]; exact Enc8Rows.pos_mem q
  · obtain ⟨q, pc, rfl, hpc⟩ := req_pos hS ht h
    have e : (decT t).req (posOf b q) h = ⟨pc.1.1, pc.1.2⟩ := reqOf_eq t hpc
    rw [e]
    obtain ⟨obs, bits, hr, hlen, hval⟩ := (mem_trCodeSet_iff hH).1 pc.2
    obtain ⟨obs', bits', hr', hfin, -⟩ := posGood_of_valid hH ht q pc hpc
    rw [hr] at hr'
    cases hr'
    exact ⟨obs, bits, hr, hfin.1, hlen, hval⟩

include hH hS ht in
lemma pvT_decT : pvT b (decT t) = posvOf t := by
  funext q
  refine Prod.ext ?_ ?_
  · simp only [pvT]
    by_cases h : (posvOf t q).1 = true
    · rw [h]; exact decide_eq_true ((mem_M_decT t q).2 h)
    · have h' : (posvOf t q).1 = false := by simpa using h
      rw [h']; exact decide_eq_false fun hm => h ((mem_M_decT t q).1 hm)
  · cases hp : (posvOf t q).2 with
    | none =>
      have : posOf b q ∉ (decT t).Req := fun h => by
        have := (posv_isSome_iff ht q).2 h; rw [hp] at this; cases this
      simp [pvT, dif_neg this]
    | some pc =>
      have hreq := (posv_isSome_iff ht q).1 (by rw [hp]; rfl)
      obtain ⟨_, e⟩ := pvT_some hH (condD_decT hH hS ht) hreq
      rw [e]
      congr 1
      apply Subtype.ext
      change ((reqOf t (posOf b q)).tr, (reqOf t (posOf b q)).codes) = pc.1
      rw [reqOf_eq t hp]

lemma taskCore_ext {c c' : TaskCore x C} (h1 : c.sl = c'.sl) (h2 : c.af = c'.af) (h3 : c.as = c'.as)
    (h4 : c.lf = c'.lf) (h5 : c.ljn = c'.ljn) (h6 : c.ls = c'.ls) : c = c' := by
  cases c; cases c'; simp_all

include hH ht in
lemma cores_decT : coreC b hb (decT t).r (posvOf t) = coresOf t := by
  set cr := coresOf t
  have hrest := rest_of_valid ht
  have hA := arrayChecks_of (fun v => rcvT t (.inl v)) (rdRest_rcvT t) hrest
  have hpg := posGood_of_valid hH ht
  have haf : ∀ v, (coreC b hb (decT t).r (posvOf t) v).af = (cr v).af := by
    intro v; funext s k
    exact (Enc8Paths.checks_first (recOf cr) (arrOf cr) hA s k v).symm
  have hlists := lists_unique (cr := coreC b hb (decT t).r (posvOf t)) (cr' := cr) (pv := posvOf t)
    (rdv := fun v => rdR b (m := S.length) (coreC b hb (decT t).r (posvOf t)) (posvOf t) v)
    (rdv' := fun v => rcvT t (.inl v)) (fun v => rdR_rest _ _ v) (rdRest_rcvT t)
    (fun v => restChk_coreC hb (recs_decT ht) hpg v (rdR_rest _ _ v)) hrest haf
  funext v
  refine taskCore_ext rfl (haf v) ?_ (hlists v).1 (hlists v).2.1 (hlists v).2.2
  -- the second segments
  change (Enc8Paths.A0 (recOf cr)).second v = (cr v).as
  have hL4 := hA.2.2.2.2.2.2 v
  cases hg : (cr v).as with
  | none =>
    have : v ∉ Vr (recOf cr) (params x).hbar := fun h => by
      have := hL4.2 h; change ((cr v).as).isSome at this; rw [hg] at this; cases this
    simp only [Enc8Paths.A0, if_neg this]
  | some g =>
    have hv : v ∈ Vr (recOf cr) (params x).hbar := hL4.1 (by change ((cr v).as).isSome; rw [hg]; rfl)
    simp only [Enc8Paths.A0, if_pos hv]
    congr 1
    funext s k
    exact (Enc8Paths.checks_second (recOf cr) (arrOf cr) hA v g hg s k).symm

include hH hS ht in
/-- **A locally valid trial term is the encoding of its decoding.** -/
theorem encT_decT : encT b hb (decT t) = t := by
  funext δ
  rcases δ with v | p | c | u | ς | q
  · change coreC b hb (decT t).r (pvT b (decT t)) v = coresOf t v
    rw [pvT_decT hH hS ht, cores_decT hH hb ht]
  · exact Subsingleton.elim (α := Unit) _ _
  · exact Subsingleton.elim (α := Unit) _ _
  · exact Subsingleton.elim (α := Unit) _ _
  · rfl
  · change pvT b (decT t) q = posvOf t q
    rw [pvT_decT hH hS ht]

include hH hS ht in
/-- The decoding of a locally valid trial term is valid. -/
theorem valid_decT : (decT t).Valid b := by
  intro p h obs bits hr j κ hκ
  obtain ⟨q, pc, rfl, hpc⟩ := req_pos hS ht h
  have e : (decT t).req (posOf b q) h = ⟨pc.1.1, pc.1.2⟩ := reqOf_eq t hpc
  rw [e] at hr hκ
  obtain ⟨obs', bits', hr', hfin, -⟩ := posGood_of_valid hH ht q pc hpc
  rw [hr] at hr'
  cases hr'
  exact hfin.2 j _ κ (List.getElem?_eq_getElem j.2) hκ

end Valid

end

end PaperII.Batch8.G.BijG

#print axioms PaperII.Batch8.G.BijG.encT_inj
#print axioms PaperII.Batch8.G.BijG.encT_decT
#print axioms PaperII.Batch8.G.BijG.valid_decT
