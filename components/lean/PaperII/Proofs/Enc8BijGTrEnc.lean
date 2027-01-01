import PaperII.Proofs.Enc8BijGRcv
import PaperII.Proofs.Enc8BijGTrSet

/-! `enc:bijection` (Part G): **the encoding of a trial term.** A trial term `τ` is written into the
trial system: the canonical cores of its record at the task cells (`coreC`), `Y_ς` at the row cells,
and at the position cell of `𝔭` the mark bit `1[𝔭 ∈ 𝓜]` and, if `𝔭` is requested, its transcript
with its codes. For a trial term that meets the conditions and is valid the encoding is a locally
valid term (`validT_encT`). -/

set_option linter.unusedSimpArgs false

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6

open Classical

noncomputable section

variable {x : RedInput} {C B : ℕ} {b : ExtBranch (keyData x C)} {S : List (Row (keyData x C))}

variable (b) in
/-- The position values of a trial term. -/
def pvT (τ : TrialTerm (keyData x C) (params x) S) (q : Fin (M0 (params x) b)) : PosV x C :=
  (decide (posOf b q ∈ τ.M),
    if h : posOf b q ∈ τ.Req then
      (if hc : ((τ.req _ h).tr, (τ.req _ h).codes) ∈ trCodeSet x C then some ⟨_, hc⟩ else none)
    else none)

variable (b) in
/-- **The encoding of a trial term.** -/
def encT (hb : b ∈ extBranches (keyData x C) (params x)) (τ : TrialTerm (keyData x C) (params x) S) :
    (Ltr b S).Term := fun δ =>
  match δ with
  | .inl v => (coreC b hb τ.r (pvT b τ) v : TaskCore x C)
  | .inr (.inl _) => ()
  | .inr (.inr (.inl _)) => ()
  | .inr (.inr (.inr (.inl _))) => ()
  | .inr (.inr (.inr (.inr (.inl ς)))) => τ.Y ς
  | .inr (.inr (.inr (.inr (.inr q)))) => pvT b τ q

lemma coresOf_encT (hb : b ∈ extBranches (keyData x C) (params x)) (τ : TrialTerm (keyData x C) (params x) S) :
    coresOf (encT b hb τ) = coreC b hb τ.r (pvT b τ) := rfl

lemma posvOf_encT (hb : b ∈ extBranches (keyData x C) (params x)) (τ : TrialTerm (keyData x C) (params x) S) :
    posvOf (encT b hb τ) = pvT b τ := rfl

variable (b) in
/-- The conditions of a trial term that the encoding reads (marks of `G_0^𝔟`, `Y_k ⊆ ς_k`, the data at
the requested positions), laid out with the projections of `TrialTerm.Cond`. -/
def CondD (τ : TrialTerm (keyData x C) (params x) S) : Prop :=
  True ∧ True ∧ τ.M ⊆ G0 (params x) b ∧ (∀ k, τ.Y k ⊆ S.get k) ∧
  (∀ p (h : p ∈ τ.Req), ∃ obs bits, replay (params x) (keyData x C) (checkProg (params x)) (τ.req p h).tr =
      some (obs, bits) ∧ LocCons b τ.r p obs ∧ (τ.req p h).codes.length = (prefTests obs).length ∧
    ∀ j : Fin (prefTests obs).length, ∀ κ, (τ.req p h).codes[j.1]? = some κ →
      κ.Valid ((prefTests obs).get j).2.2) ∧ True

lemma condD_of {Rpf0 : ℕ} {τ : TrialTerm (keyData x C) (params x) S} (hc : τ.Cond b S Rpf0) : CondD b τ :=
  ⟨trivial, trivial, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, trivial⟩

/-- The data at a requested position of a trial term that meets the conditions. -/
lemma req_data {τ : TrialTerm (keyData x C) (params x) S} (hc : CondD b τ) (hv : τ.Valid b)
    {p : Fin (keyData x C).n × Fin (keyData x C).n} (h : p ∈ τ.Req) : ∃ obs bits,
      replay (params x) (keyData x C) (checkProg (params x)) (τ.req p h).tr = some (obs, bits) ∧
      FinalOK b τ.r p obs (τ.req p h).codes ∧ (τ.req p h).codes.length = (prefTests obs).length ∧
      ∀ j : Fin (prefTests obs).length, ∀ κ, (τ.req p h).codes[j.1]? = some κ →
        κ.Valid ((prefTests obs).get j).2.2 := by
  obtain ⟨obs, bits, hr, hl, hlen, hval⟩ := hc.2.2.2.2.1 p h
  refine ⟨obs, bits, hr, ⟨hl, fun j e κ he hκ => ?_⟩, hlen, hval⟩
  have hj : j < (prefTests obs).length := by
    by_contra hn; rw [List.getElem?_eq_none (by omega)] at he; cases he
  rw [List.getElem?_eq_getElem hj] at he
  cases he
  exact hv p h obs bits hr ⟨j, hj⟩ κ hκ

lemma pvT_some (hH : x.Hyp B C) {τ : TrialTerm (keyData x C) (params x) S}
    (hc : CondD b τ) {q : Fin (M0 (params x) b)} (h : posOf b q ∈ τ.Req) :
    ∃ hc', (pvT b τ q).2 = some ⟨((τ.req _ h).tr, (τ.req _ h).codes), hc'⟩ := by
  obtain ⟨obs, bits, hr, -, hlen, hval⟩ := hc.2.2.2.2.1 _ h
  have hc' : ((τ.req _ h).tr, (τ.req _ h).codes) ∈ trCodeSet x C :=
    (mem_trCodeSet_iff hH).2 ⟨obs, bits, hr, hlen, hval⟩
  exact ⟨hc', by simp only [pvT, dif_pos h, dif_pos hc']⟩

lemma pvT_isSome (hH : x.Hyp B C) {τ : TrialTerm (keyData x C) (params x) S}
    (hc : CondD b τ) (q : Fin (M0 (params x) b)) : (pvT b τ q).2.isSome ↔ posOf b q ∈ τ.Req := by
  constructor
  · intro h
    by_contra hn
    simp [pvT, dif_neg hn] at h
  · intro h
    obtain ⟨_, e⟩ := pvT_some hH hc h
    rw [e]; rfl

lemma pvT_eq {τ : TrialTerm (keyData x C) (params x) S} {q : Fin (M0 (params x) b)}
    {pc : {pc // pc ∈ trCodeSet x C}} (e : (pvT b τ q).2 = some pc) :
    ∃ h : posOf b q ∈ τ.Req, pc.1 = ((τ.req _ h).tr, (τ.req _ h).codes) := by
  unfold pvT at e
  split_ifs at e with h hc'
  · cases e; exact ⟨h, rfl⟩

/-- The position values of a good trial term are good. -/
lemma posGood_pvT {τ : TrialTerm (keyData x C) (params x) S} (hc : CondD b τ)
    (hv : τ.Valid b) : PosGood b τ.r (pvT b τ) := by
  intro q pc e
  obtain ⟨h, hpc⟩ := pvT_eq e
  obtain ⟨obs, bits, hr, hfin, hlen, -⟩ := req_data hc hv h
  rw [hpc]
  exact ⟨obs, bits, hr, hfin, hlen⟩

/-- **The encoding of a good trial term is locally valid.** -/
theorem validT_encT (hH : x.Hyp B C) (hb : b ∈ extBranches (keyData x C) (params x)) {Rpf0 : ℕ}
    {τ : TrialTerm (keyData x C) (params x) S} (hc : τ.Cond b S Rpf0) (hv : τ.Valid b) :
    (Ltr b S).Valid (encT b hb τ) := by
  rw [validT_iff]
  have hpv := posGood_pvT (condD_of hc) hv
  rintro (v | p | c | u | ς | q)
  · show CoreChk b S.length v (coreC b hb τ.r (pvT b τ) v) (rcvT (encT b hb τ) (.inl v))
    rw [coreChk_iff]
    refine ⟨?_, restChk_coreC hb hc.1 hpv v (rdRest_rcvT (encT b hb τ) v)⟩
    exact recChk_of_recs (coresOf (encT b hb τ)) (fun v => rcvT (encT b hb τ) (.inl v))
      (fun v => rdRec_rcvT (encT b hb τ) v) hc.1 v
  · trivial
  · trivial
  · trivial
  · exact hc.2.2.2.1 ς
  · show PosChk b S.length q (pvT b τ q) (rcvT (encT b hb τ) _)
    refine ⟨?_, fun pc e => ?_⟩
    · rw [pvT_isSome hH (condD_of hc) q]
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
      obtain ⟨obs, bits, hr, hfin, hlen, -⟩ := req_data (condD_of hc) hv h
      rw [hpc]
      simp only [hr]
      exact ((checks_iff τ.r (posOf b q) obs _ hlen).2 hfin).2

end

end PaperII.Batch8.G.BijG

#print axioms PaperII.Batch8.G.BijG.validT_encT
