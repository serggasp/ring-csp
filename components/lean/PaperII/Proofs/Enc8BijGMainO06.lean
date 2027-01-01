import PaperII.Proofs.Enc8BijGMainO05

/-! `enc:bijection` (Part G), vertex part, onto: **the stored records are true** (the induction of
`enc:tree-part` (i)). In a term of `ℒ_{𝔟,F,𝔛}` in the setting `OSet` (task cores holding the slots
of `𝔯`, present vertices the embedded ones, vertex checks), for every vertex `y` of `Γ(𝔟,𝔯)` the set
`out_{emb y}` consists of embedded vertices, its stored records are the record words of the data
read off the primary fields, and it is reachable from `emb y` along the neighbours listed in these
records (`good_all`). The induction is on the mass of `out`: a sender `y'` of an assembly payload to
`emb y` has `m(out_{y'}) < 2^k ≤ m(S_y)` (the pointer bound of `CompShapeG` and (C6)), its node word
is decoded back to `out_{y'}` and its records (`decNode_sender`, `decNodeG_nodeWordG`), and the
reachability of an active `S_y` comes from the tree condition of (C6) (`listed_view`). -/

set_option linter.unusedSimpArgs false

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch5.Enc PaperII.Batch6 Enc8PotEmbed Enc8CopyGraph

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)} {r : ORec (keyData x C) (params x)}
  {S : List (Row (keyData x C))} {X : Expo.Cand (nPV x C b)}

variable {hb : b ∈ extBranches (keyData x C) (params x)} {hr : r ∈ recs (P := params x) b}

attribute [local irreducible] cpE prE

/-! ### Edges of a view of genuine records are listed -/

/-- **An edge of the tree graph of the view of genuine records is listed** by the record of its
end. -/
lemma listed_view {𝔣 : (CG b r).Fields} {T : Finset (Fin (CG b r).M1)}
    {tc : (e : Fin (CG b r).M1) → e ∉ T → Codes.Code} (hc : CodesOK T tc)
    (S' : Finset (Fin (CG b r).nV)) {rw : PV x C b → List Bool} (hg : GenW hb hr 𝔣 T tc S' rw)
    {vw : ViewG x C b} (hvw : viewG (Tr.sm (embO hb hr) S') rw = some vw) {z w : PV x C b}
    (hz : z ∈ Tr.sm (embO hb hr) S') (hadj : vw.grT.Adj z w) : w ∈ nbrsW z (rw z) := by
  rw [viewG_eq _ _ (ddG_all S' hc hg)] at hvw
  have hv := (Option.some.inj hvw).symm
  subst hv
  rw [vwOf, SimpleGraph.fromRel_adj] at hadj
  have hA : adjF (ddG (Tr.sm (embO hb hr) S') rw) z w := by
    rcases hadj.2 with h | h
    · exact h.1
    · exact (adjF_symm _ _ _).1 h.1
  obtain ⟨a, c, rfl, rfl⟩ := adjF_range S' hc hg hA
  obtain ⟨e, -, he⟩ := (adjF_emb S' hc hg a c).1 hA
  obtain ⟨s, hs, -⟩ := exists_slot he
  have ha : a ∈ S' := (mem_smE S').1 hz
  rw [hg a ha]
  exact mem_nbrsW hc hs

lemma sm_pre {Z : Finset (PV x C b)} (hZ : ∀ z ∈ Z, ∃ a, emb hb hr a = z) :
    Tr.sm (embO hb hr) (univ.filter fun a => emb hb hr a ∈ Z) = Z := by
  ext z
  rw [mem_smE']
  constructor
  · rintro ⟨a, ha, rfl⟩; simpa using ha
  · intro hz
    obtain ⟨a, rfl⟩ := hZ z hz
    exact ⟨a, by simpa using hz, rfl⟩

/-! ### Values and payloads in the setting -/

variable {t : (Lsys b S X).Term}

lemma emb_of_vAt (h : OSet hb hr t) {z : PV x C b} {val : VValG b z} (hv : vAt (vpOf t) z = some val) :
    ∃ y, emb hb hr y = z := by
  by_cases hk : pKind z = 1
  · obtain ⟨y, -, -, hy⟩ := emb_of_kind1 (hb := hb) (hr := hr) hk
    exact ⟨y, hy⟩
  · have e := vAt_eq (vpOf t) hk
    rw [hv] at e
    have hs : ((t (.inl (pTask z))).2 ⟨z, rfl, hk⟩).isSome := by
      change (vpOf t).1 (pTask z) ⟨z, rfl, hk⟩ |>.isSome
      rw [← e]; rfl
    exact (h.pres (pTask z) ⟨z, rfl, hk⟩).1 hs

lemma cp_of_vAt {y : Fin (CG b r).nV} {val : VValG b (emb hb hr y)}
    (hv : vAt (vpOf t) (emb hb hr y) = some val) : val.1.2 = cpE hb hr t y := by
  simp [cpE, hv]

/-- The assembly payloads received at `emb y`. -/
lemma mem_inA_E (h : OSet hb hr t) {y : Fin (CG b r).nV} {m : PV x C b × ℕ × List Bool}
    (hm : m ∈ inA (vpOf t) (emb hb hr y)) :
    ∃ y', ∃ kk : Fin (KmaxG x + 1), (cpE hb hr t y').ptr = some (emb hb hr y, kk) ∧
      m = (emb hb hr y', (kk : ℕ), nodeWordG b (emb hb hr y') ((cpE hb hr t y').out (emb hb hr y'))
        (cpE hb hr t y').recs) := by
  obtain ⟨z', val, hv, kk, hp, rfl⟩ := mem_inA.1 hm
  obtain ⟨y', rfl⟩ := emb_of_vAt h hv
  have e := cp_of_vAt hv
  rw [e] at hp
  exact ⟨y', kk, hp, by rw [e]⟩

/-! ### Basic facts on the computed fields -/

lemma out_eq_S (h : OSet hb hr t) (y : Fin (CG b r).nV) :
    (cpE hb hr t y).out (emb hb hr y) = (cpE hb hr t y).S := by
  unfold CompG.out
  split_ifs with ha
  · rfl
  · obtain ⟨-, nb, -, c⟩ := chkE h y
    exact (c.a2 (by simpa using ha)).1.symm

lemma self_mem_out (h : OSet hb hr t) (y : Fin (CG b r).nV) :
    emb hb hr y ∈ (cpE hb hr t y).out (emb hb hr y) := by
  rw [out_eq_S h]; exact (shapeE h y).2.2.1

lemma recs_nil (h : OSet hb hr t) (y : Fin (CG b r).nV) {z : PV x C b}
    (hz : z ∉ (cpE hb hr t y).out (emb hb hr y)) : (cpE hb hr t y).recs z = [] := by
  rw [out_eq_S h] at hz
  unfold CompG.recs
  rw [(shapeE h y).2.2.2.2.2.2.1 z hz]
  rfl

/-! ### The induction -/

variable (hb hr) in
/-- `out_{emb y}` consists of embedded vertices with true stored records, reachable from `emb y`
along the listed neighbours. -/
def GoodE (t : (Lsys b S X).Term) (y : Fin (CG b r).nV) : Prop :=
  ∀ z ∈ (cpE hb hr t y).out (emb hb hr y), (∃ a, emb hb hr a = z) ∧
    (cpE hb hr t y).recs z = recW hb hr (fE hb hr t) (TE hb hr t) (tcE hb hr t) z ∧
    Relation.ReflTransGen (fun a c => c ∈ (cpE hb hr t y).out (emb hb hr y) ∧
      c ∈ nbrsW a ((cpE hb hr t y).recs a)) (emb hb hr y) z

lemma decRec_true (h : OSet hb hr t) (a : Fin (CG b r).nV) :
    (decRecG (emb hb hr a) (recW hb hr (fE hb hr t) (TE hb hr t) (tcE hb hr t) (emb hb hr a))).isSome := by
  rw [recW_emb, decRecG_recWordG (recD_WF hb hr (codesE h) a)
    (recD_full hb hr (fE hb hr t) (TE hb hr t) (tcE hb hr t) a)]
  exact Option.isSome_some

lemma GoodE.emb_rec {y : Fin (CG b r).nV} (hg : GoodE hb hr t y) {z : PV x C b}
    (hz : z ∈ (cpE hb hr t y).out (emb hb hr y)) :
    (∃ a, emb hb hr a = z) ∧
      (cpE hb hr t y).recs z = recW hb hr (fE hb hr t) (TE hb hr t) (tcE hb hr t) z :=
  ⟨(hg z hz).1, (hg z hz).2.1⟩

/-- **The node word of a good vertex is decoded back.** -/
lemma decNode_sender (h : OSet hb hr t) {y : Fin (CG b r).nV} (hg : GoodE hb hr t y) :
    decNodeG (emb hb hr y) (nodeWordG b (emb hb hr y) ((cpE hb hr t y).out (emb hb hr y))
      (cpE hb hr t y).recs) = some ((cpE hb hr t y).out (emb hb hr y), (cpE hb hr t y).recs) := by
  have hreach : ∀ z ∈ (cpE hb hr t y).out (emb hb hr y), Relation.ReflTransGen
      (fun a c => c ∈ (cpE hb hr t y).out (emb hb hr y) ∧ c ∈ nbrsW a ((cpE hb hr t y).recs a))
      (emb hb hr y) z := by
    unfold GoodE at hg
    intro z hz
    exact (hg z hz).2.2
  have hrc : ∀ z ∈ (cpE hb hr t y).out (emb hb hr y), (decRecG z ((cpE hb hr t y).recs z)).isSome := by
    intro z hz
    obtain ⟨⟨a, ha⟩, hz2⟩ := hg.emb_rec hz
    rw [hz2, ← ha]; exact decRec_true h a
  exact decNodeG_nodeWordG (emb hb hr y) _ _ (self_mem_out h y) hreach hrc
    (fun z hz => recs_nil h y hz)

lemma recs_self (h : OSet hb hr t) (y : Fin (CG b r).nV)
    (hs : ((cpE hb hr t y).srec (emb hb hr y)).toL = (cpE hb hr t y).rcd.toL) :
    (cpE hb hr t y).recs (emb hb hr y) =
      recW hb hr (fE hb hr t) (TE hb hr t) (tcE hb hr t) (emb hb hr y) := by
  unfold CompG.recs; rw [hs]; exact rcd_true h y

set_option maxHeartbeats 1600000 in
/-- **The induction of `enc:tree-part` (i)**: every vertex is good. -/
theorem good_all (h : OSet hb hr t) (y : Fin (CG b r).nV) : GoodE hb hr t y := by
  induction hm : massG ((cpE hb hr t y).out (emb hb hr y)) using Nat.strong_induction_on generalizing y
    with
  | _ m ih =>
  obtain ⟨-, nb, -, c⟩ := chkE h y
  by_cases ha : (cpE hb hr t y).act = true
  · obtain ⟨dec, hdec, hsv, hsrec, -, -, hS, vw, hvw, htree, -, -, hmass⟩ := c.c6 ha
    have hout : (cpE hb hr t y).out (emb hb hr y) = (cpE hb hr t y).S := by
      simp [CompG.out, ha]
    rw [hout] at hm
    -- the senders are good, and their node words are decoded to their `out` and records
    have hsend : ∀ q ∈ inA (vpOf t) (emb hb hr y), ∃ y', q.1 = emb hb hr y' ∧ GoodE hb hr t y' ∧
        dec q = ((cpE hb hr t y').out (emb hb hr y'), (cpE hb hr t y').recs) := by
      intro q hq
      obtain ⟨y', kk, hp, rfl⟩ := mem_inA_E h hq
      have hlt := ((shapeE h y').2.2.2.2.2.2.2 _ _ hp).2.2.2
      have h2 := (hmass _ hq).1
      simp only at h2
      have hg' := ih _ (by omega) y' rfl
      refine ⟨y', rfl, hg', ?_⟩
      have h1 := hdec _ hq
      rw [decNode_sender h hg'] at h1
      exact (Option.some.inj h1).symm
    -- the stored records on `S` are true and `S` consists of embedded vertices
    have hrec : ∀ z ∈ (cpE hb hr t y).S, (∃ a, emb hb hr a = z) ∧
        (cpE hb hr t y).recs z = recW hb hr (fE hb hr t) (TE hb hr t) (tcE hb hr t) z := by
      intro z hz
      rw [hS, mem_insert] at hz
      rcases hz with rfl | hz
      · exact ⟨⟨y, rfl⟩, recs_self h y hsv⟩
      · obtain ⟨q, hq, hzq⟩ := mem_biUnion.1 hz
        obtain ⟨y', -, hg', hd⟩ := hsend q hq
        have hs := hsrec q hq z hzq
        rw [hd] at hzq hs
        obtain ⟨he, hr', -⟩ := hg' z hzq
        refine ⟨he, ?_⟩
        unfold CompG.recs
        rw [hs]
        exact hr'
    -- reachability from the tree condition
    set S' := univ.filter fun a => emb hb hr a ∈ (cpE hb hr t y).S
    have hsm : Tr.sm (embO hb hr) S' = (cpE hb hr t y).S := sm_pre fun z hz => (hrec z hz).1
    have hgen : GenW hb hr (fE hb hr t) (TE hb hr t) (tcE hb hr t) S' (cpE hb hr t y).recs := by
      intro a ha
      have ha' : emb hb hr a ∈ (cpE hb hr t y).S := by simpa [S'] using ha
      rw [(hrec _ ha').2, recW_emb]
    have hvw' : viewG (Tr.sm (embO hb hr) S') (cpE hb hr t y).recs = some vw := by
      rw [hsm]; exact hvw
    intro z hz
    rw [hout] at hz ⊢
    obtain ⟨he, hrz⟩ := hrec z hz
    refine ⟨he, hrz, ?_⟩
    obtain ⟨wk⟩ := htree.1.2 (emb hb hr y) (by rw [hS]; exact mem_insert_self _ _) z hz
    have key : ∀ u v, (Expo.restr (Expo.restr vw.grT (cpE hb hr t y).S) (cpE hb hr t y).S).Walk u v →
        Relation.ReflTransGen (fun a c => c ∈ (cpE hb hr t y).S ∧ c ∈ nbrsW a ((cpE hb hr t y).recs a)) u v := by
      intro u v wk
      induction wk with
      | nil => exact Relation.ReflTransGen.refl
      | @cons u v w' hadj p ihw =>
        rw [PaperII.Batch6.CentroidsProof.restr_adj, PaperII.Batch6.CentroidsProof.restr_adj] at hadj
        refine Relation.ReflTransGen.head ⟨hadj.2.2, ?_⟩ ihw
        exact listed_view (codesE h) S' hgen hvw' (by rw [hsm]; exact hadj.2.1) hadj.1.1
    exact key _ _ wk
  · have hout : (cpE hb hr t y).out (emb hb hr y) = {emb hb hr y} := by
      simp [CompG.out, ha]
    intro z hz
    rw [hout, mem_singleton] at hz
    subst hz
    exact ⟨⟨y, rfl⟩, recs_self h y (c.c5node (by simpa using ha)), Relation.ReflTransGen.refl⟩

end

end PaperII.Batch8.G.BijG

#print axioms PaperII.Batch8.G.BijG.listed_view
#print axioms PaperII.Batch8.G.BijG.good_all
