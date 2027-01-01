import PaperII.Proofs.Enc8BijGMainO08

/-! `enc:bijection` (Part G), vertex part, onto: **the assembly data of a term.** In the setting
`OSet`, the computed fields at the embedded vertices give assembly data `AE` on the vertices of
`Γ(𝔟,𝔯)` (sets and pointers pulled back along the embedding: stored sets consist of embedded
vertices by the induction `good_all`, pointers name embedded vertices, `emb_of_ptr`). For the frame
`frD (fE t)`, the edge set `TE t` and the pulled-back candidate `XP X`, these data satisfy (A1)-(A4)
of `enc:assembly-fixed` (`conds_E`, as `conds_of_pass` of Part F): (C5) gives (A1), (A2); (C6), with
the decoded node words of the senders and the view of the genuine stored records (`view_ag'`),
gives (A3); (C7) gives (A4). -/

set_option linter.unusedSimpArgs false

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch5.Enc PaperII.Batch6 Enc8PotEmbed Enc8CopyGraph

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)} {r : ORec (keyData x C) (params x)}
  {S : List (Row (keyData x C))} {X : Expo.Cand (nPV x C b)}

variable {hb : b ∈ extBranches (keyData x C) (params x)} {hr : r ∈ recs (P := params x) b}

attribute [local irreducible] cpE prE

variable {t : (Lsys b S X).Term}

variable (hb hr) in
/-- **The assembly data of a term**, on the vertices of `Γ(𝔟,𝔯)`. -/
def AE (t : (Lsys b S X).Term) : Asm.AsmData (CG b r).nV where
  act a := (cpE hb hr t a).act
  S a := univ.filter fun c => emb hb hr c ∈ (cpE hb hr t a).S
  ptr a := (cpE hb hr t a).ptr.bind fun q => (preE hb hr q.1).map fun c => (c, (q.2 : ℕ))

lemma S_emb (h : OSet hb hr t) (a : Fin (CG b r).nV) {z : PV x C b} (hz : z ∈ (cpE hb hr t a).S) :
    ∃ c, emb hb hr c = z := by
  rw [← out_eq_S h] at hz
  exact (good_all h a z hz).1

lemma sm_S (h : OSet hb hr t) (a : Fin (CG b r).nV) :
    Tr.sm (embO hb hr) ((AE hb hr t).S a) = (cpE hb hr t a).S :=
  sm_pre fun _ hz => S_emb h a hz

lemma AE_out (h : OSet hb hr t) (a : Fin (CG b r).nV) : (AE hb hr t).out a = (AE hb hr t).S a := by
  unfold Asm.AsmData.out
  split_ifs with ha
  · rfl
  · apply (Tr.sm_inj (e := embO hb hr)).1
    rw [sm_S h, Tr.sm_singleton, ← out_eq_S h]
    unfold CompG.out
    have ha' : (cpE hb hr t a).act ≠ true := ha
    rw [if_neg ha']; rfl

lemma sm_out (h : OSet hb hr t) (a : Fin (CG b r).nV) :
    Tr.sm (embO hb hr) ((AE hb hr t).out a) = (cpE hb hr t a).out (emb hb hr a) := by
  rw [AE_out h, sm_S h, out_eq_S h]

lemma AE_ptr {a c : Fin (CG b r).nV} {k : ℕ} :
    (AE hb hr t).ptr a = some (c, k) ↔
      ∃ kk : Fin (KmaxG x + 1), (cpE hb hr t a).ptr = some (emb hb hr c, kk) ∧ (kk : ℕ) = k := by
  show ((cpE hb hr t a).ptr.bind fun q => (preE hb hr q.1).map fun c => (c, (q.2 : ℕ))) = _ ↔ _
  cases hp : (cpE hb hr t a).ptr with
  | none => simp
  | some q =>
    obtain ⟨p, kk⟩ := q
    simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq]
    constructor
    · intro h'
      obtain ⟨c', hc', he⟩ := Option.map_eq_some_iff.1 h'
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨kk, ⟨(preE_some hc').symm, rfl⟩, rfl⟩
    · rintro ⟨kk', ⟨rfl, rfl⟩, rfl⟩
      rw [preE_emb]; rfl

lemma AE_ptr_none (h : OSet hb hr t) {a : Fin (CG b r).nV} :
    (AE hb hr t).ptr a = none ↔ (cpE hb hr t a).ptr = none := by
  constructor
  · intro h'
    cases hp : (cpE hb hr t a).ptr with
    | none => rfl
    | some q =>
      obtain ⟨p, kk⟩ := q
      obtain ⟨c, rfl⟩ := emb_of_ptr h hp
      have := (AE_ptr (t := t) (a := a) (c := c) (k := kk)).2 ⟨kk, hp, rfl⟩
      rw [h'] at this; cases this
  · intro h'
    show ((cpE hb hr t a).ptr.bind _) = none
    rw [h']; rfl

lemma AE_R {a w : Fin (CG b r).nV} :
    w ∈ (AE hb hr t).R a ↔ ∃ kk : Fin (KmaxG x + 1), (cpE hb hr t w).ptr = some (emb hb hr a, kk) := by
  simp only [Asm.AsmData.R, mem_filter, mem_univ, true_and, AE_ptr]
  constructor
  · rintro ⟨k, kk, h1, -⟩; exact ⟨kk, h1⟩
  · rintro ⟨kk, h1⟩; exact ⟨kk, kk, h1, rfl⟩

variable (hb hr) in
/-- The assembly payload sent by `emb w`. -/
abbrev qE (t : (Lsys b S X).Term) (w : Fin (CG b r).nV) (kk : ℕ) : PV x C b × ℕ × List Bool :=
  (emb hb hr w, kk, nodeWordG b (emb hb hr w) ((cpE hb hr t w).out (emb hb hr w)) (cpE hb hr t w).recs)

lemma inA_iff (h : OSet hb hr t) {a : Fin (CG b r).nV} {q : PV x C b × ℕ × List Bool} :
    q ∈ inA (vpOf t) (emb hb hr a) ↔
      ∃ w, ∃ kk : Fin (KmaxG x + 1), (cpE hb hr t w).ptr = some (emb hb hr a, kk) ∧ q = qE hb hr t w kk := by
  constructor
  · intro hq
    obtain ⟨w, kk, hp, rfl⟩ := mem_inA_E h hq
    exact ⟨w, kk, hp, rfl⟩
  · rintro ⟨w, kk, hp, rfl⟩
    obtain ⟨val, hv, -, h2⟩ := vAt_E h w
    exact mem_inA.2 ⟨emb hb hr w, val, hv, kk, by rw [h2]; exact hp, by rw [h2]⟩

/-- The stored records on `S_{emb a}` are genuine. -/
lemma genW_E (h : OSet hb hr t) (a : Fin (CG b r).nV) :
    GenW hb hr (fE hb hr t) (TE hb hr t) (tcE hb hr t) ((AE hb hr t).S a) (cpE hb hr t a).recs := by
  intro c hc
  have hc' : emb hb hr c ∈ (cpE hb hr t a).out (emb hb hr a) := by
    rw [out_eq_S h]; simpa [AE] using hc
  rw [(good_all h a _ hc').2.1, recW_emb]

/-- The view of the stored records at `emb a`. -/
lemma view_E (h : OSet hb hr t) (a : Fin (CG b r).nV) :
    ∃ vw, viewG (cpE hb hr t a).S (cpE hb hr t a).recs = some vw ∧
      ViewAg (hb := hb) (hr := hr) (𝔣 := fE hb hr t) (T := TE hb hr t) ((AE hb hr t).S a) vw := by
  obtain ⟨vw, hvw, hag⟩ := view_ag' (codesE h) (fun e he => copy_TOf _ he) (genW_E h a)
  exact ⟨vw, by rw [← sm_S h]; exact hvw, hag⟩

lemma hkey_E {S' : Finset (Fin (CG b r).nV)} {vw : ViewG x C b} {𝔣 : (CG b r).Fields}
    {T : Finset (Fin (CG b r).M1)}
    (hag : ViewAg (hb := hb) (hr := hr) (𝔣 := 𝔣) (T := T) S' vw) :
    Expo.restr (Expo.restr vw.grT (Tr.sm (embO hb hr) S')) (Tr.sm (embO hb hr) S') =
      Expo.restr (Tr.gm (embO hb hr) ((CG b r).gr T)) (Tr.sm (embO hb hr) S') := by
  rw [Batch7.Proofs.TreePart.restr_restr _ subset_rfl, hag.restrT, Tr.restr_gm]

lemma massAg_E {S' : Finset (Fin (CG b r).nV)} {vw : ViewG x C b} {𝔣 : (CG b r).Fields}
    {T : Finset (Fin (CG b r).M1)}
    (hag : ViewAg (hb := hb) (hr := hr) (𝔣 := 𝔣) (T := T) S' vw) :
    Tr.MassAg (e := embO hb hr) (frD hb hr 𝔣) vw.fr := by
  intro a; rw [hag.mass]; simp only [embO_apply]; rw [pMass_emb hb hr 𝔣 a, frD_mass]

lemma mem_XP_cuts {c' : Expo.CutRec (CG b r).nV} :
    c' ∈ (XP hb hr X).cuts ↔ Tr.cutMap (embO hb hr) c' ∈ X.cuts := by
  simp [XP, Tr.cpull]

lemma cutMap_pos (c' : Expo.CutRec (CG b r).nV) (a a' v : Fin (CG b r).nV) :
    ((Tr.cutMap (embO hb hr) c').u = emb hb hr a ∧ (Tr.cutMap (embO hb hr) c').v = emb hb hr a' ∧
      (Tr.cutMap (embO hb hr) c').hu = emb hb hr v) ↔ (c'.u = a ∧ c'.v = a' ∧ c'.hu = v) := by
  simp [Tr.cutMap, emb_eq_iff]

lemma cutMap_pos' (c' : Expo.CutRec (CG b r).nV) (a a' v : Fin (CG b r).nV) :
    ((Tr.cutMap (embO hb hr) c').u = emb hb hr a ∧ (Tr.cutMap (embO hb hr) c').v = emb hb hr a' ∧
      (Tr.cutMap (embO hb hr) c').hv = emb hb hr v) ↔ (c'.u = a ∧ c'.v = a' ∧ c'.hv = v) := by
  simp [Tr.cutMap, emb_eq_iff]

set_option maxHeartbeats 4000000 in
/-- **(A1)-(A4)** for the assembly data of a term. -/
theorem conds_E (h : OSet hb hr t) (hX : X ∈ candSetG x C b) (hE : X.E (params x).Be (DG x C)) :
    Asm.Conds (frD hb hr (fE hb hr t)) ((CG b r).gr (TE hb hr t)) 1 (params x).Be (XP hb hr X)
      (AE hb hr t) := by
  have hXc := X_eq_cmap h hX hE
  have hcutsX : ∀ cr ∈ X.cuts, ∃ c' ∈ (XP hb hr X).cuts, Tr.cutMap (embO hb hr) c' = cr := by
    intro cr hcr
    rw [← hXc] at hcr
    exact (Tr.mem_cuts_cmap _).1 hcr
  have hBe := Be_pos' x
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- format
    intro v
    have hsh := (shapeE h v).2
    refine ⟨?_, fun ha => ?_, fun p k hp => ?_⟩
    · show v ∈ univ.filter _
      simp only [mem_filter, mem_univ, true_and]; exact hsh.2.1
    · have := hsh.2.2.2.2.1 ha
      rw [← sm_S h, Tr.card_sm] at this; exact this
    · obtain ⟨kk, hp', rfl⟩ := AE_ptr.1 hp
      obtain ⟨h1, h2, -, -⟩ := hsh.2.2.2.2.2.2 _ _ hp'
      refine ⟨fun he => h1 (by rw [he]), h2, ?_⟩
      have hk : (kk : ℕ) ≤ KmaxG x := Nat.lt_succ_iff.1 kk.2
      exact (Nat.pow_le_pow_right (by norm_num) hk).trans (Nat.pow_log_le_self 2 (by omega))
  · -- (A1)
    intro v
    obtain ⟨-, nb, -, c⟩ := chkE h v
    obtain ⟨a1, a2⟩ := c.a1
    refine ⟨fun hv => ?_, fun hv => ?_⟩
    · have hv' : emb hb hr v ∈ X.hosts := Tr.cpull_hosts.1 hv
      obtain ⟨b1, b2⟩ := a1 hv'
      exact ⟨(AE_ptr_none h).2 b1, fun hh => b2 hh⟩
    · have hv' : emb hb hr v ∉ X.hosts := fun h' => hv (Tr.cpull_hosts.2 h')
      exact fun h' => a2 hv' ((AE_ptr_none h).1 h')
  · -- (A2)
    intro v hv
    obtain ⟨-, nb, -, c⟩ := chkE h v
    obtain ⟨b1, b2⟩ := c.a2 hv
    refine ⟨?_, ?_⟩
    · apply (Tr.sm_inj (e := embO hb hr)).1
      rw [sm_S h, b1, Tr.sm_singleton]; rfl
    · rw [Finset.eq_empty_iff_forall_notMem]
      intro w hw
      obtain ⟨kk, hp⟩ := AE_R.1 hw
      have := (inA_iff h).2 ⟨w, kk, hp, rfl⟩
      rw [b2] at this
      exact Finset.notMem_empty _ this
  · -- (A3)
    intro v hv
    obtain ⟨-, nb, -, c⟩ := chkE h v
    obtain ⟨dec, hdec, -, -, hdisj, hnot, hS, vw, hvw, htree, hlc, hfr, hmass⟩ := c.c6 hv
    have hq : ∀ w (kk : Fin (KmaxG x + 1)), (cpE hb hr t w).ptr = some (emb hb hr v, kk) →
        qE hb hr t w kk ∈ inA (vpOf t) (emb hb hr v) ∧
          dec (qE hb hr t w kk) = ((cpE hb hr t w).out (emb hb hr w), (cpE hb hr t w).recs) := by
      intro w kk hp
      have hm := (inA_iff h).2 ⟨w, kk, hp, rfl⟩
      refine ⟨hm, ?_⟩
      have h1 := hdec _ hm
      rw [decNode_sender h (good_all h w)] at h1
      exact (Option.some.inj h1).symm
    obtain ⟨vw', hvw', hag⟩ := view_E h v
    rw [hvw] at hvw'
    cases hvw'
    have hkey := hkey_E hag
    have hMA := massAg_E hag
    have hS' := sm_S h v
    have hbi : (inA (vpOf t) (emb hb hr v)).biUnion (fun q => (dec q).1) =
        Tr.sm (embO hb hr) (((AE hb hr t).R v).biUnion (AE hb hr t).out) := by
      ext z
      simp only [mem_biUnion, Tr.sm, mem_map, RelEmbedding.coe_toEmbedding, embO_apply]
      constructor
      · rintro ⟨q, hqm, hz⟩
        obtain ⟨w, kk, hp, rfl⟩ := (inA_iff h).1 hqm
        rw [(hq w kk hp).2, ← sm_out h] at hz
        obtain ⟨a, ha, rfl⟩ := Tr.mem_sm'.1 hz
        exact ⟨a, ⟨w, AE_R.2 ⟨kk, hp⟩, ha⟩, rfl⟩
      · rintro ⟨a, ⟨w, hw, ha⟩, rfl⟩
        obtain ⟨kk, hp⟩ := AE_R.1 hw
        refine ⟨_, (hq w kk hp).1, ?_⟩
        rw [(hq w kk hp).2, ← sm_out h]
        exact Tr.mem_sm.2 ha
    have him : (inA (vpOf t) (emb hb hr v)).image (fun q => (dec q).1) =
        ((AE hb hr t).R v).image fun w => Tr.sm (embO hb hr) ((AE hb hr t).out w) := by
      ext Y
      simp only [mem_image]
      constructor
      · rintro ⟨q, hqm, rfl⟩
        obtain ⟨w, kk, hp, rfl⟩ := (inA_iff h).1 hqm
        exact ⟨w, AE_R.2 ⟨kk, hp⟩, by rw [(hq w kk hp).2, sm_out h]⟩
      · rintro ⟨w, hw, rfl⟩
        obtain ⟨kk, hp⟩ := AE_R.1 hw
        exact ⟨_, (hq w kk hp).1, by rw [(hq w kk hp).2, sm_out h]⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro w hw w' hw' hne
      obtain ⟨kk, hp⟩ := AE_R.1 hw
      obtain ⟨kk', hp'⟩ := AE_R.1 hw'
      have := hdisj _ (hq w kk hp).1 _ (hq w' kk' hp').1 (fun he => hne ((emb_eq_iff (hb := hb) (hr := hr)).1 he))
      rw [(hq w kk hp).2, (hq w' kk' hp').2] at this
      simp only at this
      rw [← sm_out h, ← sm_out h] at this
      exact (Finset.disjoint_map _).1 this
    · intro w hw
      obtain ⟨kk, hp⟩ := AE_R.1 hw
      have := hnot _ (hq w kk hp).1
      rw [(hq w kk hp).2] at this
      simp only at this
      rw [← sm_out h] at this
      exact fun h' => this (Tr.mem_sm.2 h')
    · apply (Tr.sm_inj (e := embO hb hr)).1
      rw [hS', hS, hbi]
      show _ = Finset.map _ (insert _ _)
      rw [Finset.map_insert]; rfl
    · rw [← hS'] at htree
      rw [Batch7.Proofs.TreePart.isTreeOn_congr hkey, Tr.isTreeOn_sm] at htree
      exact htree
    · rw [← hS'] at hlc
      rw [Batch7.Proofs.TreePart.isLC_congr rfl hkey subset_rfl,
        show emb hb hr v = embO hb hr v from rfl, Tr.isLC_sm hMA] at hlc
      exact hlc
    · rw [← hS'] at hfr
      rw [Batch7.Proofs.TreePart.fr_congr rfl hkey, Tr.fr_sm hMA, him] at hfr
      apply Set.image_injective.2 (fun Y Y' (hY : Tr.sm (embO hb hr) Y = Tr.sm (embO hb hr) Y') =>
        (Tr.sm_inj (e := embO hb hr)).1 hY)
      rw [hfr]
      ext Z
      simp only [Set.mem_image, mem_coe, mem_insert, mem_image]
      constructor
      · rintro (rfl | ⟨w, hw, rfl⟩)
        · exact ⟨{v}, Or.inl rfl, by rw [Tr.sm_singleton]; rfl⟩
        · exact ⟨(AE hb hr t).out w, Or.inr ⟨w, hw, rfl⟩, rfl⟩
      · rintro ⟨Y', h1 | ⟨w, hw, rfl⟩, rfl⟩
        · left; rw [h1, Tr.sm_singleton]; rfl
        · right; exact ⟨w, hw, rfl⟩
    · intro w k hp
      obtain ⟨kk, hp', rfl⟩ := AE_ptr.1 hp
      have := hmass _ (hq w kk hp').1
      simp only at this
      rw [← hS', massG_sm] at this
      exact this
  · -- (A4)
    intro v hv
    have hv' : emb hb hr v ∈ X.hosts := Tr.cpull_hosts.1 hv
    obtain ⟨-, nb, -, c⟩ := chkE h v
    obtain ⟨vw', hvw', hag⟩ := view_E h v
    obtain ⟨vw0, hvw, hm, hex, hreach, hcut, hprio, -⟩ := c.c7 hv'
    have hP : (cpE hb hr t v).out (emb hb hr v) = Tr.sm (embO hb hr) ((AE hb hr t).S v) := by
      rw [out_eq_S h, sm_S h]
    rw [hP, sm_S h, hvw'] at hvw
    have hvv : vw' = vw0 := Option.some.inj hvw
    subst hvv
    rw [AE_out h]
    rw [hP] at hm hex hreach hcut hprio
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← massG_sm]; exact hm
    · intro he
      apply (Tr.sm_inj (e := embO hb hr)).1
      rw [hex he, Tr.sm_singleton]; rfl
    · intro a ha a' ha'
      have := hreach _ (Tr.mem_sm.2 ha) _ (Tr.mem_sm.2 ha')
      rw [hag.restrT] at this
      exact Tr.reach_gm.1 this
    · intro a a'
      have e1 : (((CG b r).gr (TE hb hr t)).Adj a a' ∧ a ∈ (AE hb hr t).S v ∧ a' ∉ (AE hb hr t).S v) ↔
          (vw'.grT.Adj (emb hb hr a) (emb hb hr a') ∧ emb hb hr a ∈ Tr.sm (embO hb hr) ((AE hb hr t).S v) ∧
            emb hb hr a' ∉ Tr.sm (embO hb hr) ((AE hb hr t).S v)) := by
        rw [mem_smE, mem_smE]
        constructor
        · rintro ⟨h1, h2, h3⟩; exact ⟨(hag.adjT a h2 a').2 h1, h2, h3⟩
        · rintro ⟨h1, h2, h3⟩; exact ⟨(hag.adjT a h2 a').1 h1, h2, h3⟩
      rw [e1]
      constructor
      · intro hl
        obtain ⟨cr, hcr, hpos⟩ := (hcut _ _).1 hl
        obtain ⟨c', hc', rfl⟩ := hcutsX cr hcr
        refine ⟨c', hc', ?_, ?_⟩
        · rw [show c'.prio = (Tr.cutMap (embO hb hr) c').prio from rfl,
            hprio _ _ _ hcr hl.1 hl.2.1 hl.2.2 hpos, hag.prio a ((mem_smE _).1 hl.2.1) a'
              ((hag.adjT a ((mem_smE _).1 hl.2.1) a').1 hl.1)]
        · rcases hpos with hpos | hpos
          · exact Or.inl ((cutMap_pos c' a a' v).1 hpos)
          · exact Or.inr ((cutMap_pos' c' a' a v).1 hpos)
      · rintro ⟨c', hc', -, hpos⟩
        refine (hcut _ _).2 ⟨_, mem_XP_cuts.1 hc', ?_⟩
        rcases hpos with hpos | hpos
        · exact Or.inl ((cutMap_pos c' a a' v).2 hpos)
        · exact Or.inr ((cutMap_pos' c' a' a v).2 hpos)
  · -- (A4), cut records
    intro v hv c' hc'
    have hv' : emb hb hr v ∈ X.hosts := Tr.cpull_hosts.1 hv
    obtain ⟨-, nb, -, c⟩ := chkE h v
    obtain ⟨vw', hvw', hag⟩ := view_E h v
    obtain ⟨vw0, hvw, -, -, -, hcut, hprio, -⟩ := c.c7 hv'
    have hP : (cpE hb hr t v).out (emb hb hr v) = Tr.sm (embO hb hr) ((AE hb hr t).S v) := by
      rw [out_eq_S h, sm_S h]
    rw [hP, sm_S h, hvw'] at hvw
    have hvv : vw' = vw0 := Option.some.inj hvw
    subst hvv
    rw [AE_out h]
    rw [hP] at hcut hprio
    have hcr := mem_XP_cuts.1 hc'
    refine ⟨fun hu => ?_, fun hu => ?_⟩
    · have hpos : (Tr.cutMap (embO hb hr) c').u = emb hb hr c'.u ∧
          (Tr.cutMap (embO hb hr) c').v = emb hb hr c'.v ∧ (Tr.cutMap (embO hb hr) c').hu = emb hb hr v :=
        (cutMap_pos c' _ _ _).2 ⟨rfl, rfl, hu⟩
      obtain ⟨h1, h2, h3⟩ := (hcut _ _).2 ⟨_, hcr, Or.inl hpos⟩
      have h2' := (mem_smE _).1 h2
      have hadj := (hag.adjT _ h2' _).1 h1
      refine ⟨hadj, h2', fun h' => h3 ((mem_smE _).2 h'), ?_⟩
      rw [show c'.prio = (Tr.cutMap (embO hb hr) c').prio from rfl,
        hprio _ _ _ hcr h1 h2 h3 (Or.inl hpos), hag.prio _ h2' _ hadj]
    · have hpos : (Tr.cutMap (embO hb hr) c').u = emb hb hr c'.u ∧
          (Tr.cutMap (embO hb hr) c').v = emb hb hr c'.v ∧ (Tr.cutMap (embO hb hr) c').hv = emb hb hr v :=
        (cutMap_pos' c' _ _ _).2 ⟨rfl, rfl, hu⟩
      obtain ⟨h1, h2, h3⟩ := (hcut (emb hb hr c'.v) (emb hb hr c'.u)).2 ⟨_, hcr, Or.inr hpos⟩
      have h2' := (mem_smE _).1 h2
      have hadj := (hag.adjT _ h2' _).1 h1
      refine ⟨hadj.symm, h2', fun h' => h3 ((mem_smE _).2 h'), ?_⟩
      rw [show c'.prio = (Tr.cutMap (embO hb hr) c').prio from rfl,
        hprio _ _ _ hcr h1 h2 h3 (Or.inr hpos), hag.prio _ h2' _ hadj, Sym2.eq_swap]

end

end PaperII.Batch8.G.BijG

#print axioms PaperII.Batch8.G.BijG.conds_E
