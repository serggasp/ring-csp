import PaperII.Proofs.Enc8BijGMainO04

/-! `enc:bijection` (Part G), vertex part, onto: **the records are those of the primary fields.**
In a term of `ℒ_{𝔟,F,𝔛}` passing the vertex checks whose task cores hold the slots of `𝔯` and whose
present vertices are the embedded ones, let `prE y`, `cpE y` be the primary and computed fields at
`emb y`. The incoming *edge* payload of `emb y` is the payload of the copied fields of the record
data of `(fOf, TOf, tcOf)` (`edgeIn_gen`, as `edgeIn_vpD`), so by (C5) the record of `emb y` is the
record word of these data (`rcd_true`). -/

set_option linter.unusedSimpArgs false

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch5.Enc PaperII.Batch6 Enc8PotEmbed Enc8CopyGraph

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)} {r : ORec (keyData x C) (params x)}
  {S : List (Row (keyData x C))} {X : Expo.Cand (nPV x C b)}

variable {hb : b ∈ extBranches (keyData x C) (params x)} {hr : r ∈ recs (P := params x) b}

set_option maxHeartbeats 1600000 in
/-- **The incoming edge payload of `emb y`** in any vertex part whose values at the embedded
vertices carry the designated fields of the record data. -/
theorem edgeIn_gen {𝔣 : (CG b r).Fields} {T : Finset (Fin (CG b r).M1)}
    {tc : (e : Fin (CG b r).M1) → e ∉ T → Codes.Code} (vp : VP b)
    (hvp : ∀ y, ∃ val, vAt vp (emb hb hr y) = some val ∧ val.1.1.own = (recD hb hr 𝔣 T tc y).own)
    (cr : Fin (keyData x C).n → TaskCore x C) (hcr : ∀ w, (cr w).sl = fun i => r i w)
    {y : Fin (CG b r).nV} {s : ESlot} (hs : incSlot (emb hb hr y) = some s) :
    edgeIn vp cr (emb hb hr y) =
      some (payWordG s ((recD hb hr 𝔣 T tc y).inc.getD (EI.dflt x C))) := by
  obtain ⟨y0, s0, hnb, hdes, hk, hinc⟩ := inc_eq_own hb hr hs (𝔣 := 𝔣) (T := T) (tc := tc)
  rw [hinc, Option.getD_some]
  obtain ⟨val, hval, hown⟩ := hvp y0
  have hkind := pKind_emb hb hr y
  rcases incSlot_cases hs with ⟨rfl, ⟨hk1, hodd⟩ | ⟨hk2, hni⟩⟩ | ⟨rfl, hk0, hpa⟩
  · -- an odd permanent port
    obtain ⟨hy, rfl⟩ := cnb_item hnb
    have h2 : ((y : ℕ) - (keyData x C).n) / 2 < (keyData x C).r' := by
      by_contra h2; rw [if_neg (by omega), if_neg h2] at hkind; omega
    have hp := pKind_emb_perm hb hr hy h2
    have hm := mate_val (r := r) hy
    have hodd' : ((y : ℕ) - (keyData x C).n) % 2 = 1 := by rw [hp.2] at hodd; exact hodd
    rw [if_neg (by omega)] at hm
    have m1 : (keyData x C).n ≤ ((CG.mate (CG b r) y : Fin (CG b r).nV) : ℕ) := by omega
    have m2 : (((CG.mate (CG b r) y : Fin (CG b r).nV) : ℕ) - (keyData x C).n) / 2 < (keyData x C).r' := by
      omega
    have hp' := pKind_emb_perm hb hr m1 m2
    have hpid : pidx b [1, pA (emb hb hr y) - 1, 0, 0, 0, 0, 0] =
        some (emb hb hr (CG.mate (CG b r) y)) := by
      have e : pkey (emb hb hr (CG.mate (CG b r) y)) = [1, pA (emb hb hr y) - 1, 0, 0, 0, 0, 0] := by
        rw [pkey_kind1 hp'.1, hp'.2, hp.2, hm]
        simp only [List.cons.injEq, and_true, true_and]; omega
      rw [← e]; exact pidx_pkeyY _
    unfold edgeIn
    simp only [hs, if_pos hk1, hpid, Option.bind_some, hval, Option.map_some, hown]
  · -- a hosted port that is not the issuer's port
    obtain ⟨hy, rfl⟩ := cnb_item hnb
    have h2 : (keyData x C).r' ≤ ((y : ℕ) - (keyData x C).n) / 2 := by
      by_contra h2; rw [if_neg (by omega), if_pos (by omega)] at hkind; omega
    have hih := item_host hb hr hy h2
    rw [if_neg hni] at hih
    have hm := mate_val (r := r) hy
    have m1 : (keyData x C).n ≤ ((CG.mate (CG b r) y : Fin (CG b r).nV) : ℕ) := by
      rw [hm]; split_ifs <;> omega
    have m2 : (keyData x C).r' ≤ (((CG.mate (CG b r) y : Fin (CG b r).nV) : ℕ) - (keyData x C).n) / 2 := by
      rw [hm]; split_ifs <;> omega
    have hiss : IsIssuerPort (emb hb hr (CG.mate (CG b r) y)) := issuerOf_iss hih
    have hih' := item_host hb hr m1 m2
    rw [if_pos hiss, mate_mate hy] at hih'
    have hk1 : pKind (emb hb hr y) ≠ 1 := by omega
    unfold edgeIn
    simp only [hs, if_neg hk1, hih, Option.bind_some, hval, hcr, pTask_emb, hih', if_true, hown]
  · -- an anchor `v > 0`
    have hy := (pKind_emb_eq0 hb hr y).1 hk0
    have hpa' := pA_emb_anchor hb hr hy
    have hy0 : y0 = ⟨(y : ℕ) - 1, by have := CopyData.nV_eq (CG b r); omega⟩ := by
      simp only [CG.cnb] at hnb
      rw [dif_pos (show (y : ℕ) < (CG b r).n ∧ 0 < (y : ℕ) from ⟨hy, by omega⟩)] at hnb
      exact (Option.some.inj hnb).symm
    have han := anchorOf_eq' hb hr (b := b) (r := r) (a := pA (emb hb hr y) - 1) (by omega)
    have he : (⟨pA (emb hb hr y) - 1, nV_ge_anchor _ (by omega)⟩ : Fin (CG b r).nV) = y0 := by
      rw [hy0]; apply Fin.ext; simp only; omega
    rw [he] at han
    unfold edgeIn
    simp only [hs, if_pos hpa, han, Option.bind_some, hval, Option.map_some, hown]
    exact congrArg some (payWordG_kind rfl _)

/-! ### The fields at the embedded vertices of a term -/

variable (hb hr) in
/-- The primary fields at `emb y` in a term. -/
def prE (t : (Lsys b S X).Term) (y : Fin (CG b r).nV) : PrimG x C :=
  ((vAt (vpOf t) (emb hb hr y)).map fun v => v.1.1).getD (primDflt x C)

variable (hb hr) in
/-- The computed fields at `emb y` in a term. -/
def cpE (t : (Lsys b S X).Term) (y : Fin (CG b r).nV) : CompG b :=
  ((vAt (vpOf t) (emb hb hr y)).map fun v => v.1.2).getD (compDflt (emb hb hr y))

variable {t : (Lsys b S X).Term}

/-- The setting of the onto part: the task cores hold the slots of `𝔯`, the present vertices are
the embedded ones, and the vertex checks hold. -/
structure OSet (hb : b ∈ extBranches (keyData x C) (params x)) (hr : r ∈ recs (P := params x) b)
    (t : (Lsys b S X).Term) : Prop where
  sl : ∀ v, (coresM t v).sl = fun i => r i v
  pres : ∀ v, Pres hb hr ((t (.inl v)).2)
  ok : VOk X t

lemma vAt_E (h : OSet hb hr t) (y : Fin (CG b r).nV) :
    ∃ val : VValG b (emb hb hr y), vAt (vpOf t) (emb hb hr y) = some val ∧ val.1.1 = prE hb hr t y ∧
      val.1.2 = cpE hb hr t y := by
  obtain ⟨val, hv, -⟩ := chk_emb h.sl h.pres h.ok y
  exact ⟨val, hv, by simp [prE, hv], by simp [cpE, hv]⟩

lemma shapeE (h : OSet hb hr t) (y : Fin (CG b r).nV) :
    PrimShapeG (emb hb hr y) (prE hb hr t y) ∧ CompShapeG (emb hb hr y) (cpE hb hr t y) := by
  obtain ⟨val, -, h1, h2⟩ := vAt_E h y
  rw [← h1, ← h2]; exact val.2

lemma chkE (h : OSet hb hr t) (y : Fin (CG b r).nV) :
    VChecks12G b (emb hb hr y) (prE hb hr t y) ∧
      ∃ nb : ESlot → Option (PV x C b), (∀ s ∈ slotsOf b (emb hb hr y), nb s = nbE hb hr y s) ∧
        VChecks567G b X (emb hb hr y) (prE hb hr t y) (cpE hb hr t y) nb
          (edgeIn (vpOf t) (coresM t) (emb hb hr y)) (inA (vpOf t) (emb hb hr y)) := by
  obtain ⟨val, hv, c12, nb, hnb, c567⟩ := chk_emb h.sl h.pres h.ok y
  have h1 : val.1.1 = prE hb hr t y := by simp [prE, hv]
  have h2 : val.1.2 = cpE hb hr t y := by simp [cpE, hv]
  rw [h1] at c12
  rw [h1, h2] at c567
  exact ⟨c12, nb, hnb, c567⟩

/-! ### The data read off the primary fields -/

variable (hb hr) in
/-- The fields read off a term. -/
abbrev fE (t : (Lsys b S X).Term) : (CG b r).Fields := fOf hb hr (prE hb hr t)

variable (hb hr) in
/-- The edge set read off a term. -/
abbrev TE (t : (Lsys b S X).Term) : Finset (Fin (CG b r).M1) := TOf hb hr (prE hb hr t)

variable (hb hr) in
/-- The codes read off a term. -/
abbrev tcE (t : (Lsys b S X).Term) : (e : Fin (CG b r).M1) → e ∉ TE hb hr t → Codes.Code :=
  tcOf hb hr (prE hb hr t)

lemma primE (h : OSet hb hr t) (y : Fin (CG b r).nV) :
    primD hb hr (fE hb hr t) (TE hb hr t) (tcE hb hr t) y = prE hb hr t y :=
  primD_dec (fun y => (shapeE h y).1) y

lemma codesE (h : OSet hb hr t) : CodesOK (TE hb hr t) (tcE hb hr t) :=
  codesOK_dec (fun y => (shapeE h y).1)

lemma primD_own (𝔣 : (CG b r).Fields) (T : Finset (Fin (CG b r).M1))
    (tc : (e : Fin (CG b r).M1) → e ∉ T → Codes.Code) (y : Fin (CG b r).nV) :
    (primD hb hr 𝔣 T tc y).own = (recD hb hr 𝔣 T tc y).own ∧
      (primD hb hr 𝔣 T tc y).bdm = (recD hb hr 𝔣 T tc y).bdm ∧
      (primD hb hr 𝔣 T tc y).bdp = (recD hb hr 𝔣 T tc y).bdp := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [primD]

lemma recD_nb (𝔣 : (CG b r).Fields) (T : Finset (Fin (CG b r).M1))
    (tc : (e : Fin (CG b r).M1) → e ∉ T → Codes.Code) (y : Fin (CG b r).nV) :
    (recD hb hr 𝔣 T tc y).nb = nbE hb hr y := by simp only [recD]

lemma recWordG_mk_congr {z : PV x C b} {own : EI x C} {inc : Option (EI x C)}
    {bdm bdp : Option (Fin (DG x C))} {nb : ESlot → Option (PV x C b)} {d : RecDG b z}
    (h1 : own = d.own) (h2 : inc = d.inc) (h3 : bdm = d.bdm) (h4 : bdp = d.bdp)
    (h5 : ∀ s ∈ slotsOf b z, nb s = d.nb s) : recWordG z ⟨own, inc, bdm, bdp, nb⟩ = recWordG z d :=
  recWordG_congr h1 h2 h3 h4 h5

lemma ownE' (h : OSet hb hr t) (y : Fin (CG b r).nV) :
    (prE hb hr t y).own = (recD hb hr (fE hb hr t) (TE hb hr t) (tcE hb hr t) y).own := by
  rw [← primE h y]; exact (primD_own _ _ _ y).1

/-- **The record at `emb y` is the record word of the data read off the primary fields.** -/
theorem rcd_true (h : OSet hb hr t) (y : Fin (CG b r).nV) :
    (cpE hb hr t y).rcd.toL = recW hb hr (fE hb hr t) (TE hb hr t) (tcE hb hr t) (emb hb hr y) := by
  rw [recW_emb]
  obtain ⟨-, nb, hnb, c⟩ := chkE h y
  obtain ⟨inc, hinc, hrcd⟩ := c.c5rec
  rw [hrcd]
  have hp := primE h y
  apply recWordG_mk_congr
  · exact ownE' h y
  · cases hs : incSlot (emb hb hr y) with
    | none =>
      rw [hs] at hinc
      simp only at hinc
      rw [hinc]; simp only [recD, hs]
    | some s =>
      rw [hs] at hinc
      obtain ⟨w, ei, hw, hd, rfl⟩ := hinc
      have hc := c.c5copy (by rw [hs]; simp)
      have hvp : ∀ y', ∃ val, vAt (vpOf t) (emb hb hr y') = some val ∧
          val.1.1.own = (recD hb hr (fE hb hr t) (TE hb hr t) (tcE hb hr t) y').own := by
        intro y'
        obtain ⟨val, hv, h1, -⟩ := vAt_E h y'
        exact ⟨val, hv, by rw [h1]; exact ownE' h y'⟩
      rw [edgeIn_gen (vpOf t) hvp (coresM t) h.sl hs, hw] at hc
      cases hc
      obtain ⟨y0, s0, -, hdes, hk, hinc0⟩ := inc_eq_own hb hr hs (𝔣 := fE hb hr t) (T := TE hb hr t)
        (tc := tcE hb hr t)
      rw [hinc0, Option.getD_some] at hd
      have hW : (recD hb hr (fE hb hr t) (TE hb hr t) (tcE hb hr t) y0).WF := recD_WF hb hr (codesE h) y0
      have hwf : (recD hb hr (fE hb hr t) (TE hb hr t) (tcE hb hr t) y0).own.WF s0 := by
        have := hW.1
        rw [hdes] at this
        exact this
      rw [decPayG_payWordG (incSlot_kind hs) (EI.WF_kind hk hwf)] at hd
      have hei := Option.some.inj hd
      rw [hinc0, ← hei]
  · rw [← hp]; exact (primD_own _ _ _ y).2.1
  · rw [← hp]; exact (primD_own _ _ _ y).2.2
  · intro s hs
    rw [hnb s hs, recD_nb]

end

end PaperII.Batch8.G.BijG

#print axioms PaperII.Batch8.G.BijG.edgeIn_gen
#print axioms PaperII.Batch8.G.BijG.rcd_true
