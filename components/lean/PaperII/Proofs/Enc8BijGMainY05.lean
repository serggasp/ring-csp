import PaperII.Proofs.Enc8BijGMainY04

/-! `enc:bijection` (Part G), vertex part: **the received edge payloads.** In every term of
`ℒ_{𝔟,F,𝔛}`, the *edge* payload that a vertex `z` reads for its incoming edge (`rcET` at a task
cell, as in `VertChk`; `rcEP` at a port cell, as in `ChkM`) is `edgeIn`: the item payload of the
issuer's port of its arc, if that port is present and names `z` on the slots of its task (a hosted
port), the item payload of the even port of its test pair (an odd permanent port), and the dummy
payload of the anchor `v - 1` (an anchor `v > 0`). -/

set_option linter.unusedSimpArgs false

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch5.Enc PaperII.Batch6 Enc8PotEmbed Enc8CopyGraph

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)}

/-- The *edge* payload read by the vertex `z` of the task cell `δ_v` (as in `VertChk`). -/
def rcET (v : Fin (keyData x C).n) (vs : VS b v) (sl : Slots x C) {m : ℕ}
    (rd : RL x C b m → Option (List Bool)) (z : AtTask b v) : Option (List Bool) :=
  match incSlot z.1 with
  | some .item => (issuerOf z.1).bind fun z0 =>
      if h0 : pTask z0 = v ∧ pKind z0 ≠ 1 then (vs ⟨z0, h0⟩).bind fun val =>
        if otherPort sl z0 = some z.1 then some (payWordG .item val.1.1.own) else none
      else rd (.edgeH z0 z.1)
  | some .dumL => if h : 0 < (v : ℕ) then rd (.dummy ⟨v - 1, by omega⟩) else none
  | _ => none

/-- The *edge* payload read by the vertex of the port cell `δ'_q` (as in `ChkM`). -/
def rcEP (q : Fin (2 * (keyData x C).r')) {m : ℕ} (rd : RL x C b m → Option (List Bool)) : Option (List Bool) :=
  if h : (q : ℕ) % 2 = 1 then rd (.edgeP ⟨q / 2, by omega⟩) else none

/-- **The incoming edge payload of `z` in a vertex part** (with the slots `cr` of the tasks). -/
def edgeIn (vp : VP b) (cr : Fin (keyData x C).n → TaskCore x C) (z : PV x C b) : Option (List Bool) :=
  match incSlot z with
  | some .item =>
    if pKind z = 1 then (pidx b [1, pA z - 1, 0, 0, 0, 0, 0]).bind fun z0 =>
      (vAt vp z0).map fun val => payWordG .item val.1.1.own
    else (issuerOf z).bind fun z0 => (vAt vp z0).bind fun val =>
      if otherPort (cr (pTask z0)).sl z0 = some z then some (payWordG .item val.1.1.own) else none
  | some .dumL => if 0 < pA z then (anchorOf (b := b) (pA z - 1)).bind fun a =>
      (vAt vp a).map fun val => payWordG .dumR val.1.1.own
    else none
  | _ => none

/-! ### Keys -/

lemma vAt_of_task (vp : VP b) {w : Fin (keyData x C).n} {a : PV x C b} (h : pTask a = w ∧ pKind a ≠ 1) :
    vAt vp a = vp.1 w ⟨a, h⟩ := vAt_task vp ⟨a, h⟩

lemma pidx_pkeyY (z : PV x C b) : pidx b (pkey z) = some z := by
  obtain ⟨z', h1, h2, -⟩ := pidx_of_mem (Enc8PayloadG.pkey_mem z)
  rw [h1, Enc8PayloadG.pkey_inj h2]

lemma payM_dummy {m : ℕ} (w : Fin (keyData x C).n) (z : TaskCore x C × VS b w) :
    payM b m (.dummy w) z = (anchorOf (b := b) w).bind fun a =>
      if h : pTask a = w ∧ pKind a ≠ 1 then (z.2 ⟨a, h⟩).map fun val => payWordG .dumR val.1.1.own
      else none := by
  rcases h : anchorOf (b := b) (w : ℕ) with _ | a <;> simp only [payM, h, Option.bind_none, Option.bind_some]

lemma anchorOf_spec {a0 : ℕ} {a : PV x C b} (h : anchorOf (b := b) a0 = some a) :
    pKind a = 0 ∧ pA a = a0 ∧ (pTask a : ℕ) = a0 := by
  have hk := (pkey_of_pidx h).1
  have h0 : pKind a = 0 := by unfold pKind; rw [hk]; rfl
  have h1 : pA a = a0 := by unfold pA; rw [hk]; rfl
  refine ⟨h0, h1, ?_⟩
  rw [Enc8PayloadG.pTask_eq (by omega)]
  unfold potTask
  rw [← Enc8PayloadG.pKind_eq, h0, if_pos rfl, ← Enc8PayloadG.pA_eq, h1]

lemma pTask_kind0 {z : PV x C b} (h : pKind z = 0) : (pTask z : ℕ) = pA z := by
  rw [Enc8PayloadG.pTask_eq (by omega)]
  unfold potTask
  rw [← Enc8PayloadG.pKind_eq, h, if_pos rfl, ← Enc8PayloadG.pA_eq]

lemma pkey_kind2 {z : PV x C b} (h : pKind z = 2) :
    pkey z = [2, (pcode z).2.1, (pcode z).2.2.1, (pcode z).2.2.2.1, (pcode z).2.2.2.2.1,
      hostSide (pcode z).2.2.1 (pcode z).2.2.2.1 (pcode z).2.2.2.2.2, (pcode z).2.2.2.2.2] := by
  have e := pkey_eq_potKey z
  have h2 : (pcode z).1 = 2 := by rw [← Enc8PayloadG.pKind_eq]; exact h
  unfold potKey at e
  rw [if_pos h2] at e
  exact e

lemma hostSide_ne {ρ y w : ℕ} (h : w ≠ y) : hostSide ρ y y ≠ hostSide ρ y w := by
  unfold hostSide; split_ifs <;> simp_all

/-- The *edge* link from the issuer's port of the arc of a hosted port that is not the issuer's
port is a potential link. -/
lemma okpot_edgeH {S : List (Row (keyData x C))} {z z0 : PV x C b} (hk : pKind z = 2)
    (hni : ¬ IsIssuerPort z) (h : issuerOf z = some z0) : OKpot S (.edgeH z0 z) := by
  have hk0 := (pkey_of_pidx h).1
  have hiss := issuerOf_iss h
  have hz := pkey_kind2 hk
  have hI : kI z = (pcode z).2.1 := by unfold kI; rw [hz]; rfl
  have hR : kR z = (pcode z).2.2.1 := by unfold kR; rw [hz]; rfl
  have hY : kY z = (pcode z).2.2.2.1 := by unfold kY; rw [hz]; rfl
  have hK : kK z = (pcode z).2.2.2.2.1 := by unfold kK; rw [hz]; rfl
  rw [hI, hR, hY, hK] at hk0
  have hni' : (pcode z).2.2.2.2.2 ≠ (pcode z).2.2.2.1 := by
    intro e; apply hni; refine ⟨hk, ?_⟩; rw [hz]; exact e.symm
  show IsIssuerPort z0 ∧ pKind z = 2 ∧ (pkey z0).take 5 = (pkey z).take 5 ∧ headSide z0 ≠ headSide z
  refine ⟨hiss, hk, ?_, ?_⟩
  · rw [hk0, hz]; unfold potKey; simp
  · have hk02 : pKind z0 = 2 := hiss.1
    unfold headSide
    rw [hk02, hk]
    have e0 : (pkey z0).getD 5 0 = hostSide (pcode z).2.2.1 (pcode z).2.2.2.1 (pcode z).2.2.2.1 := by
      rw [hk0]; unfold potKey; simp
    have e1 : (pkey z).getD 5 0 = hostSide (pcode z).2.2.1 (pcode z).2.2.2.1 (pcode z).2.2.2.2.2 := by
      rw [hz]; simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [e0, e1]
    have := hostSide_ne (ρ := (pcode z).2.2.1) hni'
    have h01 : ∀ ρ y w : ℕ, hostSide ρ y w = 0 ∨ hostSide ρ y w = 1 := by
      intro ρ y w; unfold hostSide; split_ifs <;> simp
    rcases h01 (pcode z).2.2.1 (pcode z).2.2.2.1 (pcode z).2.2.2.1 with a | a <;>
      rcases h01 (pcode z).2.2.1 (pcode z).2.2.2.1 (pcode z).2.2.2.2.2 with c | c <;>
      simp_all

/-! ### The edge payload at a task cell -/

variable {S : List (Row (keyData x C))} {X : Expo.Cand (nPV x C b)}

set_option maxHeartbeats 1000000 in
/-- **The incoming edge payload read at a task cell** is `edgeIn`. -/
theorem rcE_task (t : (Lsys b S X).Term) (v : Fin (keyData x C).n) (z : AtTask b v) :
    rcET v (t (.inl v)).2 (coresM t v).sl (rcvM t (.inl v)) z = edgeIn (vpOf t) (coresM t) z.1 := by
  obtain ⟨z, hzv, hzk⟩ := z
  unfold rcET edgeIn
  simp only
  cases hs : incSlot z with
  | none => rfl
  | some s =>
    cases s with
    | prevC => rfl
    | nextC => rfl
    | dumR => rfl
    | item =>
      simp only [if_neg hzk]
      have hk2 : pKind z = 2 ∧ ¬ IsIssuerPort z := by
        have := incSlot_cases hs
        rcases this with ⟨-, ⟨h, -⟩ | h⟩ | ⟨h, -⟩
        · exact absurd h hzk
        · exact h
        · cases h
      cases hi : issuerOf z with
      | none => rw [Option.bind_none, Option.bind_none]
      | some z0 =>
        rw [Option.bind_some, Option.bind_some]
        have hz0k : pKind z0 ≠ 1 := by rw [(issuerOf_iss hi).1]; omega
        by_cases hv : pTask z0 = v
        · rw [dif_pos ⟨hv, hz0k⟩]
          subst hv
          rw [vAt_vpOf_task t hz0k]
        · rw [dif_neg (fun h => hv h.1), rcvM_eq]
          have hok : OKm S (.edgeH z0 z) := by
            refine ⟨okpot_edgeH hk2.1 hk2.2 hi, ?_⟩
            show (.inl (pTask z) : GCell x C b S.length) ≠ .inl (pTask z0)
            rw [hzv]; intro h; exact hv (Sum.inl.inj h).symm
          rw [if_pos ⟨hok, by show (.inl (pTask z) : GCell x C b S.length) = .inl v; rw [hzv]⟩]
          show (if h : pKind z0 ≠ 1 then ((t (.inl (pTask z0))).2 ⟨z0, rfl, h⟩).bind fun val =>
            if otherPort (t (.inl (pTask z0))).1.sl z0 = some z then some (payWordG .item val.1.1.own) else none
            else none) = _
          rw [dif_pos hz0k, vAt_vpOf_task t hz0k]
          rfl
    | dumL =>
      have hk0 : pKind z = 0 ∧ 0 < pA z := by
        rcases incSlot_cases hs with ⟨h, -⟩ | ⟨-, h⟩
        · cases h
        · exact h
      have hpv : (v : ℕ) = pA z := by rw [← hzv]; exact pTask_kind0 hk0.1
      have hv0 : 0 < (v : ℕ) := by omega
      simp only [dif_pos hv0, if_pos hk0.2]
      rw [rcvM_eq]
      have hv1 : (v : ℕ) - 1 + 1 < (keyData x C).n := by omega
      have hok : OKm (b := b) S (RL.dummy (b := b) (m := S.length) ⟨(v : ℕ) - 1, by omega⟩) := by
        refine ⟨hv1, ?_⟩
        show (.inl (if h : ((v : ℕ) - 1) + 1 < (keyData x C).n then ⟨(v : ℕ) - 1 + 1, h⟩ else ⟨(v : ℕ) - 1, by omega⟩) :
          GCell x C b S.length) ≠ .inl ⟨(v : ℕ) - 1, by omega⟩
        rw [dif_pos hv1]; intro h; have := congrArg Fin.val (Sum.inl.inj h); simp at this
      have hrc : rcvR (RL.dummy (b := b) (m := S.length) ⟨(v : ℕ) - 1, by omega⟩) = .inl v := by
        show (.inl (if h : ((v : ℕ) - 1) + 1 < (keyData x C).n then ⟨(v : ℕ) - 1 + 1, h⟩ else ⟨(v : ℕ) - 1, by omega⟩) :
          GCell x C b S.length) = .inl v
        rw [dif_pos hv1]; exact congrArg Sum.inl (Fin.ext (show (v : ℕ) - 1 + 1 = v by omega))
      rw [if_pos ⟨hok, hrc⟩, ← hpv]
      refine (payM_dummy _ _).trans ?_
      cases ha : anchorOf (b := b) ((v : ℕ) - 1) with
      | none => rw [Option.bind_none, Option.bind_none]
      | some a =>
        obtain ⟨h0, -, ht⟩ := anchorOf_spec ha
        have hh : pTask a = ⟨(v : ℕ) - 1, by omega⟩ ∧ pKind a ≠ 1 := ⟨Fin.ext ht, by omega⟩
        rw [Option.bind_some, Option.bind_some, dif_pos hh, vAt_of_task (vpOf t) hh]
        rfl

set_option maxHeartbeats 1000000 in
/-- **The incoming edge payload read at a port cell** is `edgeIn`. -/
theorem rcE_port (t : (Lsys b S X).Term) (q : Fin (2 * (keyData x C).r')) (zz : AtPort b q) :
    rcEP q (rcvM t (.inr (.inl q))) = edgeIn (vpOf t) (coresM t) zz.1 := by
  obtain ⟨z, hzk, hzq⟩ := zz
  unfold rcEP edgeIn
  simp only
  have hs : incSlot z = if pA z % 2 = 1 then some .item else none := by
    unfold incSlot
    by_cases h : pA z % 2 = 1
    · rw [if_pos (Or.inl ⟨hzk, h⟩), if_pos h]
    · rw [if_neg, if_neg, if_neg h]
      · rintro ⟨h0, -⟩; omega
      · rintro (⟨-, h'⟩ | ⟨h', -⟩) <;> omega
  rw [hs]
  have hpa1 : pA z - 1 = (q : ℕ) - 1 := by rw [hzq]
  by_cases hodd : (q : ℕ) % 2 = 1
  · rw [dif_pos hodd, if_pos (by rw [hzq]; exact hodd), hpa1]
    simp only [if_pos hzk]
    rw [rcvM_eq]
    have hrc : rcvR (RL.edgeP (b := b) (m := S.length) ⟨(q : ℕ) / 2, by omega⟩) = .inr (.inl q) := by
      show (.inr (.inl ⟨2 * ((q : ℕ) / 2) + 1, by omega⟩) : GCell x C b S.length) = _
      congr 2; ext; simp only; omega
    have hok : OKm (b := b) S (.edgeP ⟨(q : ℕ) / 2, by omega⟩) := by
      refine ⟨trivial, ?_⟩
      show (.inr (.inl ⟨2 * ((q : ℕ) / 2) + 1, by omega⟩) : GCell x C b S.length) ≠
        .inr (.inl ⟨2 * ((q : ℕ) / 2), by omega⟩)
      intro h; have := congrArg Fin.val (Sum.inl.inj (Sum.inr.inj h)); simp at this
    rw [if_pos ⟨hok, hrc⟩]
    have hq1 : 2 * ((q : ℕ) / 2) = (q : ℕ) - 1 := by omega
    show ((portV (b := b) (2 * ((q : ℕ) / 2))).map fun zz =>
      payWordG .item (((t (.inr (.inl ⟨2 * ((q : ℕ) / 2), by omega⟩))) : PX b (2 * ((q : ℕ) / 2))) zz).1.1.own) = _
    have hlt : (q : ℕ) - 1 < 2 * (keyData x C).r' := by omega
    -- the even port
    unfold portV
    by_cases hex : ∃ z' : PV x C b, pKind z' = 1 ∧ pA z' = 2 * ((q : ℕ) / 2)
    · rw [dif_pos hex]
      have hz' := hex.choose_spec
      have hpid : pidx b [1, (q : ℕ) - 1, 0, 0, 0, 0, 0] = some hex.choose := by
        have e : pkey hex.choose = [1, (q : ℕ) - 1, 0, 0, 0, 0, 0] := by
          have h2 := hz'.2
          rw [pkey_kind1 hz'.1]; simp only [List.cons.injEq, and_true, true_and]; omega
        rw [← e]
        exact pidx_pkeyY _
      rw [hpid, Option.bind_some, Option.map_some]
      have hv := vAt_port (vpOf t) (q := ⟨2 * ((q : ℕ) / 2), by omega⟩) ⟨hex.choose, hz'.1, hz'.2⟩
      simp only at hv
      rw [hv]
      rfl
    · rw [dif_neg hex]
      have : pidx b [1, (q : ℕ) - 1, 0, 0, 0, 0, 0] = none := by
        cases hp : pidx b [1, (q : ℕ) - 1, 0, 0, 0, 0, 0] with
        | none => rfl
        | some z' =>
          exfalso; apply hex
          have hk' := (pkey_of_pidx hp).1
          refine ⟨z', by unfold pKind; rw [hk']; rfl, ?_⟩
          unfold pA; rw [hk']; simp only [List.getD_cons_succ, List.getD_cons_zero]; omega
      rw [this]; rfl
  · rw [dif_neg hodd, if_neg (by rw [hzq]; exact hodd)]

end

end PaperII.Batch8.G.BijG

#print axioms PaperII.Batch8.G.BijG.rcE_task
#print axioms PaperII.Batch8.G.BijG.rcE_port
