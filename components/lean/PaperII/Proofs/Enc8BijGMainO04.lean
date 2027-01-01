import PaperII.Proofs.Enc8BijGMainO03

/-! `enc:bijection` (Part G), vertex part, onto: **the checks at the embedded vertices.** In a term of
`ℒ_{𝔟,F,𝔛}` passing the vertex checks whose task cores hold the slots of `𝔯` and whose present
vertices are the embedded ones, every vertex `emb y` of `Γ(𝔟,𝔯)` has a local value (at its task cell,
or the value of its port cell), and this value passes (C1), (C2) and (C5)-(C7) with the neighbours
of `y` in `Γ(𝔟,𝔯)` at the slots (`nbT_eq`, `nbP_eq`, the *copy* payload of the task cell received at
the last permanent port), the incoming *edge* payload `edgeIn` and the assembly payloads `inA`
(`chk_emb`). -/

set_option linter.unusedSimpArgs false

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch5.Enc PaperII.Batch6 Enc8PotEmbed Enc8CopyGraph

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)} {r : ORec (keyData x C) (params x)}
  {S : List (Row (keyData x C))} {X : Expo.Cand (nPV x C b)}

variable {hb : b ∈ extBranches (keyData x C) (params x)} {hr : r ∈ recs (P := params x) b}

/-- Two permanent ports with the same index are equal. -/
lemma perm_unique {z z' : PV x C b} (hk : pKind z = 1) (hk' : pKind z' = 1) (ha : pA z = pA z') : z = z' := by
  have key : ∀ w : PV x C b, pKind w = 1 → pkey w = [1, pA w, 0, 0, 0, 0, 0] := by
    intro w hw
    rcases Enc8PayloadG.mem_Vpot_cases (Enc8PayloadG.pcode_spec w).1 with ⟨v, -, he⟩ | ⟨p, -, he⟩ |
      ⟨i, -, ρ, -, y, w', k, -, -, -, he⟩
    · have := Enc8PayloadG.pKind_eq w; rw [he] at this; omega
    · rw [pkey_eq_potKey, he, Enc8PayloadG.pA_eq, he]; simp [potKey]
    · have := Enc8PayloadG.pKind_eq w; rw [he] at this; omega
  exact Enc8PayloadG.pkey_inj (by rw [key z hk, key z' hk', ha])

lemma vAt_perm (vp : VP b) {z : PV x C b} (hk : pKind z = 1) (h' : pA z < 2 * (keyData x C).r') :
    vAt vp z = some (vp.2.1 ⟨pA z, h'⟩ (atP z hk h')) := by
  unfold vAt; rw [dif_neg (by omega), dif_pos h']; rfl

/-- The *copy* payload received at the port cell of the last permanent port of a task. -/
lemma rcv_copy (t : (Lsys b S X).Term) {v : Fin (keyData x C).n} {z : PV x C b} (hk : pKind z = 1)
    (h' : pA z < 2 * (keyData x C).r') (hl : (permOf b v).getLast? = some z) :
    rcvM t (.inr (.inl ⟨pA z, h'⟩)) (.copy v) = some (copyPay ((t (.inl v)).2)) := by
  have hlp : lastPerm b v = .inl ⟨pA z, h'⟩ := by unfold lastPerm; rw [hl]; simp only; rw [dif_pos h']
  rw [rcvM_eq]
  have hne : permOf b v ≠ [] := by intro h; rw [h] at hl; cases hl
  have hrcv : (rcvR (.copy v) : GCell x C b S.length) = .inr (.inl ⟨pA z, h'⟩) := by
    show (match lastPerm b v with | .inl q => (.inr (.inl q) : GCell x C b S.length) | .inr _ => .inl v) = _
    rw [hlp]
  rw [if_pos ⟨⟨hne, by rw [hrcv]; simp [sndR]⟩, hrcv⟩]
  rfl

set_option maxHeartbeats 2000000 in
/-- **The checks at an embedded vertex.** -/
theorem chk_emb {t : (Lsys b S X).Term} (hsl : ∀ v, (coresM t v).sl = fun i => r i v)
    (hP : ∀ v, Pres hb hr ((t (.inl v)).2)) (hV : VOk X t) (y : Fin (CG b r).nV) :
    ∃ val : VValG b (emb hb hr y), vAt (vpOf t) (emb hb hr y) = some val ∧
      VChecks12G b (emb hb hr y) val.1.1 ∧
      ∃ nb : ESlot → Option (PV x C b), (∀ s ∈ slotsOf b (emb hb hr y), nb s = nbE hb hr y s) ∧
        VChecks567G b X (emb hb hr y) val.1.1 val.1.2 nb (edgeIn (vpOf t) (coresM t) (emb hb hr y))
          (inA (vpOf t) (emb hb hr y)) := by
  by_cases hk : pKind (emb hb hr y) = 1
  · -- a permanent port: the checks of its port cell
    have hkind := pKind_emb hb hr y
    have h1 : (keyData x C).n ≤ (y : ℕ) := by by_contra h; rw [if_pos (by omega)] at hkind; omega
    have h2 : ((y : ℕ) - (keyData x C).n) / 2 < (keyData x C).r' := by
      by_contra h; rw [if_neg (by omega), if_neg h] at hkind; omega
    have hpa := (pKind_emb_perm hb hr h1 h2).2
    have h' : pA (emb hb hr y) < 2 * (keyData x C).r' := by rw [hpa]; omega
    set q : Fin (2 * (keyData x C).r') := ⟨pA (emb hb hr y), h'⟩ with hq
    have hc := hV.2.1 q
    obtain ⟨zz, hpv, hzz⟩ := portV_eq (b := b) hk (q := (q : ℕ)) rfl
    have hza : zz = atP _ hk h' := Subtype.ext hzz
    rw [hza] at hpv
    simp only [ChkM] at hc
    rw [hpv] at hc
    obtain ⟨c12, c567⟩ := hc
    refine ⟨(t (.inr (.inl q)) : PX b q) (atP _ hk h'), vAt_perm (vpOf t) hk h', c12, ?_⟩
    set v := (CG b r).task y with hv
    have htk : pTask (emb hb hr y) = v := pTask_emb hb hr y
    refine ⟨nbP (emb hb hr y) (rcvM t (.inr (.inl q)) (.copy (pTask (emb hb hr y)))), fun s hs => ?_, ?_⟩
    · rw [← nbP_eq hb hr h1 h2 hv.symm (hP v) s hs]
      cases s with
      | nextC =>
        simp only [nbP]
        split_ifs with hl
        · rw [htk] at hl ⊢; rw [rcv_copy t hk h' hl]
        · rfl
      | _ => rfl
    · have e1 := rcE_port t q (atP _ hk h')
      have e2 := rcA_port t q (atP _ hk h')
      change VChecks567G b X (emb hb hr y) _ _ _ (rcEP q (rcvM t (.inr (.inl q)))) _ at c567
      rw [e1, e2] at c567
      exact c567
  · -- a vertex of a task cell
    set v := pTask (emb hb hr y) with hv
    let z : AtTask b v := ⟨emb hb hr y, rfl, hk⟩
    have hpres : ((t (.inl v)).2 z).isSome := (hP v z).2 ⟨y, rfl⟩
    obtain ⟨val, hval⟩ := Option.isSome_iff_exists.1 hpres
    obtain ⟨-, -, -, -, -, -, g7⟩ := hV.1 v
    have hg := g7 z val hval
    refine ⟨val, by rw [vAt_vpOf_task t hk]; exact hval, hg.1, nbT (coresM t v).sl ((t (.inl v)).2) (emb hb hr y),
      fun s _ => ?_, ?_⟩
    · rw [hsl v]
      exact nbT_eq hb hr (hP v) (by rw [← pTask_emb hb hr y]) hk s
    · have c567 : VChecks567G b X (emb hb hr y) val.1.1 val.1.2 (nbT (coresM t v).sl ((t (.inl v)).2) (emb hb hr y))
          (rcET v (t (.inl v)).2 (coresM t v).sl (rcvM t (.inl v)) z)
          (rcAext b (rcvM t (.inl v)) z.1 ∪ ((univ : Finset (Fin (KmaxG x + 1) × AtTask b v)).filter fun q =>
            ∃ val, (t (.inl v)).2 q.2 = some val ∧ val.1.2.ptr = some (z.1, q.1)).image (fun q =>
              (q.2.1, (q.1 : ℕ), match (t (.inl v)).2 q.2 with
                | some val => nodeWordG b q.2.1 (val.1.2.out q.2.1) val.1.2.recs
                | none => []))) := hg.2
      rw [rcE_task] at c567
      convert c567 using 1
      exact (rcA_task t v z).symm

end

end PaperII.Batch8.G.BijG

#print axioms PaperII.Batch8.G.BijG.chk_emb
