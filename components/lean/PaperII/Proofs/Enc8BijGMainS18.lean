import PaperII.Proofs.Enc8BijGMainS17
import PaperII.Proofs.Enc8BijGMainO01

/-! `enc:bijection` (Part G), vertex part: **the vertex checks at the task cells of the encoded
term.** For the term of `ℒ_{𝔟,F,𝔛}` with the trial encoding of a trial term of record `𝔯` and the
encoded vertex part `vpD` (with `𝔛 = XN 𝔣 T`), `VertChk` holds at every task cell
(`vertChk_vpD`): the present vertices are the embedded ones, so (G0) holds (anchors are embedded;
an issuer's port is embedded exactly if its other end is read on the slots of `𝔯`, `item_host`,
`emb_of_otherEnd`; any other hosted port exactly if it receives the *edge* payload of its arc;
pointers, hosts and terminals name embedded vertices; a vertex outside the image receives no
assembly payload), and at a present vertex (C1), (C2) (`primD_checks12`) and (C5)-(C7)
(`vchecks567_vpD`) hold. -/

set_option linter.unusedSimpArgs false

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch5.Enc PaperII.Batch6 Enc8PotEmbed Enc8CopyGraph

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)} {r : ORec (keyData x C) (params x)}
  {S : List (Row (keyData x C))}
  {hb : b ∈ extBranches (keyData x C) (params x)} {hr : r ∈ recs (P := params x) b}
  {𝔣 : (CG b r).Fields} {T : Finset (Fin (CG b r).M1)}
  {tc : (e : Fin (CG b r).M1) → e ∉ T → Codes.Code}

lemma hosted_of_emb2 {y : Fin (CG b r).nV} (h : pKind (emb hb hr y) = 2) :
    (keyData x C).n ≤ (y : ℕ) ∧ (keyData x C).r' ≤ ((y : ℕ) - (keyData x C).n) / 2 := by
  have := pKind_emb hb hr y
  split_ifs at this with h1 h2 <;> omega

lemma kind02 (z : PV x C b) (hk : pKind z ≠ 1) : pKind z = 0 ∨ pKind z = 2 := by
  rcases Enc8PayloadG.mem_Vpot_cases (Enc8PayloadG.pcode_spec z).1 with ⟨_, -, he⟩ | ⟨_, -, he⟩ |
      ⟨_, -, _, -, _, _, _, -, -, -, he⟩ <;> rw [Enc8PayloadG.pKind_eq, he] at hk ⊢ <;> simp_all

lemma emb_of_XN_hosts {z : PV x C b} (h : z ∈ (XN hb hr 𝔣 T).hosts) : ∃ y, emb hb hr y = z := by
  have h' : z ∈ Tr.sm (embO hb hr) (extD hb hr 𝔣 T).hosts := h
  obtain ⟨a, -, rfl⟩ := Tr.mem_sm'.1 h'
  exact ⟨a, rfl⟩

lemma emb_of_XN_terms {z : PV x C b} (h : z ∈ (XN hb hr 𝔣 T).terms) : ∃ y, emb hb hr y = z := by
  have hcu : (XN hb hr 𝔣 T).cuts = (XG hb hr 𝔣 T).cuts := rfl
  have h' : z ∈ (XG hb hr 𝔣 T).terms := by
    unfold Expo.Cand.terms at h ⊢; rw [hcu] at h; exact h
  unfold XG at h'
  rw [Tr.terms_cmap] at h'
  obtain ⟨a, -, rfl⟩ := Tr.mem_sm'.1 h'
  exact ⟨a, rfl⟩

variable (hb) in
/-- The term of `ℒ_{𝔟,F,𝔛}` of a trial term and the encoded vertex part. -/
abbrev tD (𝔣 : (CG b r).Fields) (T : Finset (Fin (CG b r).M1))
    (tc : (e : Fin (CG b r).M1) → e ∉ T → Codes.Code) (hr : r ∈ recs (P := params x) b)
    (τ' : TrialTerm (keyData x C) (params x) S) : (Lsys b S (XN hb hr 𝔣 T)).Term :=
  asmM (XN hb hr 𝔣 T) (encT b hb τ') (vpD hb hr 𝔣 T tc)

set_option maxHeartbeats 4000000 in
/-- **`VertChk` at the task cells of the encoded term.** -/
theorem vertChk_vpD (hc : CodesOK T tc) (hT : T ∈ CopyData.STC (CG b r))
    (hpcons : CopyData.PinCons 𝔣 T) (hA : 𝔣.Allowed) (hD : 𝔣.Dir)
    (hvv : ∀ e (h : e ∉ T),
      (tc e h).check (wNu (keyData x C) (params x)) (nuPot x C b r 𝔣 T e ((CG b r).ends e).1) ∧
      (tc e h).check (wNu (keyData x C) (params x)) (nuPot x C b r 𝔣 T e ((CG b r).ends e).2))
    {τ' : TrialTerm (keyData x C) (params x) S} (hτ : τ'.r = r) (v : Fin (keyData x C).n) :
    let t := tD hb 𝔣 T tc hr τ'
    VertChk b S.length (XN hb hr 𝔣 T) v (t (.inl v)).1 (t (.inl v)).2 (rcvM t (.inl v)) := by
  intro t
  have hCS := cSh_of (hb := hb) (hr := hr) (𝔣 := 𝔣) (tc := tc) hT
  have hPres : ∀ w, Pres hb hr (vsD hb hr 𝔣 T tc w) := fun w => pres_vsD hc hCS w
  have hvs : ∀ w, (t (.inl w)).2 = vsD hb hr 𝔣 T tc w := fun w => rfl
  have hsl : ∀ w, (coresM t w).sl = fun i => r i w := fun w => by
    show (fun i => τ'.r i w) = _; rw [hτ]
  have hsl' : (t (.inl v)).1.sl = fun i => r i v := hsl v
  have hvp : vpOf t = vpD hb hr 𝔣 T tc := rfl
  dsimp only [VertChk]
  rw [hvs v, hsl']
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (G0) anchors
    intro z h0
    obtain ⟨y, -, hy⟩ := emb_of_kind0 hb hr h0
    exact (hPres v z).2 ⟨y, hy⟩
  · -- (G0) hosted ports
    intro z h2
    have hpz : ((vsD hb hr 𝔣 T tc v z).isSome ↔ ((IsIssuerPort z.1 ∧
        (otherEnd (b := b) (fun i => r i v) z.1).isSome) ∨
        (¬ IsIssuerPort z.1 ∧ (rcET v (t (.inl v)).2 (coresM t v).sl (rcvM t (.inl v)) z).isSome))) → _ :=
      fun h => by rw [hvs v, hsl v] at h; exact h
    apply hpz
    rw [rcE_task, hvp, hPres v z]
    have hzv : pTask z.1 = v := z.2.1
    by_cases hI : IsIssuerPort z.1
    · simp only [hI, true_and, not_true_eq_false, false_and, or_false]
      constructor
      · rintro ⟨y, hy⟩
        have hk : pKind (emb hb hr y) = 2 := by rw [hy]; exact hI.1
        obtain ⟨h1, h2'⟩ := hosted_of_emb2 hk
        have := item_host hb hr h1 h2'
        rw [hy, if_pos hI, ← pTask_emb hb hr y, hy, hzv] at this
        unfold otherPort at this
        cases ho : otherEnd (b := b) (fun i => r i v) z.1 with
        | none => rw [ho] at this; simp at this
        | some w => rfl
      · intro ho
        have ho' : (otherEnd (b := b) (fun i => r i (pTask z.1)) z.1).isSome := by rw [hzv]; exact ho
        exact emb_of_otherEnd hb hr hI ho'
    · simp only [hI, false_and, not_false_eq_true, true_and, false_or]
      have hinc : incSlot z.1 = some .item := by unfold incSlot; rw [if_pos (Or.inr ⟨h2, hI⟩)]
      have hk1 : pKind z.1 ≠ 1 := by omega
      unfold edgeIn
      rw [hinc]
      simp only [if_neg hk1]
      constructor
      · rintro ⟨y, hy⟩
        obtain ⟨h1, h2'⟩ := hosted_of_emb2 (hb := hb) (hr := hr) (by rw [hy]; exact h2)
        have hiy := item_host hb hr h1 h2'
        rw [hy, if_neg hI] at hiy
        rw [hiy, Option.bind_some]
        set y0 := CG.mate (CG b r) y
        have hm := mate_val (r := r) h1
        have m1 : (keyData x C).n ≤ (y0 : ℕ) := by rw [hm]; split_ifs <;> omega
        have m2 : (keyData x C).r' ≤ ((y0 : ℕ) - (keyData x C).n) / 2 := by rw [hm]; split_ifs <;> omega
        have hI0 : IsIssuerPort (emb hb hr y0) := by
          have := (iss_mate hb hr h1 h2').not
          rw [hy, not_not] at this
          exact this.1 hI
        have hio := item_host hb hr m1 m2
        rw [if_pos hI0, mate_mate h1, ← pTask_emb hb hr y0, hy] at hio
        obtain ⟨val, hval, -⟩ := vAt_vpD_emb hc hT y0 (𝔣 := 𝔣) (tc := tc)
        rw [hval, Option.bind_some, hsl, hio, if_pos rfl]
        rfl
      · intro hs
        obtain ⟨pl, hpl⟩ := Option.isSome_iff_exists.1 hs
        rw [Option.bind_eq_some_iff] at hpl
        obtain ⟨z0, hz0, hpl⟩ := hpl
        rw [Option.bind_eq_some_iff] at hpl
        obtain ⟨val, -, hpl⟩ := hpl
        split_ifs at hpl with hop
        have hI0 : IsIssuerPort z0 := issuerOf_iss hz0
        rw [hsl] at hop
        have hoe : (otherEnd (b := b) (fun i => r i (pTask z0)) z0).isSome := by
          unfold otherPort at hop
          cases ho : otherEnd (b := b) (fun i => r i (pTask z0)) z0 with
          | none => rw [ho] at hop; simp at hop
          | some _ => rfl
        obtain ⟨y0, hy0⟩ := emb_of_otherEnd hb hr hI0 hoe
        obtain ⟨h1, h2'⟩ := hosted_of_emb2 (hb := hb) (hr := hr) (by rw [hy0]; exact hI0.1)
        have := item_host hb hr h1 h2'
        rw [hy0, if_pos hI0, ← pTask_emb hb hr y0, hy0, hop] at this
        exact ⟨_, (Option.some.inj this).symm⟩
  · -- (G0) the issuer's port names an existing port
    intro z hI hs
    obtain ⟨y, hy⟩ := (hPres v z).1 hs
    have hk : pKind (emb hb hr y) = 2 := by rw [hy]; exact hI.1
    obtain ⟨h1, h2'⟩ := hosted_of_emb2 hk
    have := item_host hb hr h1 h2'
    rw [hy, if_pos hI, ← pTask_emb hb hr y, hy, z.2.1] at this
    rw [this]; rfl
  · -- (G0) an absent vertex receives no assembly payload
    intro z hz
    have e2 := rcA_task t v z
    rw [hvs v] at e2
    refine (Eq.trans ?_ e2).trans ?_
    · rfl
    · rw [hvp, Finset.eq_empty_iff_forall_notMem]
      intro m hm
      obtain ⟨y, -, hy, -⟩ := (mem_inA_vpD hc hT z.1 m).1 hm
      have := (hPres v z).2 ⟨y, hy⟩
      rw [hz] at this
      exact absurd this (by simp)
  · -- (G0) pointers inside the cell name present vertices
    intro z val hval p kk hp h
    obtain ⟨y, -, hw⟩ := vsD_some hval
    rw [hw] at hp
    obtain ⟨q, -, hq⟩ := (ptr_compD hT y).1 hp
    exact (hPres v ⟨p, h⟩).2 ⟨q, hq⟩
  · -- (G0) hosts and terminals are present
    intro z hz
    rcases hz with hz | hz
    · exact (hPres v z).2 (emb_of_XN_hosts hz)
    · exact (hPres v z).2 (emb_of_XN_terms hz)
  · -- (C1), (C2), (C5)-(C7)
    intro z val hval
    obtain ⟨y, hy, hw⟩ := vsD_some hval
    have hp1 : val.1.1 = primD hb hr 𝔣 T tc y := by rw [hw]
    have hp2 : val.1.2 = compD hb hr 𝔣 T tc y := by rw [hw]
    have hzk : pKind z.1 ≠ 1 := z.2.2
    have hyv : (CG b r).task y = v := by rw [← pTask_emb hb hr y, hy]; exact z.2.1
    refine ⟨by rw [hp1, ← hy]; exact primD_checks12 hb hr hc hA hD y, ?_⟩
    have c567 := vchecks567_vpD hc hT hpcons hvv (coresM t) hsl y
      (nbT (fun i => r i v) (vsD hb hr 𝔣 T tc v) (emb hb hr y))
      (fun s _ => nbT_eq hb hr (hPres v) hyv (by rw [hy]; exact hzk) s)
    have e1 := rcE_task t v z
    have e2 := rcA_task t v z
    rw [hvs v, hsl v] at e1
    rw [hvs v] at e2
    rw [hp1, hp2]
    rw [hy] at c567
    rw [hvp] at e1 e2
    rw [← e1, ← e2] at c567
    exact c567

end

end PaperII.Batch8.G.BijG

#print axioms PaperII.Batch8.G.BijG.vertChk_vpD
