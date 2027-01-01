import PaperII.Proofs.Enc8BijGMainO01

/-! `enc:bijection` (Part G), vertex part, onto: **the present vertices are the embedded ones.** Let
`t` be a term of `ℒ_{𝔟,F,𝔛}` with the trial encoding of a trial term of record `𝔯 ∈ 𝓡_𝔟` and a vertex
part `vp`, passing the vertex checks. By (G0) the anchors are present, an issuer's port is present
exactly if its other end is read on the slots of `𝔯` (exactly if it is embedded, `emb_of_otherEnd`,
`item_host`), and any other hosted port exactly if it receives the *edge* payload of its arc, that
is, if the issuer's port of its arc is present and names it (exactly if it is embedded). So at
every task cell the present vertices are the images of the vertices of `Γ(𝔟,𝔯)` at the task
(`pres_of_VOk`). -/

set_option linter.unusedSimpArgs false

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch5.Enc PaperII.Batch6 Enc8PotEmbed Enc8CopyGraph

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)} {r : ORec (keyData x C) (params x)}
  {S : List (Row (keyData x C))} {X : Expo.Cand (nPV x C b)}

variable (hb : b ∈ extBranches (keyData x C) (params x)) (hr : r ∈ recs (P := params x) b)

/-- The slots of the trial encoding at a task are those of its record. -/
lemma sl_encT (τ' : TrialTerm (keyData x C) (params x) S) (vp : VP b) (v : Fin (keyData x C).n) :
    (coresM (asmM X (encT b hb τ') vp) v).sl = fun i => τ'.r i v := rfl

/-- A hosted embedded vertex. -/
lemma host_of_emb2 {y : Fin (CG b r).nV} (h : pKind (emb hb hr y) = 2) :
    (keyData x C).n ≤ (y : ℕ) ∧ (keyData x C).r' ≤ ((y : ℕ) - (keyData x C).n) / 2 := by
  have := pKind_emb hb hr y
  split_ifs at this with h1 h2 <;> omega

variable {hb hr}

section Pres

variable {τ' : TrialTerm (keyData x C) (params x) S} {vp : VP b}

/-- **An issuer's port is present exactly if it is embedded.** -/
theorem pres_iss (hτ : τ'.r = r) (hV : VOk X (asmM X (encT b hb τ') vp)) {v : Fin (keyData x C).n}
    (z : AtTask b v) (hI : IsIssuerPort z.1) : (vp.1 v z).isSome ↔ ∃ y, emb hb hr y = z.1 := by
  obtain ⟨-, g2, -⟩ := hV.1 v
  have h2 := g2 z hI.1
  change (vp.1 v z).isSome ↔ _ at h2
  rw [h2]
  have hsl : (asmM X (encT b hb τ') vp (.inl v)).1.sl = fun i => r i (pTask z.1) := by
    rw [z.2.1, ← hτ]; rfl
  constructor
  · rintro (⟨-, ho⟩ | ⟨hn, -⟩)
    · rw [hsl] at ho; exact emb_of_otherEnd hb hr hI ho
    · exact absurd hI hn
  · rintro ⟨y, hy⟩
    left; refine ⟨hI, ?_⟩
    rw [hsl]
    have hk : pKind (emb hb hr y) = 2 := by rw [hy]; exact hI.1
    obtain ⟨h1, h2⟩ := host_of_emb2 hb hr hk
    have := item_host hb hr h1 h2
    rw [hy, if_pos hI, ← pTask_emb hb hr y, hy] at this
    unfold otherPort at this
    cases ho : otherEnd (b := b) (fun i => r i (pTask z.1)) z.1 with
    | none => rw [ho] at this; simp at this
    | some w => rfl

/-- The vertex part at a potential vertex of a task cell. -/
lemma vAt_eq (vp : VP b) {z : PV x C b} (h : pKind z ≠ 1) : vAt vp z = vp.1 (pTask z) ⟨z, rfl, h⟩ :=
  vAt_task vp ⟨z, rfl, h⟩

set_option maxHeartbeats 1000000 in
/-- **The present vertices of every task cell are the embedded ones.** -/
theorem pres_of_VOk (hτ : τ'.r = r) (hV : VOk X (asmM X (encT b hb τ') vp)) (v : Fin (keyData x C).n) :
    Pres hb hr (vp.1 v) := by
  intro z
  obtain ⟨g1, g2, -⟩ := hV.1 v
  have hzk := z.2.2
  rcases (show pKind z.1 = 0 ∨ pKind z.1 = 2 by
    rcases Enc8PayloadG.mem_Vpot_cases (Enc8PayloadG.pcode_spec z.1).1 with ⟨_, -, he⟩ | ⟨_, -, he⟩ |
      ⟨_, -, _, -, _, _, _, -, -, -, he⟩ <;> rw [Enc8PayloadG.pKind_eq, he] <;> simp_all [Enc8PayloadG.pKind_eq])
    with h0 | h2
  · -- an anchor
    have := g1 z h0
    obtain ⟨y, -, hy⟩ := emb_of_kind0 hb hr h0
    exact ⟨fun _ => ⟨y, hy⟩, fun _ => this⟩
  by_cases hI : IsIssuerPort z.1
  · exact pres_iss (hr := hr) hτ hV z hI
  -- a hosted port that is not the issuer's port
  have hpz := g2 z h2
  change (vp.1 v z).isSome ↔ ((IsIssuerPort z.1 ∧
    (otherEnd (coresM (asmM X (encT b hb τ') vp) v).sl z.1).isSome) ∨
    (¬ IsIssuerPort z.1 ∧ (rcET v (asmM X (encT b hb τ') vp (.inl v)).2
      (coresM (asmM X (encT b hb τ') vp) v).sl (rcvM (asmM X (encT b hb τ') vp) (.inl v)) z).isSome)) at hpz
  rw [rcE_task] at hpz
  simp only [hI, false_and, not_false_eq_true, true_and, false_or] at hpz
  rw [hpz, vpOf_asmM]
  have hinc : incSlot z.1 = some .item := by unfold incSlot; rw [if_pos (Or.inr ⟨h2, hI⟩)]
  have hk1 : pKind z.1 ≠ 1 := by omega
  unfold edgeIn
  rw [hinc]
  simp only [if_neg hk1]
  constructor
  · intro hs
    obtain ⟨pl, hpl⟩ := Option.isSome_iff_exists.1 hs
    rw [Option.bind_eq_some_iff] at hpl
    obtain ⟨z0, hz0, hpl⟩ := hpl
    rw [Option.bind_eq_some_iff] at hpl
    obtain ⟨val, -, hpl⟩ := hpl
    split_ifs at hpl with hop
    have hI0 : IsIssuerPort z0 := issuerOf_iss hz0
    rw [sl_encT, hτ] at hop
    have hoe : (otherEnd (b := b) (fun i => r i (pTask z0)) z0).isSome := by
      unfold otherPort at hop
      cases ho : otherEnd (b := b) (fun i => r i (pTask z0)) z0 with
      | none => rw [ho] at hop; simp at hop
      | some _ => rfl
    obtain ⟨y0, hy0⟩ := emb_of_otherEnd hb hr hI0 hoe
    obtain ⟨h1, h2'⟩ := host_of_emb2 hb hr (by rw [hy0]; exact hI0.1)
    have := item_host hb hr h1 h2'
    rw [hy0, if_pos hI0, ← pTask_emb hb hr y0, hy0, hop] at this
    exact ⟨_, (Option.some.inj this).symm⟩
  · rintro ⟨y, hy⟩
    obtain ⟨h1, h2'⟩ := host_of_emb2 hb hr (by rw [hy]; exact h2)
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
    have hk0 : pKind (emb hb hr y0) ≠ 1 := by rw [hI0.1]; omega
    have hp0 : (vAt vp (emb hb hr y0)).isSome := by
      rw [vAt_eq vp hk0]
      exact (pres_iss (hr := hr) (v := pTask (emb hb hr y0)) hτ hV
        (⟨emb hb hr y0, rfl, hk0⟩ : AtTask b (pTask (emb hb hr y0))) hI0).2 ⟨y0, rfl⟩
    obtain ⟨val, hval⟩ := Option.isSome_iff_exists.1 hp0
    rw [hval, Option.bind_some, sl_encT, hτ, hio, if_pos rfl]
    rfl

end Pres

end

end PaperII.Batch8.G.BijG

#print axioms PaperII.Batch8.G.BijG.pres_iss
#print axioms PaperII.Batch8.G.BijG.pres_of_VOk
