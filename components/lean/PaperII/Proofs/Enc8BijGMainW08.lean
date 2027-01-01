import PaperII.Proofs.Enc8BijGMainW07
import PaperII.Proofs.Enc7TreeRec

/-! `enc:bijection` (Part G), vertex part, records: **edge payloads and records are decoded
exactly.** Edge payloads `payWordG s ei` are injective on well-formed fields, so `decPayG` reads
them back (`decPayG_payWordG`). A record word determines well-formed record data whose designated
and incoming slots list a neighbour (`Full`): the presence bits give the slots used, a relative
name the neighbour (`relName_inj`, as listed neighbours are neighbours in `Γ^pot(𝔟)`), an entry
the fields of the edge, and the tail the bound records (`recWordG_inj`). So `decRecG` reads back
such record data (`decRecG_recWordG`). -/

set_option linter.unusedSimpArgs false

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch5.Enc PaperII.Batch6 PaperII.Batch7.Proofs Enc8PotEmbed

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)}

/-! ### Fields -/

lemma ei_ext {ei ei' : EI x C} (h1 : ei.j = ei'.j) (h2 : ei.b = ei'.b) (h3 : ei.mb = ei'.mb)
    (h4 : ei.code = ei'.code) : ei = ei' := by
  cases ei; cases ei'; simp_all

lemma dn_ltG (j : Fin (DG x C)) : (j : ℕ) + 1 < 2 ^ dBG x C := by
  unfold dBG
  exact lt_of_lt_of_le (by omega) (Nat.le_pow_clog (by norm_num) _)

lemma dn_injG {j j' : Fin (DG x C)} (h : natBits (dBG x C) ((j : ℕ) + 1) = natBits (dBG x C) ((j' : ℕ) + 1)) :
    j = j' := by
  have := Enc8CheckProg.natBits_inj (dn_ltG j) (dn_ltG j') h
  exact Fin.ext (by omega)

lemma code_of_codePartG {s : ESlot} {ei ei' : EI x C} (h : ei.WF s) (h' : ei'.WF s)
    (hmb : ei.mb = ei'.mb) (hc : codePartG ei = codePartG ei') : ei.code = ei'.code := by
  cases hm : ei.mb
  · obtain ⟨c, hcc⟩ := Option.isSome_iff_exists.1 (h.1.2 hm)
    obtain ⟨c', hcc'⟩ := Option.isSome_iff_exists.1 (h'.1.2 (hmb ▸ hm))
    simp only [codePartG, hm, hcc, ← hmb, hcc', Option.map_some, Option.getD_some,
      Bool.false_eq_true, if_false] at hc
    rw [hcc, hcc']
    have := TreePart.codeWord_inj c.2 c'.2 hc
    congr 1
    exact Subtype.ext this
  · have a : ei.code = none := by
      cases hh : ei.code
      · rfl
      · have := h.1.1 (by simp [hh]); rw [hm] at this; cases this
    have b : ei'.code = none := by
      cases hh : ei'.code
      · rfl
      · have := h'.1.1 (by simp [hh]); rw [← hmb, hm] at this; cases this
    rw [a, b]

lemma payWordG_inj {s : ESlot} {ei ei' : EI x C} (hk0 : s.kind ≠ 0) (h : ei.WF s) (h' : ei'.WF s)
    (heq : payWordG s ei = payWordG s ei') : ei = ei' := by
  unfold payWordG at heq
  split_ifs at heq with hi
  · simp only [List.append_assoc, List.cons_append, List.nil_append] at heq
    have hl := List.append_inj heq (by simp [natBitsV_length])
    have hj := dn_injG hl.1
    simp only [List.cons.injEq] at hl
    exact ei_ext hj hl.2.1 hl.2.2.1 (code_of_codePartG h h' hl.2.2.1 hl.2.2.2)
  · simp only [List.cons.injEq] at heq
    have hk : s.kind = 2 := by cases s <;> simp_all [ESlot.kind]
    have a := h.2 hk
    have b := h'.2 hk
    exact ei_ext (Fin.ext (a.1.trans b.1.symm)) (a.2.trans b.2.symm) heq.1
      (code_of_codePartG h h' heq.1 heq.2)

/-- **Edge payloads are decoded exactly.** -/
theorem decPayG_payWordG {s : ESlot} {ei : EI x C} (hk0 : s.kind ≠ 0) (h : ei.WF s) :
    decPayG s (payWordG s ei) = some ei := by
  have hex : ∃ ei' : EI x C, ei'.WF s ∧ payWordG s ei' = payWordG s ei := ⟨ei, h, rfl⟩
  unfold decPayG
  rw [dif_pos hex]
  exact congrArg some (payWordG_inj hk0 hex.choose_spec.1 h hex.choose_spec.2)

/-! ### Entries -/

lemma entryG_inj {z : PV x C b} {s : ESlot} {ei ei' : EI x C} (hk : s.kind ≠ 0) (h : ei.WF s)
    (h' : ei'.WF s) (heq : entryG z s (some ei) = entryG z s (some ei')) : ei = ei' := by
  unfold entryG at heq
  rw [if_neg hk, if_neg hk] at heq
  simp only [List.cons.injEq] at heq
  obtain ⟨hmb, heq⟩ := heq
  have hcode : ei.code = ei'.code := by
    cases hm : ei'.mb
    · have hm1 : ei.mb = false := hmb.trans hm
      rw [hm1, hm] at heq
      simp only [Bool.false_eq_true, if_false] at heq
      have hl := List.append_inj heq (by split_ifs <;> simp [natBitsV_length])
      simp only [List.cons.injEq, true_and] at hl
      exact code_of_codePartG h h' hmb hl.2
    · exact code_of_codePartG h h' hmb (by simp [codePartG, hmb, hm])
  by_cases hi : s.kind = 1
  · rw [if_pos hi, if_pos hi] at heq
    simp only [List.append_assoc, List.cons_append, List.nil_append] at heq
    have hl := List.append_inj heq (by simp [natBitsV_length])
    have hj := dn_injG hl.1
    simp only [List.cons.injEq] at hl
    have hb : ei.b = ei'.b := by
      have := hl.2.1
      unfold pinBit at this
      split_ifs at this
      · simpa using this
      · exact this
    exact ei_ext hj hb hmb hcode
  · have hk2 : s.kind = 2 := by cases s <;> simp_all [ESlot.kind]
    have a := h.2 hk2
    have b := h'.2 hk2
    exact ei_ext (Fin.ext (a.1.trans b.1.symm)) (a.2.trans b.2.symm) hmb hcode

/-! ### Records -/

/-- Record data whose designated and incoming slots list a neighbour. -/
def Full {z : PV x C b} (d : RecDG b z) : Prop :=
  (∀ s, desSlot z = some s → (d.nb s).isSome) ∧ (∀ s, incSlot z = some s → (d.nb s).isSome)

lemma recDG_ext {z : PV x C b} {d d' : RecDG b z} (h1 : d.own = d'.own) (h2 : d.inc = d'.inc)
    (h3 : d.bdm = d'.bdm) (h4 : d.bdp = d'.bdp) (h5 : d.nb = d'.nb) : d = d' := by
  cases d; cases d'; simp_all

lemma bdNumG_inj {o o' : Option (Fin (DG x C))}
    (h : natBits (dBG x C) (bdNumG o) = natBits (dBG x C) (bdNumG o')) : o = o' := by
  have hlt : ∀ o : Option (Fin (DG x C)), bdNumG o < 2 ^ dBG x C := by
    intro o; cases o with
    | none => simp [bdNumG]
    | some j => exact dn_ltG j
  have := Enc8CheckProg.natBits_inj (hlt o) (hlt o') h
  cases o <;> cases o' <;> simp only [bdNumG, Option.elim_none, Option.elim_some] at this
  · rfl
  · omega
  · omega
  · exact congrArg some (Fin.ext (by omega))

lemma slotSet_word {z : PV x C b} {d : RecDG b z} (hwf : d.WF) (s : ESlot) :
    SlotSet z s (match d.nb s with
      | none => [false]
      | some w => true :: (relName z w ++ entryG z s (d.fieldsAt s))) := by
  cases d.nb s with
  | none => exact Or.inl rfl
  | some y => exact Or.inr ⟨_, _, ⟨y, rfl⟩, ⟨d, hwf, rfl⟩, rfl⟩

set_option maxHeartbeats 1600000 in
/-- **Record words determine full well-formed record data.** -/
theorem recWordG_inj {z : PV x C b} {d d' : RecDG b z} (h : d.WF) (h' : d'.WF) (hF : Full d)
    (heq : recWordG z d = recWordG z d') : d = d' := by
  unfold recWordG at heq
  obtain ⟨hpieces, htail⟩ := TreePart.flatMap_split _ (SlotSet z) (fun s _ => pfree_slot z s) _ _
    (fun s _ => slotSet_word h s) (fun s _ => slotSet_word h' s) _ _ heq
  -- the neighbours and the fields at every slot of `z`
  have hslot : ∀ s ∈ slotsOf b z, d.nb s = d'.nb s ∧
      ((d.nb s).isSome → entryG z s (d.fieldsAt s) = entryG z s (d'.fieldsAt s)) := by
    intro s hs
    have e := hpieces s hs
    cases hn : d.nb s with
    | none =>
      cases hn' : d'.nb s with
      | none => exact ⟨rfl, fun h => by cases h⟩
      | some w' => rw [hn, hn'] at e; simp at e
    | some w =>
      cases hn' : d'.nb s with
      | none => rw [hn, hn'] at e; simp at e
      | some w' =>
        rw [hn, hn'] at e
        simp only [List.cons.injEq, true_and] at e
        have hr := pfree_relName z _ _ _ _ ⟨w, rfl⟩ ⟨w', rfl⟩ e
        have hw := relName_inj (h.2.2.2.2 s w hn) (h'.2.2.2.2 s w' hn') hr
        rw [hr] at e
        exact ⟨by rw [hw], fun _ => List.append_cancel_left e⟩
  have hnb : d.nb = d'.nb := by
    funext s
    by_cases hs : s ∈ slotsOf b z
    · exact (hslot s hs).1
    · rw [h.2.2.2.1 s hs, h'.2.2.2.1 s hs]
  -- the designated and incoming slots are slots of `z`
  have hdes : ∀ s, desSlot z = some s → s ∈ slotsOf b z ∧ s.kind ≠ 0 := by
    intro s hd
    unfold desSlot at hd
    unfold slotsOf
    split_ifs at hd with h1 h2 <;> cases hd
    · have hk : pKind z ≠ 0 := by
        rcases h1 with h1 | h1
        · omega
        · have := h1.1; omega
      rw [if_neg hk]; simp [ESlot.kind]
    · rw [if_pos h2.1, if_pos h2.2]; simp [ESlot.kind]
  have hinc : ∀ s, incSlot z = some s → s ∈ slotsOf b z ∧ s.kind ≠ 0 := by
    intro s hd
    unfold incSlot at hd
    unfold slotsOf
    split_ifs at hd with h1 h2 <;> cases hd
    · have hk : pKind z ≠ 0 := by
        rcases h1 with h1 | h1
        · omega
        · have := h1.1; omega
      rw [if_neg hk]; simp [ESlot.kind]
    · rw [if_pos h2.1, if_pos h2.2]; simp [ESlot.kind]
  have hdi : ∀ s, desSlot z = some s → incSlot z ≠ some s := by
    intro s hd hi
    unfold desSlot at hd; unfold incSlot at hi
    split_ifs at hd hi <;> simp only [Option.some.injEq, reduceCtorEq] at hd hi <;> subst hd <;>
      simp_all [IsIssuerPort] <;> omega
  obtain ⟨o1, i1, b1, -, -⟩ := h
  obtain ⟨o2, i2, b2, -, -⟩ := h'
  refine recDG_ext ?_ ?_ ?_ ?_ hnb
  · cases hd : desSlot z with
    | none => rw [hd] at o1 o2; exact o1.trans o2.symm
    | some s =>
      rw [hd] at o1 o2
      obtain ⟨hsm, hk⟩ := hdes s hd
      have e := (hslot s hsm).2 (hF.1 s hd)
      simp only [RecDG.fieldsAt, hd, if_true] at e
      exact entryG_inj hk o1 o2 e
  · cases hi : incSlot z with
    | none => rw [hi] at i1 i2; exact i1.trans i2.symm
    | some s =>
      rw [hi] at i1 i2
      obtain ⟨ei, hei, w1⟩ := i1
      obtain ⟨ei', hei', w2⟩ := i2
      obtain ⟨hsm, hk⟩ := hinc s hi
      have e := (hslot s hsm).2 (hF.2 s hi)
      have hnd : desSlot z ≠ some s := fun hd => hdi s hd hi
      simp only [RecDG.fieldsAt, hnd, if_false, hi, if_true, hei, hei'] at e
      rw [hei, hei', entryG_inj hk w1 w2 e]
  · by_cases hk : pKind z = 0
    · simp only [hk, if_true] at htail
      exact bdNumG_inj (List.append_inj htail (by simp [natBitsV_length])).1
    · rw [(b1 hk).1, (b2 hk).1]
  · by_cases hk : pKind z = 0
    · simp only [hk, if_true] at htail
      exact bdNumG_inj (List.append_inj htail (by simp [natBitsV_length])).2
    · rw [(b1 hk).2, (b2 hk).2]

/-- **`decRecG` reads back full well-formed record data.** -/
theorem decRecG_recWordG {z : PV x C b} {d : RecDG b z} (h : d.WF) (hF : Full d) :
    decRecG z (recWordG z d) = some d := by
  have hex : ∃ d' : RecDG b z, d'.WF ∧ recWordG z d' = recWordG z d := ⟨d, h, rfl⟩
  unfold decRecG
  rw [dif_pos hex]
  exact congrArg some (recWordG_inj h hex.choose_spec.1 hF hex.choose_spec.2.symm).symm

end

end PaperII.Batch8.G.BijG

#print axioms PaperII.Batch8.G.BijG.decPayG_payWordG
#print axioms PaperII.Batch8.G.BijG.recWordG_inj
#print axioms PaperII.Batch8.G.BijG.decRecG_recWordG
