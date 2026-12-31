/-
Paper II, Appendix A, Part G, `enc:payload`: the number of transcripts with prefix codes
(`trCodeSet`) and the largest instruction word of one transcript (`I_1`), in terms of `h` and `Mtr`.
-/
import PaperII.Proofs.Enc8PayloadG3
import PaperII.Proofs.Enc7RedBoundsLen
import PaperII.Proofs.Enc7Rounding

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false

namespace PaperII.Batch8

namespace G

namespace Enc8PayloadG

open Finset PaperII.Batch5.Enc PaperII.Batch6

open Classical

/-! ### Counting lists -/

/-- Lists of length at most `L` with entries in `A`: at most `(L+1)(|A|+1)^L`. -/
lemma card_lists_le {α : Type*} (S : Finset (List α)) (A : Finset α) (L : ℕ)
    (h : ∀ l ∈ S, l.length ≤ L ∧ ∀ a ∈ l, a ∈ A) : S.card ≤ (L + 1) * (A.card + 1) ^ L := by
  let T : Finset (Fin (L + 1) × (Fin L → Option α)) :=
    univ ×ˢ Fintype.piFinset (fun _ => A.insertNone)
  have hT : T.card = (L + 1) * (A.card + 1) ^ L := by
    simp [T, card_product, card_insertNone]
  rw [← hT]
  refine card_le_card_of_injOn (fun l => (⟨min l.length L, by omega⟩, fun k => l[(k : ℕ)]?)) ?_ ?_
  · intro l hl
    simp only [T, coe_product, coe_univ, Set.mem_prod, Set.mem_univ, true_and, mem_coe,
      Fintype.mem_piFinset]
    intro k
    rw [mem_insertNone]
    intro a ha
    exact (h l hl).2 a (List.mem_of_getElem? ha)
  · intro l hl l' hl' e
    simp only [Prod.mk.injEq, Fin.mk.injEq] at e
    obtain ⟨e1, e2⟩ := e
    have h1 := (h l hl).1
    have h2 := (h l' hl').1
    apply List.ext_getElem?
    intro k
    by_cases hk : k < L
    · exact congrFun e2 ⟨k, hk⟩
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

/-! ### Items -/

/-- The items with numbers at most `M`. -/
noncomputable def itemsM (M : ℕ) : Finset TItem :=
  ((range (M + 1)).image TItem.read) ∪ {TItem.eq} ∪
    ((range (M + 1) ×ˢ (univ : Finset (Bool × Bool))).image fun p => TItem.diff p.1 p.2.1 p.2.2) ∪
    ((range (M + 1)).image TItem.hit) ∪ ((range (M + 1) ×ˢ range (M + 1)).image fun p => TItem.gap p.1 p.2)

lemma card_itemsM (M : ℕ) : (itemsM M).card ≤ 8 * (M + 1) ^ 2 := by
  unfold itemsM
  refine (card_union_le _ _).trans ?_
  refine (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _)) _)) _).trans ?_
  have a1 := card_image_le (s := range (M + 1)) (f := TItem.read)
  have a2 := card_image_le (s := range (M + 1) ×ˢ (univ : Finset (Bool × Bool)))
    (f := fun p => TItem.diff p.1 p.2.1 p.2.2)
  have a3 := card_image_le (s := range (M + 1)) (f := TItem.hit)
  have a4 := card_image_le (s := range (M + 1) ×ˢ range (M + 1)) (f := fun p => TItem.gap p.1 p.2)
  simp only [card_product, card_range, card_univ, Fintype.card_prod, Fintype.card_bool] at a1 a2 a3 a4
  simp only [card_singleton]
  nlinarith

lemma mem_itemsM {M : ℕ} {it : TItem} (h : ItOK M it) : it ∈ itemsM M := by
  unfold itemsM
  cases it with
  | read v => simp only [ItOK] at h; simp [mem_union]; omega
  | eq => simp [mem_union]
  | diff j b1 b2 => simp only [ItOK] at h; simp [mem_union]; omega
  | hit q => simp only [ItOK] at h; simp [mem_union]; omega
  | gap q m => simp only [ItOK] at h; simp [mem_union]; omega

/-! ### Transcripts -/

variable {x : RedInput} {C : ℕ}

lemma mem_trSet {t : List TItem} (h : t ∈ trSet x C) :
    ∃ obs bits, replay (params x) (keyData x C) (checkProg (params x)) t = some (obs, bits) := by
  unfold trSet at h
  split_ifs at h with hf
  · obtain ⟨obs, bits, h1, -⟩ := hf.mem_toFinset.1 h
    exact ⟨obs, bits, h1⟩
  · simp at h

/-- The length bound of transcripts. -/
abbrev Lt (x : RedInput) : ℕ := 3 * (10 * (params x).h + 1)

/-- The length bound of obligation lists. -/
abbrev Lo (x : RedInput) : ℕ := 7 * (10 * (params x).h + 1)

/-- The number bound. -/
noncomputable abbrev MM (x : RedInput) (C : ℕ) : ℕ := Mtr (params x) (keyData x C)

lemma card_trSet : (trSet x C).card ≤ (Lt x + 1) * (8 * (MM x C + 1) ^ 2 + 1) ^ Lt x := by
  refine (card_lists_le _ (itemsM (MM x C)) (Lt x) ?_).trans ?_
  · intro t ht
    obtain ⟨obs, bits, hr⟩ := mem_trSet ht
    obtain ⟨h1, -, h3, -⟩ := replay_checkProg_numbers hr
    exact ⟨h1, fun a ha => mem_itemsM (h3 a ha)⟩
  · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by have := card_itemsM (MM x C); omega) _)

/-! ### Codes -/

lemma mem_codeLists : ∀ (ws : List ℕ) (cs : List Codes.Code), cs ∈ codeLists ws →
    cs.length = ws.length ∧ ∀ κ ∈ cs, ∃ w ∈ ws, κ ∈ Batch7.PF.codeSet w
  | [], cs, h => by
    simp only [codeLists, mem_singleton] at h; subst h; simp
  | L :: Ls, cs, h => by
    simp only [codeLists, mem_image, mem_product] at h
    obtain ⟨⟨κ0, cs0⟩, ⟨h1, h2⟩, rfl⟩ := h
    obtain ⟨e, ih⟩ := mem_codeLists Ls cs0 h2
    refine ⟨by simp [e], ?_⟩
    intro κ hκ
    simp only [List.mem_cons] at hκ
    rcases hκ with rfl | hκ
    · exact ⟨L, by simp, h1⟩
    · obtain ⟨w, hw, hκw⟩ := ih κ hκ
      exact ⟨w, by simp [hw], hκw⟩

/-- The codes of widths at most `M`. -/
noncomputable def codesM (M : ℕ) : Finset Codes.Code := (range (M + 1)).biUnion Batch7.PF.codeSet

lemma code_summand_le {w : ℕ} {κ : Codes.Code} (h : κ ∈ Batch7.PF.codeSet w) :
    κ.summand.length ≤ 6 * w ∧ 1 ≤ w ∧ κ.ρ ≤ w := by
  obtain ⟨h1, h2, -⟩ := Batch7.Proofs.mem_codeSet h
  have hb := (Batch7.Proofs.bits_le w (by omega) κ h).2
  unfold Codes.Code.bits at hb
  exact ⟨by omega, by omega, h2⟩

lemma mem_codesM {M w : ℕ} {κ : Codes.Code} (hw : w ≤ M) (h : κ ∈ Batch7.PF.codeSet w) :
    κ ∈ codesM M := by
  unfold codesM; exact mem_biUnion.2 ⟨w, mem_range.2 (by omega), h⟩

lemma codesM_spec {M : ℕ} {κ : Codes.Code} (h : κ ∈ codesM M) : κ.summand.length ≤ 6 * M ∧ κ.ρ ≤ M := by
  unfold codesM at h
  obtain ⟨w, hw, hκ⟩ := mem_biUnion.1 h
  have := code_summand_le hκ
  simp only [mem_range] at hw
  exact ⟨by omega, by omega⟩

lemma card_codesM (M : ℕ) : (codesM M).card ≤ (M + 1) * 2 * ((6 * M + 1) * 3 ^ (6 * M)) := by
  set SS := (codesM M).image Codes.Code.summand
  have hSS : SS.card ≤ (6 * M + 1) * 3 ^ (6 * M) := by
    refine (card_lists_le SS (univ : Finset Bool) (6 * M) ?_).trans (by simp)
    intro l hl
    obtain ⟨κ, hκ, rfl⟩ := mem_image.1 hl
    exact ⟨(codesM_spec hκ).1, fun a _ => mem_univ a⟩
  have hsub : codesM M ⊆ ((range (M + 1) ×ˢ (univ : Finset Bool)) ×ˢ SS).image
      fun p => (⟨p.1.1, p.1.2, p.2⟩ : Codes.Code) := by
    intro κ hκ
    refine mem_image.2 ⟨((κ.ρ, κ.plus), κ.summand), ?_, rfl⟩
    simp only [mem_product, mem_range, mem_univ, and_true]
    exact ⟨by have := (codesM_spec hκ).2; omega, mem_image_of_mem _ hκ⟩
  refine (card_le_card hsub).trans (card_image_le.trans ?_)
  simp only [card_product, card_range, card_univ, Fintype.card_bool]
  exact Nat.mul_le_mul_left _ hSS

/-! ### Transcripts with codes -/

lemma prefLs_eq {t : List TItem} {obs : List Oblig} {bits : ℕ}
    (hr : replay (params x) (keyData x C) (checkProg (params x)) t = some (obs, bits)) :
    prefLs x C t = (prefTests obs).map fun e => e.2.2 := by
  unfold prefLs; rw [hr]

lemma mem_prefTests {obs : List Oblig} {e : Opnd × Opnd × ℕ} (h : e ∈ prefTests obs) :
    Oblig.pref e.1 e.2.1 e.2.2 ∈ obs := by
  unfold prefTests at h
  obtain ⟨ob, hob, he⟩ := List.mem_filterMap.1 h
  cases ob with
  | pref o1 o2 L => simp only [Option.some.injEq] at he; subst he; exact hob
  | _ => simp at he

lemma width_le_of_pref {M : ℕ} {o1 o2 : Opnd} {L : ℕ} (h : ObOK M (.pref o1 o2 L)) : L ≤ M :=
  h L (by simp [serOb])

lemma card_codeLists_le {t : List TItem} (ht : t ∈ trSet x C) :
    (codeLists (prefLs x C t)).card ≤ (Lo x + 1) * ((codesM (MM x C)).card + 1) ^ Lo x := by
  obtain ⟨obs, bits, hr⟩ := mem_trSet ht
  obtain ⟨-, h2, -, h4⟩ := replay_checkProg_numbers hr
  rw [prefLs_eq hr]
  refine card_lists_le _ _ (Lo x) ?_
  intro cs hcs
  obtain ⟨e1, e2⟩ := mem_codeLists _ cs hcs
  refine ⟨?_, ?_⟩
  · rw [e1, List.length_map]
    exact (List.length_filterMap_le _ _).trans h2
  · intro κ hκ
    obtain ⟨w, hw, hκw⟩ := e2 κ hκ
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hw
    exact mem_codesM (width_le_of_pref (h4 _ (mem_prefTests he))) hκw

lemma card_trCodeSet : (trCodeSet x C).card ≤
    (Lt x + 1) * (8 * (MM x C + 1) ^ 2 + 1) ^ Lt x * ((Lo x + 1) * ((codesM (MM x C)).card + 1) ^ Lo x) := by
  unfold trCodeSet
  refine card_biUnion_le.trans ?_
  calc _ ≤ ∑ _t ∈ trSet x C, (Lo x + 1) * ((codesM (MM x C)).card + 1) ^ Lo x :=
        sum_le_sum fun t ht => card_image_le.trans (card_codeLists_le ht)
    _ = (trSet x C).card * ((Lo x + 1) * ((codesM (MM x C)).card + 1) ^ Lo x) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ card_trSet

/-! ### Instruction words -/

lemma serOpnd_length (o : Opnd) : (serOpnd o).length ≤ 6 := by
  rcases o with ⟨_ | ⟨s, l⟩, d⟩ <;> cases d <;> simp [serOpnd, serDesc]

lemma serOb_length (ob : Oblig) : (serOb ob).length ≤ 14 := by
  cases ob with
  | sread hm d v => cases d <;> simp [serOb, serSD]
  | half o j bit => have := serOpnd_length o; simp [serOb]; omega
  | pref o1 o2 L => have := serOpnd_length o1; have := serOpnd_length o2; simp [serOb]; omega

lemma home_mem_serOpnd {o : Opnd} {hm : Side × ℕ} (h : o.home = some hm) :
    sideN hm.1 ∈ serOpnd o ∧ hm.2 ∈ serOpnd o := by
  rcases o with ⟨_ | ⟨s, l⟩, d⟩
  · simp at h
  · simp only [Option.some.injEq] at h; subst h; simp [serOpnd]

lemma obInstrs_spec (ob : Oblig) : (obInstrs ob).length ≤ 2 ∧
    ∀ ins ∈ obInstrs ob, ins.ob = ob ∧ sideN ins.side ∈ serOb ob ∧ ins.lvl ∈ serOb ob := by
  cases ob with
  | sread hm d v => simp [obInstrs, serOb]
  | half o j bit =>
    rcases ho : o.home with _ | hm
    · simp [obInstrs, ho]
    · have := home_mem_serOpnd ho
      simp [obInstrs, ho, serOb, this]
  | pref o1 o2 L =>
    rcases ho1 : o1.home with _ | hm1 <;> rcases ho2 : o2.home with _ | hm2
    · simp [obInstrs, ho1, ho2]
    · have := home_mem_serOpnd ho2
      simp [obInstrs, ho1, ho2, serOb, this]
    · have := home_mem_serOpnd ho1
      simp [obInstrs, ho1, ho2, serOb, this]
    · have := home_mem_serOpnd ho1
      have := home_mem_serOpnd ho2
      simp_all [obInstrs, serOb]

lemma instrsC_spec : ∀ (obs : List Oblig) (cs : List Codes.Code),
    (instrsC obs cs).length ≤ 2 * obs.length ∧
    ∀ ins ∈ instrsC obs cs, ins.1.ob ∈ obs ∧ sideN ins.1.side ∈ serOb ins.1.ob ∧
      ins.1.lvl ∈ serOb ins.1.ob ∧ ∀ κ, ins.2 = some κ → κ ∈ cs
  | [], cs => by simp [instrsC]
  | ob :: obs, cs => by
    have key : ∀ (cs' : List Codes.Code) (o : Option Codes.Code), (∀ κ, o = some κ → κ ∈ cs) →
        (∀ κ ∈ cs', κ ∈ cs) →
        ((obInstrs ob).map (fun i => (i, o)) ++ instrsC obs cs').length ≤ 2 * (ob :: obs).length ∧
        ∀ ins ∈ (obInstrs ob).map (fun i => (i, o)) ++ instrsC obs cs', ins.1.ob ∈ ob :: obs ∧
          sideN ins.1.side ∈ serOb ins.1.ob ∧ ins.1.lvl ∈ serOb ins.1.ob ∧
          ∀ κ, ins.2 = some κ → κ ∈ cs := by
      intro cs' o ho hcs'
      obtain ⟨ih1, ih2⟩ := instrsC_spec obs cs'
      obtain ⟨o1, o2⟩ := obInstrs_spec ob
      refine ⟨by simp; omega, ?_⟩
      intro ins hins
      simp only [List.mem_append, List.mem_map] at hins
      rcases hins with ⟨i, hi, rfl⟩ | hins
      · obtain ⟨e1, e2, e3⟩ := o2 i hi
        exact ⟨by simp [e1], by simpa [e1] using e2, by simpa [e1] using e3, ho⟩
      · obtain ⟨f1, f2, f3, f4⟩ := ih2 ins hins
        exact ⟨List.mem_cons_of_mem _ f1, f2, f3, fun κ hκ => hcs' κ (f4 κ hκ)⟩
    cases ob with
    | pref o1 o2 L =>
      simp only [instrsC]
      exact key cs.tail cs.head? (fun κ hκ => List.mem_of_mem_head? hκ) (fun κ hκ => List.mem_of_mem_tail hκ)
    | sread hm d v =>
      simp only [instrsC]
      exact key cs none (by simp) (fun κ hκ => hκ)
    | half o j bit =>
      simp only [instrsC]
      exact key cs none (by simp) (fun κ hκ => hκ)

lemma codeWord_length (w : ℕ) (κ : Codes.Code) :
    (Batch7.PF.codeWord w κ).length = Nat.clog 2 (w + 1) + 1 + κ.summand.length := by
  simp [Batch7.PF.codeWord, Batch7.Proofs.natBits_length]; omega

lemma obWidth_le {M : ℕ} {ob : Oblig} (h : ObOK M ob) : obWidth ob ≤ M := by
  cases ob with
  | pref o1 o2 L => exact width_le_of_pref h
  | _ => simp [obWidth]

lemma clog_le_self' (w : ℕ) : Nat.clog 2 (w + 1) ≤ w + 1 :=
  Nat.clog_le_of_le_pow (by have := Nat.lt_two_pow_self (n := w + 1); omega)

/-- An instruction word with numbers at most `M` and a code of `codesM M`: at most `50(M+1)` bits. -/
lemma insWord_le {M : ℕ} (hM : 16 ≤ M) (ins : InsC) (hob : ObOK M ins.1.ob)
    (hs : sideN ins.1.side ∈ serOb ins.1.ob) (hl : ins.1.lvl ∈ serOb ins.1.ob)
    (hc : ∀ κ, ins.2 = some κ → κ ∈ codesM M) : (insWord ins).length ≤ 50 * (M + 1) := by
  have hlen := serOb_length ins.1.ob
  have hnums : ∀ q ∈ [sideN ins.1.side, ins.1.lvl] ++ serOb ins.1.ob, q ≤ M := by
    intro q hq
    simp only [List.mem_append, List.mem_cons, List.mem_singleton, List.mem_nil_iff, or_false] at hq
    rcases hq with (rfl | rfl) | hq
    · exact hob _ hs
    · exact hob _ hl
    · exact hob _ hq
  have h1 : (Batch7.RedF.listCode ([sideN ins.1.side, ins.1.lvl] ++ serOb ins.1.ob)).length ≤
      34 + 16 * (2 * M + 2) := by
    set l := [sideN ins.1.side, ins.1.lvl] ++ serOb ins.1.ob with hl
    have hl16 : l.length ≤ 16 := by simp only [hl, List.length_append]; simp; omega
    have b := (Batch7.Proofs.RedBounds.gsum_le l M hnums).trans (Nat.mul_le_mul_right (2 * M + 2) hl16)
    have a := (Batch7.Proofs.RedBounds.gl_le l.length).trans (show 2 * l.length + 2 ≤ 34 by omega)
    rw [Batch7.Proofs.RedBounds.listCode_length]
    omega
  unfold insWord
  rw [List.length_append]
  rcases h2 : ins.2 with _ | κ
  · simp only [List.length_singleton]; omega
  · simp only [List.length_cons, codeWord_length]
    have := codesM_spec (hc κ h2)
    have := clog_le_self' (obWidth ins.1.ob)
    have := obWidth_le hob
    omega

lemma insListWord_length (l : List InsC) : (insListWord l).length = (l.map fun i => (insWord i).length).sum := by
  simp [insListWord, List.length_flatMap]

/-- **`I_1 ≤ 100 L_o (M+1)`**. -/
lemma I1G_le : I1G x C ≤ 2 * Lo x * (50 * (MM x C + 1)) := by
  unfold I1G
  refine Finset.sup_le fun pc hpc => ?_
  unfold trCodeSet at hpc
  obtain ⟨t, ht, hpc⟩ := mem_biUnion.1 hpc
  obtain ⟨cs, hcs, rfl⟩ := mem_image.1 hpc
  obtain ⟨obs, bits, hr⟩ := mem_trSet ht
  obtain ⟨-, h2, -, h4⟩ := replay_checkProg_numbers hr
  have hins : insOf (x := x) (C := C) (t, cs) = instrsC obs cs := by
    unfold insOf; simp only; rw [hr]
  rw [hins, insListWord_length]
  obtain ⟨l1, l2⟩ := instrsC_spec obs cs
  obtain ⟨e1, e2⟩ := mem_codeLists ((prefTests obs).map fun e => e.2.2) cs (by rw [← prefLs_eq hr]; exact hcs)
  have hM := Mtr_16 (P := params x) (K := keyData x C)
  calc _ ≤ (instrsC obs cs).length * (50 * (MM x C + 1)) := by
        refine Batch7.Proofs.RedBounds.sum_map_le_length_mul _ _ _ fun ins hins => ?_
        obtain ⟨f1, f2, f3, f4⟩ := l2 ins hins
        refine insWord_le hM ins (h4 _ f1) f2 f3 fun κ hκ => ?_
        obtain ⟨w, hw, hκw⟩ := e2 κ (f4 κ hκ)
        obtain ⟨e, he, rfl⟩ := List.mem_map.1 hw
        exact mem_codesM (width_le_of_pref (h4 _ (mem_prefTests he))) hκw
    _ ≤ 2 * Lo x * (50 * (MM x C + 1)) := Nat.mul_le_mul_right _ (by simp only [Lo]; omega)

end Enc8PayloadG

end G

end PaperII.Batch8
