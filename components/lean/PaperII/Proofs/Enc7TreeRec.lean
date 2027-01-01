import PaperII.Proofs.Enc7DecUnique
import PaperII.Proofs.Enc7Payload

/-! Records of Part F (towards `enc:tree-part`): designated and incoming edges, payloads and records
are decoded exactly (`decPay_payWord`, `decRec_recWord`), and the view of a set of true records
(`view_true`). -/

namespace PaperII.Batch7.Proofs.TreePart

open PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6 PaperII.Batch7 PaperII.Batch7.PF

open PaperII.Batch7.Proofs

open Classical

variable {x : RedInput} {C : ℕ}

/-! ### Designated and incoming edges -/

lemma desEdge_eq_some {y : Fin (nV x)} {e : Fin (M1 x)} :
    desEdge x y = some e ↔ ¬ IsCopy x e ∧ (ends x e).1 = y := by
  unfold desEdge
  split_ifs with h
  · have hs := h.choose_spec
    constructor
    · intro he
      cases he
      exact hs
    · intro he
      rw [noncopy_ends_inj hs.1 he.1 (Or.inl (hs.2.trans he.2.symm))]
  · simp only [false_iff]
    exact fun he => h ⟨e, he⟩

lemma inEdge_eq_some {y : Fin (nV x)} {e : Fin (M1 x)} :
    inEdge x y = some e ↔ ¬ IsCopy x e ∧ (ends x e).2 = y := by
  unfold inEdge
  split_ifs with h
  · have hs := h.choose_spec
    constructor
    · intro he
      cases he
      exact hs
    · intro he
      rw [noncopy_ends_inj hs.1 he.1 (Or.inr (hs.2.trans he.2.symm))]
  · simp only [false_iff]
    exact fun he => h ⟨e, he⟩

lemma desEdge_ends (e : Fin (M1 x)) (h : ¬ IsCopy x e) : desEdge x (ends x e).1 = some e :=
  desEdge_eq_some.2 ⟨h, rfl⟩

lemma inEdge_ends (e : Fin (M1 x)) (h : ¬ IsCopy x e) : inEdge x (ends x e).2 = some e :=
  inEdge_eq_some.2 ⟨h, rfl⟩

lemma desEdge_ne_inEdge {y : Fin (nV x)} {e : Fin (M1 x)} (h : inEdge x y = some e) :
    desEdge x y ≠ some e := by
  intro h'
  have a := (inEdge_eq_some.1 h).2
  have b := (desEdge_eq_some.1 h').2
  exact ends_ne x e (b.trans a.symm)

lemma mem_edgesAt_iff {y : Fin (nV x)} {e : Fin (M1 x)} :
    e ∈ edgesAt x y ↔ (ends x e).1 = y ∨ (ends x e).2 = y := by
  unfold edgesAt
  simp

/-! ### Numbers, codes and payloads are decoded exactly -/

lemma dn_lt (j : Fin (D x C)) : dn j < 2 ^ dB x C := by
  unfold dn dB
  exact lt_of_lt_of_le (by omega) (Nat.le_pow_clog (by norm_num) _)

lemma dn_inj {j j' : Fin (D x C)} (h : dn j = dn j') : j = j' := by
  unfold dn at h; exact Fin.ext (by omega)

lemma bdNum_lt (o : Option (Fin (D x C))) : bdNum o < 2 ^ dB x C := by
  cases o with
  | none => simp [bdNum]
  | some j => exact dn_lt j

lemma bdNum_inj {o o' : Option (Fin (D x C))} (h : bdNum o = bdNum o') : o = o' := by
  cases o <;> cases o' <;> simp only [bdNum, Option.elim_none, Option.elim_some] at h
  · rfl
  · unfold dn at h; omega
  · unfold dn at h; omega
  · rw [dn_inj h]

lemma codeWord_inj {w : ℕ} {c c' : Codes.Code} (hc : c ∈ codeSet w) (hc' : c' ∈ codeSet w)
    (h : codeWord w c = codeWord w c') : c = c' := by
  unfold codeWord at h
  have hl := List.append_inj h (by simp [natBits_length])
  have hm := codeSet_spec hc
  have hm' := codeSet_spec hc'
  have hlt : ∀ q, q ≤ w → q < 2 ^ Nat.clog 2 (w + 1) := fun q hq =>
    lt_of_lt_of_le (by omega) (Nat.le_pow_clog (by norm_num) _)
  have hρ := natBits_inj (hlt _ hm.2.1) (hlt _ hm'.2.1) hl.1
  simp only [List.cons.injEq] at hl
  cases c; cases c'
  simp only at hρ hl
  rw [hρ, hl.2.1, hl.2.2]

lemma codeT_inj {c c' : CodeT x} (h : codeWord (wν x) c.val = codeWord (wν x) c'.val) : c = c' := by
  have := codeWord_inj c.mem c'.mem h
  cases c; cases c'
  simp only at this
  subst this
  rfl

lemma code_of_codePart {e : Fin (M1 x)} {ei ei' : EInfo x C} (h : ei.WF e) (h' : ei'.WF e)
    (hmb : ei.mb = ei'.mb) (hc : codePart ei = codePart ei') : ei.code = ei'.code := by
  cases hm : ei.mb
  · obtain ⟨c, hcc⟩ := Option.isSome_iff_exists.1 (h.1.2 hm)
    obtain ⟨c', hcc'⟩ := Option.isSome_iff_exists.1 (h'.1.2 (hmb ▸ hm))
    simp only [codePart, hm, hcc, ← hmb, hcc', Option.map_some, Option.getD_some,
      Bool.false_eq_true, if_false] at hc
    rw [hcc, hcc', codeT_inj hc]
  · have a : ei.code = none := by
      cases hh : ei.code
      · rfl
      · have := h.1.1 (by simp [hh]); rw [hm] at this; cases this
    have b : ei'.code = none := by
      cases hh : ei'.code
      · rfl
      · have := h'.1.1 (by simp [hh]); rw [← hmb, hm] at this; cases this
    rw [a, b]

lemma einfo_ext {ei ei' : EInfo x C} (h1 : ei.j = ei'.j) (h2 : ei.b = ei'.b) (h3 : ei.mb = ei'.mb)
    (h4 : ei.code = ei'.code) : ei = ei' := by
  cases ei; cases ei'; simp_all

lemma payWord_inj {e : Fin (M1 x)} {ei ei' : EInfo x C} (h : ei.WF e) (h' : ei'.WF e)
    (heq : payWord C e ei = payWord C e ei') : ei = ei' := by
  unfold payWord at heq
  split_ifs at heq with hi
  · simp only [List.append_assoc, List.cons_append, List.nil_append] at heq
    have hl := List.append_inj heq (by simp [natBits_length])
    have hj := dn_inj (natBits_inj (dn_lt _) (dn_lt _) hl.1)
    simp only [List.cons.injEq] at hl
    exact einfo_ext hj hl.2.1 hl.2.2.1 (code_of_codePart h h' hl.2.2.1 hl.2.2.2)
  · simp only [List.cons.injEq] at heq
    have a := h.2 hi
    have b := h'.2 hi
    exact einfo_ext (Fin.ext (a.1.trans b.1.symm)) (a.2.trans b.2.symm) heq.1
      (code_of_codePart h h' heq.1 heq.2)

lemma decPay_payWord {e : Fin (M1 x)} {ei : EInfo x C} (h : ei.WF e) :
    decPay e (payWord C e ei) = some ei := by
  have hex : ∃ ei' : EInfo x C, ei'.WF e ∧ payWord C e ei' = payWord C e ei := ⟨ei, h, rfl⟩
  unfold decPay
  rw [dif_pos hex]
  exact congrArg some (payWord_inj hex.choose_spec.1 h hex.choose_spec.2)

lemma decPay_spec {e : Fin (M1 x)} {w : List Bool} {ei : EInfo x C} (h : decPay e w = some ei) :
    ei.WF e ∧ payWord C e ei = w := by
  unfold decPay at h
  split_ifs at h with hh
  cases h; exact hh.choose_spec

/-! ### Entries and records are decoded exactly -/

lemma entry_inj {e : Fin (M1 x)} {ei ei' : EInfo x C} (g : Bool → Bool) (hg : Function.Injective g)
    (h : ei.WF e) (h' : ei'.WF e) (heq : entry e ei (g ei.b) = entry e ei' (g ei'.b)) :
    ei = ei' := by
  unfold entry at heq
  simp only [List.cons.injEq] at heq
  obtain ⟨hmb, heq⟩ := heq
  have hcode : ei.code = ei'.code := by
    cases hm : ei'.mb
    · have hm1 : ei.mb = false := hmb.trans hm
      rw [hm1, hm] at heq
      simp only [Bool.false_eq_true, if_false] at heq
      have hl := List.append_inj heq (by split_ifs <;> simp [natBits_length])
      simp only [List.cons.injEq, true_and] at hl
      exact code_of_codePart h h' hmb hl.2
    · exact code_of_codePart h h' hmb (by simp [codePart, hmb, hm])
  by_cases hi : IsItemE x e
  · rw [if_pos hi, if_pos hi] at heq
    simp only [List.append_assoc, List.cons_append, List.nil_append] at heq
    have hl := List.append_inj heq (by simp [natBits_length])
    have hj := dn_inj (natBits_inj (dn_lt _) (dn_lt _) hl.1)
    simp only [List.cons.injEq] at hl
    exact einfo_ext hj (hg hl.2.1) hmb hcode
  · have a := h.2 hi
    have b := h'.2 hi
    exact einfo_ext (Fin.ext (a.1.trans b.1.symm)) (a.2.trans b.2.symm) hmb hcode

/-- Pieces of a flat map of prefix-free families are read off one by one. -/
lemma flatMap_split {α : Type} (l : List α) (P : α → List Bool → Prop)
    (hP : ∀ e ∈ l, PFree (P e)) (f g : α → List Bool) (hf : ∀ e ∈ l, P e (f e))
    (hg : ∀ e ∈ l, P e (g e)) (s t : List Bool) (h : l.flatMap f ++ s = l.flatMap g ++ t) :
    (∀ e ∈ l, f e = g e) ∧ s = t := by
  induction l with
  | nil => simpa using h
  | cons e l ih =>
    simp only [List.flatMap_cons, List.append_assoc] at h
    have e1 := hP e List.mem_cons_self _ _ _ _ (hf e List.mem_cons_self) (hg e List.mem_cons_self) h
    rw [e1] at h
    have h2 := List.append_cancel_left h
    obtain ⟨a, b⟩ := ih (fun e' he' => hP e' (List.mem_cons_of_mem _ he'))
      (fun e' he' => hf e' (List.mem_cons_of_mem _ he'))
      (fun e' he' => hg e' (List.mem_cons_of_mem _ he')) h2
    refine ⟨fun e' he' => ?_, b⟩
    rcases List.mem_cons.1 he' with rfl | he'
    · exact e1
    · exact a e' he'

lemma recD_ext {d d' : RecD x C} (h1 : d.own = d'.own) (h2 : d.inc = d'.inc) (h3 : d.bdm = d'.bdm)
    (h4 : d.bdp = d'.bdp) : d = d' := by
  cases d; cases d'; simp_all

lemma recWord_inj {y : Fin (nV x)} {d d' : RecD x C} (h : d.WF y) (h' : d'.WF y)
    (heq : recWord C y d = recWord C y d') : d = d' := by
  let P : Fin (M1 x) → List Bool → Prop := fun e w =>
    if desEdge x y = some e then EntrySet (C := C) e w
    else if inEdge x y = some e then EntrySet (C := C) e w else w = []
  have hP : ∀ e ∈ edgesAt x y, PFree (P e) := by
    intro e _
    simp only [P]
    split_ifs
    · exact pfree_entry e
    · exact pfree_entry e
    · exact pfree_mono (pfree_len 0) (fun w h => by simp [h])
  have mem : ∀ d : RecD x C, d.WF y → ∀ e ∈ edgesAt x y, P e
      (if desEdge x y = some e then entry e d.own d.own.b
        else if inEdge x y = some e then (d.inc.map fun ei => entry e ei (!ei.b)).getD []
        else []) := by
    intro d hwf e _
    simp only [P]
    obtain ⟨h1, h2, -⟩ := hwf
    split_ifs with hd hi
    · rw [hd] at h1
      exact ⟨d.own, d.own.b, h1, rfl⟩
    · rw [hi] at h2
      obtain ⟨ei, hei, hwf'⟩ := h2
      refine ⟨ei, !ei.b, hwf', ?_⟩
      simp [hei]
    · rfl
  unfold recWord at heq
  obtain ⟨hpieces, htail⟩ := flatMap_split _ P hP _ _ (mem d h) (mem d' h') _ _ heq
  obtain ⟨o1, i1, b1⟩ := h
  obtain ⟨o2, i2, b2⟩ := h'
  apply recD_ext
  · cases hd : desEdge x y with
    | none =>
      rw [hd] at o1 o2
      exact o1.trans o2.symm
    | some e =>
      rw [hd] at o1 o2
      have he : e ∈ edgesAt x y := mem_edgesAt_iff.2 (Or.inl (desEdge_eq_some.1 hd).2)
      have := hpieces e he
      simp only [hd, if_true] at this
      exact entry_inj id (fun _ _ h => h) o1 o2 this
  · cases hi : inEdge x y with
    | none =>
      rw [hi] at i1 i2
      exact i1.trans i2.symm
    | some e =>
      rw [hi] at i1 i2
      obtain ⟨ei, hei, w1⟩ := i1
      obtain ⟨ei', hei', w2⟩ := i2
      have he : e ∈ edgesAt x y := mem_edgesAt_iff.2 (Or.inr (inEdge_eq_some.1 hi).2)
      have := hpieces e he
      simp only [desEdge_ne_inEdge hi, if_false, hi, if_true, hei, hei', Option.map_some,
        Option.getD_some] at this
      rw [hei, hei', entry_inj (fun b => !b) (fun a b h => by simpa using h) w1 w2 this]
  · by_cases hy : (y : ℕ) < n x
    · simp only [hy, if_true] at htail
      have hl := List.append_inj htail (by simp [natBits_length])
      exact bdNum_inj (natBits_inj (bdNum_lt _) (bdNum_lt _) hl.1)
    · exact (b1 (by omega)).1.trans (b2 (by omega)).1.symm
  · by_cases hy : (y : ℕ) < n x
    · simp only [hy, if_true] at htail
      have hl := List.append_inj htail (by simp [natBits_length])
      exact bdNum_inj (natBits_inj (bdNum_lt _) (bdNum_lt _) hl.2)
    · exact (b1 (by omega)).2.trans (b2 (by omega)).2.symm

lemma decRec_recWord {y : Fin (nV x)} {d : RecD x C} (h : d.WF y) :
    decRec (C := C) y (recWord C y d) = some d := by
  have hex : ∃ d' : RecD x C, d'.WF y ∧ recWord C y d' = recWord C y d := ⟨d, h, rfl⟩
  unfold decRec
  rw [dif_pos hex]
  exact congrArg some (recWord_inj hex.choose_spec.1 h hex.choose_spec.2)

/-! ### True records and their view -/

/-- The record data of `(𝔣, T)` and the codes at `y`: its primary fields, and the copy of the
fields of its incoming edge. -/
noncomputable def trueD (pr : Fin (nV x) → Prim x C) (y : Fin (nV x)) : RecD x C :=
  ⟨(pr y).own, (inEdge x y).map (fun e => (pr (ends x e).1).own), (pr y).bdm, (pr y).bdp⟩

lemma trueD_WF {pr : Fin (nV x) → Prim x C} (hpr : ∀ v, PrimShape v (pr v)) (y : Fin (nV x)) :
    (trueD pr y).WF y := by
  refine ⟨(hpr y).1, ?_, (hpr y).2⟩
  cases hi : inEdge x y with
  | none => simp [trueD, hi]
  | some e =>
    refine ⟨(pr (ends x e).1).own, by simp [trueD, hi], ?_⟩
    have := (hpr (ends x e).1).1
    rwa [desEdge_ends e (inEdge_eq_some.1 hi).1] at this

/-- The record of `y` for primary fields `pr`. -/
noncomputable def trueRec (pr : Fin (nV x) → Prim x C) (y : Fin (nV x)) : List Bool := recWord C y (trueD pr y)

/-- An edge with an end in `S`. -/
def Near (S : Finset (Fin (nV x))) (e : Fin (M1 x)) : Prop := (ends x e).1 ∈ S ∨ (ends x e).2 ∈ S

/-- The item edge of item `i`. -/
noncomputable def itemE (i : Fin (nI x)) : Fin (M1 x) := ⟨2 * nI x + i, by have := i.2; have := M1_eq x; omega⟩

lemma itemE_not_copy (i : Fin (nI x)) : ¬ IsCopy x (itemE i) := by
  unfold IsCopy itemE; simp

lemma ends_itemE (i : Fin (nI x)) :
    (ends x (itemE i)).1 = port x i false ∧ (ends x (itemE i)).2 = port x i true := by
  have h := ends_item x (itemE i) (by simp [itemE]) (by have := i.2; simp [itemE]; omega)
  unfold itemE at h ⊢
  simp only [Nat.add_sub_cancel_left] at h
  exact ⟨Fin.ext (by rw [h.1]; simp [port]), Fin.ext (by rw [h.2]; simp [port])⟩

lemma infoAt_true (pr : Fin (nV x) → Prim x C) (S : Finset (Fin (nV x))) (e : Fin (M1 x)) :
    (if (ends x e).1 ∈ S then infoAt (ends x e).1 (trueD pr (ends x e).1) e
      else if (ends x e).2 ∈ S then infoAt (ends x e).2 (trueD pr (ends x e).2) e else none) =
    if ¬ IsCopy x e ∧ Near S e then some (pr (ends x e).1).own else none := by
  by_cases hc : IsCopy x e
  · have h1 : ∀ y, desEdge x y ≠ some e := fun y h => (desEdge_eq_some.1 h).1 hc
    have h2 : ∀ y, inEdge x y ≠ some e := fun y h => (inEdge_eq_some.1 h).1 hc
    simp only [infoAt, h1, h2, if_false, hc, not_true_eq_false, false_and]
    split_ifs <;> rfl
  · unfold Near
    by_cases ha : (ends x e).1 ∈ S
    · simp [infoAt, ha, hc, desEdge_ends e hc, trueD]
    · by_cases hb : (ends x e).2 ∈ S
      · have hin := inEdge_ends e hc
        simp [infoAt, ha, hb, hc, desEdge_ne_inEdge hin, hin, trueD]
      · simp [ha, hb]

/-- **The view of true records**: the records of `(𝔣, T)` at the vertices of `S` say the fields,
memberships and codes of `pr` on the edges with an end in `S`. -/
lemma view_true {pr : Fin (nV x) → Prim x C} (hpr : ∀ v, PrimShape v (pr v))
    (S : Finset (Fin (nV x))) (recs : Fin (nV x) → List Bool)
    (hrecs : ∀ y ∈ S, recs y = trueRec pr y) :
    ∃ vw, view (C := C) S recs = some vw ∧
      (∀ e, Near S e → (e ∈ vw.2.1 ↔ e ∈ (primData pr).2.1)) ∧
      (∀ e, ¬ Near S e → (e ∈ vw.2.1 ↔ IsCopy x e)) ∧
      (∀ e, vw.2.2 e = if ¬ IsCopy x e ∧ Near S e then (pr (ends x e).1).own.code else none) ∧
      (∀ i, Near S (itemE i) → vw.1.j i = (primData pr).1.j i ∧ vw.1.b i = (primData pr).1.b i) ∧
      (∀ v, anchor x v ∈ S → vw.1.bdm v = (primData pr).1.bdm v ∧
        vw.1.bdp v = (primData pr).1.bdp v) := by
  have hv : ∀ y ∈ S, (decRec (C := C) y (recs y)).isSome := fun y hy => by
    rw [hrecs y hy, trueRec, decRec_recWord (trueD_WF hpr y)]; rfl
  have hd : ∀ y ∈ S, (decRec (C := C) y (recs y)).getD ⟨EInfo.dflt x C, none, none, none⟩ =
      trueD pr y := fun y hy => by
    rw [hrecs y hy, trueRec, decRec_recWord (trueD_WF hpr y)]; rfl
  have hinf : ∀ e, (if (ends x e).1 ∈ S then infoAt (ends x e).1
        ((decRec (C := C) (ends x e).1 (recs (ends x e).1)).getD
          ⟨EInfo.dflt x C, none, none, none⟩) e
      else if (ends x e).2 ∈ S then infoAt (ends x e).2
        ((decRec (C := C) (ends x e).2 (recs (ends x e).2)).getD
          ⟨EInfo.dflt x C, none, none, none⟩) e else none) =
      if ¬ IsCopy x e ∧ Near S e then some (pr (ends x e).1).own else none := by
    intro e
    rw [← infoAt_true pr S e]
    split_ifs with h1 h2
    · rw [hd _ h1]
    · rw [hd _ h2]
    · rfl
  unfold view
  rw [dif_pos hv]
  refine ⟨_, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro e hn
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, primData]
    rw [hinf e]
    by_cases hc : IsCopy x e
    · simp [hc]
    · simp [hc, hn]
  · intro e hn
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hinf e]
    simp [hn]
  · intro e
    simp only
    rw [hinf e]
    split_ifs <;> rfl
  · intro i hn
    simp only [primData]
    have h := hinf (itemE i)
    simp only [itemE] at h hn ⊢
    erw [h]
    have hc := itemE_not_copy i
    simp only [itemE] at hc
    have he := (ends_itemE i).1
    simp only [itemE] at he
    simp [hc, hn, he]
  · intro v hv'
    simp only [primData, hv', if_true]
    rw [hd _ hv']
    exact ⟨rfl, rfl⟩

end PaperII.Batch7.Proofs.TreePart
