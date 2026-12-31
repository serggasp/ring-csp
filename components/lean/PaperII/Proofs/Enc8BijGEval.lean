import PaperII.Proofs.Enc8BijGRec

/-! `enc:bijection` (Part G): **the evaluation at homes.** Operands and scalar reads with a home
are evaluated at the home task on its own slots (`evalOp_home`, `evalS_home`), operands without
home at the position (`evalOp_none`). The checks (H) of the instructions of a transcript, read at
the homes, together with the checks of the position cell on operands without home, are the local
consistency and the evaluation checks of the prefix codes (`insOK_iff`). -/

set_option linter.unusedSimpArgs false

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)}

/-! ### Evaluation at the home -/

lemma evalOp_home (cr : Fin (keyData x C).n → TaskCore x C) (p : Fin (keyData x C).n × Fin (keyData x C).n)
    (o : Opnd) {hm : Side × ℕ} (h : o.home = some hm) :
    evalOp b (recOf cr) p o = (homeTask (recOf cr) p hm).bind fun y => evalOpL b (cr y).sl y o.desc := by
  obtain ⟨home, d⟩ := o
  simp only at h
  subst h
  unfold evalOp
  simp only
  congr 1

lemma evalOp_none (r : ORec (keyData x C) (params x)) (p : Fin (keyData x C).n × Fin (keyData x C).n)
    (o : Opnd) (h : o.home = none) : evalOp b r p o = evalNH b p o.desc := by
  obtain ⟨home, d⟩ := o
  simp only at h
  subst h
  unfold evalOp
  cases d <;> rfl

lemma evalS_home (cr : Fin (keyData x C).n → TaskCore x C) (p : Fin (keyData x C).n × Fin (keyData x C).n)
    (hm : Side × ℕ) (d : SDesc) :
    evalS (recOf cr) p hm d = (homeTask (recOf cr) p hm).bind fun y => evalSL (cr y).sl d := by
  unfold evalS
  rfl

/-! ### The checks of an instruction -/

variable (b) in
/-- The evaluation check of a code on an operand at `𝔯` and `𝔭`. -/
def OpChk (r : ORec (keyData x C) (params x)) (p : Fin (keyData x C).n × Fin (keyData x C).n) (L : ℕ)
    (κ : Codes.Code) (o : Opnd) : Prop :=
  ∃ w, evalOp b r p o = some w ∧ L ≤ w.length ∧ κ.check L (wordFin L w)

variable (b) in
/-- The check of an instruction at `𝔯` and `𝔭` (at its home): the claimed scalar, the claimed bit,
the evaluation check of the code on every operand with the instruction's home. -/
def InsOK (r : ORec (keyData x C) (params x)) (p : Fin (keyData x C).n × Fin (keyData x C).n)
    (ins : InsC) : Prop :=
  match ins.1.ob with
  | .sread hm d v => evalS r p hm d = some v
  | .half o j bit => ∃ w, evalOp b r p o = some w ∧ w[j - 1]? = some bit
  | .pref o1 o2 L => ∃ κ, ins.2 = some κ ∧ ∀ o ∈ [o1, o2], o.home = some (ins.1.side, ins.1.lvl) →
      OpChk b r p L κ o

/-- The operands of an instruction have the instruction's home (where it matters). -/
def HomeFit (ins : InsC) : Prop :=
  match ins.1.ob with
  | .sread hm _ _ => hm = (ins.1.side, ins.1.lvl)
  | .half o _ _ => o.home = some (ins.1.side, ins.1.lvl)
  | .pref _ _ _ => True

/-- **(H) at the home is the check of the instruction.** -/
lemma homeOK_iff (cr : Fin (keyData x C).n → TaskCore x C) (p : Fin (keyData x C).n × Fin (keyData x C).n)
    (ins : InsC) (hf : HomeFit ins) {y : Fin (keyData x C).n}
    (hy : homeTask (recOf cr) p (ins.1.side, ins.1.lvl) = some y) :
    HomeOK b (cr y).sl y ins ↔ InsOK b (recOf cr) p ins := by
  obtain ⟨⟨s, l, ob⟩, κo⟩ := ins
  cases ob with
  | sread hm d v =>
    simp only [HomeFit] at hf
    subst hf
    simp only [HomeOK, InsOK, evalS_home, hy, Option.bind_some]
  | half o j bit =>
    simp only [HomeFit] at hf
    simp only [HomeOK, InsOK, evalOp_home cr p o hf, hy, Option.bind_some]
  | pref o1 o2 L =>
    simp only [HomeOK, InsOK, OpChk]
    constructor
    · rintro ⟨κ, hκ, h⟩
      refine ⟨κ, hκ, fun o ho hh => ?_⟩
      rw [evalOp_home cr p o hh, hy, Option.bind_some]
      exact h o ho hh
    · rintro ⟨κ, hκ, h⟩
      refine ⟨κ, hκ, fun o ho hh => ?_⟩
      have := h o ho hh
      rwa [evalOp_home cr p o hh, hy, Option.bind_some] at this

/-! ### The checks of a transcript -/

variable (b) in
/-- The part of an obligation checked at a home: a scalar read, a half on an operand with a home. -/
def HomePart (r : ORec (keyData x C) (params x)) (p : Fin (keyData x C).n × Fin (keyData x C).n) :
    Oblig → Prop
  | .sread hm d v => evalS r p hm d = some v
  | .half o j bit => o.home.isSome → ∃ w, evalOp b r p o = some w ∧ w[j - 1]? = some bit
  | .pref _ _ _ => True

variable (b) in
/-- The checks of the position cell on operands without home (`PosChk`). -/
def NoHomeOK (p : Fin (keyData x C).n × Fin (keyData x C).n) (obs : List Oblig) (cs : List Codes.Code) :
    Prop :=
  (∀ ob ∈ obs, match ob with
    | .half o j bit => o.home = none → ∃ w, evalNH b p o.desc = some w ∧ w[j - 1]? = some bit
    | _ => True) ∧
  ∀ (j : ℕ) e κ, (prefTests obs)[j]? = some e → cs[j]? = some κ →
    ∀ o ∈ [e.1, e.2.1], o.home = none →
      ∃ w, evalNH b p o.desc = some w ∧ e.2.2 ≤ w.length ∧ κ.check e.2.2 (wordFin e.2.2 w)

variable (b) in
/-- Local consistency and the evaluation checks of the prefix codes. -/
def FinalOK (r : ORec (keyData x C) (params x)) (p : Fin (keyData x C).n × Fin (keyData x C).n)
    (obs : List Oblig) (cs : List Codes.Code) : Prop :=
  LocCons b r p obs ∧ ∀ (j : ℕ) e κ, (prefTests obs)[j]? = some e → cs[j]? = some κ → codeChecks b r p e κ

lemma prefTests_cons_pref (o1 o2 : Opnd) (L : ℕ) (obs : List Oblig) :
    prefTests (.pref o1 o2 L :: obs) = (o1, o2, L) :: prefTests obs := by
  simp [prefTests]

lemma prefTests_cons_other (ob : Oblig) (h : ∀ o1 o2 L, ob ≠ .pref o1 o2 L) (obs : List Oblig) :
    prefTests (ob :: obs) = prefTests obs := by
  cases ob with
  | pref o1 o2 L => exact absurd rfl (h o1 o2 L)
  | _ => simp [prefTests]

/-- The instructions of a prefix test with its code. -/
lemma pref_instrs_iff (r : ORec (keyData x C) (params x)) (p : Fin (keyData x C).n × Fin (keyData x C).n)
    (o1 o2 : Opnd) (L : ℕ) (κ : Codes.Code) :
    (∀ ins ∈ (obInstrs (.pref o1 o2 L)).map (fun i => (i, some κ)), InsOK b r p ins) ↔
      ∀ o ∈ [o1, o2], o.home.isSome → OpChk b r p L κ o := by
  constructor
  · intro h o ho hs
    obtain ⟨hm, hhm⟩ := Option.isSome_iff_exists.1 hs
    have hmem : ((⟨hm.1, hm.2, .pref o1 o2 L⟩ : Instr), some κ) ∈
        (obInstrs (.pref o1 o2 L)).map (fun i => (i, some κ)) := by
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl <;> simp [obInstrs, hhm]
    obtain ⟨κ', hκ', h'⟩ := h _ hmem
    cases hκ'
    exact h' o ho (by rw [hhm])
  · intro h ins hins
    simp only [obInstrs, List.map_append, List.mem_append, List.mem_map] at hins
    rcases hins with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ <;>
    · split at hi
      · rename_i hm hhm
        simp only [List.mem_singleton] at hi
        subst hi
        exact ⟨κ, rfl, fun o ho hh => h o ho (by rw [hh]; rfl)⟩
      · simp at hi

lemma other_instrs_iff (r : ORec (keyData x C) (params x)) (p : Fin (keyData x C).n × Fin (keyData x C).n)
    (ob : Oblig) (h : ∀ o1 o2 L, ob ≠ .pref o1 o2 L) :
    (∀ ins ∈ (obInstrs ob).map (fun i => (i, (none : Option Codes.Code))), InsOK b r p ins) ↔
      HomePart b r p ob := by
  cases ob with
  | pref o1 o2 L => exact absurd rfl (h o1 o2 L)
  | sread hm d v =>
    simp [obInstrs, InsOK, HomePart]
  | half o j bit =>
    simp only [obInstrs, HomePart]
    cases hh : o.home with
    | none => simp
    | some hm => simp [InsOK]

/-- **The instructions of a transcript pass their checks** exactly if the home parts of its
obligations and the evaluation checks of its codes on operands with a home hold. -/
theorem instrs_iff (r : ORec (keyData x C) (params x)) (p : Fin (keyData x C).n × Fin (keyData x C).n) :
    ∀ (obs : List Oblig) (cs : List Codes.Code), cs.length = (prefTests obs).length →
    ((∀ ins ∈ instrsC obs cs, InsOK b r p ins) ↔
      (∀ ob ∈ obs, HomePart b r p ob) ∧
      ∀ (j : ℕ) e κ, (prefTests obs)[j]? = some e → cs[j]? = some κ →
        ∀ o ∈ [e.1, e.2.1], o.home.isSome → OpChk b r p e.2.2 κ o)
  | [], cs, h => by
    simp only [prefTests, List.filterMap_nil, List.length_nil, List.length_eq_zero_iff] at h
    subst h
    simp [instrsC]
  | ob :: obs, cs, h => by
    by_cases hp : ∃ o1 o2 L, ob = .pref o1 o2 L
    · obtain ⟨o1, o2, L, rfl⟩ := hp
      rw [prefTests_cons_pref] at h ⊢
      obtain ⟨κ, cs', rfl⟩ : ∃ κ cs', cs = κ :: cs' := by
        cases cs with
        | nil => simp at h
        | cons κ cs' => exact ⟨κ, cs', rfl⟩
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      have ih := instrs_iff r p obs cs' h
      simp only [instrsC, List.head?_cons, List.tail_cons, List.mem_append]
      rw [show (∀ ins, ins ∈ (obInstrs (.pref o1 o2 L)).map (fun i => (i, some κ)) ∨
          ins ∈ instrsC obs cs' → InsOK b r p ins) ↔
          (∀ ins ∈ (obInstrs (.pref o1 o2 L)).map (fun i => (i, some κ)), InsOK b r p ins) ∧
          (∀ ins ∈ instrsC obs cs', InsOK b r p ins) from
        ⟨fun h => ⟨fun i hi => h i (Or.inl hi), fun i hi => h i (Or.inr hi)⟩,
          fun h i hi => hi.elim (h.1 i) (h.2 i)⟩]
      rw [pref_instrs_iff, ih]
      constructor
      · rintro ⟨h0, h1, h2⟩
        refine ⟨fun ob hob => ?_, fun j e κ' he hκ => ?_⟩
        · simp only [List.mem_cons] at hob
          rcases hob with rfl | hob
          · trivial
          · exact h1 ob hob
        · cases j with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at he hκ
            subst he hκ
            exact h0
          | succ j =>
            simp only [List.getElem?_cons_succ] at he hκ
            exact h2 j e κ' he hκ
      · rintro ⟨h1, h2⟩
        refine ⟨h2 0 _ κ rfl rfl, fun ob hob => h1 ob (List.mem_cons_of_mem _ hob),
          fun j e κ' he hκ => h2 (j + 1) e κ' (by simpa using he) (by simpa using hκ)⟩
    · simp only [not_exists] at hp
      rw [prefTests_cons_other ob hp] at h ⊢
      have ih := instrs_iff r p obs cs h
      have hI : instrsC (ob :: obs) cs = (obInstrs ob).map (fun i => (i, none)) ++ instrsC obs cs := by
        cases ob with
        | pref o1 o2 L => exact absurd rfl (hp o1 o2 L)
        | _ => rfl
      rw [hI]
      simp only [List.mem_append]
      rw [show (∀ ins, ins ∈ (obInstrs ob).map (fun i => (i, (none : Option Codes.Code))) ∨
          ins ∈ instrsC obs cs → InsOK b r p ins) ↔
          (∀ ins ∈ (obInstrs ob).map (fun i => (i, (none : Option Codes.Code))), InsOK b r p ins) ∧
          (∀ ins ∈ instrsC obs cs, InsOK b r p ins) from
        ⟨fun h => ⟨fun i hi => h i (Or.inl hi), fun i hi => h i (Or.inr hi)⟩,
          fun h i hi => hi.elim (h.1 i) (h.2 i)⟩]
      rw [other_instrs_iff r p ob hp, ih]
      simp only [List.mem_cons, forall_eq_or_imp]
      tauto

lemma codeChecks_iff (r : ORec (keyData x C) (params x)) (p : Fin (keyData x C).n × Fin (keyData x C).n)
    (e : Opnd × Opnd × ℕ) (κ : Codes.Code) :
    codeChecks b r p e κ ↔ OpChk b r p e.2.2 κ e.1 ∧ OpChk b r p e.2.2 κ e.2.1 := by
  unfold codeChecks OpChk
  constructor
  · rintro ⟨w1, w2, h1, h2, l1, l2, c1, c2⟩
    exact ⟨⟨w1, h1, l1, c1⟩, ⟨w2, h2, l2, c2⟩⟩
  · rintro ⟨⟨w1, h1, l1, c1⟩, ⟨w2, h2, l2, c2⟩⟩
    exact ⟨w1, w2, h1, h2, l1, l2, c1, c2⟩

lemma opChk_none (r : ORec (keyData x C) (params x)) (p : Fin (keyData x C).n × Fin (keyData x C).n)
    (L : ℕ) (κ : Codes.Code) (o : Opnd) (h : o.home = none) :
    OpChk b r p L κ o ↔ ∃ w, evalNH b p o.desc = some w ∧ L ≤ w.length ∧ κ.check L (wordFin L w) := by
  unfold OpChk; rw [evalOp_none r p o h]

/-- **The checks at the homes and at the position are local consistency and the evaluation checks
of the codes.** -/
theorem checks_iff (r : ORec (keyData x C) (params x)) (p : Fin (keyData x C).n × Fin (keyData x C).n)
    (obs : List Oblig) (cs : List Codes.Code) (hl : cs.length = (prefTests obs).length) :
    ((∀ ins ∈ instrsC obs cs, InsOK b r p ins) ∧ NoHomeOK b p obs cs) ↔ FinalOK b r p obs cs := by
  rw [instrs_iff r p obs cs hl]
  unfold NoHomeOK FinalOK LocCons
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨fun ob hob => ?_, fun j e κ he hκ => ?_⟩
    · have a1 := h1 ob hob
      have a3 := h3 ob hob
      cases ob with
      | sread hm d v => exact a1
      | half o j bit =>
        cases hh : o.home with
        | none =>
          obtain ⟨w, hw, hb⟩ := a3 hh
          exact ⟨w, by rw [evalOp_none r p o hh]; exact hw, hb⟩
        | some hm => exact a1 (by rw [hh]; rfl)
      | pref => trivial
    · rw [codeChecks_iff]
      have k : ∀ o ∈ [e.1, e.2.1], OpChk b r p e.2.2 κ o := by
        intro o ho
        cases hh : o.home with
        | none => exact (opChk_none r p _ κ o hh).2 (h4 j e κ he hκ o ho hh)
        | some hm => exact h2 j e κ he hκ o ho (by rw [hh]; rfl)
      exact ⟨k _ (by simp), k _ (by simp)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨⟨fun ob hob => ?_, fun j e κ he hκ o ho _ => ?_⟩, fun ob hob => ?_, fun j e κ he hκ o ho hh => ?_⟩
    · have a1 := h1 ob hob
      cases ob with
      | sread hm d v => exact a1
      | half o j bit => exact fun _ => a1
      | pref => trivial
    · have := (codeChecks_iff r p e κ).1 (h2 j e κ he hκ)
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl
      · exact this.1
      · exact this.2
    · have a1 := h1 ob hob
      cases ob with
      | half o j bit =>
        intro hh
        obtain ⟨w, hw, hb⟩ := a1
        exact ⟨w, by rw [← evalOp_none r p o hh]; exact hw, hb⟩
      | _ => trivial
    · have := (codeChecks_iff r p e κ).1 (h2 j e κ he hκ)
      refine (opChk_none r p _ κ o hh).1 ?_
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl
      · exact this.1
      · exact this.2

end

end PaperII.Batch8.G.BijG
