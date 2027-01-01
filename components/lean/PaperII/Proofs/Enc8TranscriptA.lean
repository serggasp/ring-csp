/-
Paper II, Appendix A, Part G, `enc:transcript`: transcripts of the check program, node by node.
-/
import PaperII.Proofs.Enc8CheckProgB

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false

namespace PaperII.Batch8.G.Enc8Transcript

open PaperII.Batch8.G Finset Enc8CheckProg

/-! ### First differences -/

lemma cmpWords_diff_iff : ∀ (x y : List Bool), x.length = y.length → ∀ (j : ℕ) (bl : Bool),
    (cmpWords x y = .diff j bl ↔ 1 ≤ j ∧ j ≤ x.length ∧ x[j - 1]? = some bl ∧
      y[j - 1]? = some (!bl) ∧ x.take (j - 1) = y.take (j - 1))
  | [], [], _, j, bl => by simp
  | a :: x, c :: y, h, j, bl => by
    have hl : x.length = y.length := by simpa using h
    rw [cmpWords_cons]
    by_cases hac : a = c
    · subst hac
      simp only [ite_true]
      rcases j with _ | j
      · have : cshift (cmpWords x y) ≠ .diff 0 bl := by
          cases cmpWords x y <;> simp [cshift]
        simp only [this, false_iff]
        omega
      · have ih := cmpWords_diff_iff x y hl j bl
        rcases j with _ | j
        · have e1 : cshift (cmpWords x y) = .diff 1 bl ↔ cmpWords x y = .diff 0 bl := by
            cases cmpWords x y <;> simp [cshift]
          rw [e1, ih]
          simp
        · have e : cshift (cmpWords x y) = .diff (j + 1 + 1) bl ↔ cmpWords x y = .diff (j + 1) bl := by
            cases cmpWords x y <;> simp [cshift]
          rw [e, ih]
          simp only [List.length_cons, Nat.add_sub_cancel, List.getElem?_cons_succ,
            List.take_succ_cons, List.cons.injEq, true_and]
          constructor
          · rintro ⟨h1, h2, h3, h4, h5⟩; exact ⟨by omega, by omega, h3, h4, h5⟩
          · rintro ⟨h1, h2, h3, h4, h5⟩; exact ⟨by omega, by omega, h3, h4, h5⟩
    · simp only [hac, ite_false, CmpRes.diff.injEq]
      constructor
      · rintro ⟨rfl, rfl⟩
        refine ⟨le_rfl, by simp, rfl, ?_, by simp⟩
        cases a <;> cases c <;> simp_all
      · rintro ⟨h1, h2, h3, h4, h5⟩
        rcases j with _ | _ | j
        · omega
        · simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at h3 h4
          exact ⟨rfl, h3⟩
        · simp only [Nat.add_sub_cancel, List.take_succ_cons, List.cons.injEq] at h5
          exact absurd h5.1 hac
  | [], _ :: _, h, _, _ => by simp at h
  | _ :: _, [], h, _, _ => by simp at h


/-! ### Operands -/

section Ops

variable {K : KeyData} {P : GParams} {b : ExtBranch K} {r : ORec K P} {p : Fin K.n × Fin K.n}

@[simp] lemma wd_length (i : ℕ) (x : Fin K.n) : (wd (P := P) b i x).length = wcol P i := by
  simp [wd]

@[simp] lemma wdP_length (i : ℕ) (q : Fin K.n × Fin K.n) : (wdP (P := P) b i q).length = 2 * wcol P i := by
  simp [wdP]; ring

lemma evalOp_length {o : Opnd} {w : List Bool} (h : evalOp b r p o = some w) :
    w.length = o.desc.width P K := by
  rcases o with ⟨_ | hm, d⟩
  · cases d <;> simp [evalOp] at h
    subst h; simp [Desc.width]
  · cases ht : homeTask r p hm with
    | none => simp [evalOp, ht] at h
    | some x =>
      cases d with
      | self i => simp [evalOp, ht] at h; subst h; simp [Desc.width]
      | keyB => simp [evalOp, ht] at h; subst h; simp [Desc.width]
      | pos i => simp [evalOp, ht] at h
      | own i =>
        simp only [evalOp, ht, Option.bind_some] at h
        split_ifs at h with hi
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨y, -, rfl⟩ := h; simp [Desc.width]
      | wit i =>
        simp only [evalOp, ht, Option.bind_some] at h
        split_ifs at h with hi
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨y, -, rfl⟩ := h; simp [Desc.width]
      | thr i =>
        simp only [evalOp, ht, Option.bind_some] at h
        split_ifs at h with hi
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨y, -, rfl⟩ := h; simp [Desc.width]
      | entry i k =>
        simp only [evalOp, ht, Option.bind_some] at h
        split_ifs at h with hi
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨y, -, rfl⟩ := h; simp [Desc.width]
      | origO i =>
        simp only [evalOp, ht, Option.bind_some] at h
        split_ifs at h with hi
        simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
        obtain ⟨y, -, c, -, rfl⟩ := h; simp [Desc.width]
      | origL i k =>
        simp only [evalOp, ht, Option.bind_some] at h
        split_ifs at h with hi
        simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
        obtain ⟨y, -, c, -, rfl⟩ := h; simp [Desc.width]
      | origW i =>
        simp only [evalOp, ht, Option.bind_some] at h
        split_ifs at h with hi
        simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
        obtain ⟨y, -, c, -, rfl⟩ := h; simp [Desc.width]

lemma evalS_le_maxv (hI : InDom b r) {hm : Side × ℕ} {d : SDesc} {v : ℕ}
    (h : evalS r p hm d = some v) : v ≤ d.maxv P := by
  cases ht : homeTask r p hm with
  | none => simp [evalS, ht] at h
  | some x =>
    cases d with
    | sel i => simp only [evalS, ht, Option.bind_some] at h; split_ifs at h <;> simp at h <;>
        (try split_ifs at h) <;> simp_all [SDesc.maxv] <;> omega
    | ownNone i => simp only [evalS, ht, Option.bind_some] at h; split_ifs at h <;> simp at h <;>
        (try split_ifs at h) <;> simp_all [SDesc.maxv] <;> omega
    | thrNone i => simp only [evalS, ht, Option.bind_some] at h; split_ifs at h <;> simp at h <;>
        (try split_ifs at h) <;> simp_all [SDesc.maxv] <;> omega
    | len i =>
      simp only [evalS, ht, Option.bind_some] at h
      split_ifs at h with hi
      simp only [Option.some.injEq] at h
      subst h
      exact (hI ⟨i, hi⟩ x).2.2.1

end Ops


/-! ### Valid transcripts -/

section Valid

variable {K : KeyData} {P : GParams} {b : ExtBranch K} {r : ORec K P} {p : Fin K.n × Fin K.n}

lemma locCons_nil : LocCons b r p [] := by simp [LocCons]
lemma prefixOK_nil : PrefixOK b r p [] := by simp [PrefixOK]

lemma locCons_append {l1 l2 : List Oblig} :
    LocCons b r p (l1 ++ l2) ↔ LocCons b r p l1 ∧ LocCons b r p l2 := by
  simp only [LocCons, List.mem_append]
  constructor
  · intro h; exact ⟨fun ob hob => h ob (Or.inl hob), fun ob hob => h ob (Or.inr hob)⟩
  · rintro ⟨h1, h2⟩ ob (hob | hob)
    · exact h1 ob hob
    · exact h2 ob hob

lemma prefixOK_append {l1 l2 : List Oblig} :
    PrefixOK b r p (l1 ++ l2) ↔ PrefixOK b r p l1 ∧ PrefixOK b r p l2 := by
  simp only [PrefixOK, List.mem_append]
  constructor
  · intro h; exact ⟨fun ob hob => h ob (Or.inl hob), fun ob hob => h ob (Or.inr hob)⟩
  · rintro ⟨h1, h2⟩ ob (hob | hob)
    · exact h1 ob hob
    · exact h2 ob hob

lemma locCons_cons {ob : Oblig} {l : List Oblig} :
    LocCons b r p (ob :: l) ↔ LocCons b r p [ob] ∧ LocCons b r p l := locCons_append (l1 := [ob])

lemma prefixOK_cons {ob : Oblig} {l : List Oblig} :
    PrefixOK b r p (ob :: l) ↔ PrefixOK b r p [ob] ∧ PrefixOK b r p l := prefixOK_append (l1 := [ob])

@[simp] lemma locCons_sread {hm : Side × ℕ} {d : SDesc} {v : ℕ} :
    LocCons b r p [.sread hm d v] ↔ evalS r p hm d = some v := by simp [LocCons]

@[simp] lemma prefixOK_sread {hm : Side × ℕ} {d : SDesc} {v : ℕ} :
    PrefixOK b r p [.sread hm d v] := by simp [PrefixOK]

@[simp] lemma locCons_pref {o1 o2 : Opnd} {L : ℕ} : LocCons b r p [.pref o1 o2 L] := by
  simp [LocCons]

@[simp] lemma prefixOK_half {o : Opnd} {j : ℕ} {bit : Bool} : PrefixOK b r p [.half o j bit] := by
  simp [PrefixOK]

@[simp] lemma locCons_half {o : Opnd} {j : ℕ} {bit : Bool} :
    LocCons b r p [.half o j bit] ↔ ∃ w, evalOp b r p o = some w ∧ w[j - 1]? = some bit := by
  simp [LocCons]

@[simp] lemma prefixOK_pref {o1 o2 : Opnd} {L : ℕ} :
    PrefixOK b r p [.pref o1 o2 L] ↔ ∃ w1 w2, evalOp b r p o1 = some w1 ∧ evalOp b r p o2 = some w2 ∧
      L ≤ w1.length ∧ L ≤ w2.length ∧ w1.take L = w2.take L := by
  simp [PrefixOK]

@[simp] lemma locCons_sread_only {hm : Side × ℕ} {d : SDesc} {v : ℕ} :
    PrefixOK b r p [.sread hm d v] := by simp [PrefixOK]

variable (P K b r p) in
/-- A transcript `t` of `Pr` is valid at `𝔯`: replay defined, locally consistent, prefix tests
true. -/
def Valid (Pr : Prog) (t : List TItem) : Prop :=
  ∃ obs bits, replay P K Pr t = some (obs, bits) ∧ LocCons b r p obs ∧ PrefixOK b r p obs

variable (P K b r p) in
/-- The transcript facts of a program at `𝔯`: at most one valid transcript; a valid transcript
forces the output `1`; the output `1` has a valid transcript. -/
def Phi (Pr : Prog) : Prop :=
  (∀ t t', Valid K P b r p Pr t → Valid K P b r p Pr t' → t = t') ∧
  (∀ t, Valid K P b r p Pr t → run b r p Pr = some true) ∧
  (run b r p Pr = some true → ∃ t, Valid K P b r p Pr t)

lemma phi_out (bit : Bool) : Phi K P b r p (.out bit) := by
  have hv : ∀ t, Valid K P b r p (.out bit) t ↔ bit = true ∧ t = [] := by
    intro t
    constructor
    · rintro ⟨obs, bits, h, -, -⟩
      cases bit <;> cases t <;> simp [replay] at h ⊢
    · rintro ⟨rfl, rfl⟩
      exact ⟨[], 0, by simp [replay], locCons_nil, prefixOK_nil⟩
  refine ⟨fun t t' h h' => ?_, fun t h => ?_, fun h => ?_⟩
  · rw [(hv t).1 h |>.2, (hv t').1 h' |>.2]
  · rw [(hv t).1 h |>.1]; rfl
  · simp only [run, Option.some.injEq] at h
    exact ⟨[], (hv []).2 ⟨h, rfl⟩⟩

lemma valid_read_iff {hm : Side × ℕ} {d : SDesc} {next : ℕ → Prog} {t : List TItem} :
    Valid K P b r p (.read hm d next) t ↔ ∃ v rest, t = .read v :: rest ∧ v ≤ d.maxv P ∧
      evalS r p hm d = some v ∧ Valid K P b r p (next v) rest := by
  constructor
  · rintro ⟨obs, bits, h, hl, hp⟩
    rcases t with _ | ⟨it, rest⟩
    · simp [replay] at h
    cases it with
    | read v =>
      simp only [replay] at h
      split_ifs at h with hv
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨obs', bits'⟩, h1, h2⟩ := h
      simp only [Prod.mk.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      rw [locCons_cons, locCons_sread] at hl
      rw [prefixOK_cons] at hp
      exact ⟨v, rest, rfl, hv, hl.1, obs', bits', h1, hl.2, hp.2⟩
    | _ => simp [replay] at h
  · rintro ⟨v, rest, rfl, hv, he, obs', bits', h1, hl, hp⟩
    refine ⟨.sread hm d v :: obs',
      bits' + (match d with | .len i => Nat.clog 2 (P.t i + 1) | _ => 1), ?_, ?_, ?_⟩
    · simp only [replay, hv, ite_true, h1, Option.map_some]
      cases d <;> rfl
    · rw [locCons_cons, locCons_sread]; exact ⟨he, hl⟩
    · rw [prefixOK_cons]; exact ⟨prefixOK_sread, hp⟩

lemma phi_read (hI : InDom b r) {hm : Side × ℕ} {d : SDesc} {next : ℕ → Prog}
    (ih : ∀ v, evalS r p hm d = some v → Phi K P b r p (next v)) :
    Phi K P b r p (.read hm d next) := by
  refine ⟨fun t t' h h' => ?_, fun t h => ?_, fun h => ?_⟩
  · obtain ⟨v, rest, rfl, -, he, hv⟩ := valid_read_iff.1 h
    obtain ⟨v', rest', rfl, -, he', hv'⟩ := valid_read_iff.1 h'
    rw [he] at he'; cases he'
    rw [(ih v he).1 rest rest' hv hv']
  · obtain ⟨v, rest, rfl, -, he, hv⟩ := valid_read_iff.1 h
    simp only [run, he, Option.bind_some]
    exact (ih v he).2.1 rest hv
  · simp only [run] at h
    cases he : evalS r p hm d with
    | none => rw [he] at h; cases h
    | some v =>
      rw [he, Option.bind_some] at h
      obtain ⟨rest, hrest⟩ := (ih v he).2.2 h
      exact ⟨_, valid_read_iff.2 ⟨v, rest, rfl, evalS_le_maxv hI he, he, hrest⟩⟩


lemma valid_cmp_iff {o1 o2 : Opnd} {next : CmpRes → Prog} {t : List TItem} :
    Valid K P b r p (.cmp o1 o2 next) t ↔
      (∃ rest, t = .eq :: rest ∧ PrefixOK b r p [.pref o1 o2 (o1.desc.width P K)] ∧
        Valid K P b r p (next .eq) rest) ∨
      (∃ j b1 b2 rest, t = .diff j b1 b2 :: rest ∧ 1 ≤ j ∧ j ≤ o1.desc.width P K ∧ b1 ≠ b2 ∧
        LocCons b r p (diffObl o1 o2 j b1 b2) ∧ PrefixOK b r p (diffObl o1 o2 j b1 b2) ∧
        Valid K P b r p (next (.diff j b1)) rest) := by
  constructor
  · rintro ⟨obs, bits, h, hl, hp⟩
    rcases t with _ | ⟨it, rest⟩
    · simp [replay] at h
    cases it with
    | eq =>
      simp only [replay, Option.map_eq_some_iff] at h
      obtain ⟨⟨obs', bits'⟩, h1, h2⟩ := h
      simp only [Prod.mk.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      rw [prefixOK_cons] at hp; rw [locCons_cons] at hl
      exact Or.inl ⟨rest, rfl, hp.1, obs', bits', h1, hl.2, hp.2⟩
    | diff j b1 b2 =>
      simp only [replay] at h
      split_ifs at h with hc
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨obs', bits'⟩, h1, h2⟩ := h
      simp only [Prod.mk.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      rw [prefixOK_append] at hp; rw [locCons_append] at hl
      exact Or.inr ⟨j, b1, b2, rest, rfl, hc.1, hc.2.1, hc.2.2, hl.1, hp.1, obs', bits', h1, hl.2, hp.2⟩
    | _ => simp [replay] at h
  · rintro (⟨rest, rfl, hp1, obs', bits', h1, hl, hp⟩ | ⟨j, b1, b2, rest, rfl, hj1, hj2, hb, hl1, hp1,
      obs', bits', h1, hl, hp⟩)
    · refine ⟨.pref o1 o2 (o1.desc.width P K) :: obs', bits' + Nat.clog 2 (2 * o1.desc.width P K + 1),
        ?_, ?_, ?_⟩
      · simp only [replay, h1, Option.map_some]
      · rw [locCons_cons]; exact ⟨locCons_pref, hl⟩
      · rw [prefixOK_cons]; exact ⟨hp1, hp⟩
    · refine ⟨diffObl o1 o2 j b1 b2 ++ obs', bits' + Nat.clog 2 (2 * o1.desc.width P K + 1) + 2,
        ?_, ?_, ?_⟩
      · simp only [replay, hj1, hj2, ne_eq, hb, not_false_eq_true, and_self, ite_true, h1,
          Option.map_some]
      · rw [locCons_append]; exact ⟨hl1, hl⟩
      · rw [prefixOK_append]; exact ⟨hp1, hp⟩

/-- The transcript item of a comparison outcome. -/
def cmpItem : CmpRes → TItem
  | .eq => .eq
  | .diff j bl => .diff j bl (!bl)

lemma valid_cmp_some {o1 o2 : Opnd} {next : CmpRes → Prog} {x y : List Bool}
    (hx : evalOp b r p o1 = some x) (hy : evalOp b r p o2 = some y)
    (hw : o1.desc.width P K = o2.desc.width P K) {t : List TItem} :
    Valid K P b r p (.cmp o1 o2 next) t ↔
      ∃ rest, t = cmpItem (cmpWords x y) :: rest ∧ Valid K P b r p (next (cmpWords x y)) rest := by
  have lx := evalOp_length hx
  have ly := evalOp_length hy
  have hxy : x.length = y.length := by rw [lx, ly, hw]
  rw [valid_cmp_iff]
  constructor
  · rintro (⟨rest, rfl, hp1, hv⟩ | ⟨j, b1, b2, rest, rfl, hj1, hj2, hb, hl1, hp1, hv⟩)
    · rw [prefixOK_pref] at hp1
      obtain ⟨w1, w2, h1, h2, -, -, h3⟩ := hp1
      rw [hx] at h1; cases h1; rw [hy] at h2; cases h2
      rw [← lx, List.take_length, hxy, List.take_length] at h3
      subst h3
      rw [cmpWords_self]
      exact ⟨rest, rfl, hv⟩
    · simp only [diffObl] at hl1 hp1
      rw [locCons_append, locCons_cons, locCons_half, locCons_half] at hl1
      rw [prefixOK_append] at hp1
      obtain ⟨⟨⟨w1, h1, e1⟩, ⟨w2, h2, e2⟩⟩, -⟩ := hl1
      rw [hx] at h1; cases h1; rw [hy] at h2; cases h2
      have hb2 : b2 = !b1 := by cases b1 <;> cases b2 <;> simp_all
      subst hb2
      have htake : x.take (j - 1) = y.take (j - 1) := by
        by_cases hj : 2 ≤ j
        · have := hp1.2
          simp only [hj, ite_true, prefixOK_pref] at this
          obtain ⟨w1, w2, h1, h2, -, -, h3⟩ := this
          rw [hx] at h1; cases h1; rw [hy] at h2; cases h2
          exact h3
        · rw [show j - 1 = 0 by omega]; simp
      have hc : cmpWords x y = .diff j b1 :=
        (cmpWords_diff_iff x y hxy j b1).2 ⟨hj1, by omega, e1, e2, htake⟩
      rw [hc]
      exact ⟨rest, rfl, hv⟩
  · rintro ⟨rest, rfl, hv⟩
    cases hc : cmpWords x y with
    | eq =>
      rw [hc] at hv
      have := (cmpWords_eq_iff x y hxy).1 hc
      subst this
      refine Or.inl ⟨rest, rfl, ?_, hv⟩
      rw [prefixOK_pref]
      exact ⟨x, x, hx, hy, by omega, by omega, rfl⟩
    | diff j bl =>
      rw [hc] at hv
      obtain ⟨hj1, hj2, e1, e2, htake⟩ := (cmpWords_diff_iff x y hxy j bl).1 hc
      refine Or.inr ⟨j, bl, !bl, rest, rfl, hj1, by omega, by cases bl <;> simp, ?_, ?_, hv⟩
      · simp only [diffObl]
        rw [locCons_append, locCons_cons, locCons_half, locCons_half]
        refine ⟨⟨⟨x, hx, e1⟩, ⟨y, hy, e2⟩⟩, ?_⟩
        split_ifs
        · exact locCons_pref
        · exact locCons_nil
      · simp only [diffObl]
        rw [prefixOK_append]
        refine ⟨by simp [PrefixOK], ?_⟩
        split_ifs
        · rw [prefixOK_pref]; exact ⟨x, y, hx, hy, by omega, by omega, htake⟩
        · exact prefixOK_nil

lemma valid_cmp_none {o1 o2 : Opnd} {next : CmpRes → Prog} {t : List TItem}
    (h : evalOp b r p o1 = none ∨ evalOp b r p o2 = none) :
    ¬ Valid K P b r p (.cmp o1 o2 next) t := by
  rw [valid_cmp_iff]
  rintro (⟨rest, rfl, hp1, -⟩ | ⟨j, b1, b2, rest, rfl, -, -, -, hl1, -, -⟩)
  · rw [prefixOK_pref] at hp1
    obtain ⟨w1, w2, h1, h2, -⟩ := hp1
    rcases h with h | h <;> simp_all
  · simp only [diffObl] at hl1
    rw [locCons_append, locCons_cons, locCons_half, locCons_half] at hl1
    obtain ⟨⟨⟨w1, h1, -⟩, ⟨w2, h2, -⟩⟩, -⟩ := hl1
    rcases h with h | h <;> simp_all

lemma phi_cmp {o1 o2 : Opnd} {next : CmpRes → Prog} (hw : o1.desc.width P K = o2.desc.width P K)
    (ih : ∀ x y, evalOp b r p o1 = some x → evalOp b r p o2 = some y →
      Phi K P b r p (next (cmpWords x y))) :
    Phi K P b r p (.cmp o1 o2 next) := by
  cases hx : evalOp b r p o1 with
  | none =>
    refine ⟨fun t t' h => absurd h (valid_cmp_none (Or.inl hx)), fun t h => absurd h
      (valid_cmp_none (Or.inl hx)), fun h => ?_⟩
    simp [run, hx] at h
  | some x =>
    cases hy : evalOp b r p o2 with
    | none =>
      refine ⟨fun t t' h => absurd h (valid_cmp_none (Or.inr hy)), fun t h => absurd h
        (valid_cmp_none (Or.inr hy)), fun h => ?_⟩
      simp [run, hx, hy] at h
    | some y =>
      have IH := ih x y hx hy
      refine ⟨fun t t' h h' => ?_, fun t h => ?_, fun h => ?_⟩
      · obtain ⟨rest, rfl, hv⟩ := (valid_cmp_some hx hy hw).1 h
        obtain ⟨rest', rfl, hv'⟩ := (valid_cmp_some hx hy hw).1 h'
        rw [IH.1 rest rest' hv hv']
      · obtain ⟨rest, rfl, hv⟩ := (valid_cmp_some hx hy hw).1 h
        simp only [run, hx, hy, Option.bind_some]
        exact IH.2.1 rest hv
      · simp only [run, hx, hy, Option.bind_some] at h
        obtain ⟨rest, hrest⟩ := IH.2.2 h
        exact ⟨_, (valid_cmp_some hx hy hw).2 ⟨rest, rfl, hrest⟩⟩


/-- The claimed first differences of a gap claim `(q, m)` (the items after `gap q m`). -/
def GapDiffs (b : ExtBranch K) (r : ORec K P) (p : Fin K.n × Fin K.n) (o : Opnd) (hm : Side × ℕ)
    (i q m w : ℕ) (ds : List TItem) : Prop :=
  (q = 0 ∧ m = 0 ∧ ds = []) ∨
  (q = 0 ∧ 0 < m ∧ ∃ j, ds = [.diff j false true] ∧ 1 ≤ j ∧ j ≤ w ∧
    LocCons b r p (diffObl o (entryOp hm i 1) j false true) ∧
    PrefixOK b r p (diffObl o (entryOp hm i 1) j false true)) ∨
  (1 ≤ q ∧ q = m ∧ ∃ j, ds = [.diff j true false] ∧ 1 ≤ j ∧ j ≤ w ∧
    LocCons b r p (diffObl o (entryOp hm i q) j true false) ∧
    PrefixOK b r p (diffObl o (entryOp hm i q) j true false)) ∨
  (1 ≤ q ∧ q < m ∧ ∃ j j', ds = [.diff j true false, .diff j' false true] ∧ 1 ≤ j ∧ j ≤ w ∧
    1 ≤ j' ∧ j' ≤ w ∧
    LocCons b r p (diffObl o (entryOp hm i q) j true false) ∧
    PrefixOK b r p (diffObl o (entryOp hm i q) j true false) ∧
    LocCons b r p (diffObl o (entryOp hm i (q + 1)) j' false true) ∧
    PrefixOK b r p (diffObl o (entryOp hm i (q + 1)) j' false true))

lemma valid_search_iff {o : Opnd} {hm : Side × ℕ} {i : ℕ} {next : SrchRes → Prog}
    {t : List TItem} :
    Valid K P b r p (.search o hm i next) t ↔
      (∃ q rest, t = .hit q :: rest ∧ 1 ≤ q ∧ q ≤ P.t i ∧
        PrefixOK b r p [.pref o (entryOp hm i q) (o.desc.width P K)] ∧
        Valid K P b r p (next (.hit q)) rest) ∨
      (∃ q m ds rest, t = .gap q m :: (ds ++ rest) ∧ q ≤ m ∧ m ≤ P.t i ∧
        evalS r p hm (.len i) = some m ∧ GapDiffs b r p o hm i q m (o.desc.width P K) ds ∧
        Valid K P b r p (next (.gap q)) rest) := by
  constructor
  · rintro ⟨obs, bits, h, hl, hp⟩
    rcases t with _ | ⟨it, rest⟩
    · simp [replay] at h
    cases it with
    | hit q =>
      simp only [replay] at h
      split_ifs at h with hc
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨obs', bits'⟩, h1, h2⟩ := h
      simp only [Prod.mk.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      rw [prefixOK_cons] at hp; rw [locCons_cons] at hl
      exact Or.inl ⟨q, rest, rfl, hc.1, hc.2, hp.1, obs', bits', h1, hl.2, hp.2⟩
    | gap q m =>
      simp only [replay] at h
      split_ifs at h with hc
      rcases q with _ | q
      · by_cases hqm : 0 < m
        · rcases rest with _ | ⟨it2, rest2⟩
          · simp [hqm] at h
          cases it2 with
          | diff j b1 b2 =>
            simp only [hqm, decide_true] at h
            split_ifs at h with hc2
            simp only [Option.map_eq_some_iff] at h
            obtain ⟨⟨obs', bits'⟩, h1, h2⟩ := h
            simp only [Prod.mk.injEq] at h2
            obtain ⟨rfl, rfl⟩ := h2
            obtain ⟨hj1, hj2, rfl, rfl⟩ := hc2
            simp only [List.cons_append, List.append_assoc] at hl hp
            rw [locCons_cons, locCons_sread, locCons_append] at hl
            rw [prefixOK_cons, prefixOK_append] at hp
            exact Or.inr ⟨0, m, [.diff j false true], rest2, rfl, hc.1, hc.2, hl.1,
              Or.inr (Or.inl ⟨rfl, hqm, j, rfl, hj1, hj2, hl.2.1, hp.2.1⟩), obs', bits', h1, hl.2.2,
              hp.2.2⟩
          | _ => simp [hqm] at h
        · have hm0 : m = 0 := by omega
          subst hm0
          simp only [lt_self_iff_false, decide_false] at h
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨⟨obs', bits'⟩, h1, h2⟩ := h
          simp only [Prod.mk.injEq] at h2
          obtain ⟨rfl, rfl⟩ := h2
          rw [locCons_cons, locCons_sread] at hl
          rw [prefixOK_cons] at hp
          exact Or.inr ⟨0, 0, [], rest, rfl, hc.1, hc.2, hl.1, Or.inl ⟨rfl, rfl, rfl⟩, obs', bits', h1,
            hl.2, hp.2⟩
      · by_cases hqm : q + 1 < m
        · rcases rest with _ | ⟨it2, _ | ⟨it3, rest3⟩⟩
          · simp [hqm] at h
          · cases it2 <;> simp [hqm] at h
          cases it2 with
          | diff j b1 b2 =>
            cases it3 with
            | diff j' b1' b2' =>
              simp only [hqm, decide_true] at h
              split_ifs at h with hc2
              simp only [Option.map_eq_some_iff] at h
              obtain ⟨⟨obs', bits'⟩, h1, h2⟩ := h
              simp only [Prod.mk.injEq] at h2
              obtain ⟨rfl, rfl⟩ := h2
              obtain ⟨hj1, hj2, rfl, rfl, hj1', hj2', rfl, rfl⟩ := hc2
              simp only [List.cons_append, List.append_assoc] at hl hp
              rw [locCons_cons, locCons_sread, locCons_append, locCons_append] at hl
              rw [prefixOK_cons, prefixOK_append, prefixOK_append] at hp
              exact Or.inr ⟨q + 1, m, [.diff j true false, .diff j' false true], rest3, rfl, hc.1,
                hc.2, hl.1, Or.inr (Or.inr (Or.inr ⟨by omega, hqm, j, j', rfl, hj1, hj2, hj1', hj2',
                hl.2.1, hp.2.1, hl.2.2.1, hp.2.2.1⟩)), obs', bits', h1, hl.2.2.2, hp.2.2.2⟩
            | _ => simp [hqm] at h
          | _ => simp [hqm] at h
        · have hqm' : q + 1 = m := by omega
          subst hqm'
          rcases rest with _ | ⟨it2, rest2⟩
          · simp at h
          cases it2 with
          | diff j b1 b2 =>
            simp only [lt_self_iff_false, decide_false] at h
            split_ifs at h with hc2
            simp only [Option.map_eq_some_iff] at h
            obtain ⟨⟨obs', bits'⟩, h1, h2⟩ := h
            simp only [Prod.mk.injEq] at h2
            obtain ⟨rfl, rfl⟩ := h2
            obtain ⟨hj1, hj2, rfl, rfl⟩ := hc2
            simp only [List.cons_append, List.append_assoc] at hl hp
            rw [locCons_cons, locCons_sread, locCons_append] at hl
            rw [prefixOK_cons, prefixOK_append] at hp
            exact Or.inr ⟨q + 1, q + 1, [.diff j true false], rest2, rfl, hc.1, hc.2, hl.1,
              Or.inr (Or.inr (Or.inl ⟨by omega, rfl, j, rfl, hj1, hj2, hl.2.1, hp.2.1⟩)), obs', bits',
              h1, hl.2.2, hp.2.2⟩
          | _ => simp at h
    | _ => simp [replay] at h
  · rintro (⟨q, rest, rfl, hq1, hq2, hp1, obs', bits', h1, hl, hp⟩ |
      ⟨q, m, ds, rest, rfl, hqm, hmt, hev, hds, obs', bits', h1, hl, hp⟩)
    · refine ⟨.pref o (entryOp hm i q) (o.desc.width P K) :: obs', bits' + Nat.clog 2 (2 * P.t i + 2),
        ?_, ?_, ?_⟩
      · simp only [replay, hq1, hq2, and_self, ite_true, h1, Option.map_some]
      · rw [locCons_cons]; exact ⟨locCons_pref, hl⟩
      · rw [prefixOK_cons]; exact ⟨hp1, hp⟩
    · rcases hds with ⟨rfl, rfl, rfl⟩ | ⟨rfl, hm0, j, rfl, hj1, hj2, hl1, hp1⟩ |
        ⟨hq1, rfl, j, rfl, hj1, hj2, hl1, hp1⟩ |
        ⟨hq1, hqm', j, j', rfl, hj1, hj2, hj1', hj2', hl1, hp1, hl2, hp2⟩
      · refine ⟨.sread hm (.len i) 0 :: obs',
          bits' + Nat.clog 2 (2 * P.t i + 2) + Nat.clog 2 (P.t i + 1), ?_, ?_, ?_⟩
        · simp only [replay, hmt, le_refl, and_self, ite_true, lt_self_iff_false, decide_false,
            List.nil_append, h1, Option.map_some]
        · rw [locCons_cons, locCons_sread]; exact ⟨hev, hl⟩
        · rw [prefixOK_cons]; exact ⟨prefixOK_sread, hp⟩
      · refine ⟨.sread hm (.len i) m :: diffObl o (entryOp hm i 1) j false true ++ obs',
          bits' + Nat.clog 2 (2 * P.t i + 2) + Nat.clog 2 (P.t i + 1) +
            (Nat.clog 2 (2 * o.desc.width P K) + 1 + 2), ?_, ?_, ?_⟩
        · simp only [replay, hmt, zero_le, and_self, ite_true, hm0, decide_true,
            List.singleton_append, hj1, hj2, h1, Option.map_some]
        · simp only [List.cons_append]
          rw [locCons_cons, locCons_sread, locCons_append]; exact ⟨hev, hl1, hl⟩
        · simp only [List.cons_append]
          rw [prefixOK_cons, prefixOK_append]; exact ⟨prefixOK_sread, hp1, hp⟩
      · obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
        refine ⟨.sread hm (.len i) (q' + 1) :: diffObl o (entryOp hm i (q' + 1)) j true false ++ obs',
          bits' + Nat.clog 2 (2 * P.t i + 2) + Nat.clog 2 (P.t i + 1) +
            (Nat.clog 2 (2 * o.desc.width P K) + 1 + 2), ?_, ?_, ?_⟩
        · simp only [replay, hmt, le_refl, and_self, ite_true, lt_self_iff_false, decide_false,
            List.singleton_append, hj1, hj2, h1, Option.map_some]
        · simp only [List.cons_append]
          rw [locCons_cons, locCons_sread, locCons_append]; exact ⟨hev, hl1, hl⟩
        · simp only [List.cons_append]
          rw [prefixOK_cons, prefixOK_append]; exact ⟨prefixOK_sread, hp1, hp⟩
      · obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
        refine ⟨.sread hm (.len i) m :: diffObl o (entryOp hm i (q' + 1)) j true false ++
          diffObl o (entryOp hm i (q' + 2)) j' false true ++ obs',
          bits' + Nat.clog 2 (2 * P.t i + 2) + Nat.clog 2 (P.t i + 1) +
            2 * (Nat.clog 2 (2 * o.desc.width P K) + 1 + 2), ?_, ?_, ?_⟩
        · simp only [replay, hmt, hqm, hqm', and_self, ite_true, decide_true,
            List.cons_append, List.singleton_append, hj1, hj2, hj1', hj2', List.nil_append, h1,
            Option.map_some]
        · simp only [List.cons_append, List.append_assoc]
          rw [locCons_cons, locCons_sread, locCons_append, locCons_append]; exact ⟨hev, hl1, hl2, hl⟩
        · simp only [List.cons_append, List.append_assoc]
          rw [prefixOK_cons, prefixOK_append, prefixOK_append]; exact ⟨prefixOK_sread, hp1, hp2, hp⟩

lemma diffOK_iff {o1 o2 : Opnd} {x : List Bool} (hx : evalOp b r p o1 = some x)
    (hlen : ∀ y, evalOp b r p o2 = some y → y.length = x.length) {j : ℕ} {b1 b2 : Bool}
    (hb : b2 = !b1) :
    (1 ≤ j ∧ j ≤ x.length ∧ LocCons b r p (diffObl o1 o2 j b1 b2) ∧
      PrefixOK b r p (diffObl o1 o2 j b1 b2)) ↔
      ∃ y, evalOp b r p o2 = some y ∧ cmpWords x y = .diff j b1 := by
  subst hb
  constructor
  · rintro ⟨hj1, hj2, hl1, hp1⟩
    simp only [diffObl] at hl1 hp1
    rw [locCons_append, locCons_cons, locCons_half, locCons_half] at hl1
    rw [prefixOK_append] at hp1
    obtain ⟨⟨⟨w1, h1, e1⟩, ⟨y, hy, e2⟩⟩, -⟩ := hl1
    rw [hx] at h1; cases h1
    have hxy := (hlen y hy).symm
    have htake : x.take (j - 1) = y.take (j - 1) := by
      by_cases hj : 2 ≤ j
      · have := hp1.2
        simp only [hj, ite_true, prefixOK_pref] at this
        obtain ⟨w1, w2, h1, h2, -, -, h3⟩ := this
        rw [hx] at h1; cases h1; rw [hy] at h2; cases h2
        exact h3
      · rw [show j - 1 = 0 by omega]; simp
    exact ⟨y, hy, (cmpWords_diff_iff x y hxy j b1).2 ⟨hj1, hj2, e1, e2, htake⟩⟩
  · rintro ⟨y, hy, hc⟩
    have hxy := (hlen y hy).symm
    obtain ⟨hj1, hj2, e1, e2, htake⟩ := (cmpWords_diff_iff x y hxy j b1).1 hc
    refine ⟨hj1, hj2, ?_, ?_⟩
    · simp only [diffObl]
      rw [locCons_append, locCons_cons, locCons_half, locCons_half]
      refine ⟨⟨⟨x, hx, e1⟩, ⟨y, hy, e2⟩⟩, ?_⟩
      split_ifs
      · exact locCons_pref
      · exact locCons_nil
    · simp only [diffObl]
      rw [prefixOK_append]
      refine ⟨by simp [PrefixOK], ?_⟩
      split_ifs
      · rw [prefixOK_pref]; exact ⟨x, y, hx, hy, by omega, by omega, htake⟩
      · exact prefixOK_nil

end Valid

/-! ### Numbers in binary -/

lemma cmp_nb_diff {w a c j : ℕ} {bl : Bool} (ha : a < 2 ^ w) (hc : c < 2 ^ w)
    (h : cmpWords (natBits w a) (natBits w c) = .diff j bl) : (bl = decide (c < a)) ∧ a ≠ c := by
  have h1 := cmp_natBits ha hc
  rw [h] at h1
  refine ⟨by simpa [CmpRes.firstLarger] using h1.2, fun e => ?_⟩
  have := h1.1.2 e
  cases this

lemma cmp_nb_exists {w a c : ℕ} (ha : a < 2 ^ w) (hc : c < 2 ^ w) (hne : a ≠ c) :
    ∃ j, cmpWords (natBits w a) (natBits w c) = .diff j (decide (c < a)) := by
  have h1 := cmp_natBits ha hc
  cases e : cmpWords (natBits w a) (natBits w c) with
  | eq => rw [e] at h1; exact absurd (h1.1.1 rfl) hne
  | diff j bl =>
    rw [e] at h1
    exact ⟨j, by simpa [CmpRes.firstLarger] using h1.2⟩

lemma wordLt_nb {w a c : ℕ} (ha : a < 2 ^ w) (hc : c < 2 ^ w) :
    wordLt (natBits w a) (natBits w c) = decide (a < c) := by
  unfold wordLt
  have h1 := cmp_natBits ha hc
  cases e : cmpWords (natBits w a) (natBits w c) with
  | eq => rw [e] at h1; have := h1.1.1 rfl; subst this; simp
  | diff j bl =>
    rw [e] at h1
    have hb : bl = decide (c < a) := by simpa [CmpRes.firstLarger] using h1.2
    have hne : a ≠ c := fun hh => by have := h1.1.2 hh; cases this
    subst hb
    by_cases hca : c < a
    · simp [hca]; omega
    · simp [hca]; omega

/-- `x` lies strictly between the `q`-th and the `(q+1)`-th entries of `cs` (where they exist). -/
def Between (cs : List ℕ) (q cx : ℕ) : Prop :=
  (1 ≤ q → ∀ c, cs[q - 1]? = some c → c < cx) ∧ (∀ c, cs[q]? = some c → cx < c)

lemma sorted_lt {cs : List ℕ} (hs : cs.Pairwise (· < ·)) {k k' c c' : ℕ} (hk : cs[k]? = some c)
    (hk' : cs[k']? = some c') (hkk : k < k') : c < c' := by
  rw [List.pairwise_iff_getElem] at hs
  obtain ⟨h1, rfl⟩ := List.getElem?_eq_some_iff.1 hk
  obtain ⟨h2, rfl⟩ := List.getElem?_eq_some_iff.1 hk'
  exact hs k k' h1 h2 hkk

lemma sorted_le {cs : List ℕ} (hs : cs.Pairwise (· < ·)) {k k' c c' : ℕ} (hk : cs[k]? = some c)
    (hk' : cs[k']? = some c') (hkk : k ≤ k') : c ≤ c' := by
  rcases hkk.lt_or_eq with h | rfl
  · exact (sorted_lt hs hk hk' h).le
  · rw [hk] at hk'; cases hk'; exact le_rfl

lemma between_unique {cs : List ℕ} (hs : cs.Pairwise (· < ·)) {q q' cx : ℕ} (hq : q ≤ cs.length)
    (hq' : q' ≤ cs.length) (h : Between cs q cx) (h' : Between cs q' cx) : q = q' := by
  by_contra hne
  wlog hlt : q < q' generalizing q q'
  · exact this hq' hq h' h (Ne.symm hne) (by omega)
  obtain ⟨c, hc⟩ : ∃ c, cs[q]? = some c := ⟨cs[q], List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨c', hc'⟩ : ∃ c', cs[q' - 1]? = some c' :=
    ⟨cs[q' - 1], List.getElem?_eq_getElem (by omega)⟩
  have e1 := h.2 c hc
  have e2 := h'.1 (by omega) c' hc'
  have := sorted_le hs hc hc' (by omega)
  omega

lemma between_not_mem {cs : List ℕ} (hs : cs.Pairwise (· < ·)) {q cx : ℕ} (h : Between cs q cx)
    (hq : q ≤ cs.length) {k : ℕ} (hk : cs[k]? = some cx) : False := by
  by_cases hkq : k < q
  · obtain ⟨c', hc'⟩ : ∃ c', cs[q - 1]? = some c' := by
      have := (List.getElem?_eq_some_iff.1 hk).1
      exact ⟨_, List.getElem?_eq_getElem (show q - 1 < cs.length by omega)⟩
    have := h.1 (by omega) c' hc'
    have := sorted_le hs hk hc' (by omega)
    omega
  · obtain ⟨c, hc⟩ : ∃ c, cs[q]? = some c := by
      have := (List.getElem?_eq_some_iff.1 hk).1
      exact ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have := h.2 c hc
    have := sorted_le hs hc hk (by omega)
    omega

lemma between_count : ∀ {cs : List ℕ}, cs.Pairwise (· < ·) → ∀ {cx : ℕ}, cx ∉ cs →
    Between cs (cs.countP fun c => decide (c < cx)) cx
  | [], _, cx, _ => by simp [Between]
  | c :: cs, hs, cx, hm => by
    rw [List.pairwise_cons] at hs
    have hne : c ≠ cx := fun e => hm (e ▸ List.mem_cons_self)
    have hm' : cx ∉ cs := fun h => hm (List.mem_cons_of_mem _ h)
    by_cases hc : c < cx
    · have ih := between_count hs.2 hm'
      rw [List.countP_cons_of_pos (by simpa using hc)]
      set q := cs.countP fun c => decide (c < cx)
      refine ⟨fun _ c' hc' => ?_, fun c' hc' => ?_⟩
      · rcases q with _ | q
        · simp at hc'; omega
        · simp only [Nat.add_sub_cancel, List.getElem?_cons_succ] at hc'
          exact ih.1 (by omega) c' (by simpa using hc')
      · simp only [List.getElem?_cons_succ] at hc'
        exact ih.2 c' hc'
    · have hlt : cx < c := by omega
      have h0 : cs.countP (fun c => decide (c < cx)) = 0 := by
        rw [List.countP_eq_zero]
        intro a ha
        have := hs.1 a ha
        simp; omega
      rw [List.countP_cons_of_neg (by simpa using hc), h0]
      refine ⟨fun h => absurd h (by omega), fun c' hc' => ?_⟩
      simp at hc'; omega

lemma searchWords_nb {w cx : ℕ} {cs : List ℕ} (hs : cs.Pairwise (· < ·)) (hx : cx < 2 ^ w)
    (hcs : ∀ c ∈ cs, c < 2 ^ w) :
    (∀ k : ℕ, cs[k]? = some cx → searchWords (natBits w cx) (cs.map (natBits w)) = .hit (k + 1)) ∧
    (cx ∉ cs → ∃ q, searchWords (natBits w cx) (cs.map (natBits w)) = .gap q ∧ Between cs q cx ∧
      q ≤ cs.length) := by
  have key : ∀ k : ℕ, (cs.map (natBits w))[k]? = some (natBits w cx) ↔ cs[k]? = some cx := by
    intro k
    rw [List.getElem?_map]
    constructor
    · intro h
      cases hk : cs[k]? with
      | none => rw [hk] at h; cases h
      | some c =>
        rw [hk] at h
        simp only [Option.map_some, Option.some.injEq] at h
        rw [natBits_inj (hcs c (List.mem_of_getElem? hk)) hx h]
    · intro h; rw [h]; rfl
  rw [searchWords_range]
  constructor
  · intro k hk
    rcases hf : List.find? (fun k => decide ((cs.map (natBits w))[k]? = some (natBits w cx)))
        (List.range (cs.map (natBits w)).length) with _ | k'
    · exfalso
      have hkl := (List.getElem?_eq_some_iff.1 hk).1
      have := List.find?_eq_none.1 hf k (List.mem_range.2 (by simpa using hkl))
      simp only [decide_eq_true_eq] at this
      exact this ((key k).2 hk)
    · simp only [SrchRes.hit.injEq, Nat.add_right_cancel_iff]
      have h1 := List.find?_some hf
      simp only [decide_eq_true_eq] at h1
      have h1' := (key k').1 h1
      by_contra hne
      have : cs.Nodup := hs.imp (fun h => Nat.ne_of_lt h)
      have hk1 := (List.getElem?_eq_some_iff.1 hk).1
      have hk2 := (List.getElem?_eq_some_iff.1 h1').1
      rcases lt_or_gt_of_ne hne with h | h
      · have := sorted_lt hs h1' hk h; omega
      · have := sorted_lt hs hk h1' h; omega
  · intro hm
    rcases hf : List.find? (fun k => decide ((cs.map (natBits w))[k]? = some (natBits w cx)))
        (List.range (cs.map (natBits w)).length) with _ | k'
    · refine ⟨_, rfl, ?_⟩
      have hc : (cs.map (natBits w)).countP (fun y => wordLt y (natBits w cx)) =
          cs.countP fun c => decide (c < cx) := by
        rw [List.countP_map]
        apply List.countP_congr
        intro c hc
        simp only [Function.comp, wordLt_nb (hcs c hc) hx]
      rw [hc]
      exact ⟨between_count hs hm, List.countP_le_length⟩
    · exfalso
      have h1 := List.find?_some hf
      simp only [decide_eq_true_eq] at h1
      exact hm (List.mem_of_getElem? ((key k').1 h1))

/-! ### The search node -/

section SearchNode

variable {K : KeyData} {P : GParams} {b : ExtBranch K} {r : ORec K P} {p : Fin K.n × Fin K.n}

variable (K P b r p) in
/-- The facts about a list search at `𝔯` that its transcripts use: the searched word and the
entries are numbers in `w` bits, the entries strictly increasing, the length read correctly. -/
structure SOK (o : Opnd) (hm : Side × ℕ) (i w cx : ℕ) (cs : List ℕ) : Prop where
  hW : o.desc.width P K = w
  hx : evalOp b r p o = some (natBits w cx)
  hcx : cx < 2 ^ w
  hcs : ∀ c ∈ cs, c < 2 ^ w
  hs : cs.Pairwise (· < ·)
  hE : ∀ k, evalOp b r p (entryOp hm i k) = (cs[k - 1]?).map (natBits w)
  hL : evalS r p hm (.len i) = some cs.length
  hLt : cs.length ≤ P.t i

variable {o : Opnd} {hm : Side × ℕ} {i w cx : ℕ} {cs : List ℕ}

lemma SOK.diff_entry (S : SOK K P b r p o hm i w cx cs) (k j : ℕ) (bl : Bool) :
    (1 ≤ j ∧ j ≤ w ∧ LocCons b r p (diffObl o (entryOp hm i k) j bl (!bl)) ∧
      PrefixOK b r p (diffObl o (entryOp hm i k) j bl (!bl))) ↔
      ∃ c, cs[k - 1]? = some c ∧ cmpWords (natBits w cx) (natBits w c) = .diff j bl := by
  have hlx : (natBits w cx).length = w := by simp [natBits]
  have h := diffOK_iff (o2 := entryOp hm i k) (j := j) (b1 := bl) (b2 := !bl) S.hx
    (fun y hy => by
      rw [S.hE k] at hy
      simp only [Option.map_eq_some_iff] at hy
      obtain ⟨c, -, rfl⟩ := hy
      simp [natBits]) rfl
  rw [hlx] at h
  rw [h, S.hE k]
  simp only [Option.map_eq_some_iff]
  constructor
  · rintro ⟨y, ⟨c, hc, rfl⟩, h2⟩; exact ⟨c, hc, h2⟩
  · rintro ⟨c, hc, h2⟩; exact ⟨_, ⟨c, hc, rfl⟩, h2⟩

lemma SOK.diff_num (S : SOK K P b r p o hm i w cx cs) {k c j : ℕ} {bl : Bool}
    (hc : cs[k - 1]? = some c) (h : cmpWords (natBits w cx) (natBits w c) = .diff j bl) :
    bl = decide (c < cx) ∧ cx ≠ c :=
  cmp_nb_diff S.hcx (S.hcs c (List.mem_of_getElem? hc)) h

lemma SOK.hit_iff (S : SOK K P b r p o hm i w cx cs) (q : ℕ) :
    PrefixOK b r p [.pref o (entryOp hm i q) (o.desc.width P K)] ↔ cs[q - 1]? = some cx := by
  rw [prefixOK_pref, S.hW, S.hx, S.hE q]
  constructor
  · rintro ⟨w1, w2, h1, h2, -, -, h3⟩
    cases h1
    simp only [Option.map_eq_some_iff] at h2
    obtain ⟨c, hc, rfl⟩ := h2
    rw [List.take_of_length_le (by simp [natBits]), List.take_of_length_le (by simp [natBits])] at h3
    rw [hc, natBits_inj (S.hcs c (List.mem_of_getElem? hc)) S.hcx h3.symm]
  · intro hc
    refine ⟨_, _, rfl, by rw [hc]; rfl, by simp [natBits], by simp [natBits], rfl⟩


lemma SOK.diff_j_unique (S : SOK K P b r p o hm i w cx cs) {k j j' : ℕ} {bl : Bool}
    (h : 1 ≤ j ∧ j ≤ w ∧ LocCons b r p (diffObl o (entryOp hm i k) j bl (!bl)) ∧
      PrefixOK b r p (diffObl o (entryOp hm i k) j bl (!bl)))
    (h' : 1 ≤ j' ∧ j' ≤ w ∧ LocCons b r p (diffObl o (entryOp hm i k) j' bl (!bl)) ∧
      PrefixOK b r p (diffObl o (entryOp hm i k) j' bl (!bl))) : j = j' := by
  obtain ⟨c, hc, e⟩ := (S.diff_entry k j bl).1 h
  obtain ⟨c', hc', e'⟩ := (S.diff_entry k j' bl).1 h'
  rw [hc] at hc'; cases hc'
  rw [e] at e'; cases e'; rfl

lemma SOK.gap_between (S : SOK K P b r p o hm i w cx cs) {q : ℕ} {ds : List TItem}
    (h : GapDiffs b r p o hm i q cs.length w ds) : Between cs q cx := by
  rcases h with ⟨rfl, hm0, rfl⟩ | ⟨rfl, hm0, j, rfl, hj1, hj2, hl1, hp1⟩ |
      ⟨hq1, hqm, j, rfl, hj1, hj2, hl1, hp1⟩ |
      ⟨hq1, hqm, j, j', rfl, hj1, hj2, hj1', hj2', hl1, hp1, hl2, hp2⟩
  · refine ⟨fun h => absurd h (by omega), fun c hc => ?_⟩
    have := (List.getElem?_eq_some_iff.1 hc).1; omega
  · obtain ⟨c, hc, e⟩ := (S.diff_entry 1 j false).1 ⟨hj1, hj2, hl1, hp1⟩
    obtain ⟨e1, e2⟩ := S.diff_num hc e
    refine ⟨fun h => absurd h (by omega), fun c' hc' => ?_⟩
    simp only [Nat.sub_self] at hc
    rw [hc] at hc'; cases hc'
    simp only [Bool.false_eq, decide_eq_false_iff_not] at e1
    omega
  · obtain ⟨c, hc, e⟩ := (S.diff_entry q j true).1 ⟨hj1, hj2, hl1, hp1⟩
    obtain ⟨e1, e2⟩ := S.diff_num hc e
    refine ⟨fun _ c' hc' => ?_, fun c' hc' => ?_⟩
    · rw [hc] at hc'; cases hc'
      simpa using e1.symm
    · have := (List.getElem?_eq_some_iff.1 hc').1; omega
  · obtain ⟨c, hc, e⟩ := (S.diff_entry q j true).1 ⟨hj1, hj2, hl1, hp1⟩
    obtain ⟨e1, e2⟩ := S.diff_num hc e
    obtain ⟨c2, hc2, f⟩ := (S.diff_entry (q + 1) j' false).1 ⟨hj1', hj2', hl2, hp2⟩
    obtain ⟨f1, f2⟩ := S.diff_num hc2 f
    refine ⟨fun _ c' hc' => ?_, fun c' hc' => ?_⟩
    · rw [hc] at hc'; cases hc'
      simpa using e1.symm
    · simp only [Nat.add_sub_cancel] at hc2
      rw [hc2] at hc'; cases hc'
      simp only [Bool.false_eq, decide_eq_false_iff_not] at f1
      omega

lemma SOK.between_gap (S : SOK K P b r p o hm i w cx cs) {q : ℕ} (hq : q ≤ cs.length)
    (hB : Between cs q cx) : ∃ ds, GapDiffs b r p o hm i q cs.length w ds := by
  have up : ∀ k (hk : k < cs.length), cx < cs[k] →
      ∃ j, 1 ≤ j ∧ j ≤ w ∧ LocCons b r p (diffObl o (entryOp hm i (k + 1)) j false true) ∧
        PrefixOK b r p (diffObl o (entryOp hm i (k + 1)) j false true) := by
    intro k hk hlt
    have hc : cs[k + 1 - 1]? = some cs[k] := by simp [hk]
    obtain ⟨j, hj⟩ := cmp_nb_exists S.hcx (S.hcs _ (List.getElem_mem hk)) (by omega)
    have : decide (cs[k] < cx) = false := by simp; omega
    rw [this] at hj
    exact ⟨j, (S.diff_entry (k + 1) j false).2 ⟨_, hc, hj⟩⟩
  have down : ∀ k (hk : k < cs.length), cs[k] < cx →
      ∃ j, 1 ≤ j ∧ j ≤ w ∧ LocCons b r p (diffObl o (entryOp hm i (k + 1)) j true false) ∧
        PrefixOK b r p (diffObl o (entryOp hm i (k + 1)) j true false) := by
    intro k hk hlt
    have hc : cs[k + 1 - 1]? = some cs[k] := by simp [hk]
    obtain ⟨j, hj⟩ := cmp_nb_exists S.hcx (S.hcs _ (List.getElem_mem hk)) (by omega)
    have : decide (cs[k] < cx) = true := by simp; omega
    rw [this] at hj
    exact ⟨j, (S.diff_entry (k + 1) j true).2 ⟨_, hc, hj⟩⟩
  rcases q with _ | q
  · by_cases hm : cs.length = 0
    · exact ⟨[], Or.inl ⟨rfl, hm, rfl⟩⟩
    · obtain ⟨j, hj1, hj2, hl, hp⟩ := up 0 (by omega) (hB.2 _ (List.getElem?_eq_getElem _))
      exact ⟨_, Or.inr (Or.inl ⟨rfl, by omega, j, rfl, hj1, hj2, hl, hp⟩)⟩
  · have hd := down q (by omega) (hB.1 (by omega) _ (by simp))
    obtain ⟨j, hj1, hj2, hl, hp⟩ := hd
    by_cases hm : q + 1 = cs.length
    · exact ⟨_, Or.inr (Or.inr (Or.inl ⟨by omega, hm, j, rfl, hj1, hj2, hl, hp⟩))⟩
    · obtain ⟨j', hj1', hj2', hl', hp'⟩ := up (q + 1) (by omega) (hB.2 _ (List.getElem?_eq_getElem _))
      exact ⟨_, Or.inr (Or.inr (Or.inr ⟨by omega, by omega, j, j', rfl, hj1, hj2, hj1', hj2', hl, hp,
        hl', hp'⟩))⟩

lemma SOK.gap_unique (S : SOK K P b r p o hm i w cx cs) {q m : ℕ} {ds ds' : List TItem}
    (h : GapDiffs b r p o hm i q m w ds) (h' : GapDiffs b r p o hm i q m w ds') : ds = ds' := by
  rcases h with ⟨rfl, hm0, rfl⟩ | ⟨rfl, hm0, j, rfl, hj1, hj2, hl1, hp1⟩ |
      ⟨hq1, hqm, j, rfl, hj1, hj2, hl1, hp1⟩ |
      ⟨hq1, hqm, j, j2, rfl, hj1, hj2, hj1', hj2', hl1, hp1, hl2, hp2⟩ <;>
  rcases h' with ⟨hq0', hm0', rfl⟩ | ⟨hq0', hm0', k, rfl, hk1, hk2, hl1', hp1'⟩ |
      ⟨hq1', hqm', k, rfl, hk1, hk2, hl1', hp1'⟩ |
      ⟨hq1', hqm', k, k2, rfl, hk1, hk2, hk1', hk2', hl1', hp1', hl2', hp2'⟩ <;>
  (try (exfalso; omega))
  · rfl
  · rw [S.diff_j_unique (k := 1) (bl := false) ⟨hj1, hj2, hl1, hp1⟩ ⟨hk1, hk2, hl1', hp1'⟩]
  · rw [S.diff_j_unique (k := q) (bl := true) ⟨hj1, hj2, hl1, hp1⟩ ⟨hk1, hk2, hl1', hp1'⟩]
  · rw [S.diff_j_unique (k := q) (bl := true) ⟨hj1, hj2, hl1, hp1⟩ ⟨hk1, hk2, hl1', hp1'⟩,
      S.diff_j_unique (k := q + 1) (bl := false) ⟨hj1', hj2', hl2, hp2⟩ ⟨hk1', hk2', hl2', hp2'⟩]

lemma SOK.valid_iff (S : SOK K P b r p o hm i w cx cs) {next : SrchRes → Prog} {t : List TItem} :
    Valid K P b r p (.search o hm i next) t ↔
      (∃ q rest, t = .hit q :: rest ∧ 1 ≤ q ∧ cs[q - 1]? = some cx ∧
        Valid K P b r p (next (.hit q)) rest) ∨
      (∃ q ds rest, t = .gap q cs.length :: (ds ++ rest) ∧ q ≤ cs.length ∧
        GapDiffs b r p o hm i q cs.length w ds ∧ Valid K P b r p (next (.gap q)) rest) := by
  rw [valid_search_iff]
  constructor
  · rintro (⟨q, rest, rfl, hq1, hq2, hp, hv⟩ | ⟨q, m, ds, rest, rfl, hqm, hmt, hev, hds, hv⟩)
    · exact Or.inl ⟨q, rest, rfl, hq1, (S.hit_iff q).1 hp, hv⟩
    · rw [S.hL] at hev; cases hev
      rw [S.hW] at hds
      exact Or.inr ⟨q, ds, rest, rfl, hqm, hds, hv⟩
  · rintro (⟨q, rest, rfl, hq1, hc, hv⟩ | ⟨q, ds, rest, rfl, hqm, hds, hv⟩)
    · have := (List.getElem?_eq_some_iff.1 hc).1
      have := S.hLt
      exact Or.inl ⟨q, rest, rfl, hq1, by omega, (S.hit_iff q).2 hc, hv⟩
    · refine Or.inr ⟨q, cs.length, ds, rest, rfl, hqm, S.hLt, S.hL, ?_, hv⟩
      rw [S.hW]; exact hds

lemma SOK.phi (S : SOK K P b r p o hm i w cx cs) {next : SrchRes → Prog}
    (hrun : run b r p (.search o hm i next) =
      run b r p (next (searchWords (natBits w cx) (cs.map (natBits w)))))
    (ih : Phi K P b r p (next (searchWords (natBits w cx) (cs.map (natBits w))))) :
    Phi K P b r p (.search o hm i next) := by
  obtain ⟨hA, hB⟩ := searchWords_nb S.hs S.hcx S.hcs
  have nodup : cs.Nodup := S.hs.imp (fun h => Nat.ne_of_lt h)
  have idx : ∀ {k k' : ℕ}, cs[k]? = some cx → cs[k']? = some cx → k = k' := by
    intro k k' h h'
    by_contra hne
    rcases lt_or_gt_of_ne hne with hl | hl
    · have := sorted_lt S.hs h h' hl; omega
    · have := sorted_lt S.hs h' h hl; omega
  -- the outcome named by a valid transcript is the actual outcome
  have hitRes : ∀ q, 1 ≤ q → cs[q - 1]? = some cx →
      searchWords (natBits w cx) (cs.map (natBits w)) = .hit q := by
    intro q hq hc
    rw [hA (q - 1) hc]; congr 1; omega
  have gapRes : ∀ q ds, q ≤ cs.length → GapDiffs b r p o hm i q cs.length w ds →
      searchWords (natBits w cx) (cs.map (natBits w)) = .gap q := by
    intro q ds hq hds
    have hBt := S.gap_between hds
    have hm : cx ∉ cs := by
      intro hm
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hm
      exact between_not_mem S.hs hBt hq hk
    obtain ⟨q', e, hB', hq'⟩ := hB hm
    rw [e, between_unique S.hs hq' hq hB' hBt]
  refine ⟨fun t t' h h' => ?_, fun t h => ?_, fun h => ?_⟩
  · rcases S.valid_iff.1 h with ⟨q, rest, rfl, hq1, hc, hv⟩ | ⟨q, ds, rest, rfl, hqm, hds, hv⟩ <;>
    rcases S.valid_iff.1 h' with ⟨q', rest', rfl, hq1', hc', hv'⟩ |
      ⟨q', ds', rest', rfl, hqm', hds', hv'⟩
    · have := idx hc hc'
      have e : q = q' := by omega
      subst e
      rw [← hitRes q hq1 hc] at hv hv'
      rw [ih.1 _ _ hv hv']
    · exfalso
      exact between_not_mem S.hs (S.gap_between hds') hqm' hc
    · exfalso
      exact between_not_mem S.hs (S.gap_between hds) hqm hc'
    · have e := between_unique S.hs hqm hqm' (S.gap_between hds) (S.gap_between hds')
      subst e
      rw [S.gap_unique hds hds']
      rw [← gapRes q ds hqm hds] at hv hv'
      rw [ih.1 _ _ hv hv']
  · rw [hrun]
    rcases S.valid_iff.1 h with ⟨q, rest, rfl, hq1, hc, hv⟩ | ⟨q, ds, rest, rfl, hqm, hds, hv⟩
    · have := ih.2.1 _ (by rw [hitRes q hq1 hc]; exact hv)
      rwa [hitRes q hq1 hc] at this ⊢
    · have := ih.2.1 _ (by rw [gapRes q ds hqm hds]; exact hv)
      rwa [gapRes q ds hqm hds] at this ⊢
  · rw [hrun] at h
    obtain ⟨rest, hv⟩ := ih.2.2 h
    by_cases hm : cx ∈ cs
    · obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hm
      rw [hA k hk] at hv
      exact ⟨_, S.valid_iff.2 (Or.inl ⟨k + 1, rest, rfl, by omega, by simpa using hk, hv⟩)⟩
    · obtain ⟨q, e, hBt, hq⟩ := hB hm
      rw [e] at hv
      obtain ⟨ds, hds⟩ := S.between_gap hq hBt
      exact ⟨_, S.valid_iff.2 (Or.inr ⟨q, ds, rest, rfl, hq, hds, hv⟩)⟩

end SearchNode

end PaperII.Batch8.G.Enc8Transcript

#print axioms PaperII.Batch8.G.Enc8Transcript.SOK.phi
