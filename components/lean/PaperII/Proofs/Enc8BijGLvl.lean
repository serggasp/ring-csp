import PaperII.Proofs.Enc8Routing

/-! `enc:bijection` (Part G): **every instruction of a transcript of `P_𝔭` has level at most `h`**
(the homes of `P_𝔭` are `(tl, i)`, `(hd, i)` with `i ≤ h`), whatever its claimed outcomes. So every
instruction of level `j > h̄` finds its second-segment list (`h̄ + 1 + k` with `k < h - h̄`). -/

namespace PaperII.Batch8.G.BijG

open Finset Enc8Routing

variable {K : KeyData} {P : GParams}

/-- The home of an operand, if any, has level at most `d`. -/
def OpLvl (d : ℕ) (o : Opnd) : Prop := ∀ hm, o.home = some hm → hm.2 ≤ d

/-- The level invariant: every instruction of every obligation of a replay has level at most `d`. -/
def LvlP (prog : Prog) (d : ℕ) : Prop :=
  ∀ t obs bits, replay P K prog t = some (obs, bits) → ∀ ob ∈ obs, ∀ ins ∈ obInstrs ob, ins.lvl ≤ d

lemma obLvl_sread {hm : Side × ℕ} {d' : SDesc} {v d : ℕ} (h : hm.2 ≤ d) :
    ∀ ins ∈ obInstrs (.sread hm d' v), ins.lvl ≤ d := by
  intro ins hins; simp only [obInstrs, List.mem_singleton] at hins; subst hins; exact h

lemma obLvl_half {o : Opnd} {j : ℕ} {bit : Bool} {d : ℕ} (h : OpLvl d o) :
    ∀ ins ∈ obInstrs (.half o j bit), ins.lvl ≤ d := by
  intro ins hins
  simp only [obInstrs] at hins
  split at hins
  · rename_i hm hhm
    simp only [List.mem_singleton] at hins; subst hins; exact h hm hhm
  · simp at hins

lemma obLvl_pref {o1 o2 : Opnd} {L d : ℕ} (h1 : OpLvl d o1) (h2 : OpLvl d o2) :
    ∀ ins ∈ obInstrs (.pref o1 o2 L), ins.lvl ≤ d := by
  intro ins hins
  simp only [obInstrs, List.mem_append] at hins
  rcases hins with hins | hins <;> split at hins
  · rename_i hm hhm
    simp only [List.mem_singleton] at hins; subst hins; exact h1 hm hhm
  · simp at hins
  · rename_i hm hhm
    simp only [List.mem_singleton] at hins; subst hins; exact h2 hm hhm
  · simp at hins

lemma obLvl_diff {o1 o2 : Opnd} {j : ℕ} {b1 b2 : Bool} {d : ℕ} (h1 : OpLvl d o1) (h2 : OpLvl d o2) :
    ∀ ob ∈ diffObl o1 o2 j b1 b2, ∀ ins ∈ obInstrs ob, ins.lvl ≤ d := by
  intro ob hob
  unfold diffObl at hob
  split_ifs at hob <;> simp at hob <;>
    rcases hob with rfl | rfl | rfl <;>
    first | exact obLvl_half h1 | exact obLvl_half h2 | exact obLvl_pref h1 h2

lemma lvlP_out (bt : Bool) (d : ℕ) : LvlP (P := P) (K := K) (.out bt) d := by
  intro t obs bits h
  rw [replay_out h]; simp

lemma lvlP_read {hm : Side × ℕ} {d' : SDesc} {next : ℕ → Prog} {d : ℕ} (hh : hm.2 ≤ d)
    (h : ∀ v, LvlP (P := P) (K := K) (next v) d) : LvlP (P := P) (K := K) (.read hm d' next) d := by
  intro t obs bits ht
  obtain ⟨v, rest, obs', bits', h', rfl⟩ := replay_read ht
  intro ob hob
  simp only [List.mem_cons] at hob
  rcases hob with rfl | hob
  · exact obLvl_sread hh
  · exact h v rest obs' bits' h' ob hob

lemma lvlP_cmp {o1 o2 : Opnd} {next : CmpRes → Prog} {d : ℕ} (h1 : OpLvl d o1) (h2 : OpLvl d o2)
    (h : ∀ res, LvlP (P := P) (K := K) (next res) d) : LvlP (P := P) (K := K) (.cmp o1 o2 next) d := by
  intro t obs bits ht
  obtain ⟨res, rest, obs', bits', h', hobs⟩ := replay_cmp ht
  intro ob hob
  rcases hobs with rfl | ⟨j, b1, b2, rfl⟩
  · simp only [List.mem_cons] at hob
    rcases hob with rfl | hob
    · exact obLvl_pref h1 h2
    · exact h res rest obs' bits' h' ob hob
  · simp only [List.mem_append] at hob
    rcases hob with hob | hob
    · exact obLvl_diff h1 h2 ob hob
    · exact h res rest obs' bits' h' ob hob

lemma opLvl_entry {hm : Side × ℕ} {i q d : ℕ} (h : hm.2 ≤ d) : OpLvl d (entryOp hm i q) := by
  intro hm' e
  simp only [entryOp, Option.some.injEq] at e
  subst e; exact h

lemma lvlP_search {o : Opnd} {hm : Side × ℕ} {i : ℕ} {next : SrchRes → Prog} {d : ℕ}
    (h1 : OpLvl d o) (h2 : hm.2 ≤ d) (h : ∀ res, LvlP (P := P) (K := K) (next res) d) :
    LvlP (P := P) (K := K) (.search o hm i next) d := by
  intro t obs bits ht
  obtain ⟨res, rest, obs', bits', h', hobs⟩ := replay_search ht
  intro ob hob
  have tail := h res rest obs' bits' h'
  rcases hobs with ⟨L, q, rfl⟩ | ⟨m, rfl⟩ | ⟨m, q, j, b1, b2, rfl⟩ | ⟨m, q, j, b1, b2, j', b1', b2', rfl⟩
  · simp only [List.mem_cons] at hob
    rcases hob with rfl | hob
    · exact obLvl_pref h1 (opLvl_entry h2)
    · exact tail ob hob
  · simp only [List.mem_cons] at hob
    rcases hob with rfl | hob
    · exact obLvl_sread h2
    · exact tail ob hob
  · simp only [List.cons_append, List.mem_cons, List.mem_append] at hob
    rcases hob with rfl | hob | hob
    · exact obLvl_sread h2
    · exact obLvl_diff h1 (opLvl_entry h2) ob hob
    · exact tail ob hob
  · simp only [List.cons_append, List.mem_cons, List.mem_append, List.append_assoc] at hob
    rcases hob with rfl | hob | hob | hob
    · exact obLvl_sread h2
    · exact obLvl_diff h1 (opLvl_entry h2) ob hob
    · exact obLvl_diff h1 (opLvl_entry h2) ob hob
    · exact tail ob hob

lemma lvlP_optCmp {c : Bool} {o1 o2 : Opnd} {dflt : CmpRes} {k : CmpRes → Prog} {d : ℕ}
    (h1 : OpLvl d o1) (h2 : OpLvl d o2) (h : ∀ res, LvlP (P := P) (K := K) (k res) d) :
    LvlP (P := P) (K := K) (optStep c (.cmp o1 o2) dflt k) d := by
  unfold optStep
  cases c
  · exact h dflt
  · exact lvlP_cmp h1 h2 h

lemma lvlP_optSearch {c : Bool} {o : Opnd} {hm : Side × ℕ} {i : ℕ} {dflt : SrchRes}
    {k : SrchRes → Prog} {d : ℕ} (h1 : OpLvl d o) (h2 : hm.2 ≤ d)
    (h : ∀ res, LvlP (P := P) (K := K) (k res) d) :
    LvlP (P := P) (K := K) (optStep c (.search o hm i) dflt k) d := by
  unfold optStep
  cases c
  · exact h dflt
  · exact lvlP_search h1 h2 h

lemma lvlP_optRead {c : Bool} {hm : Side × ℕ} {d' : SDesc} {dflt : ℕ} {k : ℕ → Prog} {d : ℕ}
    (hh : hm.2 ≤ d) (h : ∀ v, LvlP (P := P) (K := K) (k v) d) :
    LvlP (P := P) (K := K) (optStep c (.read hm d') dflt k) d := by
  unfold optStep
  cases c
  · exact h dflt
  · exact lvlP_read hh h

lemma opLvl_mk {hm : Side × ℕ} {d : ℕ} (de : Desc) (h : hm.2 ≤ d) : OpLvl d ⟨some hm, de⟩ := by
  intro hm' e
  simp only [Option.some.injEq] at e
  subst e; exact h

lemma opLvl_none {d : ℕ} (de : Desc) : OpLvl d ⟨none, de⟩ := by
  intro hm' e; cases e

lemma lvlP_levelProg (i : ℕ) (cont : Prog) {d : ℕ} (hi : i ≤ d) (hc : LvlP (P := P) (K := K) cont d) :
    LvlP (P := P) (K := K) (levelProg i cont) d := by
  unfold levelProg
  refine lvlP_read hi fun s => lvlP_read hi fun on =>
    lvlP_optCmp (opLvl_mk _ hi) (opLvl_mk _ hi) fun c3 =>
    lvlP_optSearch (opLvl_mk _ hi) hi fun c4 => lvlP_optRead hi fun tn =>
    lvlP_optCmp (opLvl_mk _ hi) (opLvl_mk _ hi) fun c6 =>
    lvlP_optCmp (opLvl_mk _ hi) (opLvl_mk _ hi) fun c7 =>
    lvlP_optCmp (opLvl_mk _ hi) (opLvl_none _) fun c8o =>
    lvlP_optCmp (opLvl_mk _ hi) (opLvl_none _) fun c8l =>
    lvlP_optCmp (opLvl_mk _ hi) (opLvl_none _) fun c8w => ?_
  intro t obs bits ht
  dsimp only at ht
  split_ifs at ht <;> first | exact hc t obs bits ht | exact lvlP_out _ _ t obs bits ht

lemma lvlP_lastProg (i : ℕ) : LvlP (P := P) (K := K) (lastProg i) i := by
  unfold lastProg
  refine lvlP_cmp (opLvl_mk _ le_rfl) (opLvl_mk _ le_rfl) fun c => ?_
  split <;> exact lvlP_out _ _

lemma lvlP_mono {prog : Prog} {d d' : ℕ} (h : LvlP (P := P) (K := K) prog d) (hd : d ≤ d') :
    LvlP (P := P) (K := K) prog d' :=
  fun t obs bits ht ob hob ins hins => (h t obs bits ht ob hob ins hins).trans hd

lemma lvlP_progFrom (h : ℕ) : ∀ k i, LvlP (P := P) (K := K) (progFrom h i k) (i + k)
  | 0, i => lvlP_lastProg i
  | k + 1, i => lvlP_levelProg i _ (by omega)
      (lvlP_mono (lvlP_progFrom h k (i + 1)) (by omega))

/-- **Every instruction of a transcript of `P_𝔭` has level at most `h`.** -/
theorem instr_lvl_le {t : List TItem} {obs : List Oblig} {bits : ℕ}
    (ht : replay P K (checkProg P) t = some (obs, bits)) : ∀ ins ∈ instrs obs, ins.lvl ≤ P.h := by
  intro ins hins
  obtain ⟨ob, hob, hins'⟩ := List.mem_flatMap.mp hins
  have := lvlP_progFrom (P := P) (K := K) P.h P.h 0 t obs bits ht ob hob ins hins'
  simpa using this

end PaperII.Batch8.G.BijG

#print axioms PaperII.Batch8.G.BijG.instr_lvl_le
