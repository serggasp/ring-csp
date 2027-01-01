/-
Paper II, Appendix A, Part G: proof of `enc:paths (iii)` without the bit count
(`PaperII.Batch8.G.RoutingM`).
-/
import PaperII.Spec.Batch8e
import PaperII.Proofs.Enc8Paths

namespace PaperII.Batch8

namespace G

open Finset

namespace Enc8Routing

variable {K : KeyData} {P : GParams}

/-! ### Instructions -/

lemma instrs_nil : instrs [] = [] := rfl

lemma instrs_cons (ob : Oblig) (l : List Oblig) : instrs (ob :: l) = obInstrs ob ++ instrs l := by
  simp [instrs]

lemma instrs_append (l l' : List Oblig) : instrs (l ++ l') = instrs l ++ instrs l' := by
  simp [instrs]

lemma obInstrs_len_sread (hm : Side × ℕ) (d : SDesc) (v : ℕ) :
    (obInstrs (.sread hm d v)).length = 1 := rfl

lemma obInstrs_len_half (o : Opnd) (j : ℕ) (bit : Bool) : (obInstrs (.half o j bit)).length ≤ 1 := by
  simp only [obInstrs]; split <;> simp

lemma obInstrs_len_pref (o1 o2 : Opnd) (L : ℕ) : (obInstrs (.pref o1 o2 L)).length ≤ 2 := by
  simp only [obInstrs, List.length_append]
  split <;> split <;> simp

lemma instrs_diffObl_len (o1 o2 : Opnd) (j : ℕ) (b1 b2 : Bool) :
    (instrs (diffObl o1 o2 j b1 b2)).length ≤ 4 := by
  unfold diffObl
  have h1 := obInstrs_len_half o1 j b1
  have h2 := obInstrs_len_half o2 j b2
  have h3 := obInstrs_len_pref o1 o2 (j - 1)
  split_ifs <;> simp [instrs_cons, instrs_nil] at * <;> omega

/-! ### Homes are not null -/

/-- Every instruction of an obligation has a non-null home. -/
def ObOK (r : ORec K P) (p : Fin K.n × Fin K.n) (ob : Oblig) : Prop :=
  ∀ ins ∈ obInstrs ob, homeTask r p (ins.side, ins.lvl) ≠ none

/-- The home of an operand (if any) is not null. -/
def HomeOK (r : ORec K P) (p : Fin K.n × Fin K.n) (o : Opnd) : Prop :=
  ∀ hm, o.home = some hm → homeTask r p hm ≠ none

lemma homeTask_of_evalS {r : ORec K P} {p : Fin K.n × Fin K.n} {hm : Side × ℕ} {d : SDesc}
    {v : ℕ} (h : evalS r p hm d = some v) : homeTask r p hm ≠ none := by
  intro h0
  simp [evalS, h0] at h

lemma obOK_sread {r : ORec K P} {p : Fin K.n × Fin K.n} {hm : Side × ℕ} {d : SDesc} {v : ℕ}
    (h : homeTask r p hm ≠ none) : ObOK r p (.sread hm d v) := by
  intro ins hins
  simp only [obInstrs, List.mem_singleton] at hins
  subst hins
  exact h

lemma obOK_half {r : ORec K P} {p : Fin K.n × Fin K.n} {o : Opnd} (j : ℕ) (bit : Bool)
    (h : HomeOK r p o) : ObOK r p (.half o j bit) := by
  intro ins hins
  simp only [obInstrs] at hins
  split at hins
  · next hm hh =>
    simp only [List.mem_singleton] at hins
    subst hins
    exact h hm hh
  · simp at hins

lemma obOK_pref {r : ORec K P} {p : Fin K.n × Fin K.n} {o1 o2 : Opnd} (L : ℕ)
    (h1 : HomeOK r p o1) (h2 : HomeOK r p o2) : ObOK r p (.pref o1 o2 L) := by
  intro ins hins
  simp only [obInstrs, List.mem_append] at hins
  rcases hins with hins | hins
  · split at hins
    · next hm hh =>
      simp only [List.mem_singleton] at hins
      subst hins
      exact h1 hm hh
    · simp at hins
  · split at hins
    · next hm hh =>
      simp only [List.mem_singleton] at hins
      subst hins
      exact h2 hm hh
    · simp at hins

lemma obOK_diffObl {r : ORec K P} {p : Fin K.n × Fin K.n} {o1 o2 : Opnd} (j : ℕ) (b1 b2 : Bool)
    (h1 : HomeOK r p o1) (h2 : HomeOK r p o2) : ∀ ob ∈ diffObl o1 o2 j b1 b2, ObOK r p ob := by
  intro ob hob
  unfold diffObl at hob
  split_ifs at hob <;> simp at hob <;>
    rcases hob with rfl | rfl | rfl <;>
    first | exact obOK_half _ _ h1 | exact obOK_half _ _ h2 | exact obOK_pref _ h1 h2

/-- The semantic invariant: every transcript replayed along `prog` whose scalar reads are correct
gives obligations whose instructions have non-null homes. -/
def SafeP (r : ORec K P) (p : Fin K.n × Fin K.n) (prog : Prog) : Prop :=
  ∀ t obs bits, replay P K prog t = some (obs, bits) →
    (∀ hm d v, Oblig.sread hm d v ∈ obs → evalS r p hm d = some v) → ∀ ob ∈ obs, ObOK r p ob

/-- The size invariant: at most `9 d` instructions. -/
def CountP (prog : Prog) (d : ℕ) : Prop :=
  ∀ t obs bits, replay P K prog t = some (obs, bits) → (instrs obs).length ≤ 9 * d

lemma countP_mono {prog : Prog} {d d' : ℕ} (h : CountP (P := P) (K := K) prog d) (hd : d ≤ d') :
    CountP (P := P) (K := K) prog d' := fun t obs bits ht => (h t obs bits ht).trans (by omega)

lemma replay_out {b : Bool} {t : List TItem} {obs : List Oblig} {bits : ℕ}
    (h : replay P K (.out b) t = some (obs, bits)) : obs = [] := by
  cases b <;> cases t <;> simp [replay] at h
  exact h.1

lemma safeP_out (r : ORec K P) (p : Fin K.n × Fin K.n) (b : Bool) : SafeP r p (.out b) := by
  intro t obs bits h _ ob hob
  rw [replay_out h] at hob
  simp at hob

lemma countP_out (b : Bool) (d : ℕ) : CountP (P := P) (K := K) (.out b) d := by
  intro t obs bits h
  rw [replay_out h]; simp [instrs_nil]

/-- The shape of a replay at a read node. -/
lemma replay_read {hm : Side × ℕ} {d : SDesc} {next : ℕ → Prog} {t : List TItem}
    {obs : List Oblig} {bits : ℕ} (h : replay P K (.read hm d next) t = some (obs, bits)) :
    ∃ v rest obs' bits', replay P K (next v) rest = some (obs', bits') ∧
      obs = .sread hm d v :: obs' := by
  rcases t with _ | ⟨it, rest⟩
  · simp [replay] at h
  cases it <;> simp only [replay, reduceCtorEq] at h
  · next v =>
    split_ifs at h
    obtain ⟨⟨o', b'⟩, h', he⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at he
    exact ⟨v, rest, o', b', h', he.1.symm⟩

lemma replay_cmp {o1 o2 : Opnd} {next : CmpRes → Prog} {t : List TItem}
    {obs : List Oblig} {bits : ℕ} (h : replay P K (.cmp o1 o2 next) t = some (obs, bits)) :
    ∃ res rest obs' bits', replay P K (next res) rest = some (obs', bits') ∧
      (obs = .pref o1 o2 (o1.desc.width P K) :: obs' ∨
        ∃ j b1 b2, obs = diffObl o1 o2 j b1 b2 ++ obs') := by
  rcases t with _ | ⟨it, rest⟩
  · simp [replay] at h
  cases it <;> simp only [replay, reduceCtorEq] at h
  · obtain ⟨⟨o', b'⟩, h', he⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at he
    exact ⟨_, rest, o', b', h', Or.inl he.1.symm⟩
  · next j b1 b2 =>
    split_ifs at h
    obtain ⟨⟨o', b'⟩, h', he⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at he
    exact ⟨_, rest, o', b', h', Or.inr ⟨j, b1, b2, he.1.symm⟩⟩

lemma replay_search {o : Opnd} {hm : Side × ℕ} {i : ℕ} {next : SrchRes → Prog} {t : List TItem}
    {obs : List Oblig} {bits : ℕ} (h : replay P K (.search o hm i next) t = some (obs, bits)) :
    ∃ res rest obs' bits', replay P K (next res) rest = some (obs', bits') ∧
      ((∃ L q, obs = .pref o (entryOp hm i q) L :: obs') ∨
      (∃ m, obs = .sread hm (.len i) m :: obs') ∨
      (∃ m q j b1 b2, obs = .sread hm (.len i) m :: diffObl o (entryOp hm i q) j b1 b2 ++ obs') ∨
      (∃ m q j b1 b2 j' b1' b2', obs = .sread hm (.len i) m :: diffObl o (entryOp hm i q) j b1 b2 ++
        diffObl o (entryOp hm i (q + 1)) j' b1' b2' ++ obs')) := by
  rcases t with _ | ⟨it, rest⟩
  · simp [replay] at h
  cases it <;> simp only [replay, reduceCtorEq] at h
  · next q =>
    split_ifs at h
    obtain ⟨⟨o', b'⟩, h', he⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at he
    exact ⟨_, rest, o', b', h', Or.inl ⟨_, _, he.1.symm⟩⟩
  · next q m =>
    split_ifs at h with hqm
    split at h
    · obtain ⟨⟨o', b'⟩, h', he⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at he
      exact ⟨_, _, o', b', h', Or.inr (Or.inl ⟨_, he.1.symm⟩)⟩
    · split_ifs at h
      obtain ⟨⟨o', b'⟩, h', he⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at he
      exact ⟨_, _, o', b', h', Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, he.1.symm⟩))⟩
    · split_ifs at h
      obtain ⟨⟨o', b'⟩, h', he⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at he
      exact ⟨_, _, o', b', h', Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, he.1.symm⟩))⟩
    · split_ifs at h
      obtain ⟨⟨o', b'⟩, h', he⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at he
      exact ⟨_, _, o', b', h', Or.inr (Or.inr (Or.inr ⟨_, _, _, _, _, _, _, _, he.1.symm⟩))⟩
    · simp at h

lemma safeP_read {r : ORec K P} {p : Fin K.n × Fin K.n} {hm : Side × ℕ} {d : SDesc}
    {next : ℕ → Prog} (h : ∀ v, evalS r p hm d = some v → SafeP r p (next v)) :
    SafeP r p (.read hm d next) := by
  intro t obs bits ht hc ob hob
  obtain ⟨v, rest, obs', bits', h', rfl⟩ := replay_read ht
  have hv := hc hm d v (List.mem_cons_self ..)
  rcases List.mem_cons.mp hob with rfl | hob
  · exact obOK_sread (homeTask_of_evalS hv)
  · exact h v hv rest obs' bits' h' (fun hm d v hm' => hc hm d v (List.mem_cons_of_mem _ hm')) ob hob

lemma safeP_cmp {r : ORec K P} {p : Fin K.n × Fin K.n} {o1 o2 : Opnd} {next : CmpRes → Prog}
    (h1 : HomeOK r p o1) (h2 : HomeOK r p o2) (h : ∀ res, SafeP r p (next res)) :
    SafeP r p (.cmp o1 o2 next) := by
  intro t obs bits ht hc ob hob
  obtain ⟨res, rest, obs', bits', h', he⟩ := replay_cmp ht
  rcases he with rfl | ⟨j, b1, b2, rfl⟩
  · rcases List.mem_cons.mp hob with rfl | hob
    · exact obOK_pref _ h1 h2
    · exact h res rest obs' bits' h' (fun hm d v hm' => hc hm d v (List.mem_cons_of_mem _ hm')) ob hob
  · rcases List.mem_append.mp hob with hob | hob
    · exact obOK_diffObl j b1 b2 h1 h2 ob hob
    · exact h res rest obs' bits' h' (fun hm d v hm' => hc hm d v (List.mem_append_right _ hm')) ob hob

lemma homeOK_entry {r : ORec K P} {p : Fin K.n × Fin K.n} {hm : Side × ℕ} (i q : ℕ)
    (h : homeTask r p hm ≠ none) : HomeOK r p (entryOp hm i q) := by
  intro hm' e
  simp only [entryOp, Option.some.injEq] at e
  subst e; exact h

lemma safeP_search {r : ORec K P} {p : Fin K.n × Fin K.n} {o : Opnd} {hm : Side × ℕ} {i : ℕ}
    {next : SrchRes → Prog} (h1 : HomeOK r p o) (h2 : homeTask r p hm ≠ none)
    (h : ∀ res, SafeP r p (next res)) : SafeP r p (.search o hm i next) := by
  intro t obs bits ht hc ob hob
  obtain ⟨res, rest, obs', bits', h', he⟩ := replay_search ht
  have hrest : ∀ pre : List Oblig, obs = pre ++ obs' → ob ∈ pre ∨ ObOK r p ob := by
    intro pre hpre
    rw [hpre] at hob hc
    rcases List.mem_append.mp hob with hob | hob
    · exact Or.inl hob
    · exact Or.inr (h res rest obs' bits' h' (fun hm d v hm' => hc hm d v (List.mem_append_right _ hm'))
        ob hob)
  rcases he with ⟨L, q, he⟩ | ⟨m, he⟩ | ⟨m, q, j, b1, b2, he⟩ | ⟨m, q, j, b1, b2, j', b1', b2', he⟩
  · rcases hrest [_] he with hob | hob
    · simp only [List.mem_singleton] at hob; subst hob
      exact obOK_pref _ h1 (homeOK_entry i q h2)
    · exact hob
  · rcases hrest [_] he with hob | hob
    · simp only [List.mem_singleton] at hob; subst hob
      exact obOK_sread h2
    · exact hob
  · rcases hrest (.sread hm (.len i) m :: diffObl o (entryOp hm i q) j b1 b2) (by simp [he])
      with hob | hob
    · rcases List.mem_cons.mp hob with rfl | hob
      · exact obOK_sread h2
      · exact obOK_diffObl j b1 b2 h1 (homeOK_entry i q h2) ob hob
    · exact hob
  · rcases hrest (.sread hm (.len i) m :: diffObl o (entryOp hm i q) j b1 b2 ++
        diffObl o (entryOp hm i (q + 1)) j' b1' b2') (by simp [he]) with hob | hob
    · rcases List.mem_cons.mp hob with rfl | hob
      · exact obOK_sread h2
      · rcases List.mem_append.mp hob with hob | hob
        · exact obOK_diffObl j b1 b2 h1 (homeOK_entry i q h2) ob hob
        · exact obOK_diffObl j' b1' b2' h1 (homeOK_entry i (q + 1) h2) ob hob
    · exact hob

lemma countP_read {hm : Side × ℕ} {d : SDesc} {next : ℕ → Prog} {e : ℕ}
    (h : ∀ v, CountP (P := P) (K := K) (next v) e) : CountP (P := P) (K := K) (.read hm d next) (e + 1) := by
  intro t obs bits ht
  obtain ⟨v, rest, obs', bits', h', rfl⟩ := replay_read ht
  have := h v rest obs' bits' h'
  rw [instrs_cons, List.length_append, obInstrs_len_sread]
  omega

lemma countP_cmp {o1 o2 : Opnd} {next : CmpRes → Prog} {e : ℕ}
    (h : ∀ res, CountP (P := P) (K := K) (next res) e) :
    CountP (P := P) (K := K) (.cmp o1 o2 next) (e + 1) := by
  intro t obs bits ht
  obtain ⟨res, rest, obs', bits', h', he⟩ := replay_cmp ht
  have := h res rest obs' bits' h'
  rcases he with rfl | ⟨j, b1, b2, rfl⟩
  · rw [instrs_cons, List.length_append]
    have := obInstrs_len_pref o1 o2 (o1.desc.width P K)
    omega
  · rw [instrs_append, List.length_append]
    have := instrs_diffObl_len o1 o2 j b1 b2
    omega

lemma countP_search {o : Opnd} {hm : Side × ℕ} {i : ℕ} {next : SrchRes → Prog} {e : ℕ}
    (h : ∀ res, CountP (P := P) (K := K) (next res) e) :
    CountP (P := P) (K := K) (.search o hm i next) (e + 1) := by
  intro t obs bits ht
  obtain ⟨res, rest, obs', bits', h', he⟩ := replay_search ht
  have := h res rest obs' bits' h'
  rcases he with ⟨L, q, rfl⟩ | ⟨m, rfl⟩ | ⟨m, q, j, b1, b2, rfl⟩ | ⟨m, q, j, b1, b2, j', b1', b2', rfl⟩
  · rw [instrs_cons, List.length_append]
    have := obInstrs_len_pref o (entryOp hm i q) L
    omega
  · rw [instrs_cons, List.length_append, obInstrs_len_sread]
    omega
  · rw [List.cons_append, instrs_cons, instrs_append, List.length_append, List.length_append,
      obInstrs_len_sread]
    have := instrs_diffObl_len o (entryOp hm i q) j b1 b2
    omega
  · rw [List.cons_append, List.cons_append, instrs_cons, instrs_append, instrs_append,
      List.length_append, List.length_append, List.length_append, obInstrs_len_sread]
    have := instrs_diffObl_len o (entryOp hm i q) j b1 b2
    have := instrs_diffObl_len o (entryOp hm i (q + 1)) j' b1' b2'
    omega

/-! ### Optional steps -/

lemma safeP_optCmp {r : ORec K P} {p : Fin K.n × Fin K.n} {c : Bool} {o1 o2 : Opnd} {dflt : CmpRes}
    {k : CmpRes → Prog} (hh : c = true → HomeOK r p o1 ∧ HomeOK r p o2)
    (h : ∀ res, SafeP r p (k res)) : SafeP r p (optStep c (.cmp o1 o2) dflt k) := by
  unfold optStep
  cases c
  · exact h dflt
  · exact safeP_cmp (hh rfl).1 (hh rfl).2 h

lemma safeP_optSearch {r : ORec K P} {p : Fin K.n × Fin K.n} {c : Bool} {o : Opnd}
    {hm : Side × ℕ} {i : ℕ} {dflt : SrchRes} {k : SrchRes → Prog}
    (hh : c = true → HomeOK r p o ∧ homeTask r p hm ≠ none)
    (h : ∀ res, SafeP r p (k res)) : SafeP r p (optStep c (.search o hm i) dflt k) := by
  unfold optStep
  cases c
  · exact h dflt
  · exact safeP_search (hh rfl).1 (hh rfl).2 h

lemma safeP_optRead {r : ORec K P} {p : Fin K.n × Fin K.n} {c : Bool} {hm : Side × ℕ} {d : SDesc}
    {dflt : ℕ} {k : ℕ → Prog}
    (h : ∀ v, (c = true → evalS r p hm d = some v) → (c = false → v = dflt) → SafeP r p (k v)) :
    SafeP r p (optStep c (.read hm d) dflt k) := by
  unfold optStep
  cases c
  · exact h dflt (by simp) (fun _ => rfl)
  · exact safeP_read fun v hv => h v (fun _ => hv) (by simp)

lemma countP_optCmp {c : Bool} {o1 o2 : Opnd} {dflt : CmpRes} {k : CmpRes → Prog} {e : ℕ}
    (h : ∀ res, CountP (P := P) (K := K) (k res) e) :
    CountP (P := P) (K := K) (optStep c (.cmp o1 o2) dflt k) (e + 1) := by
  unfold optStep
  cases c
  · exact countP_mono (h dflt) (by omega)
  · exact countP_cmp h

lemma countP_optSearch {c : Bool} {o : Opnd} {hm : Side × ℕ} {i : ℕ} {dflt : SrchRes}
    {k : SrchRes → Prog} {e : ℕ} (h : ∀ res, CountP (P := P) (K := K) (k res) e) :
    CountP (P := P) (K := K) (optStep c (.search o hm i) dflt k) (e + 1) := by
  unfold optStep
  cases c
  · exact countP_mono (h dflt) (by omega)
  · exact countP_search h

lemma countP_optRead {c : Bool} {hm : Side × ℕ} {d : SDesc} {dflt : ℕ} {k : ℕ → Prog} {e : ℕ}
    (h : ∀ v, CountP (P := P) (K := K) (k v) e) :
    CountP (P := P) (K := K) (optStep c (.read hm d) dflt k) (e + 1) := by
  unfold optStep
  cases c
  · exact countP_mono (h dflt) (by omega)
  · exact countP_read h

/-! ### The program `P_𝔭` -/

lemma countP_levelProg (i : ℕ) (cont : Prog) (e : ℕ) (hc : CountP (P := P) (K := K) cont e) :
    CountP (P := P) (K := K) (levelProg i cont) (e + 10) := by
  unfold levelProg
  refine countP_read fun s => countP_read fun on => countP_optCmp fun c3 => countP_optSearch fun c4 =>
    countP_optRead fun tn => countP_optCmp fun c6 => countP_optCmp fun c7 =>
    countP_optCmp fun c8o => countP_optCmp fun c8l => countP_optCmp fun c8w => ?_
  intro t obs bits ht
  dsimp only at ht
  split_ifs at ht <;> first | exact hc t obs bits ht | exact countP_out _ _ t obs bits ht

lemma countP_lastProg (i : ℕ) : CountP (P := P) (K := K) (lastProg i) 1 := by
  unfold lastProg
  refine countP_cmp fun c => ?_
  split <;> exact countP_out _ _

lemma countP_progFrom (h : ℕ) : ∀ k i, CountP (P := P) (K := K) (progFrom h i k) (10 * k + 1)
  | 0, i => countP_lastProg i
  | k + 1, i => by
    have := countP_levelProg (P := P) (K := K) i _ _ (countP_progFrom h k (i + 1))
    exact countP_mono this (by omega)

lemma homeTask_eq_pathFrom (r : ORec K P) (p : Fin K.n × Fin K.n) (s : Side) (j : ℕ) :
    homeTask r p (s, j) = pathFrom r s 0 (baseTask p s) j := by
  cases s <;> rfl

lemma evalS_sel (r : ORec K P) (p : Fin K.n × Fin K.n) (hm : Side × ℕ) (i : ℕ) :
    evalS r p hm (.sel i) = (homeTask r p hm).bind fun x =>
      if h : i < P.h then some (if (r ⟨i, h⟩ x).sel = true then 1 else 0) else none := rfl

lemma evalS_ownNone (r : ORec K P) (p : Fin K.n × Fin K.n) (hm : Side × ℕ) (i : ℕ) :
    evalS r p hm (.ownNone i) = (homeTask r p hm).bind fun x =>
      if h : i < P.h then some (if (r ⟨i, h⟩ x).own = none then 1 else 0) else none := rfl

lemma evalS_thrNone (r : ORec K P) (p : Fin K.n × Fin K.n) (hm : Side × ℕ) (i : ℕ) :
    evalS r p hm (.thrNone i) = (homeTask r p hm).bind fun x =>
      if h : i < P.h then some (if (r ⟨i, h⟩ x).thr = none then 1 else 0) else none := rfl

lemma homeTask_succ (r : ORec K P) (p : Fin K.n × Fin K.n) (s : Side) (i : ℕ) :
    homeTask r p (s, i + 1) = (homeTask r p (s, i)).bind (pstep r s i) := by
  rw [homeTask_eq_pathFrom, homeTask_eq_pathFrom, Enc8Paths.pathFrom_succ, Nat.zero_add]

/-- The facts at level `i` that let the program continue to level `i + 1` give non-null homes of
level `i + 1`. -/
lemma reach_succ {b : ExtBranch K} {r : ORec K P} (hD : Direct b r) {p : Fin K.n × Fin K.n} {i : ℕ}
    {s on : ℕ} (hs : evalS r p (.tl, i) (.sel i) = some s)
    (hon : evalS r p (.hd, i) (.ownNone i) = some on) (hon1 : on ≠ 1)
    (htl : s = 1 ∨ ∃ tn, evalS r p (.tl, i) (.thrNone i) = some tn ∧ tn ≠ 1) :
    homeTask r p (.tl, i + 1) ≠ none ∧ homeTask r p (.hd, i + 1) ≠ none := by
  have hfix : ∀ (j : ℕ) (hj : j < P.h) (x : Fin K.n), x ∉ Vr r j → r ⟨j, hj⟩ x = Slot.fixed K.n j :=
    fun j hj x hx => (hD ⟨j, hj⟩ x).2.2.2.2.2.2.2.2.2.2.2.2.2 hx
  rw [homeTask_succ, homeTask_succ]
  constructor
  · rw [evalS_sel] at hs
    cases hx : homeTask r p (.tl, i) with
    | none => simp [hx] at hs
    | some x =>
      rw [hx, Option.bind_some] at hs
      by_cases hi : i < P.h
      · rw [dif_pos hi] at hs
        simp only [Option.some.injEq] at hs
        rw [Option.bind_some]
        unfold pstep
        rw [dif_pos hi]
        rcases htl with h1 | ⟨tn, htn, htn1⟩
        · subst h1
          have hsel : (r ⟨i, hi⟩ x).sel = true := by
            by_contra hc; rw [if_neg hc] at hs; omega
          have hmem : x ∈ Vr r i := by
            by_contra hn; rw [hfix i hi x hn] at hsel; simp [Slot.fixed] at hsel
          simp [hmem, hsel]
        · rw [evalS_thrNone, hx, Option.bind_some, dif_pos hi] at htn
          simp only [Option.some.injEq] at htn
          have hthr : (r ⟨i, hi⟩ x).thr ≠ none := by
            intro hc; rw [if_pos hc] at htn; omega
          have hmem : x ∈ Vr r i := by
            by_contra hn; rw [hfix i hi x hn] at hthr; simp [Slot.fixed] at hthr
          simp only [hmem, if_true]
          split_ifs <;> simp [hthr]
      · rw [dif_neg hi] at hs; cases hs
  · rw [evalS_ownNone] at hon
    cases hx : homeTask r p (.hd, i) with
    | none => simp [hx] at hon
    | some x =>
      rw [hx, Option.bind_some] at hon
      by_cases hi : i < P.h
      · rw [dif_pos hi] at hon
        simp only [Option.some.injEq] at hon
        have hown : (r ⟨i, hi⟩ x).own ≠ none := by
          intro hc; rw [if_pos hc] at hon; omega
        have hmem : x ∈ Vr r i := by
          by_contra hn; rw [hfix i hi x hn] at hown; simp [Slot.fixed] at hown
        rw [Option.bind_some]
        unfold pstep
        rw [dif_pos hi]
        simp [hmem, hown]
      · rw [dif_neg hi] at hon; cases hon

lemma homeOK_mk {r : ORec K P} {p : Fin K.n × Fin K.n} {hm : Side × ℕ} (d : Desc)
    (h : homeTask r p hm ≠ none) : HomeOK r p ⟨some hm, d⟩ := by
  intro hm' e
  simp only [Option.some.injEq] at e
  subst e; exact h

lemma homeOK_none {r : ORec K P} {p : Fin K.n × Fin K.n} (d : Desc) : HomeOK r p ⟨none, d⟩ := by
  intro hm' e; cases e

lemma safeP_levelProg {b : ExtBranch K} {r : ORec K P} (hD : Direct b r) {p : Fin K.n × Fin K.n}
    (i : ℕ) (cont : Prog)
    (hc : homeTask r p (.tl, i + 1) ≠ none → homeTask r p (.hd, i + 1) ≠ none → SafeP r p cont) :
    SafeP r p (levelProg i cont) := by
  unfold levelProg
  refine safeP_read fun s hs => safeP_read fun on hon => ?_
  have hu := homeTask_of_evalS hs
  have hv := homeTask_of_evalS hon
  refine safeP_optCmp (fun _ => ⟨homeOK_mk _ hv, homeOK_mk _ hu⟩) fun c3 =>
    safeP_optSearch (fun _ => ⟨homeOK_mk _ hv, hu⟩) fun c4 => safeP_optRead fun tn htn htn' =>
    safeP_optCmp (fun _ => ⟨homeOK_mk _ hu, homeOK_mk _ hv⟩) fun c6 =>
    safeP_optCmp (fun _ => ⟨homeOK_mk _ hu, homeOK_mk _ hv⟩) fun c7 =>
    safeP_optCmp (fun _ => ⟨homeOK_mk _ hv, homeOK_none _⟩) fun c8o =>
    safeP_optCmp (fun _ => ⟨homeOK_mk _ hu, homeOK_none _⟩) fun c8l =>
    safeP_optCmp (fun _ => ⟨homeOK_mk _ hu, homeOK_none _⟩) fun c8w => ?_
  dsimp only
  split_ifs with h1 h2
  · exact safeP_out _ _ _
  · exact safeP_out _ _ _
  · have key : on ≠ 1 ∧ (s = 1 ∨ (s ≠ 1 ∧ tn ≠ 1)) := by
      cases c4 <;> by_cases hs1 : s = 1 <;> by_cases ho1 : on = 1 <;> by_cases ht1 : tn = 1 <;>
        simp_all
    obtain ⟨hon1, hst⟩ := key
    obtain ⟨h1', h2'⟩ := reach_succ hD hs hon hon1 (by
      rcases hst with h | ⟨hs1, ht1⟩
      · exact Or.inl h
      · exact Or.inr ⟨tn, htn (by simp [hs1]), ht1⟩)
    exact hc h1' h2'

lemma safeP_lastProg {r : ORec K P} {p : Fin K.n × Fin K.n} (i : ℕ)
    (hu : homeTask r p (.tl, i) ≠ none) (hv : homeTask r p (.hd, i) ≠ none) :
    SafeP r p (lastProg i) := by
  unfold lastProg
  refine safeP_cmp (homeOK_mk _ hu) (homeOK_mk _ hv) fun c => ?_
  split <;> exact safeP_out _ _ _

lemma safeP_progFrom {b : ExtBranch K} {r : ORec K P} (hD : Direct b r) {p : Fin K.n × Fin K.n}
    (h : ℕ) : ∀ k i, homeTask r p (.tl, i) ≠ none → homeTask r p (.hd, i) ≠ none →
      SafeP r p (progFrom h i k)
  | 0, i, hu, hv => safeP_lastProg i hu hv
  | k + 1, i, _, _ => safeP_levelProg hD i _ fun hu hv => safeP_progFrom hD h k (i + 1) hu hv

/-! ### Routes -/

lemma route_spec (r : ORec K P) (p : Fin K.n × Fin K.n) (s : Side) (j : ℕ) (y : Fin K.n)
    (hy : homeTask r p (s, j) = some y) :
    ∃ l, route r p s j = some l ∧ l.getLast? = some y ∧ l.length ≤ 3 := by
  rw [homeTask_eq_pathFrom] at hy
  unfold route
  dsimp only
  split_ifs with hj0 hj
  · subst hj0
    rw [Enc8Paths.pathFrom_zero] at hy
    cases hy
    exact ⟨_, rfl, rfl, by simp⟩
  · rw [hy]
    refine ⟨_, rfl, ?_, ?_⟩
    · by_cases h : baseTask p s = y <;> simp [List.destutter, List.destutter', h]
    · by_cases h : baseTask p s = y <;> simp [List.destutter, List.destutter', h]
  · have hadd := Enc8Paths.pathFrom_add r s 0 (baseTask p s) P.hbar (j - P.hbar)
    rw [Nat.add_sub_cancel' (by omega : P.hbar ≤ j), hy] at hadd
    cases hw : pathFrom r s 0 (baseTask p s) P.hbar with
    | none => rw [hw] at hadd; cases hadd
    | some w =>
      rw [hw, Option.bind_some, Nat.zero_add] at hadd
      rw [Option.bind_some, ← hadd]
      refine ⟨_, rfl, ?_, ?_⟩
      · set x := baseTask p s
        clear_value x
        by_cases h1 : x = w <;> by_cases h2 : w = y <;> by_cases h3 : x = y <;>
          simp [List.destutter, List.destutter', h1, h2, h3] <;> subst_vars <;> simp_all
      · set x := baseTask p s
        clear_value x
        by_cases h1 : x = w <;> by_cases h2 : w = y <;> by_cases h3 : x = y <;>
          simp [List.destutter, List.destutter', h1, h2, h3] <;> subst_vars <;> simp_all

end Enc8Routing

open Enc8Routing in
/-- **enc:paths (iii)** without the bit count (`RoutingM`). -/
theorem routingM : RoutingM := by
  intro K P _ _ b _ r hr p _ t obs bits ht hreads
  have hr' := hr
  simp only [recs, mem_filter, mem_univ, true_and] at hr'
  obtain ⟨-, hD, -⟩ := hr'
  constructor
  · intro ins hins
    have hsafe := safeP_progFrom hD P.h P.h 0 (by simp [homeTask, tl, tlFrom])
      (by simp [homeTask, hd, hdFrom]) t obs bits ht hreads
    obtain ⟨ob, hob, hins'⟩ := List.mem_flatMap.mp hins
    have hne := hsafe ob hob ins hins'
    obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp hne
    exact ⟨y, hy, route_spec r p ins.side ins.lvl y hy⟩
  · have := countP_progFrom (P := P) (K := K) P.h P.h 0 t obs bits ht
    calc (instrs obs).length ≤ 9 * (10 * P.h + 1) := this
      _ ≤ 9 * 10 * (P.h + 1) := by omega

end G

end PaperII.Batch8

#print axioms PaperII.Batch8.G.routingM
