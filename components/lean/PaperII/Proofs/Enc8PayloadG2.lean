/-
Paper II, Appendix A, Part G, `enc:payload`: the transcripts of `P_𝔭` replayed. A transcript of
`P_𝔭` has at most `3(10h+1)` items and at most `7(10h+1)` obligations, and every number in an item
or an obligation is at most `M = h + D + Σ_{i≤h}(t_i + 2 + 2 w_i) + 16`.
-/
import PaperII.Proofs.Enc8PayloadG1
import PaperII.Proofs.Enc8CheckProgB

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false

namespace PaperII.Batch8

namespace G

namespace Enc8PayloadG

open Finset

variable {K : KeyData} {P : GParams}

/-! ### Bounded programs along accepted outcomes -/

variable (P) in
/-- `BndV Q C n Pr`: along every path of `Pr` with outcomes that `replay` accepts for searches
(indices at most `t_i`), at most `n` steps before an output or `C`, and every step satisfies `Q`. -/
inductive BndV (Q : StepInfo → Prop) (C : Prog) : ℕ → Prog → Prop
  | out {n : ℕ} (bit : Bool) : BndV Q C n (.out bit)
  | cont {n : ℕ} : BndV Q C n C
  | read {n : ℕ} {hm : Side × ℕ} {d : SDesc} {next : ℕ → Prog} :
      (∀ v, Q (.read hm d v)) → (∀ v, BndV Q C n (next v)) → BndV Q C (n + 1) (.read hm d next)
  | cmp {n : ℕ} {o1 o2 : Opnd} {next : CmpRes → Prog} :
      (∀ c, Q (.cmp o1 o2 c)) → (∀ c, BndV Q C n (next c)) → BndV Q C (n + 1) (.cmp o1 o2 next)
  | search {n : ℕ} {o : Opnd} {hm : Side × ℕ} {i : ℕ} {next : SrchRes → Prog} :
      (∀ c, Q (.search o hm i c)) → (∀ q, q ≤ P.t i → BndV Q C n (next (.hit q))) →
      (∀ q, q ≤ P.t i → BndV Q C n (next (.gap q))) → BndV Q C (n + 1) (.search o hm i next)

lemma bndV_opt {Q : StepInfo → Prop} {C : Prog} {n : ℕ} {α : Type} {c : Bool}
    {mk : (α → Prog) → Prog} {d : α} {k : α → Prog}
    (h1 : c = true → BndV P Q C n (mk k)) (h2 : c = false → BndV P Q C n (k d)) :
    BndV P Q C n (optStep c mk d k) := by
  unfold optStep; cases c
  · exact h2 rfl
  · exact h1 rfl

lemma bndV_ite {Q : StepInfo → Prop} {C : Prog} {n : ℕ} {c : Prop} [Decidable c] {a a' : Prog}
    (h1 : BndV P Q C n a) (h2 : BndV P Q C n a') : BndV P Q C n (if c then a else a') := by
  split_ifs
  · exact h1
  · exact h2

lemma BndV.mono {Q : StepInfo → Prop} {C : Prog} {n m : ℕ} {Pr : Prog} (h : BndV P Q C n Pr)
    (hnm : n ≤ m) : BndV P Q C m Pr := by
  induction h generalizing m with
  | out bit => exact .out bit
  | cont => exact .cont
  | read hq _ ih =>
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    exact .read hq fun v => ih v (by omega)
  | cmp hq _ ih =>
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    exact .cmp hq fun c => ih c (by omega)
  | search hq _ _ ih1 ih2 =>
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    exact .search hq (fun q hq' => ih1 q hq' (by omega)) (fun q hq' => ih2 q hq' (by omega))

/-! ### Numbers of items, operands, obligations -/

/-- The numbers of an item are at most `M`. -/
def ItOK (M : ℕ) : TItem → Prop
  | .read v => v ≤ M
  | .eq => True
  | .diff j _ _ => j ≤ M
  | .hit q => q ≤ M
  | .gap q m => q ≤ M ∧ m ≤ M

/-- The numbers of an obligation are at most `M`. -/
def ObOK (M : ℕ) (ob : Oblig) : Prop := ∀ q ∈ serOb ob, q ≤ M

/-- The numbers of an operand are at most `M`. -/
def OpOK (M : ℕ) (o : Opnd) : Prop := ∀ q ∈ serOpnd o, q ≤ M

variable (P K) in
/-- The node condition: numbers of homes, descriptors and widths at most `M` (`M ≥ 16`). -/
def NodeOK (M : ℕ) : StepInfo → Prop
  | .read hm d _ => (∀ q ∈ [sideN hm.1, hm.2] ++ serSD d, q ≤ M) ∧ d.maxv P ≤ M ∧ 16 ≤ M
  | .cmp o1 o2 _ => OpOK M o1 ∧ OpOK M o2 ∧ o1.desc.width P K ≤ M ∧ 16 ≤ M
  | .search o hm i _ => OpOK M o ∧ sideN hm.1 ≤ M ∧ hm.2 ≤ M ∧ i ≤ M ∧ P.t i + 2 ≤ M ∧
      o.desc.width P K ≤ M ∧ 16 ≤ M

lemma sideN_le (s : Side) : sideN s ≤ 1 := by cases s <;> simp [sideN]

lemma obOK_sread {M : ℕ} {hm : Side × ℕ} {d : SDesc} {v : ℕ}
    (h : ∀ q ∈ [sideN hm.1, hm.2] ++ serSD d, q ≤ M) (hv : v ≤ M) : ObOK M (.sread hm d v) := by
  intro q hq
  simp only [serOb, List.mem_append, List.mem_cons, List.mem_singleton, List.mem_nil_iff,
    or_false] at hq
  rcases hq with ((rfl | rfl | rfl) | hq) | rfl
  · exact Nat.zero_le _
  · exact h _ (by simp)
  · exact h _ (by simp)
  · exact h _ (by simp [hq])
  · exact hv

lemma obOK_half {M : ℕ} {o : Opnd} {j : ℕ} {bit : Bool} (h : OpOK M o) (hj : j ≤ M) (h1 : 1 ≤ M) :
    ObOK M (.half o j bit) := by
  intro q hq
  simp only [serOb, List.mem_append, List.mem_cons, List.mem_singleton, List.mem_nil_iff] at hq
  rcases hq with ((rfl | hq) | hq) | rfl | rfl | hq
  · exact h1
  · simp at hq
  · exact h _ hq
  · exact hj
  · cases bit <;> simp <;> omega
  · simp at hq

lemma obOK_pref {M : ℕ} {o1 o2 : Opnd} {L : ℕ} (h1 : OpOK M o1) (h2 : OpOK M o2) (hL : L ≤ M)
    (h2M : 2 ≤ M) : ObOK M (.pref o1 o2 L) := by
  intro q hq
  simp only [serOb, List.mem_append, List.mem_cons, List.mem_singleton, List.mem_nil_iff] at hq
  rcases hq with (((rfl | hq) | hq) | hq) | rfl | hq
  · exact h2M
  · simp at hq
  · exact h1 _ hq
  · exact h2 _ hq
  · exact hL
  · simp at hq

lemma opOK_entry {M : ℕ} {hm : Side × ℕ} {i q : ℕ} (hs : sideN hm.1 ≤ M) (hh : hm.2 ≤ M) (hi : i ≤ M)
    (hq : q ≤ M) (h4 : 4 ≤ M) : OpOK M (entryOp hm i q) := by
  intro a ha
  simp only [entryOp, serOpnd, serDesc, List.mem_append, List.mem_cons, List.mem_singleton,
    List.mem_nil_iff] at ha
  rcases ha with (rfl | rfl | rfl | ha) | rfl | rfl | rfl | ha
  · omega
  · exact hs
  · exact hh
  · simp at ha
  · exact h4
  · exact hi
  · exact hq
  · simp at ha

lemma obOK_diffObl {M : ℕ} {o1 o2 : Opnd} {j : ℕ} {b1 b2 : Bool} (h1 : OpOK M o1) (h2 : OpOK M o2)
    (hj : j ≤ M) (h2M : 2 ≤ M) : ∀ ob ∈ diffObl o1 o2 j b1 b2, ObOK M ob := by
  intro ob hob
  simp only [diffObl, List.mem_append, List.mem_cons, List.mem_singleton, List.mem_nil_iff] at hob
  rcases hob with (rfl | rfl | hob) | hob
  · exact obOK_half h1 hj (by omega)
  · exact obOK_half h2 hj (by omega)
  · simp at hob
  · split_ifs at hob with hj2
    · simp only [List.mem_singleton] at hob; subst hob
      exact obOK_pref h1 h2 (by omega) h2M
    · simp at hob

lemma diffObl_length (o1 o2 : Opnd) (j : ℕ) (b1 b2 : Bool) : (diffObl o1 o2 j b1 b2).length ≤ 3 := by
  unfold diffObl; split_ifs <;> simp

/-- Inversion of `replay` at a search node, with the numbers. -/
lemma replay_search_numbers {M : ℕ} {o : Opnd} {hm : Side × ℕ} {i : ℕ} {next : SrchRes → Prog}
    {t : List TItem} {obs : List Oblig} {bits : ℕ}
    (hN : NodeOK K P M (.search o hm i (.gap 0)))
    (h : replay P K (.search o hm i next) t = some (obs, bits)) :
    ∃ c pre rest obs1 bits1 ex, ((∃ q, q ≤ P.t i ∧ c = SrchRes.hit q) ∨ (∃ q, q ≤ P.t i ∧ c = .gap q)) ∧
      replay P K (next c) rest = some (obs1, bits1) ∧ t = pre ++ rest ∧ obs = ex ++ obs1 ∧
      pre.length ≤ 3 ∧ ex.length ≤ 7 ∧ (∀ it ∈ pre, ItOK M it) ∧ (∀ ob ∈ ex, ObOK M ob) := by
  obtain ⟨hoo, hs, hh, hi, ht, hw, h16⟩ := hN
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
    refine ⟨_, [.hit q], rest, obs', bits', [.pref o (entryOp hm i q) (o.desc.width P K)],
      Or.inl ⟨q, hc.2, rfl⟩, h1, rfl, rfl, by simp, by simp, ?_, ?_⟩
    · intro it hit; simp only [List.mem_singleton] at hit; subst hit; simp only [ItOK]; omega
    · intro ob hob; simp only [List.mem_singleton] at hob; subst hob
      exact obOK_pref hoo (opOK_entry hs hh hi (by omega) (by omega)) hw (by omega)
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
          refine ⟨_, [.gap 0 m, .diff j b1 b2], rest2, obs', bits',
            .sread hm (.len i) m :: diffObl o (entryOp hm i 1) j b1 b2, Or.inr ⟨0, by omega, rfl⟩,
            h1, by simp, by simp, by simp, ?_, ?_, ?_⟩
          · simp only [List.length_cons]; have := diffObl_length o (entryOp hm i 1) j b1 b2; omega
          · intro it hit; simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff] at hit
            rcases hit with rfl | rfl | hit
            · simp only [ItOK]; omega
            · simp only [ItOK]; omega
            · simp at hit
          · intro ob hob; simp only [List.mem_cons] at hob
            rcases hob with rfl | hob
            · exact obOK_sread (by intro a ha; simp [serSD] at ha; omega) (by omega)
            · exact obOK_diffObl hoo (opOK_entry hs hh hi (by omega) (by omega)) (by omega) (by omega)
                ob hob
        | _ => simp [hqm] at h
      · have hm0 : m = 0 := by omega
        subst hm0
        simp only [lt_self_iff_false, decide_false] at h
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨⟨obs', bits'⟩, h1, h2⟩ := h
        simp only [Prod.mk.injEq] at h2
        obtain ⟨rfl, rfl⟩ := h2
        refine ⟨_, [.gap 0 0], rest, obs', bits', [.sread hm (.len i) 0], Or.inr ⟨0, by omega, rfl⟩,
          h1, rfl, rfl, by simp, by simp, ?_, ?_⟩
        · intro it hit; simp only [List.mem_singleton] at hit; subst hit; simp only [ItOK]; omega
        · intro ob hob; simp only [List.mem_singleton] at hob; subst hob
          exact obOK_sread (by intro a ha; simp [serSD] at ha; omega) (by omega)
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
            refine ⟨_, [.gap (q + 1) m, .diff j b1 b2, .diff j' b1' b2'], rest3, obs', bits',
              .sread hm (.len i) m :: (diffObl o (entryOp hm i (q + 1)) j b1 b2 ++
                diffObl o (entryOp hm i (q + 2)) j' b1' b2'), Or.inr ⟨q + 1, by omega, rfl⟩,
              h1, by simp, by simp, by simp, ?_, ?_, ?_⟩
            · simp only [List.length_cons, List.length_append]
              have := diffObl_length o (entryOp hm i (q + 1)) j b1 b2
              have := diffObl_length o (entryOp hm i (q + 2)) j' b1' b2'
              omega
            · intro it hit; simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff] at hit
              rcases hit with rfl | rfl | rfl | hit
              · simp only [ItOK]; omega
              · simp only [ItOK]; omega
              · simp only [ItOK]; omega
              · simp at hit
            · intro ob hob; simp only [List.mem_cons, List.mem_append] at hob
              rcases hob with rfl | hob | hob
              · exact obOK_sread (by intro a ha; simp [serSD] at ha; omega) (by omega)
              · exact obOK_diffObl hoo (opOK_entry hs hh hi (by omega) (by omega)) (by omega) (by omega)
                  ob hob
              · exact obOK_diffObl hoo (opOK_entry hs hh hi (by omega) (by omega)) (by omega) (by omega)
                  ob hob
          | _ => simp [hqm] at h
        | _ => simp [hqm] at h
      · rcases rest with _ | ⟨it2, rest2⟩
        · simp [hqm] at h
        cases it2 with
        | diff j b1 b2 =>
          simp only [hqm, decide_false] at h
          split_ifs at h with hc2
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨⟨obs', bits'⟩, h1, h2⟩ := h
          simp only [Prod.mk.injEq] at h2
          obtain ⟨rfl, rfl⟩ := h2
          refine ⟨_, [.gap (q + 1) m, .diff j b1 b2], rest2, obs', bits',
            .sread hm (.len i) m :: diffObl o (entryOp hm i (q + 1)) j b1 b2,
            Or.inr ⟨q + 1, by omega, rfl⟩, h1, by simp, by simp, by simp, ?_, ?_, ?_⟩
          · simp only [List.length_cons]; have := diffObl_length o (entryOp hm i (q + 1)) j b1 b2; omega
          · intro it hit; simp only [List.mem_cons, List.mem_singleton, List.mem_nil_iff] at hit
            rcases hit with rfl | rfl | hit
            · simp only [ItOK]; omega
            · simp only [ItOK]; omega
            · simp at hit
          · intro ob hob; simp only [List.mem_cons] at hob
            rcases hob with rfl | hob
            · exact obOK_sread (by intro a ha; simp [serSD] at ha; omega) (by omega)
            · exact obOK_diffObl hoo (opOK_entry hs hh hi (by omega) (by omega)) (by omega) (by omega)
                ob hob
        | _ => simp [hqm] at h
  | _ => simp [replay] at h

/-- **Replay along a bounded program**: the items and obligations of the steps before `C`. -/
lemma replay_bndV {M : ℕ} {Q : StepInfo → Prop} {C : Prog} {n : ℕ} {Pr : Prog}
    (h : BndV P Q C n Pr) (hQ : ∀ st, Q st → NodeOK K P M st) :
    ∀ t obs bits, replay P K Pr t = some (obs, bits) →
      ∃ pre rest ex obs' bits', t = pre ++ rest ∧ obs = ex ++ obs' ∧ pre.length ≤ 3 * n ∧
        ex.length ≤ 7 * n ∧ (∀ it ∈ pre, ItOK M it) ∧ (∀ ob ∈ ex, ObOK M ob) ∧
        ((rest = [] ∧ obs' = [] ∧ bits' = 0) ∨ replay P K C rest = some (obs', bits')) := by
  induction h with
  | out bit =>
    intro t obs bits h
    refine ⟨[], [], [], [], 0, ?_, ?_, by simp, by simp, by simp, by simp, Or.inl ⟨rfl, rfl, rfl⟩⟩
    · cases bit <;> cases t <;> simp [replay] at h ⊢
    · cases bit <;> cases t <;> simp [replay] at h ⊢; exact h.1
  | cont =>
    intro t obs bits h
    exact ⟨[], t, [], obs, bits, rfl, rfl, by simp, by simp, by simp, by simp, Or.inr h⟩
  | @read n hm d next hq _ ih =>
    intro t obs bits h
    rcases t with _ | ⟨it, rest⟩
    · simp [replay] at h
    cases it with
    | read v =>
      simp only [replay] at h
      split_ifs at h with hv
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨obs1, bits1⟩, h1, h2⟩ := h
      simp only [Prod.mk.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      obtain ⟨pre, rest', ex, obs', bits', e1, e2, l1, l2, i1, o1, hR⟩ := ih v rest obs1 bits1 h1
      obtain ⟨hn1, hn2, hn3⟩ := hQ _ (hq v)
      refine ⟨.read v :: pre, rest', .sread hm d v :: ex, obs', bits', by simp [e1], by simp [e2],
        by simp; omega, by simp; omega, ?_, ?_, hR⟩
      · intro a ha; simp only [List.mem_cons] at ha
        rcases ha with rfl | ha
        · simp only [ItOK]; omega
        · exact i1 a ha
      · intro ob hob; simp only [List.mem_cons] at hob
        rcases hob with rfl | hob
        · exact obOK_sread hn1 (by omega)
        · exact o1 ob hob
    | _ => simp [replay] at h
  | @cmp n o1 o2 next hq _ ih =>
    intro t obs bits h
    rcases t with _ | ⟨it, rest⟩
    · simp [replay] at h
    cases it with
    | eq =>
      simp only [replay, Option.map_eq_some_iff] at h
      obtain ⟨⟨obs1, bits1⟩, h1, h2⟩ := h
      simp only [Prod.mk.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      obtain ⟨pre, rest', ex, obs', bits', e1, e2, l1, l2, i1, oo, hR⟩ := ih _ rest obs1 bits1 h1
      obtain ⟨hn1, hn2, hn3, hn4⟩ := hQ _ (hq .eq)
      refine ⟨.eq :: pre, rest', .pref o1 o2 (o1.desc.width P K) :: ex, obs', bits', by simp [e1],
        by simp [e2], by simp; omega, by simp; omega, ?_, ?_, hR⟩
      · intro a ha; simp only [List.mem_cons] at ha
        rcases ha with rfl | ha
        · simp only [ItOK]
        · exact i1 a ha
      · intro ob hob; simp only [List.mem_cons] at hob
        rcases hob with rfl | hob
        · exact obOK_pref hn1 hn2 hn3 (by omega)
        · exact oo ob hob
    | diff j b1 b2 =>
      simp only [replay] at h
      split_ifs at h with hc
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨obs1, bits1⟩, h1, h2⟩ := h
      simp only [Prod.mk.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      obtain ⟨pre, rest', ex, obs', bits', e1, e2, l1, l2, i1, oo, hR⟩ := ih _ rest obs1 bits1 h1
      obtain ⟨hn1, hn2, hn3, hn4⟩ := hQ _ (hq .eq)
      refine ⟨.diff j b1 b2 :: pre, rest', diffObl o1 o2 j b1 b2 ++ ex, obs', bits', by simp [e1],
        by simp [e2], by simp; omega, ?_, ?_, ?_, hR⟩
      · simp only [List.length_append]; have := diffObl_length o1 o2 j b1 b2; omega
      · intro a ha; simp only [List.mem_cons] at ha
        rcases ha with rfl | ha
        · simp only [ItOK]; omega
        · exact i1 a ha
      · intro ob hob; simp only [List.mem_append] at hob
        rcases hob with hob | hob
        · exact obOK_diffObl hn1 hn2 (by omega) (by omega) ob hob
        · exact oo ob hob
    | _ => simp [replay] at h
  | @search n o hm i next hq _ _ ih1 ih2 =>
    intro t obs bits h
    obtain ⟨c, pre, rest, obs1, bits1, ex, hc, h1, e1, e2, l1, l2, i1, o1⟩ :=
      replay_search_numbers (hQ _ (hq (.gap 0))) h
    rcases hc with ⟨q, hq', rfl⟩ | ⟨q, hq', rfl⟩
    · obtain ⟨pre', rest', ex', obs', bits', f1, f2, m1, m2, j1, p1, hR⟩ := ih1 q hq' rest obs1 bits1 h1
      refine ⟨pre ++ pre', rest', ex ++ ex', obs', bits', by simp [e1, f1], by simp [e2, f2],
        by simp; omega, by simp; omega, ?_, ?_, hR⟩
      · intro a ha; simp only [List.mem_append] at ha; rcases ha with ha | ha
        · exact i1 a ha
        · exact j1 a ha
      · intro ob hob; simp only [List.mem_append] at hob; rcases hob with hob | hob
        · exact o1 ob hob
        · exact p1 ob hob
    · obtain ⟨pre', rest', ex', obs', bits', f1, f2, m1, m2, j1, p1, hR⟩ := ih2 q hq' rest obs1 bits1 h1
      refine ⟨pre ++ pre', rest', ex ++ ex', obs', bits', by simp [e1, f1], by simp [e2, f2],
        by simp; omega, by simp; omega, ?_, ?_, hR⟩
      · intro a ha; simp only [List.mem_append] at ha; rcases ha with ha | ha
        · exact i1 a ha
        · exact j1 a ha
      · intro ob hob; simp only [List.mem_append] at hob; rcases hob with hob | hob
        · exact o1 ob hob
        · exact p1 ob hob

end Enc8PayloadG

end G

end PaperII.Batch8
