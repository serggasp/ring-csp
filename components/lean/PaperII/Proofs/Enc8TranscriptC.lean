/-
Paper II, Appendix A, Part G, `enc:transcript`: sizes of the transcripts of `P_𝔭`.
-/
import PaperII.Proofs.Enc8TranscriptA

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false

namespace PaperII.Batch8.G.Enc8Transcript

open PaperII.Batch8.G Finset Enc8CheckProg

variable {K : KeyData} {P : GParams}

/-- The number of prefix tests of a list of obligations. -/
def pc (obs : List Oblig) : ℕ := (prefTests obs).length

/-- `Σ⌈log₂(2w)⌉` over the prefix tests of a list of obligations. -/
noncomputable def pl (obs : List Oblig) : ℕ := ((prefTests obs).map fun e => Nat.clog 2 (2 * e.2.2)).sum

@[simp] lemma pc_append (l1 l2 : List Oblig) : pc (l1 ++ l2) = pc l1 + pc l2 := by
  simp [pc, prefTests, List.filterMap_append]

@[simp] lemma pl_append (l1 l2 : List Oblig) : pl (l1 ++ l2) = pl l1 + pl l2 := by
  simp [pl, prefTests, List.filterMap_append]

@[simp] lemma pc_nil : pc [] = 0 := rfl
@[simp] lemma pl_nil : pl [] = 0 := rfl

@[simp] lemma pc_sread (hm : Side × ℕ) (d : SDesc) (v : ℕ) (l : List Oblig) :
    pc (.sread hm d v :: l) = pc l := by simp [pc, prefTests]
@[simp] lemma pl_sread (hm : Side × ℕ) (d : SDesc) (v : ℕ) (l : List Oblig) :
    pl (.sread hm d v :: l) = pl l := by simp [pl, prefTests]
@[simp] lemma pc_pref (o1 o2 : Opnd) (L : ℕ) (l : List Oblig) :
    pc (.pref o1 o2 L :: l) = pc l + 1 := by simp [pc, prefTests]
@[simp] lemma pl_pref (o1 o2 : Opnd) (L : ℕ) (l : List Oblig) :
    pl (.pref o1 o2 L :: l) = Nat.clog 2 (2 * L) + pl l := by simp [pl, prefTests]

lemma pc_diffObl (o1 o2 : Opnd) (j : ℕ) (b1 b2 : Bool) : pc (diffObl o1 o2 j b1 b2) ≤ 1 := by
  unfold diffObl; split_ifs <;> simp [pc, prefTests]

lemma pl_diffObl (o1 o2 : Opnd) (j : ℕ) (b1 b2 : Bool) {w : ℕ} (hj : j ≤ w) :
    pl (diffObl o1 o2 j b1 b2) ≤ Nat.clog 2 (2 * w) := by
  unfold diffObl; split_ifs
  · simp [pl, prefTests]; exact Nat.clog_mono_right _ (by omega)
  · simp [pl, prefTests]

lemma replay_search_inv {o : Opnd} {hm : Side × ℕ} {i : ℕ} {next : SrchRes → Prog} {t : List TItem}
    {obs : List Oblig} {bits : ℕ} (h : replay P K (.search o hm i next) t = some (obs, bits)) :
    ∃ c rest obs1 bits1 ex, replay P K (next c) rest = some (obs1, bits1) ∧ obs = ex ++ obs1 ∧
      pc ex ≤ 2 ∧ pl ex ≤ 2 * Nat.clog 2 (2 * o.desc.width P K) ∧
      bits ≤ bits1 + (Nat.clog 2 (2 * P.t i + 2) + Nat.clog 2 (P.t i + 1) +
        2 * (Nat.clog 2 (2 * o.desc.width P K) + 3)) := by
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
    refine ⟨_, rest, obs', bits', [.pref o (entryOp hm i q) (o.desc.width P K)], h1, rfl, ?_, ?_, ?_⟩
    · simp
    · simp; omega
    · omega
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
          refine ⟨_, rest2, obs', bits', .sread hm (.len i) m :: diffObl o (entryOp hm i 1) j b1 b2,
            h1, by simp, ?_, ?_, ?_⟩
          · simp only [List.cons_append, pc_sread]; have := pc_diffObl o (entryOp hm i 1) j b1 b2; simp at this ⊢; omega
          · simp only [pl_sread]; have := pl_diffObl o (entryOp hm i 1) j b1 b2 hc2.2.1; omega
          · omega
        | _ => simp [hqm] at h
      · have hm0 : m = 0 := by omega
        subst hm0
        simp only [lt_self_iff_false, decide_false] at h
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨⟨obs', bits'⟩, h1, h2⟩ := h
        simp only [Prod.mk.injEq] at h2
        obtain ⟨rfl, rfl⟩ := h2
        refine ⟨_, rest, obs', bits', [.sread hm (.len i) 0], h1, rfl, by simp, by simp, ?_⟩
        omega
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
            refine ⟨_, rest3, obs', bits', .sread hm (.len i) m ::
              (diffObl o (entryOp hm i (q + 1)) j b1 b2 ++ diffObl o (entryOp hm i (q + 2)) j' b1' b2'),
              h1, by simp, ?_, ?_, ?_⟩
            · simp only [pc_sread, pc_append]
              have := pc_diffObl o (entryOp hm i (q + 1)) j b1 b2
              have := pc_diffObl o (entryOp hm i (q + 2)) j' b1' b2'
              omega
            · simp only [pl_sread, pl_append]
              have := pl_diffObl o (entryOp hm i (q + 1)) j b1 b2 hc2.2.1
              have := pl_diffObl o (entryOp hm i (q + 2)) j' b1' b2' hc2.2.2.2.2.2.1
              omega
            · omega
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
          refine ⟨_, rest2, obs', bits', .sread hm (.len i) m :: diffObl o (entryOp hm i (q + 1)) j b1 b2,
            h1, by simp, ?_, ?_, ?_⟩
          · simp only [List.cons_append, pc_sread]; have := pc_diffObl o (entryOp hm i (q + 1)) j b1 b2; simp at this ⊢; omega
          · simp only [pl_sread]; have := pl_diffObl o (entryOp hm i (q + 1)) j b1 b2 hc2.2.1; omega
          · omega
        | _ => simp [hqm] at h
  | _ => simp [replay] at h

variable (P K) in
/-- The transcript bits of a node (the largest over its outcomes). -/
noncomputable def nodeBits : StepInfo → ℕ
  | .read _ d _ => match d with | .len i => Nat.clog 2 (P.t i + 1) | _ => 1
  | .cmp o1 _ _ => Nat.clog 2 (2 * o1.desc.width P K + 1) + 2
  | .search o _ i _ => Nat.clog 2 (2 * P.t i + 2) + Nat.clog 2 (P.t i + 1) +
      2 * (Nat.clog 2 (2 * o.desc.width P K) + 3)

variable (P K) in
/-- `⌈log₂(2w)⌉` for the prefix tests of a node (at most two per node). -/
noncomputable def nodeLog : StepInfo → ℕ
  | .read _ _ _ => 0
  | .cmp o1 _ _ => Nat.clog 2 (2 * o1.desc.width P K)
  | .search o _ _ _ => Nat.clog 2 (2 * o.desc.width P K)

variable (P K) in
def QT (A Lg : ℕ) (st : StepInfo) : Prop := nodeBits K P st ≤ A ∧ nodeLog K P st ≤ Lg

lemma replay_bnd {A Lg : ℕ} {Q : StepInfo → Prop} {C : Prog} {n : ℕ} {Pr : Prog}
    (h : Enc8CheckProg.Bnd Q C n Pr) (hQ : ∀ st, Q st → QT K P A Lg st) :
    ∀ t obs bits, replay P K Pr t = some (obs, bits) →
      ∃ obs' bits', ((obs' = [] ∧ bits' = 0) ∨ ∃ t', replay P K C t' = some (obs', bits')) ∧
        pc obs ≤ 2 * n + pc obs' ∧ pl obs ≤ 2 * n * Lg + pl obs' ∧ bits ≤ n * A + bits' := by
  induction h with
  | out bit =>
    intro t obs bits h
    refine ⟨[], 0, Or.inl ⟨rfl, rfl⟩, ?_⟩
    cases bit <;> cases t <;> simp [replay] at h
    obtain ⟨rfl, rfl⟩ := h; simp
  | cont =>
    intro t obs bits h
    exact ⟨obs, bits, Or.inr ⟨t, h⟩, by omega, by omega, by omega⟩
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
      obtain ⟨obs', bits', hR, e1, e2, e3⟩ := ih v rest obs1 bits1 h1
      have hb := (hQ _ (hq v)).1
      refine ⟨obs', bits', hR, by simp; omega, by simp only [pl_sread]; nlinarith, ?_⟩
      have : (n + 1) * A = n * A + A := by ring
      cases d <;> simp only [nodeBits] at hb ⊢ <;> omega
    | _ => simp [replay] at h
  | @cmp n o1 o2 next hq _ ih =>
    intro t obs bits h
    have hb := hQ _ (hq .eq)
    simp only [QT, nodeBits, nodeLog] at hb
    rcases t with _ | ⟨it, rest⟩
    · simp [replay] at h
    cases it with
    | eq =>
      simp only [replay, Option.map_eq_some_iff] at h
      obtain ⟨⟨obs1, bits1⟩, h1, h2⟩ := h
      simp only [Prod.mk.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      obtain ⟨obs', bits', hR, e1, e2, e3⟩ := ih _ rest obs1 bits1 h1
      refine ⟨obs', bits', hR, by simp; omega, ?_, ?_⟩
      · simp only [pl_pref]
        have : 2 * (n + 1) * Lg = 2 * n * Lg + 2 * Lg := by ring
        omega
      · have : (n + 1) * A = n * A + A := by ring
        omega
    | diff j b1 b2 =>
      simp only [replay] at h
      split_ifs at h with hc
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨obs1, bits1⟩, h1, h2⟩ := h
      simp only [Prod.mk.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      obtain ⟨obs', bits', hR, e1, e2, e3⟩ := ih _ rest obs1 bits1 h1
      have f1 := pc_diffObl o1 o2 j b1 b2
      have f2 := pl_diffObl o1 o2 j b1 b2 hc.2.1
      refine ⟨obs', bits', hR, by simp; omega, ?_, ?_⟩
      · simp only [pl_append]
        have : 2 * (n + 1) * Lg = 2 * n * Lg + 2 * Lg := by ring
        omega
      · have : (n + 1) * A = n * A + A := by ring
        omega
    | _ => simp [replay] at h
  | @search n o hm i next hq _ ih =>
    intro t obs bits h
    have hb := hQ _ (hq (.gap 0))
    simp only [QT, nodeBits, nodeLog] at hb
    obtain ⟨c, rest, obs1, bits1, ex, h1, rfl, f1, f2, f3⟩ := replay_search_inv h
    obtain ⟨obs', bits', hR, e1, e2, e3⟩ := ih c rest obs1 bits1 h1
    refine ⟨obs', bits', hR, by simp; omega, ?_, ?_⟩
    · simp only [pl_append]
      have : 2 * (n + 1) * Lg = 2 * n * Lg + 2 * Lg := by ring
      have : 2 * Nat.clog 2 (2 * o.desc.width P K) ≤ 2 * Lg := by omega
      omega
    · have : (n + 1) * A = n * A + A := by ring
      omega

variable (K P) in
/-- The bits bound of a node of level `i`. -/
noncomputable def Abits (i : ℕ) : ℕ :=
  Nat.clog 2 (2 * P.t i + 2) + Nat.clog 2 (P.t i + 1) + 2 * Nat.clog 2 (4 * wcol P i + 1) + 6

variable (K P) in
/-- The log-width bound of a node of level `i`. -/
noncomputable def Alog (i : ℕ) : ℕ := Nat.clog 2 (4 * wcol P i)

set_option maxHeartbeats 2000000 in
lemma bnd_levelT (i : ℕ) (C : Prog) :
    Enc8CheckProg.Bnd (QT K P (Abits P i) (Alog P i)) C 10 (levelProg i C) := by
  have c1 : Nat.clog 2 (2 * wcol P i + 1) ≤ Nat.clog 2 (4 * wcol P i + 1) :=
    Nat.clog_mono_right _ (by omega)
  have c2 : Nat.clog 2 (2 * (2 * wcol P i) + 1) ≤ Nat.clog 2 (4 * wcol P i + 1) :=
    Nat.clog_mono_right _ (by omega)
  have c3 : Nat.clog 2 (2 * wcol P i) ≤ Nat.clog 2 (4 * wcol P i) :=
    Nat.clog_mono_right _ (by omega)
  have c4 : Nat.clog 2 (2 * (2 * wcol P i)) ≤ Nat.clog 2 (4 * wcol P i) :=
    Nat.clog_mono_right _ (by omega)
  have c5 : Nat.clog 2 (2 * wcol P i) ≤ Nat.clog 2 (4 * wcol P i + 1) :=
    Nat.clog_mono_right _ (by omega)
  dsimp only [levelProg]
  repeat (first
    | exact Enc8CheckProg.Bnd.out _
    | exact Enc8CheckProg.Bnd.cont
    | (refine Enc8CheckProg.Bnd.read (fun _ => ?_) (fun _ => ?_))
    | (refine Enc8CheckProg.Bnd.cmp (fun _ => ?_) (fun _ => ?_))
    | (refine Enc8CheckProg.Bnd.search (fun _ => ?_) (fun _ => ?_))
    | (refine Enc8CheckProg.bnd_opt (fun _ => ?_) (fun _ => ?_))
    | (refine Enc8CheckProg.bnd_ite ?_ ?_)
    | (simp only [QT, nodeBits, nodeLog, Desc.width, Abits, Alog]; omega)
    | (dsimp only))

lemma bnd_lastT (C : Prog) :
    Enc8CheckProg.Bnd (QT K P (Nat.clog 2 (2 * K.D + 1) + 2) (Nat.clog 2 (2 * K.D))) C 1
      (lastProg P.h) := by
  unfold lastProg
  refine Enc8CheckProg.Bnd.cmp (fun c => ?_) (fun c => ?_)
  · simp [QT, nodeBits, nodeLog, Desc.width]
  · split
    · exact Enc8CheckProg.Bnd.out _
    · exact Enc8CheckProg.Bnd.out _

lemma replay_progFrom : ∀ (k i : ℕ), i + k = P.h → ∀ t obs bits,
    replay P K (progFrom P.h i k) t = some (obs, bits) →
    pc obs ≤ 2 * (10 * k + 1) ∧
    pl obs ≤ (∑ j ∈ Finset.Ico i P.h, 20 * Alog P j) + 2 * Nat.clog 2 (2 * K.D) ∧
    bits ≤ (∑ j ∈ Finset.Ico i P.h, 10 * Abits P j) + (Nat.clog 2 (2 * K.D + 1) + 2)
  | 0, i, hik => by
    intro t obs bits h
    simp only [Nat.add_zero] at hik; subst hik
    obtain ⟨obs', bits', hR, e1, e2, e3⟩ := replay_bnd (bnd_lastT (K := K) (P := P) (.out true)) (fun _ h => h)
      t obs bits h
    have : obs' = [] ∧ bits' = 0 := by
      rcases hR with h' | ⟨t', h'⟩
      · exact h'
      · cases t' <;> simp [replay] at h'; exact ⟨h'.1, h'.2.symm⟩
    obtain ⟨rfl, rfl⟩ := this
    simp only [Finset.Ico_self, Finset.sum_empty, Nat.zero_add, pc_nil, pl_nil] at e1 e2 e3 ⊢
    refine ⟨by omega, by omega, by omega⟩
  | k + 1, i, hik => by
    intro t obs bits h
    obtain ⟨obs', bits', hR, e1, e2, e3⟩ := replay_bnd (bnd_levelT (K := K) (P := P) i
      (progFrom P.h (i + 1) k)) (fun _ h => h) t obs bits h
    rw [Finset.sum_eq_sum_Ico_succ_bot (show i < P.h by omega) (fun j => 20 * Alog P j),
      Finset.sum_eq_sum_Ico_succ_bot (show i < P.h by omega) (fun j => 10 * Abits P j)]
    rcases hR with ⟨rfl, rfl⟩ | ⟨t', h'⟩
    · simp only [pc_nil, pl_nil] at e1 e2 e3
      refine ⟨by omega, by omega, by omega⟩
    · obtain ⟨f1, f2, f3⟩ := replay_progFrom k (i + 1) (by omega) t' obs' bits' h'
      refine ⟨by omega, by omega, by omega⟩

end PaperII.Batch8.G.Enc8Transcript

#print axioms PaperII.Batch8.G.Enc8Transcript.replay_progFrom
