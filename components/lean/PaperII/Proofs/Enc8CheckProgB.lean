/-
Paper II, Appendix A, Part G, `enc:checkprog`: exactness of `P_𝔭` (the run is `z_𝔭(𝔯)`), the
steps of each level (`Bnd`), and the arithmetic of the standard parameters.
-/
import PaperII.Proofs.Enc8CheckProg
import PaperII.Proofs.Enc8Numbers

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace PaperII.Batch8.G.Enc8CheckProg

open PaperII.Batch8.G Finset Enc8ScanRec Enc8ScanI

variable {K : KeyData} {P : GParams} {b : ExtBranch K} {r : ORec K P} {p : Fin K.n × Fin K.n}

lemma κb_spec (b : ExtBranch K) (v : Fin K.n) : ∃ m : ℕ, m < 2 ^ K.D ∧ κb b v = m := by
  unfold κb
  cases b.2 v with
  | none => exact ⟨0, Nat.two_pow_pos _, rfl⟩
  | some κ => exact ⟨κ, κ.2, rfl⟩

lemma run_last (hK : K.Good) (hb : b ∈ extBranches K P) (hp : p ∈ G0 P b)
    (hr : r ∈ recs (P := P) b) {q : Fin K.n × Fin K.n} (hq : (genPath r p)[P.h]? = some q) :
    run b r p (lastProg P.h) = some (decide (¬ κb b q.1 < κb b q.2)) := by
  have hK0 : ∀ e ∈ K.arcs, e.1 ≠ e.2 := hK.2.2.2
  simp only [recs, Finset.mem_filter, Finset.mem_univ, true_and] at hr
  obtain ⟨hI, hD, -⟩ := hr
  obtain ⟨htl, hhd⟩ := genPath_tl_hd hb hK0 hD hp P.h q hq
  have hu : homeTask r p (.tl, P.h) = some q.1 := htl
  have hv : homeTask r p (.hd, P.h) = some q.2 := hhd
  obtain ⟨a, ha, hea⟩ := κb_spec b q.1
  obtain ⟨c, hc, hec⟩ := κb_spec b q.2
  have hcmp := cmp_natBits ha hc
  simp only [lastProg, run, evalOp_keyB hu, evalOp_keyB hv, Option.bind_some, hea, hec,
    Int.toNat_natCast]
  by_cases hac : a = c
  · subst hac
    rw [cmpWords_self]
    simp [run]
  · obtain ⟨j, bl, hj⟩ : ∃ j bl, cmpWords (natBits K.D a) (natBits K.D c) = .diff j bl := by
      cases h : cmpWords (natBits K.D a) (natBits K.D c) with
      | eq => exact absurd (hcmp.1.1 h) hac
      | diff j bl => exact ⟨j, bl, rfl⟩
    have hbl : bl = decide (c < a) := by rw [← hcmp.2, hj]; rfl
    rw [hj]
    subst hbl
    by_cases hca : c < a
    · simp [hca, run]; omega
    · simp [hca, run]; omega

open Classical in
/-- Failure at level `j` of the path of `𝔭`. -/
def FailAt (b : ExtBranch K) (r : ORec K P) (p : Fin K.n × Fin K.n) (j : ℕ) : Prop :=
  (∃ hj : j < P.h, ∃ q, (genPath r p)[j]? = some q ∧ ¬ ZOK b r p ⟨j, hj⟩ q) ∨
  (j = P.h ∧ ∃ q, (genPath r p)[P.h]? = some q ∧ ¬ κb b q.1 < κb b q.2)

lemma genPath_none_ge {j : ℕ} (h : (genPath r p)[j]? = none) {k : ℕ} (hk : j ≤ k) :
    (genPath r p)[k]? = none := by
  have := genPath_none h (k - j)
  rwa [show j + (k - j) = k by omega] at this

lemma notFail_of_none {j : ℕ} (h : (genPath r p)[j]? = none) {k : ℕ} (hk : j ≤ k) :
    ¬ FailAt b r p k := by
  rintro (⟨hk', q, hq, -⟩ | ⟨rfl, q, hq, -⟩) <;> rw [genPath_none_ge h hk] at hq <;> cases hq

open Classical in
lemma run_from (hK : K.Good) (hP : P.Pos) (hb : b ∈ extBranches K P) (hp : p ∈ G0 P b)
    (hr : r ∈ recs (P := P) b) : ∀ (k i : ℕ), i + k = P.h → ∀ q, (genPath r p)[i]? = some q →
      run b r p (progFrom P.h i k) = some (decide (∃ j, i ≤ j ∧ FailAt b r p j))
  | 0, i, hik, q, hq => by
    simp only [Nat.add_zero] at hik
    subst hik
    simp only [progFrom]
    rw [run_last hK hb hp hr hq]
    congr 1
    simp only [decide_eq_decide]
    constructor
    · intro h; exact ⟨P.h, le_rfl, Or.inr ⟨rfl, q, hq, h⟩⟩
    · rintro ⟨j, hj, (⟨hj', -⟩ | ⟨rfl, q', hq', h⟩)⟩
      · omega
      · rw [hq] at hq'; cases hq'; exact h
  | k + 1, i, hik, q, hq => by
    have hi : i < P.h := by omega
    simp only [progFrom]
    rw [run_level hK hP hb hp hr hi hq]
    by_cases hz : ZOK b r p ⟨i, hi⟩ q
    · rw [if_pos hz]
      have hnot : ¬ FailAt b r p i := by
        rintro (⟨hj', q', hq', h⟩ | ⟨h1, -⟩)
        · rw [hq] at hq'; cases hq'; exact h hz
        · omega
      cases hg : genStep r i q with
      | none =>
        have hn : (genPath r p)[i + 1]? = none := by rw [genPath_succ, hq, Option.bind_some, hg]
        rw [decide_eq_false]
        rintro ⟨j, hj, hf⟩
        rcases Nat.eq_or_lt_of_le hj with rfl | hj
        · exact hnot hf
        · exact notFail_of_none hn hj hf
      | some q' =>
        have hn : (genPath r p)[i + 1]? = some q' := by rw [genPath_succ, hq, Option.bind_some, hg]
        rw [run_from hK hP hb hp hr k (i + 1) (by omega) q' hn]
        simp only [Option.some.injEq, decide_eq_decide]
        constructor
        · rintro ⟨j, hj, hf⟩; exact ⟨j, by omega, hf⟩
        · rintro ⟨j, hj, hf⟩
          rcases Nat.eq_or_lt_of_le hj with rfl | hj
          · exact absurd hf hnot
          · exact ⟨j, hj, hf⟩
    · rw [if_neg hz, decide_eq_true]
      exact ⟨i, le_rfl, Or.inl ⟨hi, q, hq, hz⟩⟩

theorem run_checkProg (hK : K.Good) (hP : P.Pos) (hb : b ∈ extBranches K P) (hp : p ∈ G0 P b)
    (hr : r ∈ recs (P := P) b) : run b r p (checkProg P) = some (zbit b r p == 1) := by
  classical
  unfold checkProg
  rw [run_from hK hP hb hp hr P.h 0 (by omega) p (genPath_zero r p)]
  congr 1
  unfold zbit
  have : (∃ j, 0 ≤ j ∧ FailAt b r p j) ↔ ZFail b r p := by
    constructor
    · rintro ⟨j, -, (⟨hj, q, hq, h⟩ | ⟨rfl, q, hq, h⟩)⟩
      · exact Or.inl ⟨⟨j, hj⟩, q, hq, h⟩
      · exact Or.inr ⟨q, hq, h⟩
    · rintro (⟨i, q, hq, h⟩ | ⟨q, hq, h⟩)
      · exact ⟨i, Nat.zero_le _, Or.inl ⟨i.2, q, hq, h⟩⟩
      · exact ⟨P.h, Nat.zero_le _, Or.inr ⟨rfl, q, hq, h⟩⟩
  by_cases h : ZFail b r p
  · rw [decide_eq_true (this.2 h)]; simp [h]
  · rw [decide_eq_false (fun e => h (this.1 e))]; simp [h]


/-! ### Bounded programs -/

/-- `Bnd Q C n P`: along every path of `P`, at most `n` steps before an output or the program `C`,
and every step (with every outcome) satisfies `Q`. -/
inductive Bnd (Q : StepInfo → Prop) (C : Prog) : ℕ → Prog → Prop
  | out {n : ℕ} (bit : Bool) : Bnd Q C n (.out bit)
  | cont {n : ℕ} : Bnd Q C n C
  | read {n : ℕ} {hm : Side × ℕ} {d : SDesc} {next : ℕ → Prog} :
      (∀ v, Q (.read hm d v)) → (∀ v, Bnd Q C n (next v)) → Bnd Q C (n + 1) (.read hm d next)
  | cmp {n : ℕ} {o1 o2 : Opnd} {next : CmpRes → Prog} :
      (∀ c, Q (.cmp o1 o2 c)) → (∀ c, Bnd Q C n (next c)) → Bnd Q C (n + 1) (.cmp o1 o2 next)
  | search {n : ℕ} {o : Opnd} {hm : Side × ℕ} {i : ℕ} {next : SrchRes → Prog} :
      (∀ c, Q (.search o hm i c)) → (∀ c, Bnd Q C n (next c)) → Bnd Q C (n + 1) (.search o hm i next)

section Bnd

variable {Q : StepInfo → Prop} {C : Prog}

lemma Bnd.runSteps_le {n : ℕ} {Pr : Prog} (h : Bnd Q C n Pr) :
    runSteps b r p Pr ≤ n + runSteps b r p C := by
  induction h with
  | out bit => simp [runSteps]
  | cont => omega
  | @read n hm d next _ _ ih =>
    simp only [runSteps]
    cases hv : evalS r p hm d with
    | none => simp only; omega
    | some v => simp only; have := ih v; omega
  | @cmp n o1 o2 next _ _ ih =>
    simp only [runSteps]
    cases h1 : evalOp b r p o1 with
    | none => simp only; omega
    | some x =>
      cases h2 : evalOp b r p o2 with
      | none => simp only; omega
      | some y => simp only; have := ih (cmpWords x y); omega
  | @search n o hm i next _ _ ih =>
    simp only [runSteps]
    cases h1 : evalOp b r p o with
    | none => simp only; omega
    | some x =>
      cases h2 : homeTask r p hm with
      | none => simp only; omega
      | some t =>
        simp only
        split_ifs with hi
        · have := ih (searchWords x ((sortedEntries (P := P) b i (r ⟨i, hi⟩ t).lst).map
            (wd (P := P) b i))); omega
        · omega

lemma Bnd.trace_mem {n : ℕ} {Pr : Prog} (h : Bnd Q C n Pr) :
    ∀ st ∈ trace b r p Pr, Q st ∨ st ∈ trace b r p C := by
  induction h with
  | out bit => simp [trace]
  | cont => intro st hst; exact Or.inr hst
  | @read n hm d next hQ _ ih =>
    intro st hst
    simp only [trace] at hst
    cases hv : evalS r p hm d with
    | none => rw [hv] at hst; simp at hst
    | some v =>
      rw [hv] at hst
      rcases List.mem_cons.1 hst with rfl | hst
      · exact Or.inl (hQ v)
      · exact ih v st hst
  | @cmp n o1 o2 next hQ _ ih =>
    intro st hst
    simp only [trace] at hst
    cases h1 : evalOp b r p o1 <;> cases h2 : evalOp b r p o2 <;> rw [h1, h2] at hst <;>
      simp only [List.not_mem_nil] at hst
    rcases List.mem_cons.1 hst with rfl | hst
    · exact Or.inl (hQ _)
    · exact ih _ st hst
  | @search n o hm i next hQ _ ih =>
    intro st hst
    simp only [trace] at hst
    cases h1 : evalOp b r p o <;> cases h2 : homeTask r p hm <;> rw [h1, h2] at hst <;>
      simp only [List.not_mem_nil] at hst
    split_ifs at hst with hi
    · rcases List.mem_cons.1 hst with rfl | hst
      · exact Or.inl (hQ _)
      · exact ih _ st hst
    · simp at hst

lemma Bnd.trace_sum {n : ℕ} {Pr : Prog} (h : Bnd Q C n Pr) (g : StepInfo → ℕ) (M : ℕ)
    (hg : ∀ st, Q st → g st ≤ M) :
    ((trace b r p Pr).map g).sum ≤ n * M + ((trace b r p C).map g).sum := by
  induction h with
  | out bit => simp [trace]
  | cont => omega
  | @read n hm d next hQ _ ih =>
    simp only [trace]
    cases hv : evalS r p hm d with
    | none => simp
    | some v =>
      simp only [List.map_cons, List.sum_cons]
      have := ih v; have := hg _ (hQ v); rw [Nat.succ_mul]; omega
  | @cmp n o1 o2 next hQ _ ih =>
    simp only [trace]
    cases h1 : evalOp b r p o1 with
    | none => simp
    | some x =>
      cases h2 : evalOp b r p o2 with
      | none => simp
      | some y =>
        simp only [List.map_cons, List.sum_cons]
        have := ih (cmpWords x y); have := hg _ (hQ (cmpWords x y)); rw [Nat.succ_mul]; omega
  | @search n o hm i next hQ _ ih =>
    simp only [trace]
    cases h1 : evalOp b r p o with
    | none => simp
    | some x =>
      cases h2 : homeTask r p hm with
      | none => simp
      | some t =>
        simp only
        split_ifs with hi
        · simp only [List.map_cons, List.sum_cons]
          have := ih (searchWords x ((sortedEntries (P := P) b i (r ⟨i, hi⟩ t).lst).map
            (wd (P := P) b i)))
          have := hg _ (hQ (searchWords x ((sortedEntries (P := P) b i (r ⟨i, hi⟩ t).lst).map
            (wd (P := P) b i))))
          rw [Nat.succ_mul]; omega
        · simp

end Bnd


/-! ### The steps of one level -/

/-- The word operands of a step. -/
def wordOps : StepInfo → List Opnd
  | .read _ _ _ => []
  | .cmp o1 o2 _ => [o1, o2]
  | .search o _ _ _ => [o]

/-- The properties of a step of level `i < h` of `P_𝔭`. -/
def QL (P : GParams) (K : KeyData) (i : ℕ) (st : StepInfo) : Prop :=
  st.level P = i ∧ (∀ o ∈ wordOps st, o.desc.width P K ≤ wcol P (i + 1)) ∧
  (∀ hm ∈ st.homes, ∀ s j, hm = some (s, j) → j = i) ∧
  st.descBits P ≤ 10 * (1 + Nat.clog 2 (P.t i) + Nat.clog 2 (P.h + 1)) ∧
  st.outBits P K ≤ Nat.clog 2 (2 * P.t i + 2) + Nat.clog 2 (2 * wcol P (i + 1) + 1) + 1 ∧
  st.logWidths P K ≤ 2 * Nat.clog 2 (2 * wcol P (i + 1))

lemma bnd_opt {Q : StepInfo → Prop} {C : Prog} {n : ℕ} {α : Type} {c : Bool}
    {mk : (α → Prog) → Prog} {d : α} {k : α → Prog}
    (h1 : c = true → Bnd Q C n (mk k)) (h2 : c = false → Bnd Q C n (k d)) :
    Bnd Q C n (optStep c mk d k) := by
  unfold optStep; cases c
  · exact h2 rfl
  · exact h1 rfl

lemma bnd_ite {Q : StepInfo → Prop} {C : Prog} {n : ℕ} {c : Prop} [Decidable c] {a a' : Prog}
    (h1 : Bnd Q C n a) (h2 : Bnd Q C n a') : Bnd Q C n (if c then a else a') := by
  split_ifs
  · exact h1
  · exact h2

set_option maxHeartbeats 2000000 in
lemma bnd_level {i : ℕ} (hw2 : 2 * wcol P i ≤ wcol P (i + 1)) (C : Prog) :
    Bnd (QL P K i) C 10 (levelProg i C) := by
  have c1 : Nat.clog 2 (2 * wcol P i + 1) ≤ Nat.clog 2 (2 * wcol P (i + 1) + 1) :=
    Nat.clog_mono_right _ (by omega)
  have c2 : Nat.clog 2 (2 * (2 * wcol P i) + 1) ≤ Nat.clog 2 (2 * wcol P (i + 1) + 1) :=
    Nat.clog_mono_right _ (by omega)
  have c3 : Nat.clog 2 (2 * wcol P i) ≤ Nat.clog 2 (2 * wcol P (i + 1)) :=
    Nat.clog_mono_right _ (by omega)
  have c4 : Nat.clog 2 (2 * (2 * wcol P i)) ≤ Nat.clog 2 (2 * wcol P (i + 1)) :=
    Nat.clog_mono_right _ (by omega)
  have c5 : Nat.clog 2 2 ≤ Nat.clog 2 (2 * P.t i + 2) := Nat.clog_mono_right _ (by omega)
  dsimp only [levelProg]
  repeat (first
    | exact Bnd.out _
    | exact Bnd.cont
    | (refine Bnd.read (fun _ => ?_) (fun _ => ?_))
    | (refine Bnd.cmp (fun _ => ?_) (fun _ => ?_))
    | (refine Bnd.search (fun _ => ?_) (fun _ => ?_))
    | (refine bnd_opt (fun _ => ?_) (fun _ => ?_))
    | (refine bnd_ite ?_ ?_)
    | (simp [QL, wordOps, StepInfo.level, StepInfo.homes, StepInfo.descBits, StepInfo.outBits,
        StepInfo.logWidths, Desc.width, Desc.bits, Desc.level]; omega)
    | (dsimp only))


lemma wcol_double (hΔ : 1 ≤ P.Δs) (i : ℕ) : 2 * wcol P i ≤ wcol P (i + 1) := by
  unfold wcol
  set L := Real.logb 2 (2 * (P.Δs : ℝ) + 1)
  have hL : 1 ≤ L := by
    have h1 : (1 : ℝ) ≤ P.Δs := by exact_mod_cast hΔ
    rw [show (1 : ℝ) = Real.logb 2 2 by simp]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by linarith)
  set x : ℝ := 32 * 4 ^ i * L
  have hx : 32 ≤ x := by
    have : (1 : ℝ) ≤ 4 ^ i := one_le_pow₀ (by norm_num)
    have : (32 : ℝ) * 1 * 1 ≤ 32 * 4 ^ i * L := by gcongr
    simpa using this
  have e : (32 : ℝ) * 4 ^ (i + 1) * L = 4 * x := by simp only [x]; ring
  rw [e]
  have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ x by linarith)
  have h2 := Nat.le_ceil (4 * x)
  have : (2 * ⌈x⌉₊ + 1 : ℝ) ≤ ⌈4 * x⌉₊ := by linarith
  have : 2 * ⌈x⌉₊ + 1 ≤ ⌈4 * x⌉₊ := by exact_mod_cast this
  omega

/-- The step of level `h`. -/
def QH (P : GParams) (st : StepInfo) : Prop :=
  ∃ c, st = .cmp ⟨some (.tl, P.h), .keyB⟩ ⟨some (.hd, P.h), .keyB⟩ c

lemma bnd_last (C : Prog) : Bnd (QH P) C 1 (lastProg P.h) := by
  unfold lastProg
  refine Bnd.cmp (fun c => ⟨c, rfl⟩) (fun c => ?_)
  split
  · exact Bnd.out _
  · exact Bnd.out _

lemma trace_progFrom (hP : 1 ≤ P.Δs) : ∀ (k i : ℕ), i + k = P.h →
    ∀ st ∈ trace b r p (progFrom P.h i k), (∃ j, i ≤ j ∧ j < P.h ∧ QL P K j st) ∨ QH P st
  | 0, i, hik => by
    intro st hst
    simp only [Nat.add_zero] at hik; subst hik
    rcases (bnd_last (P := P) (.out true)).trace_mem st hst with h | h
    · exact Or.inr h
    · simp [trace] at h
  | k + 1, i, hik => by
    intro st hst
    rcases (bnd_level (K := K) (wcol_double hP i) (progFrom P.h (i + 1) k)).trace_mem st hst with h | h
    · exact Or.inl ⟨i, le_rfl, by omega, h⟩
    · rcases trace_progFrom hP k (i + 1) (by omega) st h with ⟨j, h1, h2, h3⟩ | h
      · exact Or.inl ⟨j, by omega, h2, h3⟩
      · exact Or.inr h

lemma runSteps_progFrom (hP : 1 ≤ P.Δs) : ∀ (k i : ℕ), i + k = P.h →
    runSteps b r p (progFrom P.h i k) ≤ 10 * k + 1
  | 0, i, hik => by
    simp only [Nat.add_zero] at hik; subst hik
    have := (bnd_last (P := P) (.out true)).runSteps_le (b := b) (r := r) (p := p)
    simp only [runSteps, Nat.add_zero] at this
    simp only [progFrom]; omega
  | k + 1, i, hik => by
    have h1 := (bnd_level (K := K) (wcol_double hP i) (progFrom P.h (i + 1) k)).runSteps_le
      (b := b) (r := r) (p := p)
    have h2 := runSteps_progFrom hP k (i + 1) (by omega)
    simp only [progFrom]
    omega

lemma sum_progFrom (hP : 1 ≤ P.Δs) (g : StepInfo → ℕ) (M : ℕ → ℕ) (Mh : ℕ)
    (hM : ∀ j st, j < P.h → QL P K j st → g st ≤ M j) (hMh : ∀ st, QH P st → g st ≤ Mh) :
    ∀ (k i : ℕ), i + k = P.h →
      ((trace b r p (progFrom P.h i k)).map g).sum ≤ (∑ j ∈ Finset.Ico i P.h, 10 * M j) + Mh
  | 0, i, hik => by
    simp only [Nat.add_zero] at hik; subst hik
    have := (bnd_last (P := P) (.out true)).trace_sum (b := b) (r := r) (p := p) g Mh hMh
    simp only [trace, List.map_nil, List.sum_nil, Nat.add_zero, Nat.one_mul] at this
    simp only [progFrom, Finset.Ico_self, Finset.sum_empty, Nat.zero_add]; exact this
  | k + 1, i, hik => by
    have h1 := (bnd_level (K := K) (wcol_double hP i) (progFrom P.h (i + 1) k)).trace_sum
      (b := b) (r := r) (p := p) g (M i) (fun st h => hM i st (by omega) h)
    have h2 := sum_progFrom hP g M Mh hM hMh k (i + 1) (by omega)
    simp only [progFrom]
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    omega

lemma trace_homes : ∀ (Pr : Prog), ∀ st ∈ trace b r p Pr, ∀ hm ∈ st.homes, ∀ s j,
    hm = some (s, j) → homeTask r p (s, j) ≠ none
  | .out _ => by simp [trace]
  | .read hm d next => by
    intro st hst
    simp only [trace] at hst
    cases hv : evalS r p hm d with
    | none => rw [hv] at hst; simp at hst
    | some v =>
      rw [hv] at hst
      rcases List.mem_cons.1 hst with rfl | hst
      · intro hm' hhm s j e
        simp only [StepInfo.homes, List.mem_singleton] at hhm
        subst hhm; cases e
        intro hn
        simp [evalS, hn] at hv
      · exact trace_homes (next v) st hst
  | .cmp o1 o2 next => by
    intro st hst
    simp only [trace] at hst
    cases h1 : evalOp b r p o1 with
    | none => rw [h1] at hst; simp at hst
    | some x =>
      cases h2 : evalOp b r p o2 with
      | none => rw [h1, h2] at hst; simp at hst
      | some y =>
        rw [h1, h2] at hst
        rcases List.mem_cons.1 hst with rfl | hst
        · intro hm' hhm s j e
          simp only [StepInfo.homes, List.mem_cons, List.not_mem_nil, or_false] at hhm
          rcases hhm with rfl | rfl
          · intro hn; simp [evalOp, e, hn] at h1
          · intro hn; simp [evalOp, e, hn] at h2
        · exact trace_homes (next _) st hst
  | .search o hm i next => by
    intro st hst
    simp only [trace] at hst
    cases h1 : evalOp b r p o with
    | none => rw [h1] at hst; simp at hst
    | some x =>
      cases h2 : homeTask r p hm with
      | none => rw [h1, h2] at hst; simp at hst
      | some t =>
        rw [h1, h2] at hst
        simp only at hst
        split_ifs at hst with hi
        · rcases List.mem_cons.1 hst with rfl | hst
          · intro hm' hhm s j e
            simp only [StepInfo.homes, List.mem_cons, List.not_mem_nil, or_false] at hhm
            rcases hhm with rfl | rfl
            · intro hn; simp [evalOp, e, hn] at h1
            · cases e; rw [h2]; simp
          · exact trace_homes (next _) st hst
        · simp at hst


/-! ### The standard parameters -/

section Std

lemma sq_le_four_two_pow : ∀ x : ℕ, x ^ 2 ≤ 4 * 2 ^ x
  | 0 => by norm_num
  | 1 => by norm_num
  | 2 => by norm_num
  | 3 => by norm_num
  | x + 4 => by
    have ih := sq_le_four_two_pow (x + 3)
    have : (x + 4) ^ 2 ≤ 2 * (x + 3) ^ 2 := by
      have e : (x + 4) ^ 2 + (x ^ 2 + 4 * x + 2) = 2 * (x + 3) ^ 2 := by ring
      omega
    calc (x + 4) ^ 2 ≤ 2 * (x + 3) ^ 2 := this
      _ ≤ 2 * (4 * 2 ^ (x + 3)) := by omega
      _ = 4 * 2 ^ (x + 4) := by ring

variable {ℓ : ℕ}

lemma lam_pos (hℓ : 1 ≤ ℓ) : 1 ≤ Nat.clog 2 (2 * ℓ) := Nat.clog_pos (by norm_num) (by omega)

lemma two_pow_lt_of_lt_h (_hℓ : 1 ≤ ℓ) {j : ℕ} (hj : j < hStd ℓ) : 2 ^ j < 2 * Nat.clog 2 (2 * ℓ) := by
  set L := Nat.clog 2 (2 * ℓ)
  have h1 := Enc8Numbers.PStd_lt_of_lt_h hj
  have h2 := Enc8Numbers.two_pow_two_pow_le j
  have h3 : 2 * ℓ ≤ 2 ^ L := Nat.le_pow_clog (by norm_num) _
  have h4 : 4 * ℓ ^ 2 ≤ 2 ^ (2 * L) := by
    have := Nat.pow_le_pow_left h3 2
    have e3 : (2 * ℓ) ^ 2 = 4 * ℓ ^ 2 := by ring
    have e4 : (2 ^ L) ^ 2 = 2 ^ (2 * L) := by rw [← pow_mul, mul_comm]
    rw [e3, e4] at this; exact this
  have h5 : 2 ^ (2 ^ j) < 2 ^ (2 * L) := by omega
  exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 h5

/-- `a = ⌈log₂(2λ)⌉`, with `h ≤ a`, `λ ≤ 2^a` and `2^a < 4λ`. -/
lemma a_facts (hℓ : 1 ≤ ℓ) :
    hStd ℓ ≤ Nat.clog 2 (2 * Nat.clog 2 (2 * ℓ)) ∧
    2 * Nat.clog 2 (2 * ℓ) ≤ 2 ^ Nat.clog 2 (2 * Nat.clog 2 (2 * ℓ)) ∧
    2 ^ Nat.clog 2 (2 * Nat.clog 2 (2 * ℓ)) < 4 * Nat.clog 2 (2 * ℓ) := by
  set L := Nat.clog 2 (2 * ℓ)
  set a := Nat.clog 2 (2 * L)
  have hL := lam_pos hℓ
  have h1 : 2 * L ≤ 2 ^ a := Nat.le_pow_clog (by norm_num) _
  have ha : 1 ≤ a := Nat.clog_pos (by norm_num) (by omega)
  have h2 : 2 ^ a.pred < 2 * L := Nat.pow_pred_clog_lt_self 2 (by omega)
  have e : 2 ^ a = 2 * 2 ^ a.pred := by
    conv_lhs => rw [← Nat.succ_pred_eq_of_pos (by omega : 0 < a)]
    rw [pow_succ]; ring
  refine ⟨?_, h1, by omega⟩
  rcases Nat.eq_zero_or_pos (hStd ℓ) with h | h
  · omega
  · have := two_pow_lt_of_lt_h hℓ (j := hStd ℓ - 1) (by omega)
    have h6 : 2 ^ (hStd ℓ - 1) < 2 ^ a := by omega
    have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 h6
    omega

lemma wcol_std_le (N : ℕ) (hℓ : 1 ≤ ℓ) (a : ℕ) (ha : Nat.clog 2 (2 * ℓ) ≤ 2 ^ a) (j : ℕ) :
    wcol (GParams.std ℓ N) j ≤ 2 ^ (2 * j + a + 8) := by
  set L := Nat.clog 2 (2 * ℓ)
  have h3 : 2 * ℓ ≤ 2 ^ L := Nat.le_pow_clog (by norm_num) _
  have hn : 2 * ℓ ^ 2 + 1 ≤ 2 ^ (2 * L + 1) := by
    have := Nat.pow_le_pow_left h3 2
    have e3 : (2 * ℓ) ^ 2 = 4 * ℓ ^ 2 := by ring
    have e4 : (2 ^ L) ^ 2 = 2 ^ (2 * L) := by rw [← pow_mul, mul_comm]
    rw [e3, e4] at this
    have : 2 ^ (2 * L + 1) = 2 * 2 ^ (2 * L) := by rw [pow_succ]; ring
    nlinarith
  have hlog : Real.logb 2 (2 * ((GParams.std ℓ N).Δs : ℝ) + 1) ≤ 2 * L + 1 := by
    have e : ((GParams.std ℓ N).Δs : ℝ) = ((ℓ ^ 2 : ℕ) : ℝ) := rfl
    rw [e, Real.logb_le_iff_le_rpow (by norm_num) (by positivity)]
    have : ((2 * ℓ ^ 2 + 1 : ℕ) : ℝ) ≤ ((2 ^ (2 * L + 1) : ℕ) : ℝ) := by exact_mod_cast hn
    push_cast at this ⊢
    rw [show ((2 : ℝ) * L + 1) = ((2 * L + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    exact this
  unfold wcol
  have hc : ⌈32 * 4 ^ j * Real.logb 2 (2 * ((GParams.std ℓ N).Δs : ℝ) + 1)⌉₊ ≤
      32 * 4 ^ j * (2 * L + 1) := by
    apply Nat.ceil_le.2
    push_cast
    have : (0 : ℝ) ≤ 32 * 4 ^ j := by positivity
    nlinarith
  have hL1 : 2 * L + 1 ≤ 2 ^ (a + 2) := by
    have := lam_pos hℓ
    rw [pow_add]; omega
  have e4 : 4 ^ j = 2 ^ (2 * j) := by rw [pow_mul]; norm_num
  have : 32 * 4 ^ j * (2 * L + 1) ≤ 2 ^ (2 * j + a + 7) := by
    calc 32 * 4 ^ j * (2 * L + 1) ≤ 32 * 4 ^ j * 2 ^ (a + 2) := Nat.mul_le_mul_left _ hL1
      _ = 2 ^ (2 * j + a + 7) := by
        rw [e4, show (32 : ℕ) = 2 ^ 5 by norm_num, ← pow_add, ← pow_add]; congr 1; ring
  have h2 : 2 ≤ 2 ^ (2 * j + a + 7) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (2 * j + a + 7) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have : 2 ^ (2 * j + a + 8) = 2 * 2 ^ (2 * j + a + 7) := by rw [show 2 * j + a + 8 = (2 * j + a + 7) + 1 by ring, pow_succ]; ring
  omega

lemma clog_le_of {x y : ℕ} (h : x ≤ 2 ^ y) : Nat.clog 2 x ≤ y :=
  (Nat.clog_le_iff_le_pow (by norm_num)).2 h

end Std

end PaperII.Batch8.G.Enc8CheckProg
