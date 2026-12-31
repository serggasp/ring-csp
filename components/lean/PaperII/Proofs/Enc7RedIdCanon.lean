/-
Paper II, Appendix A, proof of `enc:reduction-fixed`: the canonical version `RedF.canonX x` of an
input keeps the hypotheses, `N`, `λ`, `U`, `μ'` and `Z_A(𝓘_0)`; the instance of *Small `N`* has
`Z(𝒬^A) = Z_A(𝓘_0)` and `0 ≤ Z(𝒬^A) < 2^K`.
-/
import PaperII.Spec.Batch7

namespace PaperII.Batch7.Proofs.RedIdCanon

open PaperII PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6 PaperII.Batch7 PaperII.Batch7.PF
  PaperII.Batch7.RedF

open Classical

variable (x : RedInput)

@[simp] lemma canonX_n0 : (canonX x).I0.n0 = x.I0.n0 := rfl
@[simp] lemma canonX_lo : (canonX x).I0.lo = x.I0.lo := rfl
@[simp] lemma canonX_hi : (canonX x).I0.hi = x.I0.hi := rfl
lemma canonX_U : (canonX x).U = x.U := rfl
lemma canonX_μ' : (canonX x).μ' = x.μ' := rfl

lemma canonX_m0 : (canonX x).I0.m0 = x.I0.m0 := rfl

lemma canonX_r : (canonX x).I0.r = x.I0.r := by
  show (x.I0.further.map _).length = x.I0.further.length
  simp

lemma canonX_Nfix : (canonX x).Nfix = x.Nfix := by
  unfold RedInput.Nfix; rw [canonX_r]; rfl

lemma canonX_lamR : (canonX x).lamR = x.lamR := by
  unfold RedInput.lamR; rw [canonX_r]; rfl

lemma canonX_canonical : (canonX x).I0.Canonical := OrderInst.canon_canonical _

lemma canonX_hyp {B C : ℕ} (h : x.Hyp B C) : (canonX x).Hyp B C := by
  refine ⟨OrderInst.InClass_canon _ h.1, ?_, ?_, h.2.2.2⟩
  · show x.I0.canon.encLen ≤ _
    rw [OrderInst.encLen_canon]; exact h.2.1
  · intro c hc a ha
    obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
    rw [OrderInst.canon_f_of_mem x.I0 c' ha]
    exact h.2.2.1 c' hc' a ha

lemma canonX_weight (a : Fin x.I0.n0 → ℤ) (ha : a ∈ x.I0.assignments) :
    (canonX x).I0.weight a = x.I0.weight a := by
  unfold OrderInst.weight
  congr 1
  show ((x.I0.further.map (OrderConstraint.canon x.I0.lo x.I0.hi)).map
      fun c : OrderConstraint x.I0.n0 ℚ => c.f fun y => a y).prod = _
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun c _ => OrderInst.canon_f_of_mem x.I0 c ?_
  exact Fintype.mem_piFinset.mpr fun y => Fintype.mem_piFinset.mp ha y

lemma canonX_ZA (A : (Fin x.U.card → Bool) → ℕ) : (canonX x).ZA A = x.ZA A := by
  unfold RedInput.ZA
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [canonX_weight x a ha]
  rfl

/-! ### Weights in `{0, 1}` -/

lemma prod01 (l : List ℚ) (h : ∀ q ∈ l, q = 0 ∨ q = 1) : l.prod = 0 ∨ l.prod = 1 := by
  induction l with
  | nil => simp
  | cons q l ih =>
    rw [List.prod_cons]
    rcases h q (by simp) with h1 | h1 <;>
    rcases ih (fun q hq => h q (by simp [hq])) with h2 | h2 <;> simp [h1, h2]

lemma weight01 {B C : ℕ} (h : x.Hyp B C) (a : Fin x.I0.n0 → ℤ) (ha : a ∈ x.I0.assignments) :
    x.I0.weight a = 0 ∨ x.I0.weight a = 1 := by
  unfold OrderInst.weight
  have h1 := prod01 (x.I0.cmp.map fun c => if c.holds a then (1 : ℚ) else 0) (by
    intro q hq
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hq
    split_ifs <;> simp)
  have h2 := prod01 (x.I0.further.map fun c => c.f fun y => a y) (by
    intro q hq
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hq
    exact h.2.2.1 c hc _ (Fintype.mem_piFinset.mpr fun y => Fintype.mem_piFinset.mp ha y))
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [h1, h2]

/-! ### The instance of *Small `N`* -/

lemma readY_small (φ : Fin (smallInst x).nX → Bool) :
    (smallInst x).readY (k := x.U.card) φ = φ := by
  funext i
  unfold YInst.readY
  split_ifs with h
  · rfl
  · exact absurd i.2 h

lemma small_term (A : (Fin x.U.card → Bool) → ℕ) (φ : Fin (smallInst x).nX → Bool) :
    (A ((smallInst x).readY φ) : ℤ) * ((smallInst x).cons.map fun c => c.f fun z => φ z).prod =
      (A φ : ℤ) * ((x.I0.assignments.filter fun a =>
        x.restrictU a = φ ∧ x.I0.weight a = 1).card : ℤ) := by
  rw [readY_small]
  simp only [smallInst, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  congr 3
  exact Finset.filter_congr fun _ _ => Iff.rfl

/-- `Z(𝒬^A)` of the instance of *Small `N`* is `Z_A(𝓘_0)`. -/
theorem small_ZA {B C : ℕ} (h : x.Hyp B C) (A : (Fin x.U.card → Bool) → ℕ) :
    ((smallInst x).ZA A : ℚ) = x.ZA A := by
  unfold YInst.ZA RedInput.ZA
  rw [Fintype.sum_congr _ _ (small_term x A)]
  push_cast
  -- the weights are `0` or `1`
  have hw : ∀ a ∈ x.I0.assignments, (A (x.restrictU a) : ℚ) * x.I0.weight a =
      if x.I0.weight a = 1 then (A (x.restrictU a) : ℚ) else 0 := by
    intro a ha
    rcases weight01 x h a ha with h0 | h1
    · simp [h0]
    · simp [h1]
  rw [Finset.sum_congr rfl hw, ← Finset.sum_filter]
  rw [← Finset.sum_fiberwise (x.I0.assignments.filter fun a => x.I0.weight a = 1) x.restrictU]
  refine Fintype.sum_congr _ _ fun φ => ?_
  rw [Finset.sum_filter, Finset.sum_filter, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h1 : x.I0.weight a = 1 <;> by_cases h2 : x.restrictU a = φ <;> simp [h1, h2]

lemma card_assignments_le {B C : ℕ} (h : x.Hyp B C) :
    x.I0.assignments.card ≤ (x.I0.n0 ^ C + 1) ^ x.I0.n0 := by
  unfold OrderInst.assignments
  rw [Fintype.card_piFinset]
  calc ∏ i, (Finset.Icc (x.I0.lo i : ℤ) (x.I0.hi i)).card ≤ ∏ _i : Fin x.I0.n0, (x.I0.n0 ^ C + 1) :=
        Finset.prod_le_prod' fun i _ => by
          rw [Int.card_Icc]
          have := h.1.1 i
          omega
    _ = _ := by simp

lemma ZA_nonneg_le {B C : ℕ} (h : x.Hyp B C) (A : (Fin x.U.card → Bool) → ℕ)
    (hA : ∀ a, A a < 2 ^ x.μ') :
    0 ≤ x.ZA A ∧ x.ZA A ≤ x.I0.assignments.card * ((2 : ℚ) ^ x.μ' - 1) := by
  unfold RedInput.ZA
  constructor
  · refine Finset.sum_nonneg fun a ha => ?_
    rcases weight01 x h a ha with h0 | h1 <;> simp [*]
  · rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun a ha => ?_
    have h2 : (A (x.restrictU a) : ℚ) ≤ 2 ^ x.μ' - 1 := by
      have := hA (x.restrictU a)
      have : (A (x.restrictU a) : ℚ) + 1 ≤ 2 ^ x.μ' := by exact_mod_cast this
      linarith
    rcases weight01 x h a ha with h0 | h1
    · rw [h0, mul_zero]; linarith [show (1 : ℚ) ≤ 2 ^ x.μ' from one_le_pow₀ (by norm_num)]
    · rw [h1, mul_one]; exact h2

lemma pow_le_two_pow_ceil (N b : ℕ) (hb : 1 ≤ b) :
    b ^ N ≤ 2 ^ ⌈(N : ℝ) * Real.logb 2 b⌉₊ := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have h1 : ((b : ℝ)) ^ N = (2 : ℝ) ^ ((N : ℝ) * Real.logb 2 b) := by
    rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hb',
      Real.rpow_natCast]
  have h2 : (2 : ℝ) ^ ((N : ℝ) * Real.logb 2 b) ≤ (2 : ℝ) ^ ((⌈(N : ℝ) * Real.logb 2 b⌉₊ : ℕ) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
  rw [Real.rpow_natCast] at h2
  have : ((b ^ N : ℕ) : ℝ) ≤ ((2 ^ ⌈(N : ℝ) * Real.logb 2 b⌉₊ : ℕ) : ℝ) := by
    push_cast; linarith
  exact_mod_cast this

/-- The bound of *Small `N`*: `Z_A(𝓘_0) < 2^K` for `N < N_*`. -/
theorem small_lt {B C Nstar : ℕ} (h : x.Hyp B C) (hN : x.Nfix < Nstar)
    (A : (Fin x.U.card → Bool) → ℕ) (hA : ∀ a, A a < 2 ^ x.μ') :
    x.ZA A < 2 ^ Ksmall C Nstar x := by
  obtain ⟨h0, h1⟩ := ZA_nonneg_le x h A hA
  have hn0 : x.I0.n0 ≤ Nstar := by unfold RedInput.Nfix at hN; omega
  have hcard : x.I0.assignments.card ≤ 2 ^ ⌈(Nstar : ℝ) * Real.logb 2 ((Nstar : ℝ) ^ C + 2)⌉₊ := by
    refine (card_assignments_le x h).trans ?_
    have e : ((Nstar : ℝ) ^ C + 2) = ((Nstar ^ C + 2 : ℕ) : ℝ) := by push_cast; ring
    rw [e]
    refine le_trans ?_ (pow_le_two_pow_ceil Nstar (Nstar ^ C + 2) (by omega))
    calc (x.I0.n0 ^ C + 1) ^ x.I0.n0 ≤ (Nstar ^ C + 2) ^ x.I0.n0 :=
          Nat.pow_le_pow_left (by have := Nat.pow_le_pow_left hn0 C; omega) _
      _ ≤ (Nstar ^ C + 2) ^ Nstar := Nat.pow_le_pow_right (by omega) hn0
  set M := 2 ^ ⌈(Nstar : ℝ) * Real.logb 2 ((Nstar : ℝ) ^ C + 2)⌉₊
  have hK : (2 : ℚ) ^ Ksmall C Nstar x = 2 ^ x.μ' * M := by
    unfold Ksmall; rw [pow_add]; simp [M]
  rw [hK]
  have hc : (x.I0.assignments.card : ℚ) ≤ M := by exact_mod_cast hcard
  have hM : (1 : ℚ) ≤ M := by exact_mod_cast Nat.one_le_two_pow
  have hp : (1 : ℚ) ≤ 2 ^ x.μ' := one_le_pow₀ (by norm_num)
  nlinarith

end PaperII.Batch7.Proofs.RedIdCanon
