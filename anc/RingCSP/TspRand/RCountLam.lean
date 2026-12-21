module

public import RingCSP.TspRand.RDefs
public import RingCSP.TspRand.REngLam
public import RingCSP.TspRand.RGuessCount

@[expose] public section

namespace RingCSP.TspRand

open Finset RingCSPSpecCont RingCSP.Cont RingCSP.ContSp

/-- `τ(n) ≥ 0` for `n ≥ 2`, since `log₂(n+4) ≥ 1`. -/
theorem RCountLam_trRate_nonneg (n : ℕ) (hn : 2 ≤ n) : 0 ≤ RingCSPSpecTspRand.trRate n := by
  unfold RingCSPSpecTspRand.trRate
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (1 : ℝ) ≤ Real.logb 2 ((n : ℝ) + 4) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith), Real.rpow_one]
    linarith
  apply div_nonneg
  · exact mul_nonneg (by positivity) (Real.logb_nonneg (by norm_num) h1)
  · exact Real.sqrt_nonneg _

/-- A sum over a list of terms each `≤ B` is `≤ length · B`. -/
theorem RCountLam_sum_le (f : List ℕ → ℕ) (B : ℝ) : ∀ (L : List (List ℕ)),
    (∀ r ∈ L, (f r : ℝ) ≤ B) → (((L.map f).sum : ℕ) : ℝ) ≤ (L.length : ℝ) * B
  | [], _ => by simp
  | x :: xs, h => by
    have hx : (f x : ℝ) ≤ B := h x (by simp)
    have hxs := RCountLam_sum_le f B xs (fun r hr => h r (by simp [hr]))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    push_cast at hxs ⊢
    linarith

/-- **S10.** -/
theorem rCountLam_le (c' : ℝ) (hc' : 0 < c') (a : ℝ) (ha : 0 ≤ a) : ∃ c₀ : ℝ, 0 < c₀ ∧
    ∃ c : ℕ, ∀ P : Digraph, P.WellFormed → 2 ≤ P.n →
      (P.arcs.length : ℝ) ≤ a * P.n * Real.logb 2 (P.n + 4) ^ 2 + 1 →
        (rCountLam c' P : ℝ) ≤ c * (2 : ℝ) ^ (c₀ * RingCSPSpecTspRand.trRate P.n) := by
  obtain ⟨c₁, hc₁, hS8⟩ := engLam_rBCspD_le c' hc' a ha
  obtain ⟨a₂, ha₂, hS9⟩ := guess_rate
  refine ⟨a₂ + c₁, by linarith, 2, ?_⟩
  intro P hwf hn harcs
  have hτ : 0 ≤ RingCSPSpecTspRand.trRate P.n := RCountLam_trRate_nonneg P.n hn
  have hX : (1 : ℝ) ≤ (2 : ℝ) ^ (c₁ * RingCSPSpecTspRand.trRate P.n) :=
    Real.one_le_rpow (by norm_num) (mul_nonneg hc₁.le hτ)
  unfold rCountLam
  refine (RCountLam_sum_le _ (2 * (2 : ℝ) ^ (c₁ * RingCSPSpecTspRand.trRate P.n))
    (allLists (tZ P.n * tZ P.n) P.n) ?_).trans ?_
  · intro r _
    split_ifs with hg
    · have h1 := hS8 P r hwf hn hg harcs
      rw [Nat.cast_max]
      apply max_le
      · push_cast
        linarith
      · linarith
    · push_cast
      linarith
  · rw [allLists_length]
    have hA := hS9 P.n hn
    have hpow : (2 : ℝ) ^ ((a₂ + c₁) * RingCSPSpecTspRand.trRate P.n) =
        (2 : ℝ) ^ (a₂ * RingCSPSpecTspRand.trRate P.n) * (2 : ℝ) ^ (c₁ * RingCSPSpecTspRand.trRate P.n) := by
      rw [← Real.rpow_add (by norm_num)]
      ring_nf
    have hB : (0 : ℝ) ≤ 2 * (2 : ℝ) ^ (c₁ * RingCSPSpecTspRand.trRate P.n) := by positivity
    have hmul := mul_le_mul_of_nonneg_right hA hB
    rw [hpow]
    push_cast
    nlinarith [hmul]

end RingCSP.TspRand
