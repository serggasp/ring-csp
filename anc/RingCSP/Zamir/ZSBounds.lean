module

public import RingCSP.Zamir.ZDefs

@[expose] public section

namespace RingCSP.Zamir

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecCont RingCSPSpecZamir RingCSP.Cont RingCSP.Cont.SC

/-- A downward closed predicate on `ℕ` has a filtered initial segment of `range n` equal to
`range c` for some `c`. -/
private theorem ZSBounds_filter_range (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ a b, b ≤ a → P a → P b) (n : ℕ) :
    ∃ c, (List.range n).filter (fun k => decide (P k)) = List.range c := by
  induction n with
  | zero => exact ⟨0, rfl⟩
  | succ n ih =>
    obtain ⟨c, hc⟩ := ih
    by_cases hn : P n
    · have hall : (List.range n).filter (fun k => decide (P k)) = List.range n := by
        rw [List.filter_eq_self]
        intro a ha
        rw [List.mem_range] at ha
        exact decide_eq_true (hP n a (by omega) hn)
      refine ⟨n + 1, ?_⟩
      rw [List.range_succ, List.filter_append, hall]
      simp [hn]
    · refine ⟨c, ?_⟩
      rw [List.range_succ, List.filter_append, hc]
      simp [hn]

theorem zLg_spec (m : ℕ) : 2 ≤ zLg m ∧ 2 ^ zLg m ≤ m + 4 ∧ m + 4 < 2 ^ (zLg m + 1) := by
  have h4 : 2 ^ 2 ≤ m + 4 := by
    rw [show (2 : ℕ) ^ 2 = 4 from rfl]
    omega
  have hs : 2 < Nat.size (m + 4) := Nat.lt_size.2 h4
  have e : zLg m + 1 = Nat.size (m + 4) := by
    unfold zLg
    omega
  refine ⟨by omega, Nat.lt_size.1 (by omega), ?_⟩
  rw [e]
  exact Nat.lt_size_self _

theorem zSm_spec (m : ℕ) : 2 ≤ zSm m ∧ (zSm m - 1) ^ 4 ≤ zLg m ∧ zLg m < zSm m ^ 4 := by
  have hL := zLg_spec m
  have hP : ∀ a b, b ≤ a → a ^ 4 ≤ zLg m → b ^ 4 ≤ zLg m := by
    intro a b hba ha
    exact le_trans (Nat.pow_le_pow_left hba 4) ha
  obtain ⟨c, hc⟩ : ∃ c, ((List.range (zLg m + 1)).filter fun k => decide (k ^ 4 ≤ zLg m)) =
      List.range c :=
    ZSBounds_filter_range (fun k => k ^ 4 ≤ zLg m) hP (zLg m + 1)
  have hs : zSm m = c := by
    unfold zSm
    rw [hc, List.length_range]
  have key : ∀ k, k < c ↔ (k < zLg m + 1 ∧ k ^ 4 ≤ zLg m) := by
    intro k
    have h := congrArg (fun l => k ∈ l) hc
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at h
    exact Eq.to_iff h.symm
  have h1 : 1 < c := (key 1).2 ⟨by omega, by rw [one_pow]; omega⟩
  rw [hs]
  refine ⟨by omega, ((key (c - 1)).1 (by omega)).2, ?_⟩
  by_contra hcon
  have hcon' : c ^ 4 ≤ zLg m := not_lt.mp hcon
  have hcL : c < zLg m + 1 := by
    have := Nat.le_self_pow (by norm_num : (4 : ℕ) ≠ 0) c
    omega
  have := (key c).2 ⟨hcL, hcon'⟩
  omega

theorem zSm_real (m : ℕ) :
    ((zSm m : ℝ) - 1) ^ 4 ≤ Real.logb 2 ((m : ℝ) + 4) ∧
      Real.logb 2 ((m : ℝ) + 4) < (zSm m : ℝ) ^ 4 := by
  have hS := zSm_spec m
  have hL := zLg_spec m
  have hc : ((zSm m - 1 : ℕ) : ℝ) = (zSm m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ zSm m), Nat.cast_one]
  have hLow : ((zLg m : ℕ) : ℝ) ≤ Real.logb 2 ((m : ℝ) + 4) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_natCast]
    exact_mod_cast hL.2.1
  have hU : Real.logb 2 ((m : ℝ) + 4) < ((zLg m : ℕ) : ℝ) + 1 := by
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by positivity)]
    have h' : ((m : ℝ) + 4) < 2 ^ (((zLg m + 1 : ℕ)) : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast hL.2.2
    push_cast at h'
    exact h'
  have h1 : ((zSm m - 1 : ℕ) : ℝ) ^ 4 ≤ (zLg m : ℝ) := by
    exact_mod_cast hS.2.1
  have hL1 : ((zLg m : ℕ) : ℝ) + 1 ≤ (zSm m : ℝ) ^ 4 := by
    have h2 : zLg m + 1 ≤ zSm m ^ 4 := hS.2.2
    exact_mod_cast h2
  constructor
  · rw [← hc]
    linarith
  · exact lt_of_lt_of_le hU hL1

theorem one_le_loglog (m : ℕ) : 1 ≤ Real.logb 2 (Real.logb 2 ((m : ℝ) + 4)) := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h2 : (2 : ℝ) ≤ Real.logb 2 ((m : ℝ) + 4) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_two]
    linarith
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith), Real.rpow_one]
  linarith

theorem zRate_nonneg (m : ℕ) : 0 ≤ zRate m := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hy : 0 ≤ Real.logb 2 ((m : ℝ) + 4) :=
    Real.logb_nonneg (by norm_num) (by linarith)
  have hz := one_le_loglog m
  unfold zRate
  apply div_nonneg
  · exact mul_nonneg hm (by linarith)
  · exact Real.rpow_nonneg hy _

end RingCSP.Zamir
