module

public import RingCSP.TspRand.RDefs
public import RingCSP.TspRand.RNv
public import RingCSP.TspRand.RScope
public import RingCSP.TspRand.RTotal
public import RingCSP.TspRand.RNArith
public import RingCSP.TspRand.RNRate
public import RingCSP.Cont.ELarge

@[expose] public section

namespace RingCSP.TspRand

open Finset RingCSPSpecCont RingCSP.Cont RingCSP.ContSp

/-- **S08.** -/
theorem engLam_rBCspD_le (c' : ℝ) (hc' : 0 < c') (a : ℝ) (ha : 0 ≤ a) : ∃ c₁ : ℝ, 0 < c₁ ∧
    ∀ (P : Digraph) (r : List ℕ), P.WellFormed → 2 ≤ P.n → rGood P r →
      (P.arcs.length : ℝ) ≤ a * P.n * Real.logb 2 (P.n + 4) ^ 2 + 1 →
        (engLam c' rEvG (rBCspD P r) : ℝ) ≤ (2 : ℝ) ^ (c₁ * RingCSPSpecTspRand.trRate P.n) + 1 := by
  obtain ⟨K, hK2, hKb⟩ := rN_bounds a ha
  obtain ⟨c₁, hc₁, hrate⟩ := rN_rate K hK2 c' hc'
  refine ⟨c₁, hc₁, ?_⟩
  intro P r hwf hn hgood ha'
  unfold rGood at hgood
  obtain ⟨hm, hr⟩ := hgood
  have hn1 : 1 ≤ P.n := by omega
  obtain ⟨hN2, hL, hB⟩ := hKb P.n P.arcs.length hn hm ha'
  have hbTw : bTw (rBCspD P r) ≤ 3 * (K * P.n * (Real.logb 2 (Real.logb 2 (P.n + 4)) + 1)) := by
    have h1 := bTw_rBCspD_le P r
    have h2 := rNv_le P hwf hn1 hm r hr
    have h3 : (2 : ℝ) * (rNv P r : ℝ) ≤
        2 * ((tZ P.n : ℝ) ^ 2 + P.n * Real.logb 2 (6 * (P.arcs.length + 1) / P.n)) := by
      linarith
    linarith
  have hB' : ∀ k < (rBCspD P r).m, bCw (rBCspD P r) k ≤
      (K * P.n * (Real.logb 2 (Real.logb 2 (P.n + 4)) + 1)) ^ ((1 : ℝ) - 1 / 4) := by
    intro k hk
    rw [rBCspD_m] at hk
    rw [bCw_rBCspD P r k hk]
    have hl := rScope_length_le P r hr k hk
    have hg := grpCard_le P.n (tZ P.n) k (tZ_spec P.n hn1).1
    have hnat : (rScope P r k).length ≤
        2 * (P.n / tZ P.n + 1) * Nat.clog 2 (2 * P.arcs.length) :=
      le_trans hl (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hg))
    have hreal : ((rScope P r k).length : ℝ) ≤
        ((2 * (P.n / tZ P.n + 1) * Nat.clog 2 (2 * P.arcs.length) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    linarith
  have key := engLam_le c' 3 (1 / 4) (K * P.n * (Real.logb 2 (Real.logb 2 (P.n + 4)) + 1))
    hc' (by norm_num) (by norm_num) (by norm_num) hN2 rEvG (rBCspD P r) (rBCspD_wf P r)
    hbTw hB'
  have hexp := hrate P.n hn
  have hpow : (2 : ℝ) ^ (c' * Real.sqrt 2 * 3 *
      (K * P.n * (Real.logb 2 (Real.logb 2 (P.n + 4)) + 1)) /
        Real.sqrt ((1 / 4) * Real.logb 2 (K * P.n * (Real.logb 2 (Real.logb 2 (P.n + 4)) + 1))))
      ≤ (2 : ℝ) ^ (c₁ * RingCSPSpecTspRand.trRate P.n) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
  linarith

end RingCSP.TspRand
