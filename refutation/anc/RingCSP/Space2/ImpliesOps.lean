module

public import RingCSP.Space2.ToO
public import RingCSP.Par.CostLemmas
public import RingCSP.WR.ArithSmall

@[expose] public section

namespace RingCSP.Space2

open RingCSPSpecSpace2 RingCSPSpecWRate RingCSPSpecParity

open RingCSP.Prog

/-! Private helpers (prefix `X1_`). -/

/-- `Real.logb 2 4 = 2`. -/
theorem X1_logb4 : Real.logb 2 4 = 2 := by
  rw [show (4:ℝ) = 2 ^ (2:ℕ) by norm_num, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
  norm_num

theorem X1_two_le_logb (N : ℕ) : 2 ≤ Real.logb 2 ((N:ℝ) + 4) := by
  have hN : (0:ℝ) ≤ N := Nat.cast_nonneg N
  have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num : (0:ℝ) < 4)
    (show (4:ℝ) ≤ (N:ℝ) + 4 by linarith)
  rw [X1_logb4] at h
  exact h

theorem X1_one_le_logb_logb (N : ℕ) : 1 ≤ Real.logb 2 (Real.logb 2 ((N:ℝ) + 4)) := by
  have h := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num : (0:ℝ) < 2)
    (X1_two_le_logb N)
  rw [Real.logb_self_eq_one (by norm_num)] at h
  exact h

theorem X1_one_le_logb (N : ℕ) : 1 ≤ Real.logb 2 ((N:ℝ) + 4) := by
  have := X1_two_le_logb N
  linarith

theorem X1_ell_le (N : ℕ) : Real.logb 2 ((N:ℝ) + 4) ≤ 2 * ((N:ℝ) + 4) := by
  have hN : (0:ℝ) ≤ N := Nat.cast_nonneg N
  have hpos : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have h1 := Real.log_le_sub_one_of_pos (show (0:ℝ) < (N:ℝ) + 4 by linarith)
  have h2 := Real.log_two_gt_d9
  unfold Real.logb
  rw [div_le_iff₀ hpos]
  nlinarith [mul_nonneg (show (0:ℝ) ≤ (N:ℝ) + 4 by linarith) (show (0:ℝ) ≤ Real.log 2 - 0.69 by linarith)]

theorem X1_sqrt_le (N : ℕ) : Real.sqrt (Real.logb 2 ((N:ℝ) + 4)) ≤ Real.logb 2 ((N:ℝ) + 4) := by
  have hℓ := X1_two_le_logb N
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ Real.logb 2 ((N:ℝ) + 4) by linarith)
  have hs0 := Real.sqrt_nonneg (Real.logb 2 ((N:ℝ) + 4))
  nlinarith

theorem X1_rateLL_nonneg (n : ℕ) : 0 ≤ rateLL n := by
  unfold rateLL
  apply div_nonneg _ (Real.sqrt_nonneg _)
  exact mul_nonneg (Nat.cast_nonneg _) (Real.logb_nonneg (by norm_num) (X1_one_le_logb n))

theorem X1_rateS_nonneg (n : ℕ) : 0 ≤ rateS n :=
  div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)

/-- The space bound absorbs one extra instruction into the constant. -/
theorem X1_wr_absorb (c : ℝ) (hc : 0 < c) (N ν : ℕ) (hν : 1 ≤ ν) :
    wrBound c N ν + 1 ≤ wrBound (c + 8) N ν := by
  have hν' : (1:ℝ) ≤ (ν:ℝ) := by exact_mod_cast hν
  have hN : (0:ℝ) ≤ N := Nat.cast_nonneg N
  have hℓ := X1_two_le_logb N
  have hL := X1_one_le_logb_logb N
  have hS := X1_sqrt_le N
  have hSpos : 0 < Real.sqrt (Real.logb 2 ((N:ℝ) + 4)) :=
    Real.sqrt_pos.mpr (by linarith)
  have hℓle := X1_ell_le N
  obtain ⟨Y, hYdef⟩ : ∃ Y : ℝ, Y = ((N:ℝ) + ν) * Real.logb 2 (Real.logb 2 ((N:ℝ) + 4)) /
      Real.sqrt (Real.logb 2 ((N:ℝ) + 4)) := ⟨_, rfl⟩
  have hY8 : 1 / 8 ≤ Y := by
    rw [hYdef, le_div_iff₀ hSpos]
    nlinarith
  have e1 : c * ((N:ℝ) + ν) * Real.logb 2 (Real.logb 2 ((N:ℝ) + 4)) /
      Real.sqrt (Real.logb 2 ((N:ℝ) + 4)) = c * Y := by
    rw [hYdef]; ring
  have e2 : (c + 8) * ((N:ℝ) + ν) * Real.logb 2 (Real.logb 2 ((N:ℝ) + 4)) /
      Real.sqrt (Real.logb 2 ((N:ℝ) + 4)) = c * Y + 8 * Y := by
    rw [hYdef]; ring
  unfold wrBound
  rw [e1, e2, Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  have hcY : 0 ≤ c * Y := by nlinarith
  have h1 : (1:ℝ) ≤ (2:ℝ) ^ (c * Y) := Real.one_le_rpow (by norm_num) hcY
  have h2 : (2:ℝ) ≤ (2:ℝ) ^ (8 * Y) := by
    calc (2:ℝ) = (2:ℝ) ^ (1:ℝ) := (Real.rpow_one 2).symm
      _ ≤ (2:ℝ) ^ (8 * Y) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ (2:ℝ) ^ (c * Y) by positivity)]

/-- Doubling the constant covers the factor `2` of two runs. -/
theorem X1_tBound_double (c r : ℝ) (W : ℕ) (hc : 0 < c) (hr : 0 ≤ r) :
    2 * tBound c r W ≤ tBound (2 * c) r W := by
  unfold tBound
  have hW : (0:ℝ) ≤ (W:ℝ) := Nat.cast_nonneg W
  have hA : (2:ℝ) ^ (c * r) ≤ (2:ℝ) ^ (2 * c * r) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
  have hB : ((W:ℝ) + 1) ^ c ≤ ((W:ℝ) + 1) ^ (2 * c) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hAB : (2:ℝ) ^ (c * r) * ((W:ℝ) + 1) ^ c ≤ (2:ℝ) ^ (2 * c * r) * ((W:ℝ) + 1) ^ (2 * c) :=
    mul_le_mul hA hB (by positivity) (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left hAB hc.le]

/-- Translation of a register run into an operations run (the same register program, with
the translation of the header; one extra instruction for the result). -/
def X1_trP {n : ℕ} (p : RPProg n) : RingCSPSpecParity.PProg n :=
  { D := p.D, B := p.B, prog := toOProg p.prog }

def X1_trA {n : ℕ} (A : RPAlg n) : RingCSPSpecParity.PAlg n := A.map X1_trP

theorem X1_result_gen {n : ℕ} (D B : ℕ) (prog : List (RingCSPSpecSpace.RInstr (RingCSPSpecParity.DQ n))) (w : Fin n → ℕ)
    (ω : Fin n → Fin (2 * n)) :
    RingCSPSpecParity.PProg.result (RingCSPSpecParity.PProg.mk D B (toOProg prog)) w ω =
      (RPProg.mk D B prog).result w ω := by
  unfold RingCSPSpecParity.PProg.result RPProg.result
  rw [toOProg_getLastD]

theorem X1_result {n : ℕ} (p : RPProg n) (w : Fin n → ℕ) (ω : Fin n → Fin (2 * n)) :
    (X1_trP p).result w ω = p.result w ω :=
  X1_result_gen p.D p.B p.prog w ω

theorem X1_output {n : ℕ} (A : RPAlg n) (w : Fin n → ℕ) (ω : Fin n → Fin (2 * n)) :
    (X1_trA A).output w ω = A.output w ω := by
  simp only [RingCSPSpecParity.PAlg.output, RPAlg.output, X1_trA, List.map_map, Function.comp_def,
    X1_result]

theorem X1_cost_gen {n : ℕ} (D B : ℕ) (prog : List (RingCSPSpecSpace.RInstr (RingCSPSpecParity.DQ n))) (w : Fin n → ℕ)
    (ω : Fin n → Fin (2 * n)) :
    RingCSPSpecParity.PProg.cost (RingCSPSpecParity.PProg.mk D B (toOProg prog)) w ω =
      RPProg.cost (RPProg.mk D B prog) + (D + 1) := by
  unfold RingCSPSpecParity.PProg.cost RPProg.cost
  rw [toProg_time, cost_toOProg]

theorem X1_cost_elem {n : ℕ} (p : RPProg n) (w : Fin n → ℕ) (ω : Fin n → Fin (2 * n)) :
    (X1_trP p).cost w ω = RPProg.cost p + (p.D + 1) :=
  X1_cost_gen p.D p.B p.prog w ω

theorem X1_cost_ge {n : ℕ} (p : RPProg n) : p.D + 1 ≤ RPProg.cost p := by
  unfold RPProg.cost
  omega

theorem X1_sum_le {n : ℕ} (w : Fin n → ℕ) (ω : Fin n → Fin (2 * n)) (A : RPAlg n) :
    ((A.map X1_trP).map fun q => q.cost w ω).sum ≤ 2 * (A.map RPProg.cost).sum := by
  induction A with
  | nil => simp
  | cons p A ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := X1_cost_elem p w ω
    have h2 := X1_cost_ge p
    omega

theorem X1_cost_le {n : ℕ} (A : RPAlg n) (w : Fin n → ℕ) (ω : Fin n → Fin (2 * n)) :
    (X1_trA A).cost w ω ≤ 2 * A.cost := by
  unfold RingCSPSpecParity.PAlg.cost RPAlg.cost X1_trA
  exact X1_sum_le w ω A

/-- Specialization to the `ℝ`-valued bound. -/
theorem X1_cost_real {n : ℕ} (A : RPAlg n) (w : Fin n → ℕ) (ω : Fin n → Fin (2 * n)) :
    (((X1_trA A).cost w ω : ℕ) : ℝ) ≤ 2 * ((A.cost : ℕ) : ℝ) := by
  exact_mod_cast X1_cost_le A w ω

theorem impliesOps : ImpliesOps := by
  refine ⟨fun hS => ?_, fun hS => ?_, fun hS => ?_, fun hS => ?_⟩
  · -- weighted rate
    unfold ThmWeightedRateSpace at hS
    unfold ThmWeightedRate
    intro k hk
    obtain ⟨c, hc, a, d, A, hA⟩ := hS k hk
    refine ⟨c + 8, by linarith, fun I ν => toOProg (A I ν), fun I ν hν hK hW => ?_⟩
    obtain ⟨hlen, -, hrun⟩ := hA I ν hν hK hW
    refine ⟨?_, ?_⟩
    · rw [length_toOProg]
      push_cast
      linarith [X1_wr_absorb c hc I.size ν hν]
    · intro R _ h2 f
      rw [toOProg_last, hrun R h2 f]
  · -- linear rate
    unfold CorLinearRateSpace at hS
    unfold CorLinearRate
    intro k hk
    obtain ⟨c, hc, A, out, h⟩ := hS k hk
    refine ⟨c, hc, fun n s W F => toOBody (A n s W F),
      fun n s W F v => toOLoc (A n s W F) (out n s W F v), ?_⟩
    intro n s W F a hs hW hF
    obtain ⟨e1, e2, -⟩ := h n s W F a hs hW hF
    dsimp only
    refine ⟨fun v => ?_, ?_⟩
    · rw [toProg_eval, toOBody_getD, e1 v]
    · rw [toProg_time, cost_toOBody]
      exact e2
  · -- parity isolation
    unfold CorParityIsolationSpace at hS
    unfold CorParityIsolation
    intro k b hk hb
    obtain ⟨c, hc, A, h1, h2⟩ := hS k b hk hb
    refine ⟨2 * c, by positivity, fun n W I => X1_trA (A n W I),
      fun n W I 𝓕 w hI hN hw hodd => ?_, fun b' => ?_⟩
    · obtain ⟨hmin, hprob, hcost, -⟩ := h1 n W I 𝓕 w hI hN hw hodd
      refine ⟨fun ω => ?_, ?_, fun ω => ?_⟩
      · rw [X1_output]; exact hmin ω
      · simp only [X1_output]; exact hprob
      · have h3 := X1_cost_real (A n W I) w ω
        have h4 := X1_tBound_double c (rateLL n) W hc (X1_rateLL_nonneg n)
        linarith
    · obtain ⟨c', hc', h4⟩ := h2 b'
      refine ⟨2 * c', by positivity, fun n W I w ω hI hN hw hF => ?_⟩
      have h5 := h4 n W I hI hN hF
      have h6 := X1_cost_real (A n W I) w ω
      have h7 := X1_tBound_double c' (rateS n) W hc' (X1_rateS_nonneg n)
      linarith
  · -- connected
    unfold CorConnectedSpace at hS
    unfold CorConnected
    obtain ⟨c, hc, A, h1, h2⟩ := hS
    refine ⟨2 * c, by positivity, fun n W G p => X1_trA (A n W G p), fun n W G p w hw => ?_,
      fun a => ?_⟩
    · obtain ⟨hmin, hprob, hcost, -⟩ := h1 n W G p w hw
      refine ⟨fun ω => ?_, ?_, fun ω => ?_⟩
      · rw [X1_output]; exact hmin ω
      · simp only [X1_output]; exact hprob
      · have h3 := X1_cost_real (A n W G p) w ω
        have h4 := X1_tBound_double c (rateLL n) W hc (X1_rateLL_nonneg n)
        linarith
    · obtain ⟨c', hc', h4⟩ := h2 a
      refine ⟨2 * c', by positivity, fun n W G p w ω hw hE => ?_⟩
      have h5 := h4 n W G p hE
      have h6 := X1_cost_real (A n W G p) w ω
      have h7 := X1_tBound_double c' (rateS n) W hc' (X1_rateS_nonneg n)
      linarith

end RingCSP.Space2
