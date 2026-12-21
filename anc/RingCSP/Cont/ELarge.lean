module

public import RingCSP.Cont.EShape

@[expose] public section

namespace RingCSP.Cont

open RingCSPSpec RingCSPSpecUniform RingCSP.Unif RingCSP.Rcsp RingCSP.Value

private theorem ELarge_width_nonneg (S : Shape) (x : Fin S.n) : 0 ≤ S.width x := by
  unfold Shape.width
  exact Real.logb_nonneg one_lt_two (by exact_mod_cast S.dom_pos x)

private theorem ELarge_cwidth_nonneg (S : Shape) (j : Fin S.m) : 0 ≤ S.cwidth j := by
  unfold Shape.cwidth
  exact Finset.sum_nonneg fun x _ => ELarge_width_nonneg S x

private theorem ELarge_total_nonneg (S : Shape) : 0 ≤ S.totalWidth := by
  unfold Shape.totalWidth
  exact Finset.sum_nonneg fun j _ => ELarge_cwidth_nonneg S j

private theorem ELarge_max_nonneg (S : Shape) : 0 ≤ S.maxWidth := by
  unfold Shape.maxWidth
  exact Real.iSup_nonneg fun j => ELarge_cwidth_nonneg S j

private theorem ELarge_max_pos (S : Shape) (hS : S.Reduced) : 0 < S.maxWidth := by
  obtain ⟨hm, hne, hdom, -⟩ := hS
  let j : Fin S.m := ⟨0, hm⟩
  obtain ⟨x, hx⟩ := hne j
  have hw : 0 < S.width x := by
    unfold Shape.width
    exact Real.logb_pos one_lt_two (by exact_mod_cast (hdom x : 2 ≤ S.dom x))
  have h1 : S.width x ≤ S.cwidth j := by
    unfold Shape.cwidth
    exact Finset.single_le_sum (fun y _ => ELarge_width_nonneg S y) hx
  have h2 : S.cwidth j ≤ S.maxWidth := by
    unfold Shape.maxWidth
    exact le_ciSup (Finite.bddAbove_range _) j
  linarith

private theorem ELarge_logb_ge (S : Shape) :
    1 ≤ Real.sqrt (Real.logb 2 (2 + S.totalWidth / S.maxWidth)) := by
  have h0 := div_nonneg (ELarge_total_nonneg S) (ELarge_max_nonneg S)
  rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
  apply Real.sqrt_le_sqrt
  rw [Real.le_logb_iff_rpow_le one_lt_two (by linarith), Real.rpow_one]
  linarith

/-- **E07.** The arithmetic of `cor:large-constraints`. -/
theorem large_arith' (c₀ a c N L B : ℝ) (hc₀ : 0 < c₀) (ha : 1 ≤ a) (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hN : 2 ≤ N) (hB : 0 < B) (hL0 : 0 ≤ L) (hL : L ≤ a * N) (hBN : B ≤ N ^ (1 - c)) :
    c₀ * L / Real.sqrt (Real.logb 2 (2 + L / B)) ≤
      c₀ * Real.sqrt 2 * a * N / Real.sqrt (c * Real.logb 2 N) := by
  have hN0 : 0 < N := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_half : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    norm_num at this ⊢
    linarith
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = c / 2 * Real.logb 2 N := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = N ^ (c / 2) := ⟨_, rfl⟩
  have hs_pos : 0 < s := by
    rw [hs]
    exact mul_pos (by linarith) (Real.logb_pos one_lt_two (by linarith))
  have hq_pos : 0 < q := by
    rw [hq]
    exact Real.rpow_pos_of_pos hN0 _
  have hlogq : Real.log q = s * Real.log 2 := by
    rw [hq, Real.log_rpow hN0, hs, Real.logb]
    field_simp
  have hq_exp : Real.exp (s * Real.log 2) = q := by
    rw [← hlogq, Real.exp_log hq_pos]
  have hq_ge : 1 + s * Real.log 2 ≤ q := by
    have h := Real.add_one_le_exp (s * Real.log 2)
    rw [hq_exp] at h
    linarith
  have hq_ge' : 1 + s / 2 ≤ q := by
    nlinarith [mul_le_mul_of_nonneg_left hlog2_half.le hs_pos.le]
  have hsq : s ≤ q ^ 2 := by
    nlinarith [mul_self_le_mul_self (by linarith : (0 : ℝ) ≤ 1 + s / 2) hq_ge', sq_nonneg s]
  have hlogbq : Real.logb 2 q = s := by
    rw [Real.logb, hlogq]
    field_simp
  -- the square root of the denominator of the target
  have hY : c * Real.logb 2 N = 2 * s := by
    rw [hs]; ring
  rw [hY, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hsqrt_s_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs_pos
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hD1 : 1 ≤ Real.logb 2 (2 + L / B) := by
    rw [Real.le_logb_iff_rpow_le one_lt_two (by have := div_nonneg hL0 hB.le; linarith),
      Real.rpow_one]
    have := div_nonneg hL0 hB.le
    linarith
  have hsqrtD1 : 1 ≤ Real.sqrt (Real.logb 2 (2 + L / B)) := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt hD1
  have hkey : N ^ (1 - c) * q = N ^ (1 - c / 2) := by
    rw [hq, ← Real.rpow_add hN0]
    congr 1
    ring
  have hkey2 : N ^ (1 - c / 2) = N / q := by
    rw [hq, Real.rpow_sub hN0, Real.rpow_one]
  rcases le_or_gt L (N ^ (1 - c / 2)) with h1 | h1
  · -- case 1: small L, the left side is at most c₀ L
    have hLq : L * q ≤ N := by
      rw [hkey2] at h1
      exact (le_div_iff₀ hq_pos).mp h1
    have hsq' : Real.sqrt s ≤ q := Real.sqrt_le_iff.mpr ⟨hq_pos.le, hsq⟩
    calc c₀ * L / Real.sqrt (Real.logb 2 (2 + L / B))
        ≤ c₀ * L / 1 := div_le_div_of_nonneg_left (mul_nonneg hc₀.le hL0) one_pos hsqrtD1
      _ = c₀ * L := by ring
      _ ≤ c₀ * Real.sqrt 2 * a * N / (Real.sqrt 2 * Real.sqrt s) := by
          rw [le_div_iff₀ (mul_pos hsqrt2_pos hsqrt_s_pos)]
          have e1 : L * Real.sqrt s ≤ L * q := mul_le_mul_of_nonneg_left hsq' hL0
          have e2 : 0 ≤ c₀ * Real.sqrt 2 := mul_nonneg hc₀.le hsqrt2_pos.le
          have e3 : c₀ * Real.sqrt 2 * (L * q) ≤ c₀ * Real.sqrt 2 * N :=
            mul_le_mul_of_nonneg_left hLq e2
          have e4 : c₀ * Real.sqrt 2 * N ≤ c₀ * Real.sqrt 2 * a * N := by
            have : 0 ≤ c₀ * Real.sqrt 2 * N := mul_nonneg e2 hN0.le
            nlinarith [mul_le_mul_of_nonneg_left ha this]
          nlinarith [mul_le_mul_of_nonneg_left e1 e2]
  · -- case 2: large L, the logarithm of the denominator is at least s
    have hqB : q * B ≤ L := by
      have h2 : q * B ≤ q * N ^ (1 - c) := mul_le_mul_of_nonneg_left hBN hq_pos.le
      have h3 : q * N ^ (1 - c) = N ^ (1 - c / 2) := by rw [← hkey]; ring
      rw [h3, hkey2] at h2
      rw [hkey2] at h1
      have : N / q ≤ L := h1.le
      linarith
    have hqBdiv : q ≤ L / B := (le_div_iff₀ hB).mpr hqB
    have hDs : s ≤ Real.logb 2 (2 + L / B) := by
      rw [← hlogbq]
      exact Real.logb_le_logb_of_le one_lt_two hq_pos (by linarith)
    have hsqrtDs : Real.sqrt s ≤ Real.sqrt (Real.logb 2 (2 + L / B)) := Real.sqrt_le_sqrt hDs
    calc c₀ * L / Real.sqrt (Real.logb 2 (2 + L / B))
        ≤ c₀ * L / Real.sqrt s :=
          div_le_div_of_nonneg_left (mul_nonneg hc₀.le hL0) hsqrt_s_pos hsqrtDs
      _ ≤ c₀ * Real.sqrt 2 * a * N / (Real.sqrt 2 * Real.sqrt s) := by
          rw [div_le_div_iff₀ hsqrt_s_pos (mul_pos hsqrt2_pos hsqrt_s_pos)]
          have e2 : 0 ≤ c₀ * Real.sqrt 2 * Real.sqrt s :=
            mul_nonneg (mul_nonneg hc₀.le hsqrt2_pos.le) hsqrt_s_pos.le
          have e3 := mul_le_mul_of_nonneg_right hL e2
          nlinarith [e3]

/-- **E07.** `cor:large-constraints` for `TsqU`: total width `≤ aN`, constraint widths
`≤ N^{1-c}`. -/
theorem tsqU_large (c' a c N : ℝ) (hc' : 0 < c') (ha : 1 ≤ a) (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hN : 2 ≤ N) (S : Shape) (hS : S.Reduced) (hL : S.totalWidth ≤ a * N)
    (hB : ∀ j, S.cwidth j ≤ N ^ (1 - c)) :
    TsqU c' S ≤ (2 : ℝ) ^ (c' * Real.sqrt 2 * a * N / Real.sqrt (c * Real.logb 2 N)) := by
  have hBpos := ELarge_max_pos S hS
  have hm : 0 < S.m := hS.1
  have hBN : S.maxWidth ≤ N ^ (1 - c) := by
    have : Nonempty (Fin S.m) := ⟨⟨0, hm⟩⟩
    unfold Shape.maxWidth
    exact ciSup_le hB
  unfold TsqU
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  exact large_arith' c' a c N S.totalWidth S.maxWidth hc' ha hc0 hc1 hN hBpos
    (ELarge_total_nonneg S) hL hBN

/-- **E07.** The measure of the engine on an instance of total width `≤ aN` and constraint widths
`≤ N^{1-c}`. -/
theorem engLam_le (c' a c N : ℝ) (hc' : 0 < c') (ha : 1 ≤ a) (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hN : 2 ≤ N) (ev : List ℕ → ℕ → List ℕ → Option ℕ) (b : BCsp) (hb : b.WF)
    (hL : bTw b ≤ a * N) (hB : ∀ k < b.m, bCw b k ≤ N ^ (1 - c)) :
    (engLam c' ev b : ℝ) ≤
      (2 : ℝ) ^ (c' * Real.sqrt 2 * a * N / Real.sqrt (c * Real.logb 2 N)) + 1 := by
  unfold engLam
  split
  · push_cast
    have := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2)
      (c' * Real.sqrt 2 * a * N / Real.sqrt (c * Real.logb 2 N))
    linarith
  · rename_i p h
    obtain ⟨hred, -⟩ := redShape_reduced ev b hb p h
    obtain ⟨hw1, hw2⟩ := redShape_widths ev b hb p h
    have hT := tsqU_large c' a c N hc' ha hc0 hc1 hN (redShape p) hred (hw1.trans hL)
      (hw2 _ hB)
    have hpos : 0 ≤ TsqU c' (redShape p) := by unfold TsqU; positivity
    have := Nat.ceil_lt_add_one hpos
    linarith

/-- **E07.** The trivial bound, valid for every reduced shape: `TsqU c S ≤ 2^{c L}`
(`log₂(2 + L/B) ≥ 1`, `L ≥ 0`). -/
theorem tsqU_le_total (c : ℝ) (hc : 0 < c) (S : Shape) (hS : S.Reduced) :
    TsqU c S ≤ (2 : ℝ) ^ (c * S.totalWidth) := by
  unfold TsqU
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hL := ELarge_total_nonneg S
  exact div_le_self (by positivity) (ELarge_logb_ge S)

/-- **E07.** The trivial bound on the measure of the engine. -/
theorem engLam_le_total (c : ℝ) (hc : 0 < c) (ev : List ℕ → ℕ → List ℕ → Option ℕ) (b : BCsp)
    (hb : b.WF) : (engLam c ev b : ℝ) ≤ (2 : ℝ) ^ (c * bTw b) + 1 := by
  unfold engLam
  split
  · push_cast
    have := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (c * bTw b)
    linarith
  · rename_i p h
    obtain ⟨hred, -⟩ := redShape_reduced ev b hb p h
    obtain ⟨hw1, -⟩ := redShape_widths ev b hb p h
    have hT := tsqU_le_total c hc (redShape p) hred
    have hT2 : (2 : ℝ) ^ (c * (redShape p).totalWidth) ≤ (2 : ℝ) ^ (c * bTw b) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_left hw1 hc.le)
    have hpos : 0 ≤ TsqU c (redShape p) := by unfold TsqU; positivity
    have := Nat.ceil_lt_add_one hpos
    linarith

/-- **E07.** Constraint widths from a bound `2^β` on the domains of the scope. -/
theorem bCw_le (b : BCsp) (k β : ℕ) (hd : ∀ x ∈ b.scope k, 1 ≤ b.domAt x ∧ b.domAt x ≤ 2 ^ β) :
    bCw b k ≤ β * (b.scope k).length := by
  unfold bCw
  have h : ∀ y ∈ (b.scope k).map (fun x => Real.logb 2 (b.domAt x)), y ≤ (β : ℝ) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    obtain ⟨h1, h2⟩ := hd x hx
    have h1' : (0 : ℝ) < b.domAt x := by exact_mod_cast h1
    have h2' : (b.domAt x : ℝ) ≤ (2 : ℝ) ^ (β : ℝ) := by
      rw [Real.rpow_natCast]; exact_mod_cast h2
    calc Real.logb 2 (b.domAt x) ≤ Real.logb 2 ((2 : ℝ) ^ (β : ℝ)) :=
          Real.logb_le_logb_of_le one_lt_two h1' h2'
      _ = β := Real.logb_rpow (by norm_num) (by norm_num)
  have := List.sum_le_card_nsmul _ _ h
  simpa [nsmul_eq_mul, mul_comm] using this

end RingCSP.Cont
