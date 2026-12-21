module

public import RingCSP.Space2.RRoutes
public import RingCSP.Space2.RCost
public import RingCSP.Space2.ThmWRSpace
public import RingCSP.Space.SpaceSqrt
public import RingCSP.Par.ParAssembly

@[expose] public section

namespace RingCSP.Space2

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecWRate RingCSPSpecParity RingCSPSpecSpace RingCSPSpecSpace2
open RingCSP.Par

private lemma P4_foldr_max_le (l : List ℕ) (S : ℝ) (hS : 0 ≤ S) (h : ∀ x ∈ l, (x : ℝ) ≤ S) :
    ((l.foldr max 0 : ℕ) : ℝ) ≤ S := by
  induction l with
  | nil => simpa using hS
  | cons a l ih =>
    simp only [List.foldr_cons, Nat.cast_max]
    exact max_le (h a (by simp)) (ih fun x hx => h x (by simp [hx]))

private lemma P4_numRegs_le {Q : Type} (P : List (RInstr Q)) (Sp : ℝ) (hSp : 0 ≤ Sp)
    (h : ∀ ins ∈ P, ∀ i ∈ ins.regs, (i : ℝ) < Sp) : (rNumRegs P : ℝ) ≤ Sp + 1 := by
  unfold rNumRegs
  refine P4_foldr_max_le _ _ (by linarith) ?_
  intro x hx
  simp only [List.mem_map, List.mem_flatMap] at hx
  obtain ⟨i, ⟨ins, hins, hi⟩, rfl⟩ := hx
  have := h ins hins i hi
  push_cast
  linarith

private lemma P4_lenWR (AW : WRRAlg) {n : ℕ} (I : PInst n) :
    (rprogWR AW I).length ≤ n * (Bp n + 3) + 2 * (AW (toWR I) 1).length + 2 := by
  unfold rprogWR
  have := length_rsubstQ_le (Q₂ := DQ n) (n + 1) (rsigWR I) (AW (toWR I) 1)
  simp only [List.length_append, length_rpre, List.length_cons, List.length_nil]
  omega

private lemma P4_lenS (AS : RAlg) {n : ℕ} (I : PInst n) :
    (rprogS AS I).length ≤ n * (Bp n + 3) + 2 * (AS (rShape I)).length + 2 := by
  unfold rprogS
  have := length_rsubstQ_le (Q₂ := DQ n) (n + 1) (rsigS I) (AS (rShape I))
  simp only [List.length_append, length_rpre, List.length_cons, List.length_nil]
  omega

private lemma P4_rpre_le (n : ℕ) : ((n * (Bp n + 3) : ℕ) : ℝ) ≤ 4 * ((n : ℝ) + 1) ^ 3 := by
  unfold Bp; push_cast
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith [sq_nonneg (n : ℝ), mul_nonneg hn (sq_nonneg (n : ℝ))]

/-- A program of length `≤ rpre + 2 X + 2` with `X ≤ A 2^{A r}`. -/
private lemma P4_len_shape (n len : ℕ) (X A r : ℝ) (hA : 0 < A) (hr : 0 ≤ r)
    (hlen : (len : ℝ) ≤ ((n * (Bp n + 3) : ℕ) : ℝ) + 2 * X + 2) (hX : X ≤ A * (2 : ℝ) ^ (A * r)) :
    (len : ℝ) + 1 ≤ (7 + 2 * A) * ((n : ℝ) + 1) ^ 3 * (2 : ℝ) ^ ((7 + 2 * A) * r) := by
  have h1 := P4_rpre_le n
  have hn1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 3 := one_le_pow₀ (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
  have hE : (2 : ℝ) ^ (A * r) ≤ (2 : ℝ) ^ ((7 + 2 * A) * r) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_right (by linarith) hr)
  have hE1 : (1 : ℝ) ≤ (2 : ℝ) ^ (A * r) := Real.one_le_rpow (by norm_num) (by positivity)
  set E := (2 : ℝ) ^ ((7 + 2 * A) * r)
  set y := ((n : ℝ) + 1) ^ 3
  have hX' : X ≤ A * E := hX.trans (mul_le_mul_of_nonneg_left hE hA.le)
  have hE1' : 1 ≤ E := hE1.trans hE
  have p1 : y ≤ y * E := by nlinarith
  have p2 : 1 ≤ y * E := by nlinarith
  have p3 : A * E ≤ A * y * E := by
    have : 0 ≤ A * E := by positivity
    nlinarith
  have : 4 * y + 2 * (A * E) + 3 ≤ (7 + 2 * A) * y * E := by nlinarith
  linarith

private lemma P4_cost_shape (C : ℝ) (hC : 0 < C) : ∃ c : ℝ, 0 < c ∧ ∀ (n W : ℕ) (r len : ℝ),
    rateS n ≤ r → len + 1 ≤ C * ((n : ℝ) + 1) ^ 3 * (2 : ℝ) ^ (C * r) →
    ((Dp n W : ℝ) + 1) ^ 2 * (len + 1) ≤ tBound c r W := by
  obtain ⟨C9, hC9, h9⟩ := poly_le_rateS 9
  refine ⟨max (max (16 * C * C9) (C9 + C)) 2, by positivity, ?_⟩
  intro n W r len hr hlen
  set c := max (max (16 * C * C9) (C9 + C)) 2 with hc
  have hc1 : 16 * C * C9 ≤ c := le_trans (le_max_left _ _) (le_max_left _ _)
  have hc2 : C9 + C ≤ c := le_trans (le_max_right _ _) (le_max_left _ _)
  have hc3 : (2 : ℝ) ≤ c := le_max_right _ _
  have hr0 : 0 ≤ r := (rateS_nonneg n).trans hr
  have hW1 : (1 : ℝ) ≤ (W : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) W; linarith
  have hD : ((Dp n W : ℝ) + 1) ^ 2 ≤ 16 * ((n : ℝ) + 1) ^ 6 * ((W : ℝ) + 1) ^ 2 := by
    have h := Dp_succ_le n W
    have h0 : (0 : ℝ) ≤ (Dp n W : ℝ) + 1 := by positivity
    calc ((Dp n W : ℝ) + 1) ^ 2 ≤ (4 * ((n : ℝ) + 1) ^ 3 * ((W : ℝ) + 1)) ^ 2 :=
          pow_le_pow_left₀ h0 h 2
      _ = 16 * ((n : ℝ) + 1) ^ 6 * ((W : ℝ) + 1) ^ 2 := by ring
  have h9n := h9 n
  have hS : (2 : ℝ) ^ (C9 * rateS n) ≤ (2 : ℝ) ^ (C9 * r) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_left hr hC9.le)
  have hWc : ((W : ℝ) + 1) ^ 2 ≤ ((W : ℝ) + 1) ^ c := by
    have := Real.rpow_le_rpow_of_exponent_le hW1 hc3
    simpa using this
  have hEc : (2 : ℝ) ^ ((C9 + C) * r) ≤ (2 : ℝ) ^ (c * r) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_right hc2 hr0)
  unfold tBound
  calc ((Dp n W : ℝ) + 1) ^ 2 * (len + 1)
      ≤ ((Dp n W : ℝ) + 1) ^ 2 * (C * ((n : ℝ) + 1) ^ 3 * (2 : ℝ) ^ (C * r)) :=
        mul_le_mul_of_nonneg_left hlen (sq_nonneg _)
    _ ≤ 16 * ((n : ℝ) + 1) ^ 6 * ((W : ℝ) + 1) ^ 2 *
          (C * ((n : ℝ) + 1) ^ 3 * (2 : ℝ) ^ (C * r)) :=
        mul_le_mul_of_nonneg_right hD (by positivity)
    _ = 16 * C * ((n : ℝ) + 1) ^ 9 * (2 : ℝ) ^ (C * r) * ((W : ℝ) + 1) ^ 2 := by ring
    _ ≤ 16 * C * (C9 * (2 : ℝ) ^ (C9 * r)) * (2 : ℝ) ^ (C * r) * ((W : ℝ) + 1) ^ 2 := by
        gcongr
        exact h9n.trans (mul_le_mul_of_nonneg_left hS hC9.le)
    _ = 16 * C * C9 * (2 : ℝ) ^ ((C9 + C) * r) * ((W : ℝ) + 1) ^ 2 := by
        rw [add_mul, Real.rpow_add (by norm_num)]; ring
    _ ≤ c * (2 : ℝ) ^ (c * r) * ((W : ℝ) + 1) ^ c := by
        gcongr

private lemma P4_tBound_mono (c c' r : ℝ) (hc : 0 < c) (hcc : c ≤ c') (hr : 0 ≤ r) (W : ℕ) :
    tBound c r W ≤ tBound c' r W := by
  unfold tBound
  have hc' : 0 < c' := by linarith
  have hW : (1 : ℝ) ≤ (W : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) W; linarith
  have h1 : (2 : ℝ) ^ (c * r) ≤ (2 : ℝ) ^ (c' * r) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_right hcc hr)
  have h2 : ((W : ℝ) + 1) ^ c ≤ ((W : ℝ) + 1) ^ c' := Real.rpow_le_rpow_of_exponent_le hW hcc
  have : c * (2 : ℝ) ^ (c * r) ≤ c' * (2 : ℝ) ^ (c' * r) :=
    mul_le_mul hcc h1 (by positivity) (by linarith)
  exact mul_le_mul this h2 (by positivity) (by positivity)

/-- The space shape: `(D + 1) · R ≤ sBound c n W` when `R ≤ K (n+1)^E`. -/
private lemma P4_space_shape (K : ℝ) (E : ℕ) (n W : ℕ) (R : ℝ) (c : ℝ) (_hK : 0 ≤ K)
    (hcK : 4 * K ≤ c) (hcE : ((E + 3 : ℕ) : ℝ) ≤ c) (hR : R ≤ K * ((n : ℝ) + 1) ^ E) :
    ((Dp n W : ℝ) + 1) * R ≤ sBound c n W := by
  have hx : (1 : ℝ) ≤ (n : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
  have hW : (1 : ℝ) ≤ (W : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) W; linarith
  have hc1 : (1 : ℝ) ≤ c := by
    have : (3 : ℝ) ≤ ((E + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ E + 3)
    linarith
  have hD := Dp_succ_le n W
  have hD0 : (0 : ℝ) ≤ (Dp n W : ℝ) + 1 := by positivity
  have hxE : ((n : ℝ) + 1) ^ (E + 3) ≤ ((n : ℝ) + 1) ^ c := by
    have := Real.rpow_le_rpow_of_exponent_le hx hcE
    rwa [Real.rpow_natCast] at this
  have hWc : ((W : ℝ) + 1) ≤ ((W : ℝ) + 1) ^ c := by
    have := Real.rpow_le_rpow_of_exponent_le hW hc1
    rwa [Real.rpow_one] at this
  unfold sBound
  rcases le_or_gt R 0 with hR0 | hR0
  · have : ((Dp n W : ℝ) + 1) * R ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hD0 hR0
    have : 0 ≤ c * ((n : ℝ) + 1) ^ c * ((W : ℝ) + 1) ^ c := by positivity
    linarith
  calc ((Dp n W : ℝ) + 1) * R ≤ (4 * ((n : ℝ) + 1) ^ 3 * ((W : ℝ) + 1)) * (K * ((n : ℝ) + 1) ^ E) :=
        mul_le_mul hD hR hR0.le (by positivity)
    _ = (4 * K) * ((n : ℝ) + 1) ^ (E + 3) * ((W : ℝ) + 1) := by ring
    _ ≤ c * ((n : ℝ) + 1) ^ c * ((W : ℝ) + 1) ^ c := by gcongr

private lemma P4_two_rpow_mono {C C' r : ℝ} (hr : 0 ≤ r) (hC : 0 ≤ C) (hCC : C ≤ C') :
    C * (2 : ℝ) ^ (C * r) ≤ C' * (2 : ℝ) ^ (C' * r) := by
  have h2 : (2 : ℝ) ^ (C * r) ≤ (2 : ℝ) ^ (C' * r) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_right hCC hr)
  exact mul_le_mul hCC h2 (by positivity) (hC.trans hCC)

private lemma P4_result_zero {n : ℕ} (D B : ℕ) (w : Fin n → ℕ) (ω : Fin n → Fin (2 * n)) :
    RPProg.result ⟨D, B, [.zero 0]⟩ w ω = ⊤ := by
  have h0 : rrun (dOracle D w ω) [(.zero 0 : RInstr (DQ n))] 0 = 0 := by
    simp [rrun, rstep]
  unfold RPProg.result
  dsimp only
  rw [h0]
  simpa [PProg.result, runO] using result_zero_prog (n := n) D B w ω

set_option maxHeartbeats 800000 in
theorem corParityIsolationSpace_of (hW : ThmWeightedRateSpace) (hS : SpaceRcspSqrt) :
    CorParityIsolationSpace := by
  intro k b hk hb
  obtain ⟨cW, hcW, a, d, AW, hAW⟩ := hW k hk
  obtain ⟨cS, hcS, aS, dS, AS, hAS⟩ := hS
  obtain ⟨Cw, hCw, hrw⟩ := rate_wr b cW hcW
  obtain ⟨c1, hc1, hcost1⟩ := P4_cost_shape (7 + 2 * Cw) (by linarith)
  set K : ℝ := 3 + (a : ℝ) * ((b : ℝ) + 2) ^ d + (aS : ℝ) * 2 ^ dS with hK
  set E : ℕ := d + 2 * dS + 1 with hE
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  set c := max (max c1 (4 * K)) ((E + 3 : ℕ) : ℝ) with hc
  have hc1c : c1 ≤ c := le_trans (le_max_left _ _) (le_max_left _ _)
  have hcK : 4 * K ≤ c := le_trans (le_max_right _ _) (le_max_left _ _)
  have hcE : ((E + 3 : ℕ) : ℝ) ≤ c := le_max_right _ _
  have hc0 : 0 < c := lt_of_lt_of_le hc1 hc1c
  have hWR : ∀ {n : ℕ} (I : PInst n), I.IsKCNF k →
      WRRComputesWithin AW (toWR I) 1 (wrBound cW (toWR I).size 1 + 2 * (toWR I).m)
        ((a : ℝ) * (((toWR I).size : ℝ) + ((1 : ℕ) : ℝ) + 1) ^ d) := by
    intro n I hI
    refine hAW (toWR I) 1 le_rfl hI ?_
    intro v
    simp [toWR]
    omega
  have hsize : ∀ {n : ℕ} (I : PInst n), I.N ≤ b * n → (toWR I).size ≤ (b + 1) * n := by
    intro n I hN
    simp [WRInst.size, WRInst.totalWidth, toWR]
    change I.N + (Finset.univ : Finset (Fin n)).card ≤ _
    rw [Finset.card_fin]
    nlinarith
  have hlenWR : ∀ {n : ℕ} (I : PInst n), I.IsKCNF k → I.N ≤ b * n →
      ((AW (toWR I) 1).length : ℝ) ≤ Cw * (2 : ℝ) ^ (Cw * rateLL n) := by
    intro n I hI hN
    have h1 := (hWR I hI).1
    have h2 := hrw n _ (hsize I hN)
    have hm : (toWR I).m = n := rfl
    rw [hm] at h1
    linarith
  have hx1 : ∀ n : ℕ, (1 : ℝ) ≤ (n : ℝ) + 1 := fun n => by
    have := Nat.cast_nonneg (α := ℝ) n; linarith
  have hxE : ∀ (n e : ℕ), e ≤ E → ((n : ℝ) + 1) ^ e ≤ ((n : ℝ) + 1) ^ E :=
    fun n e he => pow_le_pow_right₀ (hx1 n) he
  have hregWR : ∀ {n : ℕ} (I : PInst n), I.IsKCNF k → I.N ≤ b * n →
      (rNumRegs (rprogWR AW I) : ℝ) ≤ K * ((n : ℝ) + 1) ^ E := by
    intro n I hI hN
    have h1 : (rNumRegs (rprogWR AW I) : ℝ) ≤ n + 2 + rNumRegs (AW (toWR I) 1) := by
      exact_mod_cast rNumRegs_rprogWR_le AW I
    have h2 := P4_numRegs_le _ _ (by positivity) (hWR I hI).2.1
    have hs : (((toWR I).size : ℕ) : ℝ) ≤ ((b + 1) * n : ℕ) := by exact_mod_cast hsize I hN
    push_cast at hs
    have hs2 : (((toWR I).size : ℝ) + ((1 : ℕ) : ℝ) + 1) ≤ ((b : ℝ) + 2) * ((n : ℝ) + 1) := by
      push_cast
      have : (0 : ℝ) ≤ b := Nat.cast_nonneg b
      nlinarith
    have hs3 : (((toWR I).size : ℝ) + ((1 : ℕ) : ℝ) + 1) ^ d ≤
        ((b : ℝ) + 2) ^ d * ((n : ℝ) + 1) ^ d := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hs2 d
    have hd := hxE n d (by omega)
    have h1E := hxE n 1 (by omega)
    rw [pow_one] at h1E
    have hxp : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ E := one_le_pow₀ (hx1 n)
    have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    have hb2 : (0 : ℝ) ≤ ((b : ℝ) + 2) ^ d := by positivity
    have hS0 : (0 : ℝ) ≤ (aS : ℝ) * 2 ^ dS := by positivity
    have e1 : (a : ℝ) * (((toWR I).size : ℝ) + ((1 : ℕ) : ℝ) + 1) ^ d ≤
        (a : ℝ) * ((b : ℝ) + 2) ^ d * ((n : ℝ) + 1) ^ E := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hs3.trans (mul_le_mul_of_nonneg_left hd hb2)) ha
    have e2 : (aS : ℝ) * 2 ^ dS * 0 ≤ (aS : ℝ) * 2 ^ dS * ((n : ℝ) + 1) ^ E := by
      exact mul_le_mul_of_nonneg_left (by positivity) hS0
    rw [hK]
    nlinarith
  have hregS : ∀ {n : ℕ} (I : PInst n), (rShape I).Reduced →
      (rShape I).totalWidth ≤ ((n : ℝ) + 1) ^ 2 →
      (rNumRegs (rprogS AS I) : ℝ) ≤ K * ((n : ℝ) + 1) ^ E := by
    intro n I hred hg
    have h1 : (rNumRegs (rprogS AS I) : ℝ) ≤ n + 2 + rNumRegs (AS (rShape I)) := by
      exact_mod_cast rNumRegs_rprogS_le AS I
    have hL0 : (0 : ℝ) ≤ (rShape I).totalWidth :=
      (Nat.cast_nonneg n).trans (rShape_totalWidth_ge I)
    have h2 := P4_numRegs_le _ _ (by positivity) (hAS (rShape I) hred).2.1
    have hx2 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := one_le_pow₀ (hx1 n)
    have hs2 : (rShape I).totalWidth + 1 ≤ 2 * ((n : ℝ) + 1) ^ 2 := by linarith
    have hs3 : ((rShape I).totalWidth + 1) ^ dS ≤ 2 ^ dS * ((n : ℝ) + 1) ^ (2 * dS) := by
      rw [pow_mul, ← mul_pow]; exact pow_le_pow_left₀ (by positivity) hs2 dS
    have hd := hxE n (2 * dS) (by omega)
    have h1E := hxE n 1 (by omega)
    rw [pow_one] at h1E
    have hxp : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ E := one_le_pow₀ (hx1 n)
    have ha : (0 : ℝ) ≤ aS := Nat.cast_nonneg aS
    have hb2 : (0 : ℝ) ≤ ((b : ℝ) + 2) ^ d * a := by positivity
    have e1 : (aS : ℝ) * ((rShape I).totalWidth + 1) ^ dS ≤
        (aS : ℝ) * 2 ^ dS * ((n : ℝ) + 1) ^ E := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hs3.trans (mul_le_mul_of_nonneg_left hd (by positivity))) ha
    have e2 : (a : ℝ) * ((b : ℝ) + 2) ^ d * 0 ≤ (a : ℝ) * ((b : ℝ) + 2) ^ d * ((n : ℝ) + 1) ^ E := by
      exact mul_le_mul_of_nonneg_left (by positivity) (by positivity)
    rw [hK]
    nlinarith
  have hA0 : ∀ {n W : ℕ} (I : PInst n), [] ∈ I.F →
      rparAlg AW AS n W I = [⟨Dp n W, Bp n, [.zero 0]⟩] := by
    intro n W I hne
    unfold rparAlg
    simp [hne]
  have hval : ∀ {n W : ℕ} (I : PInst n) (w : Fin n → ℕ) (ω : Fin n → Fin (2 * n)),
      I.IsKCNF k → [] ∉ I.F →
      (rparAlg AW AS n W I).output w ω = WithTop.map (fun i => i / Bp n)
        (ordT (∑ X : Finset (Fin n), (I.extCount X : PRing (Dp n W)) *
          tT (Dp n W) ^ eSum (eExp n w ω) X)) := by
    intro n W I w ω hI hne
    unfold rparAlg
    simp only [hne, ite_false]
    split_ifs with h
    · rw [RPAlg.output_singleton]
      unfold RPProg.result
      dsimp only
      rw [rprogS_value AS I _ w ω (fun R _ env => (hAS (rShape I) h.1).2.2 R env)]
    · rw [RPAlg.output_singleton]
      unfold RPProg.result
      dsimp only
      rw [rprogWR_value AW I _ w ω (hWR I hI).2.2]
  have hzlen : ∀ (n : ℕ) (A r : ℝ), 0 < A → 0 ≤ r →
      ((([.zero 0] : List (RInstr (DQ n))).length : ℕ) : ℝ) + 1 ≤
        (7 + 2 * A) * ((n : ℝ) + 1) ^ 3 * (2 : ℝ) ^ ((7 + 2 * A) * r) := by
    intro n A r hA hr
    refine P4_len_shape n _ 0 A r hA hr ?_ (by positivity)
    have := Nat.cast_nonneg (α := ℝ) (n * (Bp n + 3))
    simp only [List.length_singleton, Nat.cast_one]
    linarith
  have hzspace : ∀ (n W : ℕ), ((RPAlg.space [(⟨Dp n W, Bp n, [.zero 0]⟩ : RPProg n)] : ℕ) : ℝ) ≤
      sBound c n W := by
    intro n W
    rw [RPAlg.space_singleton]
    unfold RPProg.space
    have h1 : rNumRegs ([.zero 0] : List (RInstr (DQ n))) = 1 := by
      simp [rNumRegs, RInstr.regs]
    rw [h1]
    push_cast
    refine P4_space_shape K E n W _ c hK0 hcK hcE ?_
    have hxp : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ E := one_le_pow₀ (hx1 n)
    have hK3 : (3 : ℝ) ≤ K := by
      have : (0:ℝ) ≤ (a : ℝ) * ((b : ℝ) + 2) ^ d := by positivity
      have : (0:ℝ) ≤ (aS : ℝ) * 2 ^ dS := by positivity
      rw [hK]; linarith
    nlinarith
  refine ⟨c, hc0, rparAlg AW AS, ?_, ?_⟩
  · intro n W I 𝓕 w hI hN hw h𝓕
    have hLL : 0 ≤ rateLL n := (rateS_nonneg n).trans (rateS_le_rateLL n)
    have hfin : ∀ P : List (RInstr (DQ n)), ((P.length : ℝ) + 1 ≤
        (7 + 2 * Cw) * ((n : ℝ) + 1) ^ 3 * (2 : ℝ) ^ ((7 + 2 * Cw) * rateLL n)) →
        ((RPAlg.cost [(⟨Dp n W, Bp n, P⟩ : RPProg n)] : ℕ) : ℝ) ≤ tBound c (rateLL n) W := by
      intro P hP
      rw [RPAlg.cost_singleton]
      have h1 := RPProg.cost_le (⟨Dp n W, Bp n, P⟩ : RPProg n)
      have h2 := hcost1 n W (rateLL n) (P.length : ℝ) (rateS_le_rateLL n) hP
      have h3 := P4_tBound_mono c1 c (rateLL n) hc1 hc1c hLL W
      dsimp only at h1
      linarith
    have hWlen : ((rprogWR AW I).length : ℝ) + 1 ≤
        (7 + 2 * Cw) * ((n : ℝ) + 1) ^ 3 * (2 : ℝ) ^ ((7 + 2 * Cw) * rateLL n) :=
      P4_len_shape n _ _ Cw _ hCw hLL (by exact_mod_cast P4_lenWR AW I) (hlenWR I hI hN)
    by_cases hne : [] ∈ I.F
    · have hcnt : ∀ X, I.extCount X = 0 := by
        intro X
        unfold PInst.extCount
        simp only [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro φ _ hφ
        obtain ⟨l, hl, _⟩ := hφ.2 [] hne
        simp at hl
      have h𝓕e : 𝓕 = ∅ := by
        ext X
        simp [← h𝓕, hcnt]
      have hws : wStar 𝓕 w = ⊤ := by
        subst h𝓕e
        simp [wStar]
      have hout : ∀ ω, (rparAlg AW AS n W I).output w ω = ⊤ := by
        intro ω
        rw [hA0 I hne, RPAlg.output_singleton, P4_result_zero]
      refine ⟨fun ω => by rw [hws, hout ω], ?_, ?_, ?_⟩
      · rw [prob_of_forall (fun ω => (hout ω).trans hws.symm)]
        norm_num
      · rw [hA0 I hne]
        exact hfin _ (hzlen n Cw _ hCw hLL)
      · rw [hA0 I hne]
        exact hzspace n W
    · have hge : ∀ ω, wStar 𝓕 w ≤ (rparAlg AW AS n W I).output w ω := by
        intro ω
        rw [hval I w ω hI hne]
        exact decode_ge I 𝓕 h𝓕 w hw ω
      refine ⟨hge, ?_, ?_, ?_⟩
      · rcases 𝓕.eq_empty_or_nonempty with h0 | hne𝓕
        · have hws : wStar 𝓕 w = ⊤ := by
            subst h0
            simp [wStar]
          rw [prob_of_forall (fun ω => le_antisymm (by rw [hws]; exact le_top)
            (hge ω))]
          norm_num
        · obtain ⟨X, hX, hXeq⟩ := Finset.exists_mem_eq_inf 𝓕 hne𝓕
            (fun X => ((wsum w X : ℕ) : WithTop ℕ))
          have hmin : (minFam 𝓕 w).Nonempty := by
            refine ⟨X, ?_⟩
            simp [minFam, hX, wStar, hXeq]
          refine (prob_isoUnique _ hmin).trans (prob_mono fun ω hiso => ?_)
          rw [hval I w ω hI hne]
          exact decode_eq I 𝓕 h𝓕 w hw ω hiso
      · unfold rparAlg
        simp only [hne, ite_false]
        split_ifs with h
        · refine hfin _ (P4_len_shape n _ _ Cw _ hCw hLL ?_ (hlenWR I hI hN))
          have h1 := h.2.1
          have h2 := P4_lenWR AW I
          exact_mod_cast (h1.le.trans h2)
        · exact hfin _ hWlen
      · unfold rparAlg
        simp only [hne, ite_false]
        split_ifs with h
        · rw [RPAlg.space_singleton]
          unfold RPProg.space
          push_cast
          exact P4_space_shape K E n W _ c hK0 hcK hcE (hregS I h.1 h.2.2)
        · rw [RPAlg.space_singleton]
          unfold RPProg.space
          push_cast
          exact P4_space_shape K E n W _ c hK0 hcK hcE (hregWR I hI hN)
  · intro b'
    obtain ⟨Cs, hCs, hrs⟩ := rate_sqrt (k * b' + 1 + b) k (by omega) cS hcS
    set M : ℝ := ∑ j ∈ Finset.range (k * b' + 1 + b), (2 : ℝ) ^ (Cw * rateLL j) with hM
    have hM0 : 0 ≤ M := Finset.sum_nonneg fun j _ => by positivity
    have hMj : ∀ j < k * b' + 1 + b, (2 : ℝ) ^ (Cw * rateLL j) ≤ M := fun j hj =>
      Finset.single_le_sum (f := fun j => (2 : ℝ) ^ (Cw * rateLL j)) (fun j _ => by positivity)
        (Finset.mem_range.2 hj)
    have hCwM : 0 ≤ Cw * M := by positivity
    set A' : ℝ := Cw + Cs + Cw * M + 1 with hA'
    have hA'0 : 0 < A' := by rw [hA']; linarith
    obtain ⟨c2, hc2, hcost2⟩ := P4_cost_shape (7 + 2 * A') (by linarith)
    refine ⟨c2, hc2, ?_⟩
    intro n W I hI hN hF
    have hr0 := rateS_nonneg n
    have hmonoW : Cw * (2 : ℝ) ^ (Cw * rateS n) ≤ A' * (2 : ℝ) ^ (A' * rateS n) :=
      P4_two_rpow_mono hr0 hCw.le (by rw [hA']; linarith)
    have hmonoS : Cs * (2 : ℝ) ^ (Cs * rateS n) ≤ A' * (2 : ℝ) ^ (A' * rateS n) :=
      P4_two_rpow_mono hr0 hCs.le (by rw [hA']; linarith)
    have hfin : ∀ P : List (RInstr (DQ n)), ((P.length : ℝ) + 1 ≤
        (7 + 2 * A') * ((n : ℝ) + 1) ^ 3 * (2 : ℝ) ^ ((7 + 2 * A') * rateS n)) →
        ((RPAlg.cost [(⟨Dp n W, Bp n, P⟩ : RPProg n)] : ℕ) : ℝ) ≤ tBound c2 (rateS n) W := by
      intro P hP
      rw [RPAlg.cost_singleton]
      exact (RPProg.cost_le _).trans (hcost2 n W (rateS n) _ le_rfl hP)
    have hLa : (rShape I).totalWidth ≤ ((k * b' + 1 + b : ℕ) : ℝ) * n := by
      refine (rShape_totalWidth_le I k hI).trans ?_
      have hF' : (I.F.length : ℝ) ≤ (b' : ℝ) * n := by exact_mod_cast hF
      have hN' : (I.N : ℝ) ≤ (b : ℝ) * n := by exact_mod_cast hN
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      push_cast
      nlinarith
    have hlenS : [] ∉ I.F → (rShape I).Reduced →
        ((AS (rShape I)).length : ℝ) ≤ Cs * (2 : ℝ) ^ (Cs * rateS n) := by
      intro hne hred
      have h1 := (hAS (rShape I) hred).1
      have hN0 : 0 < I.N := by
        obtain ⟨hm, hsc, -, -⟩ := hred
        obtain ⟨x, -⟩ := hsc ⟨0, hm⟩
        exact Fin.pos x
      have hB := rShape_maxWidth_pos I hne hN0
      have hBk := rShape_maxWidth_le I k hI (by omega)
      have hL1 := rShape_totalWidth_ge I
      have := hrs n _ _ hL1 hLa hB hBk
      linarith
    by_cases hne : [] ∈ I.F
    · rw [hA0 I hne]
      exact hfin _ (hzlen n A' _ hA'0 hr0)
    · unfold rparAlg
      simp only [hne, ite_false]
      split_ifs with h
      · exact hfin _ (P4_len_shape n _ _ A' _ hA'0 hr0 (by exact_mod_cast P4_lenS AS I)
          ((hlenS hne h.1).trans hmonoS))
      · by_cases hred : (rShape I).Reduced
        · by_cases hg : (rShape I).totalWidth ≤ ((n : ℝ) + 1) ^ 2
          · have hle : (rprogWR AW I).length ≤ (rprogS AS I).length := by
              by_contra hlt
              exact h ⟨hred, by omega, hg⟩
            have h2 := P4_lenS AS I
            exact hfin _ (P4_len_shape n _ _ A' _ hA'0 hr0 (by exact_mod_cast hle.trans h2)
              ((hlenS hne hred).trans hmonoS))
          · have hn : n < k * b' + 1 + b := by
              by_contra hn
              push Not at hn
              have hn' : ((k * b' + 1 + b : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
              apply hg
              have : ((k * b' + 1 + b : ℕ) : ℝ) * n ≤ n * n :=
                mul_le_mul_of_nonneg_right hn' (Nat.cast_nonneg n)
              nlinarith
            have hX : ((AW (toWR I) 1).length : ℝ) ≤ A' * (2 : ℝ) ^ (A' * rateS n) := by
              have h1 := hlenWR I hI hN
              have h3 : Cw * (2 : ℝ) ^ (Cw * rateLL n) ≤ Cw * M :=
                mul_le_mul_of_nonneg_left (hMj n hn) hCw.le
              have h4 : A' ≤ A' * (2 : ℝ) ^ (A' * rateS n) :=
                le_mul_of_one_le_right hA'0.le (Real.one_le_rpow (by norm_num) (by positivity))
              have h5 : Cw * M ≤ A' := by rw [hA']; linarith
              linarith
            exact hfin _ (P4_len_shape n _ _ A' _ hA'0 hr0 (by exact_mod_cast P4_lenWR AW I) hX)
        · have hN0 : I.N = 0 := by
            by_contra hN0
            exact hred (rShape_reduced I hne (Nat.pos_of_ne_zero hN0))
          have hn : n = 0 := by
            rcases Nat.eq_zero_or_pos n with h0 | h0
            · exact h0
            · exact absurd (Fin.pos (I.xv ⟨0, h0⟩)) (by omega)
          have hrr : rateLL n = rateS n := by
            subst hn
            simp [rateLL, rateS]
          have hX : ((AW (toWR I) 1).length : ℝ) ≤ A' * (2 : ℝ) ^ (A' * rateS n) := by
            have := hlenWR I hI hN
            rw [hrr] at this
            linarith
          exact hfin _ (P4_len_shape n _ _ A' _ hA'0 hr0 (by exact_mod_cast P4_lenWR AW I) hX)

theorem corParityIsolationSpace : CorParityIsolationSpace :=
  corParityIsolationSpace_of thmWeightedRateSpace RingCSP.Space.spaceRcspSqrt

end RingCSP.Space2
