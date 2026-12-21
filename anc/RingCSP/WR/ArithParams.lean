module

public import RingCSP.WR.WRDefs

@[expose] public section

namespace RingCSP.WR

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecWRate Finset
open Groundwork Groundwork.Prog PaddedDescent.F VariableBound VariableBound.Net
open ClauseBound.ParityChecks (LD Vof)
open PaddedDescent.F.Mark (qv WfL occ)

/-- The exponent `E` with `ΔW k n ≤ 2^E`, linear in `j = ⌊log₂ ⌊log₂ n⌋⌋`. -/
def WRA1_E (k j : ℕ) : ℕ := 2 * k * (4 * UniformInK.s0U k + 21) + 1 + (8 * k + 1) * j

private lemma WRA1_Δ_le (k n : ℕ) : ΔW k n ≤ 2 ^ WRA1_E k (Nat.log 2 (Nat.log 2 n)) := by
  have hs : sW k n ≤ UniformInK.s0U k + Nat.log 2 (Nat.log 2 n) + 1 := by unfold sW; omega
  unfold ΔW
  set ℓ := Nat.log 2 n
  set j := Nat.log 2 ℓ
  have hb : UniformInK.betaU k (sW k n) ≤ 2 * k * (4 * UniformInK.s0U k + 21) + 8 * k * j := by
    unfold UniformInK.betaU; nlinarith
  have hl : ℓ + 1 ≤ 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) ℓ
  calc 2 ^ UniformInK.betaU k (sW k n) * (ℓ + 1)
      ≤ 2 ^ (2 * k * (4 * UniformInK.s0U k + 21) + 8 * k * j) * 2 ^ (j + 1) :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hb) hl
    _ = 2 ^ WRA1_E k j := by rw [← pow_add]; unfold WRA1_E; ring_nf

private lemma WRA1_LD_le (k n : ℕ) : LD (ΔW k n) ≤ WRA1_E k (Nat.log 2 (Nat.log 2 n)) + 1 := by
  unfold LD
  apply Nat.clog_le_of_le_pow
  rw [pow_succ]; have := WRA1_Δ_le k n; omega

private lemma WRA1_clog_le (k n : ℕ) :
    Nat.clog 2 (96 * ΔW k n * LD (ΔW k n)) ≤ 2 * WRA1_E k (Nat.log 2 (Nat.log 2 n)) + 8 := by
  apply Nat.clog_le_of_le_pow
  set E := WRA1_E k (Nat.log 2 (Nat.log 2 n))
  have h1 := WRA1_Δ_le k n
  have h2 : LD (ΔW k n) ≤ 2 ^ (E + 1) :=
    (WRA1_LD_le k n).trans (Nat.lt_two_pow_self).le
  calc 96 * ΔW k n * LD (ΔW k n) ≤ 2 ^ 7 * 2 ^ E * 2 ^ (E + 1) := by gcongr; omega
    _ = 2 ^ (2 * E + 8) := by rw [← pow_add, ← pow_add]; ring_nf

private lemma WRA1_qv (t m e : ℕ) (h : m < 2 ^ (3 * t + e)) : qv (2 ^ t) m ≤ 2 ^ (2 * t + e + 1) := by
  unfold qv
  apply Nat.div_le_of_le_mul
  have h1 : 2 ^ t ≤ 2 ^ (3 * t + e) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 2 ^ t * 2 ^ (2 * t + e + 1) = 2 * 2 ^ (3 * t + e) := by
    rw [← pow_add, ← pow_succ']; ring_nf
  rw [h2]; omega

private lemma WRA1_g (n : ℕ) (ht : 1 ≤ Nat.log 2 n / 3) : gW n = 2 ^ (Nat.log 2 n / 3) := by
  unfold gW
  have : 2 ≤ 2 ^ (Nat.log 2 n / 3) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) ht
  exact max_eq_right this

private lemma WRA1_tb (k n : ℕ) :
    tbMax n (ΔW k n) ≤ 34 * WRA1_E k (Nat.log 2 (Nat.log 2 n)) + Nat.log 2 n + 35 := by
  unfold tbMax
  have h1 : Nat.clog 2 (ΔW k n * n) ≤ WRA1_E k (Nat.log 2 (Nat.log 2 n)) + (Nat.log 2 n + 1) := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add]
    exact Nat.mul_le_mul (WRA1_Δ_le k n) (Nat.lt_pow_succ_log_self (by norm_num) n).le
  have h2 := WRA1_LD_le k n
  omega

/-- `PW ≤ 2^15 T² P² Q` with `T = 2^t`, `P = 2^E`, `Q = 2^j`. -/
private lemma WRA1_PW (k n : ℕ) (ht : 1 ≤ Nat.log 2 n / 3) :
    PW n (ΔW k n) ≤ 2 ^ 15 * (2 ^ (Nat.log 2 n / 3)) ^ 2 *
      (2 ^ WRA1_E k (Nat.log 2 (Nat.log 2 n))) ^ 2 * 2 ^ Nat.log 2 (Nat.log 2 n) := by
  have hg := WRA1_g n ht
  set ℓ := Nat.log 2 n with hℓ
  set j := Nat.log 2 ℓ with hj
  set t := ℓ / 3 with ht'
  set E := WRA1_E k j with hE
  have hn : n < 2 ^ (ℓ + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hn' : n < 2 ^ (3 * t + 3) :=
    lt_of_lt_of_le hn (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hq1 : qv (2 ^ t) n ≤ 16 * (2 ^ t) ^ 2 := by
    have := WRA1_qv t n 3 hn'
    calc _ ≤ _ := this
      _ = _ := by rw [← pow_mul]; rw [show 16 = 2 ^ 4 by norm_num, ← pow_add]; ring_nf
  have hq2 : qv (2 ^ t) (10 * n) ≤ 256 * (2 ^ t) ^ 2 := by
    have h10 : 10 * n < 2 ^ (3 * t + 7) := by
      rw [pow_add] at hn' ⊢; rw [show 2 ^ 7 = 16 * 2 ^ 3 by norm_num]; nlinarith
    have := WRA1_qv t (10 * n) 7 h10
    calc _ ≤ _ := this
      _ = _ := by rw [← pow_mul]; rw [show 256 = 2 ^ 8 by norm_num, ← pow_add]; ring_nf
  have htb := WRA1_tb k n
  have hΔ := WRA1_Δ_le k n
  have hLD := WRA1_LD_le k n
  have hEP : E + 1 ≤ 2 ^ E := Nat.lt_two_pow_self
  have hlQ : ℓ + 1 ≤ 2 * 2 ^ j := by rw [← pow_succ']; exact Nat.lt_pow_succ_log_self (by norm_num) ℓ
  rw [← hE] at htb hΔ hLD
  unfold PW PD P0
  rw [hg]
  apply Nat.ceil_le.mpr
  set T := 2 ^ t
  set P := 2 ^ E
  set Q := 2 ^ j
  set Δ := ΔW k n
  have hP : 1 ≤ P := Nat.one_le_two_pow
  have hQ : 1 ≤ Q := Nat.one_le_two_pow
  have key : 2 * (qv T n * (1 + Δ * (tbMax n Δ + 3)) + qv T (10 * n) * sbMax Δ) ≤
      2 ^ 15 * T ^ 2 * P ^ 2 * Q := by
    have a1 : qv T n * (1 + Δ * (tbMax n Δ + 3)) ≤ 16 * T ^ 2 * (1 + P * (34 * P + 2 * Q + 38)) := by
      gcongr <;> omega
    have a2 : qv T (10 * n) * sbMax Δ ≤ 256 * T ^ 2 * (32 * P * P) := by
      unfold sbMax; gcongr; omega
    have hPQ : P ≤ P * Q := Nat.le_mul_of_pos_right P hQ
    have b1 : 1 + P * (34 * P + 2 * Q + 38) ≤ 75 * (P ^ 2 * Q) := by nlinarith
    have b2 : 32 * P * P ≤ 32 * (P ^ 2 * Q) := by nlinarith
    have c1 : 16 * T ^ 2 * (1 + P * (34 * P + 2 * Q + 38)) ≤ 16 * T ^ 2 * (75 * (P ^ 2 * Q)) := by
      gcongr
    have c2 : 256 * T ^ 2 * (32 * P * P) ≤ 256 * T ^ 2 * (32 * (P ^ 2 * Q)) := by gcongr
    nlinarith
  exact_mod_cast key

private lemma WRA1_nPr (k n : ℕ) (ht : 1 ≤ Nat.log 2 n / 3) :
    nPrW n (ΔW k n) ≤ 2 ^ ((Nat.log 2 n + 2 * WRA1_E k (Nat.log 2 (Nat.log 2 n)) + 10) *
      (2 * (2 ^ (Nat.log 2 n / 3)) ^ 2)) := by
  unfold nPrW
  rw [WRA1_g n ht, pow_mul (2 : ℕ) (Nat.log 2 n + 2 * WRA1_E k (Nat.log 2 (Nat.log 2 n)) + 10)]
  apply Nat.pow_le_pow_left
  set E := WRA1_E k (Nat.log 2 (Nat.log 2 n))
  have hΔ := WRA1_Δ_le k n
  have hLD := WRA1_LD_le k n
  have hEP : E + 1 ≤ 2 ^ E := Nat.lt_two_pow_self
  have hn : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  set M := 2 ^ (Nat.log 2 n + 1)
  set P := 2 ^ E
  have hP : 1 ≤ P := Nat.one_le_two_pow
  have he : 2 ^ (Nat.log 2 n + 2 * E + 10) = M * P ^ 2 * 2 ^ 9 := by
    simp only [M, P]; rw [← pow_mul, ← pow_add, ← pow_add]; ring_nf
  rw [he]
  unfold objMax sbMax
  have a1 : 10 * n * (32 * ΔW k n * LD (ΔW k n)) ≤ 10 * M * (32 * P * P) := by gcongr; omega
  have a2 : ΔW k n * n ≤ P * M := by gcongr
  have hM : 1 ≤ M := Nat.one_le_two_pow
  have h3 : P * M ≤ M * P ^ 2 := by
    have : P ≤ P ^ 2 := by nlinarith
    calc P * M = M * P := by ring
      _ ≤ M * P ^ 2 := Nat.mul_le_mul_left M this
  have h4 : 1 ≤ M * P ^ 2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h5 : 10 * M * (32 * P * P) = 320 * (M * P ^ 2) := by ring
  linarith

private lemma WRA1_val (k n ν : ℕ) (hg : 1 ≤ gW n) :
    nValW n (ΔW k n) * (nodeCost k n (ΔW k n) ν + 1) + 3 * nValW n (ΔW k n) + 3 ≤
      2 ^ (2 * PW n (ΔW k n) + 2 * gW n + Nat.log 2 n + k + 10) * (ν + 1) := by
  unfold nValW nodeCost
  set G := gW n
  have hGB : G < 2 ^ G := Nat.lt_two_pow_self
  have hn : n < 2 * 2 ^ Nat.log 2 n := by rw [← pow_succ']; exact Nat.lt_pow_succ_log_self (by norm_num) n
  have hK : k + 1 ≤ 2 ^ k := Nat.lt_two_pow_self
  have hqv : qv G n ≤ n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp only [qv, zero_add]; rw [Nat.div_eq_of_lt (by omega)]
    unfold qv; apply Nat.div_le_of_le_mul
    zify [show 1 ≤ n + G by omega]
    nlinarith
  rw [pow_add (2 : ℕ) (PW n (ΔW k n)) G]
  set A := 2 ^ PW n (ΔW k n)
  set B := 2 ^ G
  set M := 2 ^ Nat.log 2 n
  set K := 2 ^ k
  have hA : 1 ≤ A := Nat.one_le_two_pow
  have hM : 1 ≤ M := Nat.one_le_two_pow
  have he : 2 ^ (2 * PW n (ΔW k n) + 2 * G + Nat.log 2 n + k + 10) = A ^ 2 * B ^ 2 * M * K * 2 ^ 10 := by
    simp only [A, B, M, K]; rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add, ← pow_add]; ring_nf
  rw [he]
  unfold BD
  have hW : 4 * ((k + 1) * (13 * n + ν) + 1) + 2 * qv G n + 20 ≤ (ν + 1) * (K * M * 136) := by
    have h1 : (k + 1) * (13 * n + ν) ≤ K * (26 * M + ν) :=
      Nat.mul_le_mul hK (by omega)
    have h2 : K * (26 * M + ν) ≤ (ν + 1) * (K * M * 26) := by
      nlinarith [Nat.mul_le_mul_left (K * ν) hM]
    have h3 : 1 ≤ K := by omega
    nlinarith
  set W := 4 * ((k + 1) * (13 * n + ν) + 1) + 2 * qv G n + 20
  have hAW : A * W + 1 + 1 ≤ A * ((ν + 1) * (K * M * 138)) := by
    have : 1 ≤ K * M := Nat.one_le_iff_ne_zero.mpr (by positivity)
    nlinarith
  have hGAB : 1 ≤ G * (A * B) := by
    have : 1 ≤ B := Nat.one_le_two_pow
    have : 1 ≤ A * B := Nat.one_le_iff_ne_zero.mpr (by positivity)
    nlinarith
  calc G * (A * B) * (A * W + 1 + 1) + 3 * (G * (A * B)) + 3
      ≤ G * (A * B) * (A * ((ν + 1) * (K * M * 138))) + 6 * (G * (A * B)) := by
        nlinarith [Nat.mul_le_mul_left (G * (A * B)) hAW]
    _ ≤ G * (A * B) * (A * ((ν + 1) * (K * M * 144))) := by
        have : 1 ≤ A * ((ν + 1) * (K * M)) := Nat.one_le_iff_ne_zero.mpr (by positivity)
        nlinarith
    _ ≤ B * (A * B) * (A * ((ν + 1) * (K * M * 144))) := by gcongr
    _ ≤ _ := by
        rw [show B * (A * B) * (A * ((ν + 1) * (K * M * 144))) = 144 * (A ^ 2 * B ^ 2 * M * K * (ν + 1)) by ring,
          show A ^ 2 * B ^ 2 * M * K * 2 ^ 10 * (ν + 1) = 1024 * (A ^ 2 * B ^ 2 * M * K * (ν + 1)) by ring]
        omega

private lemma WRA1_sq_le_two_pow (j : ℕ) (hj : 4 ≤ j) : j * j ≤ 2 ^ j := by
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ m hm ih => rw [pow_succ]; nlinarith

private lemma WRA1_lin_le_pow (A B : ℕ) : ∃ J, ∀ j, J ≤ j → A + B * j ≤ 2 ^ j := by
  refine ⟨A + B + 4, fun j hj => ?_⟩
  have := WRA1_sq_le_two_pow j (by omega)
  nlinarith

/-- The bounds by `2^Y`, `Y = 2t + 2E + j + 20`. -/
private lemma WRA1_Y (k n : ℕ) (ht : 1 ≤ Nat.log 2 n / 3) :
    PW n (ΔW k n) + gW n ≤ 2 ^ (2 * (Nat.log 2 n / 3) + 2 * WRA1_E k (Nat.log 2 (Nat.log 2 n)) +
        Nat.log 2 (Nat.log 2 n) + 20) ∧
    gW n ^ 2 ≤ 2 ^ (2 * (Nat.log 2 n / 3) + 2 * WRA1_E k (Nat.log 2 (Nat.log 2 n)) +
        Nat.log 2 (Nat.log 2 n) + 20) ∧
    (Nat.log 2 n + 2 * WRA1_E k (Nat.log 2 (Nat.log 2 n)) + 10) * (2 * (2 ^ (Nat.log 2 n / 3)) ^ 2)
      ≤ 2 ^ (2 * (Nat.log 2 n / 3) + 2 * WRA1_E k (Nat.log 2 (Nat.log 2 n)) +
        Nat.log 2 (Nat.log 2 n) + 20) ∧
    2 * PW n (ΔW k n) + 2 * gW n + Nat.log 2 n + k + 10 ≤
      2 ^ (2 * (Nat.log 2 n / 3) + 2 * WRA1_E k (Nat.log 2 (Nat.log 2 n)) +
        Nat.log 2 (Nat.log 2 n) + 20) := by
  have hPW := WRA1_PW k n ht
  have hg := WRA1_g n ht
  have hkE : k ≤ WRA1_E k (Nat.log 2 (Nat.log 2 n)) := by
    unfold WRA1_E; nlinarith
  set ℓ := Nat.log 2 n
  set j := Nat.log 2 ℓ
  set t := ℓ / 3
  set E := WRA1_E k j
  have hEP : E + 1 ≤ 2 ^ E := Nat.lt_two_pow_self
  have hlQ : ℓ + 1 ≤ 2 * 2 ^ j := by rw [← pow_succ']; exact Nat.lt_pow_succ_log_self (by norm_num) ℓ
  have he : 2 ^ (2 * t + 2 * E + j + 20) = (2 ^ t) ^ 2 * (2 ^ E) ^ 2 * 2 ^ j * 2 ^ 20 := by
    rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]; ring_nf
  rw [he, hg]
  set T := 2 ^ t
  set P := 2 ^ E
  set Q := 2 ^ j
  have hT : 1 ≤ T := Nat.one_le_two_pow
  have hP : 1 ≤ P := Nat.one_le_two_pow
  have hQ : 1 ≤ Q := Nat.one_le_two_pow
  have hTT : T ≤ T ^ 2 := by nlinarith
  have hPP : 1 ≤ P ^ 2 := by nlinarith
  have h1 : 1 ≤ P ^ 2 * Q := by nlinarith
  have h2 : T ^ 2 ≤ T ^ 2 * P ^ 2 * Q := by
    calc T ^ 2 = T ^ 2 * 1 := by ring
      _ ≤ T ^ 2 * (P ^ 2 * Q) := Nat.mul_le_mul_left _ h1
      _ = _ := by ring
  have h3 : 1 ≤ T ^ 2 := by nlinarith
  have h4 : P * Q ≤ P ^ 2 * Q := by
    have : P ≤ P ^ 2 := by nlinarith
    exact Nat.mul_le_mul_right Q this
  have h5 : P ^ 2 * Q ≤ T ^ 2 * P ^ 2 * Q := by
    calc P ^ 2 * Q = 1 * (P ^ 2 * Q) := by ring
      _ ≤ T ^ 2 * (P ^ 2 * Q) := Nat.mul_le_mul_right _ h3
      _ = _ := by ring
  have hPQ1 : P ≤ P * Q := Nat.le_mul_of_pos_right P hQ
  have hQ1 : Q ≤ P * Q := Nat.le_mul_of_pos_left Q hP
  refine ⟨by nlinarith, by nlinarith, ?_, by nlinarith⟩
  have : ℓ + 2 * E + 10 ≤ 14 * (P ^ 2 * Q) := by nlinarith
  calc (ℓ + 2 * E + 10) * (2 * T ^ 2) ≤ 14 * (P ^ 2 * Q) * (2 * T ^ 2) := Nat.mul_le_mul_right _ this
    _ ≤ _ := by nlinarith

private lemma WRA1_rpow (X Y n : ℕ) (hX : X ≤ 2 ^ Y) (hY : 4 * Y ≤ 3 * Nat.log 2 n) (hn : n ≠ 0) :
    (X : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 4) := by
  have h4 : X ^ 4 ≤ n ^ 3 := by
    calc X ^ 4 ≤ (2 ^ Y) ^ 4 := Nat.pow_le_pow_left hX 4
      _ = 2 ^ (4 * Y) := by rw [← pow_mul, mul_comm]
      _ ≤ 2 ^ (3 * Nat.log 2 n) := Nat.pow_le_pow_right (by norm_num) hY
      _ = (2 ^ Nat.log 2 n) ^ 3 := by rw [← pow_mul, mul_comm]
      _ ≤ n ^ 3 := Nat.pow_le_pow_left (Nat.pow_log_le_self 2 hn) 3
  have h4' : ((X : ℝ)) ^ 4 ≤ (n : ℝ) ^ 3 := by exact_mod_cast h4
  calc (X : ℝ) = (((X : ℝ)) ^ 4) ^ (((4 : ℕ) : ℝ)⁻¹) :=
        (Real.pow_rpow_inv_natCast (by positivity) (by norm_num)).symm
    _ ≤ ((n : ℝ) ^ 3) ^ (((4 : ℕ) : ℝ)⁻¹) :=
        Real.rpow_le_rpow (by positivity) h4' (by positivity)
    _ = (n : ℝ) ^ ((3 : ℝ) / 4) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num

theorem arith_params (k : ℕ) (hk : 2 ≤ k) : ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    29 * LD (ΔW k n) + 19 ≤ n ∧
    (Nat.clog 2 (96 * ΔW k n * LD (ΔW k n)) : ℝ) ≤ C * Real.logb 2 (Real.logb 2 n) ∧
    (LD (ΔW k n) : ℝ) ≤ C * Real.logb 2 (Real.logb 2 n) ∧
    ((n / 2 ^ sW k n : ℕ) : ℝ) ≤ 2 * n / Real.sqrt (Real.logb 2 n) ∧
    ((PW n (ΔW k n) + gW n : ℕ) : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 4) ∧
    ((gW n ^ 2 : ℕ) : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 4) ∧
    Real.logb 2 (nPrW n (ΔW k n)) ≤ (n : ℝ) ^ ((3 : ℝ) / 4) ∧
    ∀ ν : ℕ, ((nValW n (ΔW k n) * (nodeCost k n (ΔW k n) ν + 1) + 3 * nValW n (ΔW k n) + 3 : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (3 * (n : ℝ) ^ ((3 : ℝ) / 4)) * (ν + 1) := by
  set a' := 2 * k * (4 * UniformInK.s0U k + 21) + 1 with ha'
  set γ := 8 * k + 1 with hγ
  set α := 8 * a' + 80 with hα
  set β := 8 * γ + 4 with hβ
  obtain ⟨J, hJ⟩ := WRA1_lin_le_pow (3 * α + 2) (3 * β)
  set Cn := 2 * a' + 10 + 2 * γ with hCn
  refine ⟨(Cn : ℝ), by positivity, 2 ^ (3 * (α + β * J) + 6), ?_⟩
  intro n hn
  have hn0 : n ≠ 0 := by
    have : 1 ≤ 2 ^ (3 * (α + β * J) + 6) := Nat.one_le_two_pow
    omega
  have hℓ0 : 3 * (α + β * J) + 6 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) hn
  have hlog := WRA1_Y k n (by omega)
  have hPW := WRA1_PW k n (by omega)
  have hnPr := WRA1_nPr k n (by omega)
  have hLD := WRA1_LD_le k n
  have hclog := WRA1_clog_le k n
  have hnl : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 hn0
  have hnu : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hsW : (Nat.log 2 (Nat.log 2 n) + 1) / 2 ≤ sW k n := le_max_right _ _
  set ℓ := Nat.log 2 n with hℓ
  have hj1 : 1 ≤ Nat.log 2 ℓ := Nat.le_log_of_pow_le (by norm_num) (by norm_num; omega)
  set j := Nat.log 2 ℓ with hj
  have hjl : 2 ^ j ≤ ℓ := Nat.pow_log_le_self 2 (by omega)
  have hlj : ℓ < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) ℓ
  have hEeq : WRA1_E k j = a' + γ * j := by simp only [WRA1_E, ha', hγ]
  set E := WRA1_E k j with hE
  have hβj : β * j = 8 * (γ * j) + 4 * j := by rw [hβ]; ring
  have hH : α + β * j ≤ ℓ / 3 := by
    rcases le_or_gt J j with h | h
    · have := hJ j h
      rw [mul_assoc] at this
      omega
    · have : β * j ≤ β * J := Nat.mul_le_mul_left _ h.le
      omega
  have hY : 4 * (2 * (ℓ / 3) + 2 * E + j + 20) ≤ 3 * ℓ := by omega
  have hg1 : 1 ≤ gW n := le_trans (by norm_num) (le_max_left 2 _)
  -- real facts about the logarithms
  have hℓR : (ℓ : ℝ) ≤ Real.logb 2 n := by
    have := Real.natLog_le_logb n 2; simpa using this
  have hjR' : (j : ℝ) ≤ Real.logb 2 ℓ := by
    have := Real.natLog_le_logb ℓ 2; simpa using this
  have hℓpos : (0 : ℝ) < ℓ := by exact_mod_cast (show 0 < ℓ by omega)
  have hjR : (j : ℝ) ≤ Real.logb 2 (Real.logb 2 n) :=
    hjR'.trans (Real.logb_le_logb_of_le one_lt_two hℓpos hℓR)
  have hCj : 2 * E + 8 ≤ Cn * j := by
    have h1 : (2 * a' + 10) * 1 ≤ (2 * a' + 10) * j := Nat.mul_le_mul_left _ hj1
    have h2 : Cn * j = (2 * a' + 10) * j + 2 * (γ * j) := by rw [hCn]; ring
    omega
  have hCR : ((Cn * j : ℕ) : ℝ) ≤ (Cn : ℝ) * Real.logb 2 (Real.logb 2 n) := by
    push_cast; exact mul_le_mul_of_nonneg_left hjR (by positivity)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `29 LD + 19 ≤ n`
    have h4 : 4 ≤ ℓ := by omega
    have hsq := WRA1_sq_le_two_pow ℓ h4
    have : 2 * ℓ ≤ ℓ * ℓ := Nat.mul_le_mul_right ℓ (by omega)
    omega
  · have : Nat.clog 2 (96 * ΔW k n * LD (ΔW k n)) ≤ Cn * j := by omega
    exact (by exact_mod_cast this : ((Nat.clog 2 (96 * ΔW k n * LD (ΔW k n)) : ℕ) : ℝ) ≤
      ((Cn * j : ℕ) : ℝ)).trans hCR
  · have : LD (ΔW k n) ≤ Cn * j := by omega
    exact (by exact_mod_cast this : ((LD (ΔW k n) : ℕ) : ℝ) ≤ ((Cn * j : ℕ) : ℝ)).trans hCR
  · -- `n / 2^s ≤ 2n / √(log₂ n)`
    set σ := sW k n
    have h2s : j ≤ 2 * σ := by omega
    have hnat : ℓ + 1 ≤ (2 * 2 ^ σ) ^ 2 := by
      have : 2 ^ j ≤ 2 ^ (2 * σ) := Nat.pow_le_pow_right (by norm_num) h2s
      have e1 : (2 * 2 ^ σ) ^ 2 = 4 * 2 ^ (2 * σ) := by rw [mul_pow, ← pow_mul, mul_comm σ]; norm_num
      rw [pow_succ] at hlj
      omega
    have hL : Real.logb 2 n < ℓ + 1 := by
      rw [Real.logb_lt_iff_lt_rpow one_lt_two (by exact_mod_cast Nat.pos_of_ne_zero hn0)]
      rw [show ((ℓ : ℝ) + 1) = ((ℓ + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
      exact_mod_cast hnu
    have hLpos : 0 < Real.logb 2 n := lt_of_lt_of_le hℓpos hℓR
    have hsq : Real.sqrt (Real.logb 2 n) ≤ 2 * 2 ^ σ := by
      have h1 : Real.logb 2 n ≤ (2 * 2 ^ σ : ℝ) ^ 2 := by
        have : ((ℓ + 1 : ℕ) : ℝ) ≤ (((2 * 2 ^ σ) ^ 2 : ℕ) : ℝ) := by exact_mod_cast hnat
        push_cast at this; linarith
      calc Real.sqrt (Real.logb 2 n) ≤ Real.sqrt ((2 * 2 ^ σ : ℝ) ^ 2) := Real.sqrt_le_sqrt h1
        _ = 2 * 2 ^ σ := Real.sqrt_sq (by positivity)
    have hspos : 0 < Real.sqrt (Real.logb 2 n) := Real.sqrt_pos.mpr hLpos
    calc ((n / 2 ^ σ : ℕ) : ℝ) ≤ (n : ℝ) / ((2 ^ σ : ℕ) : ℝ) := Nat.cast_div_le
      _ = 2 * n / (2 * 2 ^ σ) := by push_cast; field_simp
      _ ≤ 2 * n / Real.sqrt (Real.logb 2 n) :=
          div_le_div_of_nonneg_left (by positivity) hspos hsq
  · exact WRA1_rpow _ _ n hlog.1 hY hn0
  · exact WRA1_rpow _ _ n hlog.2.1 hY hn0
  · have hpos : (0 : ℝ) < (nPrW n (ΔW k n) : ℝ) := by
      have : 0 < nPrW n (ΔW k n) := by unfold nPrW; positivity
      exact_mod_cast this
    have hZ := WRA1_rpow _ _ n hlog.2.2.1 hY hn0
    refine le_trans ?_ hZ
    rw [Real.logb_le_iff_le_rpow one_lt_two hpos, Real.rpow_natCast]
    exact_mod_cast hnPr
  · intro ν
    have hv := WRA1_val k n ν hg1
    have hm := WRA1_rpow _ _ n hlog.2.2.2 hY hn0
    have h34 : (0 : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 4) := by positivity
    calc _ ≤ ((2 ^ (2 * PW n (ΔW k n) + 2 * gW n + ℓ + k + 10) * (ν + 1) : ℕ) : ℝ) := by
          exact_mod_cast hv
      _ = (2 : ℝ) ^ (((2 * PW n (ΔW k n) + 2 * gW n + ℓ + k + 10 : ℕ)) : ℝ) * (ν + 1) := by
          rw [Real.rpow_natCast]; push_cast; ring
      _ ≤ (2 : ℝ) ^ (3 * (n : ℝ) ^ ((3 : ℝ) / 4)) * (ν + 1) := by
          gcongr
          · norm_num
          · linarith

end RingCSP.WR
