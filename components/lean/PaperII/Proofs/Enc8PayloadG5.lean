/-
Paper II, Appendix A, Part G, `enc:payload`: the transcript numbers in powers of the master bound
`Q = 2^{Kλ³}`: `Mtr < Q³`, `I_1 ≤ Q⁷`, `W_L ≤ Q^{10}`, `|trCodeSet| < 2^{Q^{12}}`.
-/
import PaperII.Proofs.Enc8PayloadG4

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.style.multiGoal false

namespace PaperII.Batch8

namespace G

namespace Enc8PayloadG

open Finset PaperII.Batch5.Enc PaperII.Batch6

open Classical

variable {B C : ℕ} {x : RedInput}

lemma Q_big (B C : ℕ) (x : RedInput) : 2 ^ 4096 ≤ Q B C x := by
  unfold Q
  apply Nat.pow_le_pow_right (by norm_num)
  have := KB_ge B C
  have := one_le_cube (N := x.Ngen)
  rw [params_lam]; nlinarith

lemma Q_ge (B C : ℕ) (x : RedInput) (k : ℕ) (hk : k ≤ 4096) : k ≤ Q B C x :=
  (hk.trans (Nat.lt_two_pow_self (n := 4096)).le).trans (Q_big B C x)

lemma le_pow_succ_of {a i : ℕ} (h : a ≤ Q B C x ^ i) (k : ℕ) (hk : k ≤ 4096) :
    k * a ≤ Q B C x ^ (i + 1) := by
  rw [pow_succ, mul_comm (Q B C x ^ i)]
  exact Nat.mul_le_mul (Q_ge B C x k hk) h

lemma add_le_pow {a b i : ℕ} (ha : a ≤ Q B C x ^ i) (hb : b ≤ Q B C x ^ i) :
    a + b ≤ Q B C x ^ (i + 1) := by
  have := le_pow_succ_of (B := B) (C := C) (x := x) (a := Q B C x ^ i) le_rfl 2 (by norm_num)
  omega

/-- `w_i ≤ 2^{16λ³} ≤ Q` for `i ≤ h`. -/
lemma wcol_le_Q {i : ℕ} (hi : i ≤ (params x).h) : wcol (params x) i ≤ Q B C x := by
  have hL := lam_pos (N := x.Ngen)
  have h4 : 4 ^ i ≤ 16 * lam x.Ngen ^ 2 := four_pow_le_h hi
  have hlog : Real.logb 2 (2 * ((params x).Δs : ℝ) + 1) ≤ 2 * lam x.Ngen + 1 := by
    have := Enc8Numbers.logb_Δ (N := x.Ngen); exact_mod_cast this
  have hw : wcol (params x) i ≤ 32 * 4 ^ i * (2 * lam x.Ngen + 1) + 1 := by
    unfold wcol
    have : ⌈32 * 4 ^ i * Real.logb 2 (2 * ((params x).Δs : ℝ) + 1)⌉₊ ≤ 32 * 4 ^ i * (2 * lam x.Ngen + 1) := by
      rw [Nat.ceil_le]
      push_cast
      have : (0 : ℝ) ≤ 32 * 4 ^ i := by positivity
      nlinarith
    omega
  refine le_Q (a := 2048) (hw.trans ?_) (by have := KB_ge B C; omega)
  rw [params_lam]
  have hc := lam_sq_le_cube (N := x.Ngen)
  have hc1 := lam_le_cube (N := x.Ngen)
  have h1 : 32 * 4 ^ i * (2 * lam x.Ngen + 1) + 1 ≤ 2048 * lam x.Ngen ^ 3 := by
    have : 32 * 4 ^ i * (2 * lam x.Ngen + 1) ≤ 32 * (16 * lam x.Ngen ^ 2) * (2 * lam x.Ngen + 1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h4)
    have e : 32 * (16 * lam x.Ngen ^ 2) * (2 * lam x.Ngen + 1) =
        1024 * lam x.Ngen ^ 3 + 512 * lam x.Ngen ^ 2 := by ring
    have := one_le_cube (N := x.Ngen)
    omega
  exact h1.trans (Nat.lt_two_pow_self).le

lemma D_le_Q (hC : 1 ≤ C) : (keyData x C).D ≤ Q B C x := by
  have h1 := D_le' (x := x) hC
  have h2 : ell x.Ngen ≤ 2 ^ lam x.Ngen := ell_le_pow
  refine le_Q (a := C + 3) ?_ (by unfold KB; omega)
  calc (keyData x C).D ≤ (C + 2) * 2 ^ lam x.Ngen := h1.trans (Nat.mul_le_mul_left _ h2)
    _ ≤ 2 ^ (C + 2) * 2 ^ lam x.Ngen := Nat.mul_le_mul_right _ (Nat.lt_two_pow_self).le
    _ = 2 ^ (C + 2 + lam x.Ngen) := by rw [← pow_add]
    _ ≤ 2 ^ ((C + 3) * lam x.Ngen ^ 3) := by
        apply Nat.pow_le_pow_right (by norm_num)
        have h1 := one_le_cube (N := x.Ngen); have h2 := lam_le_cube (N := x.Ngen)
        have : (C + 2) * 1 ≤ (C + 2) * lam x.Ngen ^ 3 := Nat.mul_le_mul_left _ h1
        have e : (C + 3) * lam x.Ngen ^ 3 = (C + 2) * lam x.Ngen ^ 3 + lam x.Ngen ^ 3 := by ring
        omega
    _ = 2 ^ ((C + 3) * (params x).lam ^ 3) := by rw [params_lam]

/-- `Mtr + 1 ≤ Q³`. -/
lemma MM_le (hC : 1 ≤ C) : MM x C + 1 ≤ Q B C x ^ 3 := by
  have hh := h_le_Q B C x
  have hD := D_le_Q (B := B) (x := x) hC
  have hQ := Q_big B C x
  have hs : ∑ i ∈ range ((params x).h + 1), ((params x).t i + 2 + 2 * wcol (params x) i) ≤
      ((params x).h + 1) * (3 * Q B C x + 2) := by
    calc _ ≤ ∑ _i ∈ range ((params x).h + 1), (3 * Q B C x + 2) := by
          refine sum_le_sum fun i hi => ?_
          have hi' : i ≤ (params x).h := by simp at hi; omega
          have := t_le_Q B C x hi'
          have := wcol_le_Q (B := B) (C := C) hi'
          omega
      _ = _ := by simp
  have : ((params x).h + 1) * (3 * Q B C x + 2) ≤ (Q B C x + 1) * (3 * Q B C x + 2) :=
    Nat.mul_le_mul_right _ (by omega)
  have h16 : 16 ≤ Q B C x := Q_ge B C x 16 (by norm_num)
  set q := Q B C x
  have k1 : (q + 1) * (3 * q + 2) = 3 * (q * q) + 5 * q + 2 := by ring
  have k2 : 16 * q ≤ q * q := Nat.mul_le_mul_right _ h16
  have k3 : 16 * (q * q) ≤ q * (q * q) := Nat.mul_le_mul_right _ h16
  have e : q ^ 3 = q * (q * q) := by ring
  unfold MM Mtr
  rw [e]
  clear_value q
  clear hQ
  omega

lemma Lo_le : Lo x + 1 ≤ Q B C x ^ 2 := by
  have hh := h_le_Q B C x
  have h16 : 100 ≤ Q B C x := Q_ge B C x 100 (by norm_num)
  unfold Lo; nlinarith

lemma Lt_le : Lt x + 1 ≤ Q B C x ^ 2 := by
  have := Lo_le (B := B) (C := C) (x := x); unfold Lo at this; unfold Lt; omega

/-- `I_1 ≤ Q⁷`. -/
lemma I1G_le_Q (hC : 1 ≤ C) : I1G x C ≤ Q B C x ^ 7 := by
  have h1 := I1G_le (x := x) (C := C)
  have h2 := MM_le (B := B) (x := x) hC
  have h3 := Lo_le (B := B) (C := C) (x := x)
  have h100 : 100 ≤ Q B C x := Q_ge B C x 100 (by norm_num)
  calc I1G x C ≤ 2 * Lo x * (50 * (MM x C + 1)) := h1
    _ = 100 * Lo x * (MM x C + 1) := by ring
    _ ≤ Q B C x * Q B C x ^ 2 * Q B C x ^ 3 := Nat.mul_le_mul (Nat.mul_le_mul h100 (by omega)) h2
    _ ≤ Q B C x ^ 7 := by
        rw [← pow_succ', ← pow_add]; exact Nat.pow_le_pow_right (Q_pos B C x) (by norm_num)

/-- `(2Δ_s + 1)^{4^{h̄}} ≤ Q`. -/
lemma junc_le_Q : (2 * (params x).Δs + 1) ^ (4 ^ (params x).hbar) ≤ Q B C x := by
  have h1 : 2 * (params x).Δs + 1 ≤ 2 ^ (2 * lam x.Ngen + 1) := delta_le
  have h4 : 4 ^ (params x).hbar ≤ 16 * lam x.Ngen ^ 2 :=
    four_pow_le_h (show (params x).hbar ≤ (params x).h by unfold GParams.hbar; omega)
  refine le_Q (a := 48) ((Nat.pow_le_pow_left h1 _).trans ?_) (by have := KB_ge B C; omega)
  rw [← pow_mul, params_lam]
  apply Nat.pow_le_pow_right (by norm_num)
  have hc := lam_sq_le_cube (N := x.Ngen)
  calc (2 * lam x.Ngen + 1) * 4 ^ (params x).hbar ≤ (2 * lam x.Ngen + 1) * (16 * lam x.Ngen ^ 2) :=
        Nat.mul_le_mul_left _ h4
    _ = 32 * lam x.Ngen ^ 3 + 16 * lam x.Ngen ^ 2 := by ring
    _ ≤ 48 * lam x.Ngen ^ 3 := by omega

lemma Δs_le_Q : (params x).Δs ≤ Q B C x := by
  have h1 : 2 * (params x).Δs + 1 ≤ 2 ^ (2 * lam x.Ngen + 1) := delta_le
  refine le_Q (a := 3) ?_ (by have := KB_ge B C; omega)
  rw [params_lam]
  calc (params x).Δs ≤ 2 ^ (2 * lam x.Ngen + 1) := by omega
    _ ≤ 2 ^ (3 * lam x.Ngen ^ 3) := Nat.pow_le_pow_right (by norm_num) (by
        have := lam_le_cube (N := x.Ngen); have := lam_pos (N := x.Ngen); omega)

/-- `W_L ≤ Q^{10}`. -/
lemma WLG_le_Q (hC : 1 ≤ C) : WLG x C ≤ Q B C x ^ 10 := by
  unfold WLG
  have h1 := I1G_le_Q (B := B) (x := x) hC
  have h2 := junc_le_Q (B := B) (C := C) (x := x)
  have h3 := Δs_le_Q (B := B) (C := C) (x := x)
  have h6 : 6 ≤ Q B C x := Q_ge B C x 6 (by norm_num)
  have hQ1 := Q_pos B C x
  calc 2 * (params x).Δs * I1G x C * (1 + 2 * (2 * (params x).Δs + 1) ^ (4 ^ (params x).hbar))
      ≤ 2 * Q B C x * Q B C x ^ 7 * (3 * Q B C x) := by
        refine Nat.mul_le_mul (Nat.mul_le_mul (by omega) h1) (by omega)
    _ = 6 * Q B C x ^ 9 := by ring
    _ ≤ Q B C x * Q B C x ^ 9 := Nat.mul_le_mul_right _ h6
    _ = Q B C x ^ 10 := by ring

/-- `a + 1 ≤ 2^a`. -/
lemma succ_le_two_pow (a : ℕ) : a + 1 ≤ 2 ^ a := Nat.lt_two_pow_self

/-- `|codesM M| + 1 ≤ 2^{20(M+1)}`. -/
lemma card_codesM_le (M : ℕ) : (codesM M).card + 1 ≤ 2 ^ (20 * (M + 1)) := by
  have h := card_codesM M
  have a1 : M + 1 ≤ 2 ^ (M + 1) := (succ_le_two_pow (M + 1)).trans' (by omega)
  have a2 : 6 * M + 1 ≤ 2 ^ (6 * M + 1) := (succ_le_two_pow _).trans' (by omega)
  have a3 : 3 ^ (6 * M) ≤ 2 ^ (12 * M) := by
    calc 3 ^ (6 * M) ≤ 4 ^ (6 * M) := Nat.pow_le_pow_left (by norm_num) _
      _ = 2 ^ (12 * M) := by rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul]; ring_nf
  have : (codesM M).card ≤ 2 ^ (M + 1) * 2 * (2 ^ (6 * M + 1) * 2 ^ (12 * M)) :=
    h.trans (Nat.mul_le_mul (Nat.mul_le_mul_right _ a1) (Nat.mul_le_mul a2 a3))
  have e : 2 ^ (M + 1) * 2 * (2 ^ (6 * M + 1) * 2 ^ (12 * M)) = 2 ^ (19 * M + 3) := by
    rw [← pow_succ, ← pow_add, ← pow_add]; congr 1; omega
  rw [e] at this
  have : 2 ^ (19 * M + 3) + 1 ≤ 2 ^ (19 * M + 4) := by
    have := Nat.one_le_two_pow (n := 19 * M + 3)
    have e2 : 2 ^ (19 * M + 4) = 2 ^ (19 * M + 3) * 2 := pow_succ _ _
    omega
  have : 2 ^ (19 * M + 4) ≤ 2 ^ (20 * (M + 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

lemma pow_le_two_pow_mul {a L : ℕ} : (a + 1) ^ L ≤ 2 ^ (a * L) := by
  rw [pow_mul]; exact Nat.pow_le_pow_left (succ_le_two_pow a) L

/-- `|trCodeSet| ≤ 2^{Q⁹}`. -/
lemma card_trCodeSet_le (hC : 1 ≤ C) : (trCodeSet x C).card ≤ 2 ^ (Q B C x ^ 9) := by
  have h := card_trCodeSet (x := x) (C := C)
  set M := MM x C
  have hM := MM_le (B := B) (x := x) hC
  have hLt := Lt_le (B := B) (C := C) (x := x)
  have hLo := Lo_le (B := B) (C := C) (x := x)
  have hc := card_codesM_le M
  have f1 : Lt x + 1 ≤ 2 ^ (Lt x + 1) := (succ_le_two_pow _).trans' (by omega)
  have f2 : (8 * (M + 1) ^ 2 + 1) ^ Lt x ≤ 2 ^ (8 * (M + 1) ^ 2 * Lt x) := pow_le_two_pow_mul
  have f3 : Lo x + 1 ≤ 2 ^ (Lo x + 1) := (succ_le_two_pow _).trans' (by omega)
  have f4 : ((codesM M).card + 1) ^ Lo x ≤ 2 ^ (20 * (M + 1) * Lo x) :=
    (Nat.pow_le_pow_left hc _).trans_eq (pow_mul 2 (20 * (M + 1)) (Lo x)).symm
  have hE : (Lt x + 1) + 8 * (M + 1) ^ 2 * Lt x + ((Lo x + 1) + 20 * (M + 1) * Lo x) ≤ Q B C x ^ 9 := by
    have h100 : 100 ≤ Q B C x := Q_ge B C x 100 (by norm_num)
    have g1 : 8 * (M + 1) ^ 2 * Lt x ≤ 8 * (Q B C x ^ 3) ^ 2 * Q B C x ^ 2 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hM 2)) (by omega)
    have g2 : 20 * (M + 1) * Lo x ≤ 20 * Q B C x ^ 3 * Q B C x ^ 2 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hM) (by omega)
    have e1 : 8 * (Q B C x ^ 3) ^ 2 * Q B C x ^ 2 = 8 * Q B C x ^ 8 := by ring
    have e2 : 20 * Q B C x ^ 3 * Q B C x ^ 2 = 20 * Q B C x ^ 5 := by ring
    have p2 : Q B C x ^ 2 ≤ Q B C x ^ 5 := Nat.pow_le_pow_right (Q_pos B C x) (by norm_num)
    have p5 : Q B C x ^ 5 ≤ Q B C x ^ 8 := Nat.pow_le_pow_right (Q_pos B C x) (by norm_num)
    have p9 : Q B C x ^ 9 = Q B C x * Q B C x ^ 8 := by ring
    have : 100 * Q B C x ^ 8 ≤ Q B C x * Q B C x ^ 8 := Nat.mul_le_mul_right _ h100
    omega
  calc (trCodeSet x C).card ≤ _ := h
    _ ≤ 2 ^ (Lt x + 1) * 2 ^ (8 * (M + 1) ^ 2 * Lt x) * (2 ^ (Lo x + 1) * 2 ^ (20 * (M + 1) * Lo x)) :=
        Nat.mul_le_mul (Nat.mul_le_mul f1 f2) (Nat.mul_le_mul f3 f4)
    _ = 2 ^ ((Lt x + 1) + 8 * (M + 1) ^ 2 * Lt x + ((Lo x + 1) + 20 * (M + 1) * Lo x)) := by
        simp only [← pow_add]
    _ ≤ 2 ^ (Q B C x ^ 9) := Nat.pow_le_pow_right (by norm_num) hE

end Enc8PayloadG

end G

end PaperII.Batch8
