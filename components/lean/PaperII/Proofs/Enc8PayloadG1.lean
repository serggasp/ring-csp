/-
Paper II, Appendix A, Part G, `enc:payload`: the numbers. For the standard parameters every
level `i ≤ h` has `2^i ≤ 4λ`, `4^i ≤ 16λ²`, `t_i ≤ 2^{9λ}`, and `2Δ_s + 1 ≤ 2^{2λ+1}`; these hold
for every `N` (also `N = 0`). The master bound `Q = 2^{K λ³}` with `K = KB B C`.
-/
import PaperII.Proofs.Enc8Numbers
import PaperII.Proofs.Enc8Locality
import PaperII.Proofs.Enc7Arith
import PaperII.Spec.Batch8h

namespace PaperII.Batch8

namespace G

namespace Enc8PayloadG

open Finset PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6

/-! ### `ℓ`, `λ`, `h`, `t_i` for every `N` -/

section Num

variable {N : ℕ}

lemma ell_pos : 1 ≤ ell N := by
  unfold ell
  exact Nat.succ_le_of_lt (Nat.clog_pos (by norm_num) (by omega))

lemma lam_pos : 1 ≤ lam N := by
  unfold lam
  have := ell_pos (N := N)
  exact Nat.succ_le_of_lt (Nat.clog_pos (by norm_num) (by omega))

lemma ell_le_pow : ell N ≤ 2 ^ lam N := by
  have := Enc8Numbers.two_ell_le (N := N); omega

lemma four_ell_sq_le : 4 * ell N ^ 2 ≤ 2 ^ (2 * lam N) := by
  have h3 := Enc8Numbers.two_ell_le (N := N)
  have := Nat.pow_le_pow_left h3 2
  have e3 : (2 * ell N) ^ 2 = 4 * ell N ^ 2 := by ring
  have e4 : (2 ^ lam N) ^ 2 = 2 ^ (2 * lam N) := by rw [← pow_mul, mul_comm]
  rw [e3, e4] at this; exact this

lemma two_pow_lt_h {i : ℕ} (hi : i < hStd (ell N)) : 2 ^ i < 2 * lam N := by
  have h1 := Enc8Numbers.PStd_lt_of_lt_h hi
  have h2 := Enc8Numbers.two_pow_two_pow_le i
  have h4 := four_ell_sq_le (N := N)
  have h5 : 2 ^ (2 ^ i) < 2 ^ (2 * lam N) := by omega
  have h6 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 h5
  omega

lemma h_le : hStd (ell N) ≤ 2 * lam N := by
  rcases Nat.eq_zero_or_pos (hStd (ell N)) with h | h
  · omega
  · have := two_pow_lt_h (N := N) (i := hStd (ell N) - 1) (by omega)
    have := (Nat.lt_two_pow_self (n := hStd (ell N) - 1)).le
    omega

lemma two_pow_le_h {i : ℕ} (hi : i ≤ hStd (ell N)) : 2 ^ i ≤ 4 * lam N := by
  have hL := lam_pos (N := N)
  rcases Nat.eq_zero_or_pos i with h0 | h0
  · subst h0; simp; omega
  · have := two_pow_lt_h (N := N) (i := i - 1) (by omega)
    have e : 2 ^ i = 2 * 2 ^ (i - 1) := by
      conv_lhs => rw [show i = i - 1 + 1 by omega, pow_succ]
      ring
    omega

lemma four_pow_le_h {i : ℕ} (hi : i ≤ hStd (ell N)) : 4 ^ i ≤ 16 * lam N ^ 2 := by
  have := two_pow_le_h hi
  have e : 4 ^ i = (2 ^ i) ^ 2 := by
    rw [← pow_mul, show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul, mul_comm]
  have := Nat.pow_le_pow_left this 2
  rw [e]; calc (2 ^ i) ^ 2 ≤ (4 * lam N) ^ 2 := this
    _ = 16 * lam N ^ 2 := by ring

lemma tStd_le {i : ℕ} (hi : i ≤ hStd (ell N)) : tStd i ≤ 2 ^ (9 * lam N) := by
  have h1 := two_pow_le_h hi
  have h2 : i ≤ 2 ^ i := (Nat.lt_two_pow_self).le
  have hL := lam_pos (N := N)
  unfold tStd; exact Nat.pow_le_pow_right (by norm_num) (by omega)

lemma delta_le : 2 * ell N ^ 2 + 1 ≤ 2 ^ (2 * lam N + 1) := by
  have := Enc8Numbers.sq_le_lam (N := N); omega

lemma lam_le_cube : lam N ≤ lam N ^ 3 :=
  calc lam N = lam N ^ 1 := (pow_one _).symm
    _ ≤ lam N ^ 3 := Nat.pow_le_pow_right lam_pos (by norm_num)

lemma lam_sq_le_cube : lam N ^ 2 ≤ lam N ^ 3 := Nat.pow_le_pow_right lam_pos (by norm_num)

lemma one_le_cube : 1 ≤ lam N ^ 3 := Nat.one_le_pow _ _ lam_pos

/-- `2^{aλ} ≤ 2^{aλ³}`. -/
lemma pow_lam_le_cube (a : ℕ) : 2 ^ (a * lam N) ≤ 2 ^ (a * lam N ^ 3) :=
  Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ lam_le_cube)

/-- `N + 2 ≤ 2^{2^λ}`. -/
lemma N_le : N + 2 ≤ 2 ^ (2 ^ lam N) :=
  (Enc8Numbers.N_le_ell (N := N)).trans (Nat.pow_le_pow_right (by norm_num) ell_le_pow)

/-- `2^λ ≤ 2^{λ³}`, `λ ≤ 2^λ`. -/
lemma lam_le_two_pow : lam N ≤ 2 ^ lam N := (Nat.lt_two_pow_self).le

end Num

/-! ### Balls -/

section Balls

variable {K : KeyData} {N : ℕ}

/-- Balls of radius `R` have at most `2^{(2λ+1)R}` tasks. -/
lemma card_ball_le {b : ExtBranch K} (hb : b ∈ extBranches K (GParams.std (ell N) N)) (R : ℕ)
    (u : Fin K.n) : (ball (GParams.std (ell N) N) b R u).card ≤ 2 ^ ((2 * lam N + 1) * R) := by
  refine (Enc8Locality.card_ball_le hb R u).trans ?_
  rw [pow_mul]
  exact Nat.pow_le_pow_left delta_le R

end Balls

/-! ### The master bound -/

/-- The constant of the master bound. -/
def KB (B C : ℕ) : ℕ := 4096 + 64 * (3 * (max B 2) ^ 2 + C + 2)

/-- **The master bound** `Q = 2^{K λ³}`. -/
def Q (B C : ℕ) (x : RedInput) : ℕ := 2 ^ (KB B C * (params x).lam ^ 3)

lemma params_eq (x : RedInput) : params x = GParams.std (ell x.Ngen) x.Ngen := rfl

lemma params_lam (x : RedInput) : (params x).lam = lam x.Ngen := rfl

lemma Q_pos (B C : ℕ) (x : RedInput) : 1 ≤ Q B C x := Nat.one_le_two_pow

lemma KB_ge (B C : ℕ) : 4096 ≤ KB B C := by unfold KB; omega

/-- A quantity at most `2^{aλ³}` with `a ≤ K` is at most `Q`. -/
lemma le_Q {B C : ℕ} {x : RedInput} {m a : ℕ} (h : m ≤ 2 ^ (a * (params x).lam ^ 3)) (ha : a ≤ KB B C) :
    m ≤ Q B C x :=
  h.trans (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ ha))

/-- Products and sums of powers of `Q`. -/
lemma Q_pow_mul (B C : ℕ) (x : RedInput) (a c : ℕ) : Q B C x ^ a * Q B C x ^ c = Q B C x ^ (a + c) :=
  (pow_add _ _ _).symm

lemma Q_pow_eq (B C : ℕ) (x : RedInput) (a : ℕ) :
    Q B C x ^ a = 2 ^ (a * KB B C * (params x).lam ^ 3) := by
  unfold Q; rw [← pow_mul]; congr 1; ring

lemma le_Q_pow {B C : ℕ} {x : RedInput} {m : ℕ} {a c : ℕ} (h : m ≤ Q B C x ^ a) (hac : a ≤ c) :
    m ≤ Q B C x ^ c := h.trans (Nat.pow_le_pow_right (Q_pos B C x) hac)

/-- `λ`, `2^λ`, `h`, `t_i`, `4^i` are at most `Q`. -/
lemma two_pow_lam_le_Q (B C : ℕ) (x : RedInput) : 2 ^ (params x).lam ≤ Q B C x := by
  refine le_Q (a := 1) ?_ (by have := KB_ge B C; omega)
  rw [one_mul]; exact Nat.pow_le_pow_right (by norm_num) lam_le_cube

lemma lam_le_Q (B C : ℕ) (x : RedInput) : (params x).lam ≤ Q B C x :=
  lam_le_two_pow.trans (two_pow_lam_le_Q B C x)

lemma h_le_Q (B C : ℕ) (x : RedInput) : (params x).h ≤ Q B C x := by
  have h1 : (params x).h ≤ 2 * (params x).lam := h_le
  have h2 := two_pow_lam_le_Q B C x
  have h3 : 2 * (params x).lam ≤ 2 ^ (params x).lam := Enc8Numbers.two_mul_le_two_pow _
  omega

lemma t_le_Q (B C : ℕ) (x : RedInput) {i : ℕ} (hi : i ≤ (params x).h) : (params x).t i ≤ Q B C x :=
  le_Q (a := 9) ((tStd_le hi).trans (pow_lam_le_cube 9)) (by have := KB_ge B C; omega)

lemma four_pow_le_Q (B C : ℕ) (x : RedInput) {i : ℕ} (hi : i ≤ (params x).h) : 4 ^ i ≤ Q B C x := by
  refine le_Q (a := 16) ((four_pow_le_h hi).trans ?_) (by have := KB_ge B C; omega)
  calc 16 * lam x.Ngen ^ 2 ≤ 2 ^ (16 * lam x.Ngen) := by
        have h1 : lam x.Ngen ^ 2 ≤ 2 ^ (2 * lam x.Ngen) := by
          have := Enc8Numbers.two_mul_le_two_pow (lam x.Ngen)
          have := Nat.pow_le_pow_left (show lam x.Ngen ≤ 2 ^ lam x.Ngen from lam_le_two_pow) 2
          calc lam x.Ngen ^ 2 ≤ (2 ^ lam x.Ngen) ^ 2 := this
            _ = 2 ^ (2 * lam x.Ngen) := by rw [← pow_mul, mul_comm]
        have h2 : 16 * 2 ^ (2 * lam x.Ngen) ≤ 2 ^ (16 * lam x.Ngen) := by
          have hL := lam_pos (N := x.Ngen)
          calc 16 * 2 ^ (2 * lam x.Ngen) = 2 ^ (4 + 2 * lam x.Ngen) := by rw [pow_add]; norm_num
            _ ≤ 2 ^ (16 * lam x.Ngen) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
    _ ≤ 2 ^ (16 * lam x.Ngen ^ 3) := pow_lam_le_cube 16

/-- Every ball of radius at most `64 · 4^h` has at most `Q` tasks. -/
lemma ball_le_Q (B C : ℕ) (x : RedInput) {K : KeyData} {b : ExtBranch K} (hb : b ∈ extBranches K (params x))
    {R : ℕ} (hR : R ≤ 64 * 4 ^ (params x).h) (u : Fin K.n) : (ball (params x) b R u).card ≤ Q B C x := by
  have h1 := card_ball_le (N := x.Ngen) hb R u
  have h4 : 4 ^ (params x).h ≤ 16 * lam x.Ngen ^ 2 := four_pow_le_h le_rfl
  refine le_Q (a := 4096) (h1.trans (Nat.pow_le_pow_right (by norm_num) ?_)) (KB_ge B C)
  have hL := lam_pos (N := x.Ngen)
  have hc := lam_sq_le_cube (N := x.Ngen)
  have hc1 := lam_le_cube (N := x.Ngen)
  calc (2 * lam x.Ngen + 1) * R ≤ (2 * lam x.Ngen + 1) * (64 * (16 * lam x.Ngen ^ 2)) :=
        Nat.mul_le_mul_left _ (hR.trans (Nat.mul_le_mul_left _ h4))
    _ = 2048 * (lam x.Ngen * lam x.Ngen ^ 2) + 1024 * lam x.Ngen ^ 2 := by ring
    _ ≤ 4096 * lam x.Ngen ^ 3 := by
        have : lam x.Ngen * lam x.Ngen ^ 2 = lam x.Ngen ^ 3 := by ring
        rw [this]; omega

/-! ### Sizes of the reduction input -/

section Sizes

variable {B C : ℕ} {x : RedInput}

lemma n_eq' : (keyData x C).n = 2 * x.I0.n0 + 1 := rfl

lemma n_le_N : (keyData x C).n ≤ 2 * x.Ngen + 1 := by
  rw [n_eq']; unfold RedInput.Ngen; omega

/-- `n + 1 ≤ 2^{2^λ + 1}`: `log₂ n` is at most `Q`. -/
lemma n_le_pow : (keyData x C).n + 1 ≤ 2 ^ (2 ^ (params x).lam + 1) := by
  have h1 := n_le_N (x := x) (C := C)
  have h2 : x.Ngen + 2 ≤ 2 ^ (2 ^ lam x.Ngen) := N_le
  rw [pow_succ]; rw [params_lam]; omega

lemma r'_le_N (hx : x.Hyp B C) : (keyData x C).r' ≤ 3 * (max B 2) ^ 2 * x.Ngen := by
  set β : ℕ := (max B 2) ^ 2
  have hβ : 4 ≤ β := Nat.pow_le_pow_left (le_max_right B 2) 2
  have hNn : x.I0.n0 ≤ x.Ngen := by simp [RedInput.Ngen]
  have hNr : x.I0.r ≤ x.Ngen := by simp [RedInput.Ngen]
  have hNs : x.Ngen = x.I0.n0 + x.I0.r := rfl
  have hnc : (NF.I1 x).further.length ≤ x.I0.r + 2 * x.I0.n0 := Batch7.Proofs.nc_le x
  have hk : x.U.card ≤ x.I0.n0 := Batch7.Proofs.k_le x
  have hr' : (keyData x C).r' ≤ ((NF.I1 x).further.length) * β + x.U.card := by
    have := Batch7.Proofs.r'_le x hx
    have e : (keyData x C).r' = Batch7.PF.r' x := List.length_map _
    rw [e]; exact this
  have h1 : (NF.I1 x).further.length * β ≤ 2 * x.Ngen * β := Nat.mul_le_mul_right _ (by omega)
  have h2 : x.U.card ≤ x.Ngen * β := (hk.trans hNn).trans (Nat.le_mul_of_pos_right _ (by omega))
  have e : 3 * β * x.Ngen = 2 * x.Ngen * β + x.Ngen * β := by ring
  omega

lemma D_le' (hC : 1 ≤ C) : (keyData x C).D ≤ (C + 2) * ell x.Ngen := Batch7.Proofs.D_le (x := x) hC

end Sizes

end Enc8PayloadG

end G

end PaperII.Batch8
