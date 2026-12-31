/-
Paper II, `cor:directed-multiway-cuts`, exponent arithmetic: proof of
`PaperII.Batch4.CorDirectedMultiwayCutsExpM`. Does not depend on `TandonHyp`.

* `tauHat_le_mul`: `τ̂(S) ≤ 2^a (a+1)² τ̂(x)` for `x ≤ S ≤ 2^a x` (gives (a) with `a = 3` and (b)
  with `a = d`).
* (c): `ℓ(nd) ≤ 2ℓ(n)` for `d ≤ n`, so `λ(nd) ≤ λ(n) + 1` and
  `τ̂(nd) ≤ n d (λ(n)+1)²/√ℓ(n)`; with `d ≤ log₂ p + 1`, `λ(n) + 1 ≤ 2 log₂ log₂ n` and
  `(log₂ log₂ n)² = o(√log₂ n)` this is at most `ε n` for `δ = ε/8` and large `n`.
-/
import PaperII.Proofs.DirSizeCost

namespace PaperII.Batch4.Proofs.DirectedMultiwayCutsExp

open PaperII PaperII.Batch4 Real Filter

lemma ell_pos (S : ℕ) : 1 ≤ ell S := Nat.clog_pos (by norm_num) (by omega)

lemma lam_pos (S : ℕ) : 1 ≤ lam S := Nat.clog_pos (by norm_num) (by have := ell_pos S; omega)

lemma ell_mono {S S' : ℕ} (h : S ≤ S') : ell S ≤ ell S' := Nat.clog_mono_right _ (by omega)

lemma ell_le_add (a x S : ℕ) (h : S ≤ 2 ^ a * x) : ell S ≤ a + ell x := by
  unfold ell
  refine Nat.clog_le_of_le_pow ?_
  have h1 := Nat.le_pow_clog (b := 2) (by norm_num) (x + 2)
  have h2 : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  calc S + 2 ≤ 2 ^ a * (x + 2) := by nlinarith
    _ ≤ 2 ^ a * 2 ^ Nat.clog 2 (x + 2) := Nat.mul_le_mul_left _ h1
    _ = 2 ^ (a + Nat.clog 2 (x + 2)) := by rw [pow_add]

lemma lam_le_add (a x S : ℕ) (h : ell S ≤ a + ell x) : lam S ≤ a + lam x := by
  unfold lam
  refine Nat.clog_le_of_le_pow ?_
  have h1 := Nat.le_pow_clog (b := 2) (by norm_num) (2 * ell x)
  have hl := ell_pos x
  have ha : a + 1 ≤ 2 ^ a := Nat.lt_two_pow_self
  calc 2 * ell S ≤ 2 * (a + ell x) := by omega
    _ ≤ 2 ^ a * (2 * ell x) := by nlinarith
    _ ≤ 2 ^ a * 2 ^ Nat.clog 2 (2 * ell x) := Nat.mul_le_mul_left _ h1
    _ = 2 ^ (a + Nat.clog 2 (2 * ell x)) := by rw [pow_add]

lemma tauHat_nonneg (S : ℕ) : 0 ≤ tauHat S := by unfold tauHat; positivity

theorem tauHat_le_mul (a x S : ℕ) (h1 : x ≤ S) (h2 : S ≤ 2 ^ a * x) :
    tauHat S ≤ 2 ^ a * (a + 1) ^ 2 * tauHat x := by
  have hl := lam_le_add a x S (ell_le_add a x S h2)
  have hlx := lam_pos x
  have hlam : (lam S : ℝ) ≤ (a + 1) * lam x := by
    have : lam S ≤ (a + 1) * lam x := by nlinarith
    exact_mod_cast this
  have hell : (ell x : ℝ) ≤ ell S := by exact_mod_cast ell_mono h1
  have hsx : 0 < Real.sqrt (ell x) := Real.sqrt_pos.2 (by have := ell_pos x; positivity)
  have hsq : Real.sqrt (ell x) ≤ Real.sqrt (ell S) := Real.sqrt_le_sqrt hell
  have hS : (S : ℝ) ≤ 2 ^ a * x := by exact_mod_cast h2
  unfold tauHat
  rw [div_le_iff₀ (lt_of_lt_of_le hsx hsq)]
  have hl0 : (0 : ℝ) ≤ lam S := by positivity
  calc (S : ℝ) * (lam S : ℝ) ^ 2 ≤ (2 ^ a * x) * ((a + 1) * lam x) ^ 2 := by gcongr
    _ = 2 ^ a * (a + 1) ^ 2 * ((x : ℝ) * (lam x : ℝ) ^ 2 / Real.sqrt (ell x)) * Real.sqrt (ell x) := by
        field_simp
    _ ≤ 2 ^ a * (a + 1) ^ 2 * ((x : ℝ) * (lam x : ℝ) ^ 2 / Real.sqrt (ell x)) * Real.sqrt (ell S) := by
        gcongr

/-! ### (c) -/

lemma ell_mul (x y : ℕ) : ell (x * y) ≤ ell x + ell y := by
  unfold ell
  refine Nat.clog_le_of_le_pow ?_
  have h1 := Nat.le_pow_clog (b := 2) (by norm_num) (x + 2)
  have h2 := Nat.le_pow_clog (b := 2) (by norm_num) (y + 2)
  calc x * y + 2 ≤ (x + 2) * (y + 2) := by nlinarith
    _ ≤ 2 ^ Nat.clog 2 (x + 2) * 2 ^ Nat.clog 2 (y + 2) := Nat.mul_le_mul h1 h2
    _ = _ := by rw [pow_add]

lemma tauHat_nd (n d : ℕ) (hd1 : 1 ≤ d) (hdn : d ≤ n) :
    tauHat (n * d) ≤ (n : ℝ) * d * ((lam n : ℝ) + 1) ^ 2 / Real.sqrt (ell n) := by
  have he : ell (n * d) ≤ 2 * ell n := by
    have := ell_mul n d; have := ell_mono hdn; omega
  have hl : lam (n * d) ≤ lam n + 1 := by
    unfold lam
    refine Nat.clog_le_of_le_pow ?_
    have h1 := Nat.le_pow_clog (b := 2) (by norm_num) (2 * ell n)
    rw [pow_succ]; omega
  have hge : ell n ≤ ell (n * d) := ell_mono (Nat.le_mul_of_pos_right n hd1)
  have hsx : 0 < Real.sqrt (ell n) := Real.sqrt_pos.2 (by have := ell_pos n; positivity)
  have hsq : Real.sqrt (ell n) ≤ Real.sqrt (ell (n * d)) := Real.sqrt_le_sqrt (by exact_mod_cast hge)
  unfold tauHat
  rw [div_le_div_iff₀ (lt_of_lt_of_le hsx hsq) hsx]
  have hlr : (lam (n * d) : ℝ) ≤ lam n + 1 := by exact_mod_cast hl
  push_cast
  calc (n : ℝ) * d * (lam (n * d) : ℝ) ^ 2 * Real.sqrt (ell n)
      ≤ (n : ℝ) * d * ((lam n : ℝ) + 1) ^ 2 * Real.sqrt (ell (n * d)) := by gcongr
    _ = _ := by ring

lemma nat_le_logb {k : ℕ} {y : ℝ} (hy : 0 < y) (h : (2 : ℝ) ^ k ≤ y) : (k : ℝ) ≤ logb 2 y := by
  rw [Real.le_logb_iff_rpow_le (by norm_num) hy, Real.rpow_natCast]; exact h

lemma logb_le_nat {k : ℕ} {y : ℝ} (hy : 0 < y) (h : y ≤ (2 : ℝ) ^ k) : logb 2 y ≤ k := by
  rw [Real.logb_le_iff_le_rpow (by norm_num) hy, Real.rpow_natCast]; exact h

lemma logb_le_ell (n : ℕ) (hn : 1 ≤ n) : logb 2 (n : ℝ) ≤ ell n := by
  refine logb_le_nat (by positivity) ?_
  have := Nat.le_pow_clog (b := 2) (by norm_num) (n + 2)
  have : (n : ℝ) ≤ ((2 ^ ell n : ℕ) : ℝ) := by unfold ell; exact_mod_cast (by omega : n ≤ 2 ^ Nat.clog 2 (n + 2))
  simpa using this

/-- `k - 1 ≤ log₂ y` for `2^{k-1} < y`, as reals. -/
lemma pred_le_logb {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (h : 2 ^ (k - 1) ≤ m) :
    (k : ℝ) - 1 ≤ logb 2 m := by
  have := nat_le_logb (k := k - 1) (y := m) (by positivity) (by exact_mod_cast h)
  rw [Nat.cast_sub hk] at this; simpa using this

lemma ell_le_logb (n : ℕ) (hn : 2 ≤ n) : (ell n : ℝ) ≤ logb 2 n + 2 := by
  have h1 := Nat.pow_pred_clog_lt_self 2 (x := n + 2) (by omega)
  rw [Nat.pred_eq_sub_one] at h1
  have h2 := pred_le_logb (k := ell n) (m := 2 * n) (ell_pos n) (by omega) (by unfold ell; omega)
  have h3 : logb 2 ((2 * n : ℕ) : ℝ) = 1 + logb 2 n := by
    push_cast; rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_self_eq_one (by norm_num)]
  linarith

lemma lam_le_logb (n : ℕ) : (lam n : ℝ) ≤ logb 2 (ell n) + 2 := by
  have he := ell_pos n
  have h1 := Nat.pow_pred_clog_lt_self 2 (x := 2 * ell n) (by omega)
  rw [Nat.pred_eq_sub_one] at h1
  have h2 := pred_le_logb (k := lam n) (m := 2 * ell n) (lam_pos n) (by omega) (by unfold lam; omega)
  have h3 : logb 2 ((2 * ell n : ℕ) : ℝ) = 1 + logb 2 (ell n) := by
    push_cast; rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_self_eq_one (by norm_num)]
  linarith

lemma clog_le_logb (p : ℕ) (hp : 2 ≤ p) : (Nat.clog 2 p : ℝ) ≤ logb 2 p + 1 := by
  have h1 := Nat.pow_pred_clog_lt_self 2 (x := p) (by omega)
  rw [Nat.pred_eq_sub_one] at h1
  have h2 := pred_le_logb (k := Nat.clog 2 p) (m := p) (Nat.clog_pos (by norm_num) (by omega))
    (by omega) h1.le
  linarith

theorem part_c : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ N0 : ℕ, ∀ n p : ℕ, N0 ≤ n → 2 ≤ p → p ≤ n →
    Real.logb 2 p ≤ δ * Real.sqrt (Real.logb 2 n) / (Real.logb 2 (Real.logb 2 n)) ^ 2 →
    tauHat (n * Nat.clog 2 p) ≤ ε * n := by
  intro ε hε
  set c := Real.sqrt (ε / 8) * Real.log 2 with hc
  have hcpos : 0 < c := by rw [hc]; have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity
  have hlo := (isLittleO_log_rpow_atTop (r := 1 / 4) (by norm_num)).def hcpos
  obtain ⟨L0, hL0⟩ := eventually_atTop.1 hlo
  refine ⟨ε / 8, by positivity, ⌈(2 : ℝ) ^ (max L0 16)⌉₊ + 2, fun n p hn hp hpn hlog => ?_⟩
  have hn2 : 2 ≤ n := by omega
  have hnr : (2 : ℝ) ^ (max L0 16) ≤ n := by
    have := Nat.le_ceil ((2 : ℝ) ^ (max L0 16))
    have h' : ((⌈(2 : ℝ) ^ (max L0 16)⌉₊ : ℕ) : ℝ) ≤ n := by exact_mod_cast (by omega : ⌈(2 : ℝ) ^ (max L0 16)⌉₊ ≤ n)
    linarith
  set L := logb 2 (n : ℝ) with hLdef
  have hL : max L0 16 ≤ L := by
    rw [hLdef, Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]; exact hnr
  have hL16 : 16 ≤ L := le_trans (le_max_right _ _) hL
  have hLpos : 0 < L := by linarith
  set LL := logb 2 L with hLLdef
  have hLL4 : 4 ≤ LL := by
    rw [hLLdef, Real.le_logb_iff_rpow_le (by norm_num) hLpos]; norm_num; linarith
  -- the bound on τ̂
  set d := Nat.clog 2 p with hd
  have hd1 : 1 ≤ d := Nat.clog_pos (by norm_num) (by omega)
  have hdn : d ≤ n := by
    calc d ≤ Nat.clog 2 n := Nat.clog_mono_right _ hpn
      _ ≤ n := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self).le
  have hT := tauHat_nd n d hd1 hdn
  have hell := logb_le_ell n (by omega)
  have hell2 := ell_le_logb n hn2
  have hlam := lam_le_logb n
  have hellpos : (0 : ℝ) < ell n := by have := ell_pos n; positivity
  have hlog1 : logb 2 (ell n : ℝ) ≤ logb 2 (L + 2) :=
    Real.logb_le_logb_of_le (by norm_num) hellpos hell2
  have hlog2 : logb 2 (L + 2) ≤ 1 + LL := by
    have : logb 2 (2 * L) = 1 + LL := by
      rw [Real.logb_mul (by norm_num) hLpos.ne', Real.logb_self_eq_one (by norm_num)]
    rw [← this]
    exact Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)
  have hlamLL : (lam n : ℝ) + 1 ≤ 2 * LL := by linarith
  have hlam0 : (0 : ℝ) ≤ (lam n : ℝ) + 1 := by positivity
  have hdlog := clog_le_logb p hp
  have hsL : Real.sqrt L ≤ Real.sqrt (ell n) := Real.sqrt_le_sqrt hell
  have hsLpos : 0 < Real.sqrt L := Real.sqrt_pos.2 hLpos
  have hLLpos : 0 < LL := by linarith
  have hdd : (d : ℝ) ≤ ε / 8 * Real.sqrt L / LL ^ 2 + 1 := by linarith
  -- the little-o bound
  have hlogL := hL0 L (le_trans (le_max_left _ _) hL)
  have hLL2 : 4 * LL ^ 2 ≤ ε / 2 * Real.sqrt L := by
    have hl2 : Real.log 2 > 0 := Real.log_pos (by norm_num)
    have e1 : LL = Real.log L / Real.log 2 := by rw [hLLdef, Real.logb]
    have hlogLpos : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
    rw [Real.norm_of_nonneg hlogLpos, Real.norm_of_nonneg (by positivity)] at hlogL
    have e2 : (L ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt L := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le, Real.sqrt_eq_rpow]; norm_num
    have h3 : Real.log L ^ 2 ≤ c ^ 2 * Real.sqrt L := by
      rw [← e2, ← mul_pow]; exact pow_le_pow_left₀ hlogLpos hlogL 2
    have h4 : c ^ 2 = ε / 8 * Real.log 2 ^ 2 := by
      rw [hc, mul_pow, Real.sq_sqrt (by positivity)]
    rw [h4] at h3
    have e3 : LL ^ 2 = Real.log L ^ 2 / Real.log 2 ^ 2 := by rw [e1, div_pow]
    rw [e3]
    have : Real.log L ^ 2 / Real.log 2 ^ 2 ≤ ε / 8 * Real.sqrt L := by
      rw [div_le_iff₀ (by positivity)]; linarith
    linarith
  calc tauHat (n * d) ≤ (n : ℝ) * d * ((lam n : ℝ) + 1) ^ 2 / Real.sqrt (ell n) := hT
    _ ≤ (n : ℝ) * d * ((lam n : ℝ) + 1) ^ 2 / Real.sqrt L := by gcongr
    _ ≤ (n : ℝ) * (ε / 8 * Real.sqrt L / LL ^ 2 + 1) * (2 * LL) ^ 2 / Real.sqrt L := by gcongr
    _ = n * (ε / 2 + 4 * LL ^ 2 / Real.sqrt L) := by field_simp; ring
    _ ≤ n * (ε / 2 + ε / 2) := by
        have : 4 * LL ^ 2 / Real.sqrt L ≤ ε / 2 := by rw [div_le_iff₀ hsLpos]; linarith
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = ε * n := by ring

/-- **cor:directed-multiway-cuts**, exponent arithmetic. -/
theorem corDirectedMultiwayCutsExpM : CorDirectedMultiwayCutsExpM := by
  refine ⟨⟨2 ^ 3 * (3 + 1) ^ 2, by norm_num, fun n d hn hd => ?_⟩, fun d hd => ⟨2 ^ d * (d + 1) ^ 2,
    by positivity, fun n => ?_⟩, part_c⟩
  · have h := tauHat_le_mul 3 (n * d) ((3 + 2 * d) * n) (by nlinarith) (by nlinarith)
    have := tauHat_nonneg (n * d)
    push_cast at h ⊢
    nlinarith
  · have h := tauHat_le_mul d n (n * d) (Nat.le_mul_of_pos_right n hd)
      (by rw [mul_comm]; exact Nat.mul_le_mul_right n (Nat.lt_two_pow_self).le)
    have := tauHat_nonneg n
    push_cast at h ⊢
    exact h.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

end PaperII.Batch4.Proofs.DirectedMultiwayCutsExp

#print axioms PaperII.Batch4.Proofs.DirectedMultiwayCutsExp.corDirectedMultiwayCutsExpM
