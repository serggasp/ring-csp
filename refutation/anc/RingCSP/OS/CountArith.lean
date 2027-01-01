module

public import RingCSP.OS.Abs

@[expose] public section

namespace RingCSP.OS

open RingCSPSpecOaiSparsify

theorem count_arith (k M n p q : ℕ) (hk : 2 ≤ k) (hM : 2 ≤ M) (hp : 1 ≤ p) (hpq : p ≤ q)
    (hok : q * (Gam k * Nat.size (Cc k M * M) + 2) ≤ p * M) :
    ((Cc k M * M : ℕ) : ℝ) ^ (Gam k * n / M) * (1 + 1 / ((Cc k M * M : ℕ) : ℝ)) ^ (Cc k M * n) ≤
      (2 : ℝ) ^ ((p : ℝ) / q * n) := by
  have hC1 : 1 ≤ Cc k M := by
    obtain ⟨j, hj⟩ : ∃ j, k - 1 = j + 1 := ⟨k - 2, by omega⟩
    have hx : 1 ≤ (3 * M) ^ j := Nat.one_le_pow _ _ (by omega)
    have hg : geo (k - 1) (3 * M) = geo j (3 * M) + (3 * M) ^ j := by
      rw [hj]; rfl
    unfold Cc
    omega
  have hCpos : (0:ℝ) < (Cc k M : ℝ) := by exact_mod_cast (by omega : 0 < Cc k M)
  have hMpos : (0:ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hq0 : 0 < q := by omega
  have hqpos : (0:ℝ) < (q : ℝ) := by exact_mod_cast hq0
  set t : ℕ := Cc k M * M with ht
  have ht_eq : (t : ℝ) = (Cc k M : ℝ) * (M : ℝ) := by rw [ht]; push_cast; ring
  have htpos : (0:ℝ) < (t : ℝ) := by rw [ht_eq]; exact mul_pos hCpos hMpos
  have hts : t < 2 ^ Nat.size t := Nat.lt_size_self t
  have htsR : (t : ℝ) ≤ (2 : ℝ) ^ (Nat.size t) := by exact_mod_cast hts.le
  -- the factor `t^A`
  have hA : (t : ℝ) ^ (Gam k * n / M) ≤
      (2 : ℝ) ^ ((Gam k : ℝ) * (Nat.size t : ℝ) * n / M) := by
    have h1 : (t : ℝ) ^ (Gam k * n / M) ≤ ((2 : ℝ) ^ (Nat.size t)) ^ (Gam k * n / M) :=
      pow_le_pow_left₀ htpos.le htsR _
    have h2 : ((2 : ℝ) ^ (Nat.size t)) ^ (Gam k * n / M) =
        (2 : ℝ) ^ ((Nat.size t * (Gam k * n / M) : ℕ) : ℝ) := by
      rw [Real.rpow_natCast, ← pow_mul]
    have he : ((Gam k * n / M : ℕ) : ℝ) ≤ (Gam k : ℝ) * n / M := by
      have := Nat.cast_div_le (α := ℝ) (m := Gam k * n) (n := M)
      push_cast at this
      exact this
    have h3 : ((Nat.size t * (Gam k * n / M) : ℕ) : ℝ) ≤
        (Gam k : ℝ) * (Nat.size t : ℝ) * n / M := by
      push_cast
      have hs : (0:ℝ) ≤ (Nat.size t : ℝ) := by positivity
      calc (Nat.size t : ℝ) * ((Gam k * n / M : ℕ) : ℝ)
          ≤ (Nat.size t : ℝ) * ((Gam k : ℝ) * n / M) := mul_le_mul_of_nonneg_left he hs
        _ = (Gam k : ℝ) * (Nat.size t : ℝ) * n / M := by ring
    calc (t : ℝ) ^ (Gam k * n / M)
        ≤ ((2 : ℝ) ^ (Nat.size t)) ^ (Gam k * n / M) := h1
      _ = (2 : ℝ) ^ ((Nat.size t * (Gam k * n / M) : ℕ) : ℝ) := h2
      _ ≤ (2 : ℝ) ^ ((Gam k : ℝ) * (Nat.size t : ℝ) * n / M) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) h3
  -- the factor `(1 + 1/t)^{C n} ≤ 2^{2n/M}`
  have hB : (1 + 1 / (t : ℝ)) ^ (Cc k M * n) ≤ (2 : ℝ) ^ ((2 : ℝ) * n / M) := by
    have h1 : (1 + 1 / (t : ℝ)) ≤ Real.exp (1 / (t : ℝ)) := by
      linarith [Real.add_one_le_exp (1 / (t : ℝ))]
    have h2 : (1 + 1 / (t : ℝ)) ^ (Cc k M * n) ≤ (Real.exp (1 / (t : ℝ))) ^ (Cc k M * n) :=
      pow_le_pow_left₀ (by positivity) h1 _
    have h3 : (Real.exp (1 / (t : ℝ))) ^ (Cc k M * n) = Real.exp ((n : ℝ) / M) := by
      rw [← Real.exp_nat_mul]
      congr 1
      rw [ht_eq]
      push_cast
      field_simp
    have hx : (0:ℝ) ≤ (n : ℝ) / M := by positivity
    have h4 : Real.exp ((n : ℝ) / M) ≤ (2 : ℝ) ^ ((2 : ℝ) * n / M) := by
      have e1 : Real.exp ((n : ℝ) / M) = Real.exp 1 ^ ((n : ℝ) / M) :=
        (Real.exp_one_rpow _).symm
      have h5 : Real.exp 1 ^ ((n : ℝ) / M) ≤ (4 : ℝ) ^ ((n : ℝ) / M) :=
        Real.rpow_le_rpow (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) hx
      have h6 : (4 : ℝ) ^ ((n : ℝ) / M) = (2 : ℝ) ^ ((2 : ℝ) * n / M) := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
        congr 1
        ring
      rw [e1]
      exact h5.trans h6.le
    exact h2.trans (h3 ▸ h4)
  -- combine and compare exponents
  have hmul := mul_le_mul hA hB (by positivity) (by positivity)
  rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)] at hmul
  have hkey : ((Gam k : ℝ) * (Nat.size t : ℝ) + 2) / M ≤ (p : ℝ) / q := by
    rw [div_le_div_iff₀ hMpos hqpos]
    have h := (by exact_mod_cast hok : ((q * (Gam k * Nat.size t + 2) : ℕ) : ℝ) ≤
      ((p * M : ℕ) : ℝ))
    push_cast at h
    linarith
  have hexp : (Gam k : ℝ) * (Nat.size t : ℝ) * n / M + (2 : ℝ) * n / M =
      (((Gam k : ℝ) * (Nat.size t : ℝ) + 2) / M) * n := by
    ring
  rw [hexp] at hmul
  refine hmul.trans ?_
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonneg_right hkey (by positivity))

end RingCSP.OS
