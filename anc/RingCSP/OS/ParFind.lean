module

public import RingCSP.OS.Defs

@[expose] public section

namespace RingCSP.OS

open RingCSPSpecOaiSparsify

/-- `geo j x + 1 ≤ x ^ j` for `x ≥ 2`. -/
theorem ParFind_geo_le (j x : ℕ) (hx : 2 ≤ x) : geo j x + 1 ≤ x ^ j := by
  induction j with
  | zero => simp [geo]
  | succ j ih =>
    have h1 : x ^ j * 2 ≤ x ^ j * x := Nat.mul_le_mul_left _ hx
    rw [geo, pow_succ]
    nlinarith [ih, h1]

/-- `Γ = 4 Σ_{j<k-1} 3^j < 4^k` for `k ≥ 1`. -/
theorem ParFind_Gam_lt (m : ℕ) : Gam (m + 1) < 4 ^ (m + 1) := by
  have h := ParFind_geo_le m 3 (by norm_num)
  have h2 : 3 ^ m ≤ 4 ^ m := Nat.pow_le_pow_left (by norm_num) m
  simp only [Gam, Nat.add_sub_cancel]
  rw [pow_succ]
  nlinarith [h, h2]

/-- `C M · M < 2^{(t+2) k}` for `M = 2^t`, `k = m + 1`. -/
theorem ParFind_Cc_lt (m t : ℕ) : Cc (m + 1) (2 ^ t) * 2 ^ t < 2 ^ ((t + 2) * (m + 1)) := by
  have hM : 1 ≤ 2 ^ t := Nat.one_le_two_pow
  have h1 := ParFind_geo_le m (3 * 2 ^ t) (by linarith)
  have h2 : (3 * 2 ^ t) ^ m ≤ (4 * 2 ^ t) ^ m := Nat.pow_le_pow_left (by linarith) m
  have h5 : 4 * 2 ^ t = 2 ^ (t + 2) := by rw [pow_add]; ring
  have h4 : 2 ^ ((t + 2) * (m + 1)) = (4 * 2 ^ t) ^ (m + 1) := by
    rw [h5, ← pow_mul]
  have hGX : geo m (3 * 2 ^ t) < (4 * 2 ^ t) ^ m := by omega
  have hGM : geo m (3 * 2 ^ t) * 2 ^ t < (4 * 2 ^ t) ^ m * 2 ^ t :=
    Nat.mul_lt_mul_of_pos_right hGX (by omega)
  rw [h4]
  simp only [Cc, Nat.add_sub_cancel]
  rw [pow_succ]
  nlinarith [hGM]

theorem ParFind_size_CM (m t : ℕ) :
    Nat.size (Cc (m + 1) (2 ^ t) * 2 ^ t) ≤ (t + 2) * (m + 1) :=
  Nat.size_le.mpr (ParFind_Cc_lt m t)

/-- The numerical inequality behind the witness. -/
theorem ParFind_arith (s K : ℕ) (hK : 1 ≤ K) :
    4 ^ K * ((2 * s + 4 * K + 8 + 2) * K) + 2 ≤ 2 ^ s * 2 ^ (4 * K + 8) := by
  have hA : s < 2 ^ s := Nat.lt_two_pow_self
  have hA1 : 1 ≤ 2 ^ s := Nat.one_le_two_pow
  have hKY : K < 2 ^ K := Nat.lt_two_pow_self
  have hQ1 : 1 ≤ 4 ^ K := Nat.one_le_pow _ _ (by norm_num)
  have hX : (4 : ℕ) ^ K = 2 ^ K * 2 ^ K := by rw [← mul_pow]; norm_num
  have hK2 : K * K < 4 ^ K := by rw [hX]; nlinarith [hKY]
  have hK3 : K ≤ K * K := Nat.le_mul_self K
  have h16 : (2 : ℕ) ^ (4 * K + 8) = 256 * (4 ^ K * 4 ^ K) := by
    have e1 : (4 : ℕ) ^ K * 4 ^ K = 16 ^ K := by rw [← mul_pow]; norm_num
    have e2 : (2 : ℕ) ^ (4 * K) = 16 ^ K := by rw [pow_mul]; norm_num
    rw [pow_add, e2, ← e1]
    ring
  have hs : 2 * s + 4 * K + 8 + 2 ≤ (4 * K + 12) * 2 ^ s := by nlinarith [hA1, hA]
  have hQ : 4 ^ K * (4 * K + 12) * K + 2 ≤ 256 * (4 ^ K * 4 ^ K) := by
    have a1 : 4 ^ K * (K * K) ≤ 4 ^ K * 4 ^ K := Nat.mul_le_mul_left _ hK2.le
    have a2 : 4 ^ K * K ≤ 4 ^ K * (K * K) := Nat.mul_le_mul_left _ hK3
    have a3 : 1 * 1 ≤ 4 ^ K * 4 ^ K := Nat.mul_le_mul hQ1 hQ1
    nlinarith [a1, a2, a3]
  have hmain : 4 ^ K * ((2 * s + 4 * K + 8 + 2) * K) ≤ 2 ^ s * (4 ^ K * (4 * K + 12) * K) := by
    have h := Nat.mul_le_mul_right K hs
    have h' := Nat.mul_le_mul_left (4 ^ K) h
    calc _ ≤ 4 ^ K * (((4 * K + 12) * 2 ^ s) * K) := h'
      _ = 2 ^ s * (4 ^ K * (4 * K + 12) * K) := by ring
  have hfin : 2 ^ s * (4 ^ K * (4 * K + 12) * K + 2) ≤ 2 ^ s * (256 * (4 ^ K * 4 ^ K)) :=
    Nat.mul_le_mul_left _ hQ
  have h2 : 2 ≤ 2 * 2 ^ s := by linarith
  rw [h16]
  nlinarith [hmain, hfin, h2]

/-- The witness `t₀ = 2 size q + 4k + 8` passes the test. -/
theorem ParFind_witness (k p q : ℕ) (hk : 2 ≤ k) (hp : 1 ≤ p) :
    okT k p q (2 ^ (2 * Nat.size q + 4 * k + 8)) = true := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  unfold okT
  rw [decide_eq_true_iff]
  have hS := ParFind_size_CM m (2 * Nat.size q + 4 * (m + 1) + 8)
  have hG := ParFind_Gam_lt m
  have hq : q < 2 ^ Nat.size q := Nat.lt_size_self q
  have hA := ParFind_arith (Nat.size q) (m + 1) (by omega)
  have h1 : Gam (m + 1) * (Cc (m + 1) (2 ^ (2 * Nat.size q + 4 * (m + 1) + 8)) *
      2 ^ (2 * Nat.size q + 4 * (m + 1) + 8)).size + 2
      ≤ 4 ^ (m + 1) * ((2 * Nat.size q + 4 * (m + 1) + 8 + 2) * (m + 1)) + 2 :=
    Nat.add_le_add_right (Nat.mul_le_mul hG.le hS) 2
  have h2 : q * (Gam (m + 1) * (Cc (m + 1) (2 ^ (2 * Nat.size q + 4 * (m + 1) + 8)) *
      2 ^ (2 * Nat.size q + 4 * (m + 1) + 8)).size + 2)
      ≤ 2 ^ Nat.size q * (4 ^ (m + 1) * ((2 * Nat.size q + 4 * (m + 1) + 8 + 2) * (m + 1)) + 2) :=
    Nat.mul_le_mul hq.le h1
  have h3 : 2 ^ Nat.size q * (4 ^ (m + 1) * ((2 * Nat.size q + 4 * (m + 1) + 8 + 2) * (m + 1)) + 2)
      ≤ 2 ^ Nat.size q * (2 ^ Nat.size q * 2 ^ (4 * (m + 1) + 8)) :=
    Nat.mul_le_mul_left _ hA
  have h4 : 2 ^ Nat.size q * (2 ^ Nat.size q * 2 ^ (4 * (m + 1) + 8))
      = 2 ^ (2 * Nat.size q + 4 * (m + 1) + 8) := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  have h5 : 2 ^ (2 * Nat.size q + 4 * (m + 1) + 8) ≤ p * 2 ^ (2 * Nat.size q + 4 * (m + 1) + 8) :=
    Nat.le_mul_of_pos_left _ hp
  exact h2.trans (h3.trans (h4.le.trans h5))

theorem parM_spec {k p q : ℕ} (hk : 2 ≤ k) (hp : 1 ≤ p) (hpq : p ≤ q) :
    2 ≤ parM k p q ∧ okT k p q (parM k p q) = true := by
  have hL : (tBL k q).length = 2 * Nat.size q + 8 * k + 8 := by
    simp [tBL, Nat.size_eq_bits_len]; ring
  have hmem : 2 * Nat.size q + 4 * k + 8 ∈ List.range (tBL k q).length :=
    List.mem_range.mpr (by rw [hL]; omega)
  have hpred : (decide (1 ≤ 2 * Nat.size q + 4 * k + 8) &&
      okT k p q (candM k q (2 * Nat.size q + 4 * k + 8))) = true := by
    have hc : candM k q (2 * Nat.size q + 4 * k + 8) = 2 ^ (2 * Nat.size q + 4 * k + 8) := by
      unfold candM
      rw [min_eq_left (by rw [hL]; omega)]
    rw [hc, Bool.and_eq_true, decide_eq_true_iff]
    exact ⟨by omega, ParFind_witness k p q hk hp⟩
  have hsome : (List.find? (fun t => decide (1 ≤ t) && okT k p q (candM k q t))
      (List.range (tBL k q).length)).isSome = true :=
    List.find?_isSome.mpr ⟨_, hmem, hpred⟩
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp hsome
  have ht' := List.find?_some ht
  rw [Bool.and_eq_true, decide_eq_true_iff] at ht'
  have hpar : parM k p q = candM k q t := by
    unfold parM
    rw [ht]
    rfl
  have htL : t < (tBL k q).length := List.mem_range.mp (List.mem_of_find?_eq_some ht)
  have hc : candM k q t = 2 ^ t := by
    unfold candM
    rw [min_eq_left htL.le]
  rw [hpar]
  refine ⟨?_, ?_⟩
  · rw [hc]
    have : 2 ^ 1 ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) ht'.1
    simpa using this
  · exact ht'.2

theorem parM_min {k p q : ℕ} (hk : 2 ≤ k) (hp : 1 ≤ p) (hpq : p ≤ q) :
    parM k p q = 2 ∨ (4 ≤ parM k p q ∧ 2 ∣ parM k p q ∧ okT k p q (parM k p q / 2) = false) := by
  unfold parM
  cases hf : List.find? (fun t => decide (1 ≤ t) && okT k p q (candM k q t))
      (List.range (tBL k q).length) with
  | none => left; rfl
  | some t =>
    have ht' := List.find?_some hf
    rw [Bool.and_eq_true, decide_eq_true_iff] at ht'
    have htL : t < (tBL k q).length := List.mem_range.mp (List.mem_of_find?_eq_some hf)
    have hpar : (Option.map (candM k q) (some t)).getD 2 = 2 ^ t := by
      simp only [Option.map_some, Option.getD_some]
      unfold candM
      rw [min_eq_left htL.le]
    rw [hpar]
    rcases Nat.lt_or_ge t 2 with h2 | h2
    · left
      have ht1 : t = 1 := by omega
      subst ht1
      norm_num
    · right
      obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
      have hu1 : 1 ≤ u := by omega
      have hpow : (4 : ℕ) ≤ 2 ^ (u + 1) := by
        have : 2 ^ 2 ≤ 2 ^ (u + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        simpa using this
      have hdiv : 2 ^ (u + 1) / 2 = 2 ^ u := by
        rw [pow_succ, Nat.mul_div_cancel _ (by norm_num)]
      refine ⟨hpow, dvd_pow_self 2 (by omega), ?_⟩
      rw [hdiv]
      -- minimality of the first success: the earlier exponent `u` fails the test
      have hpairs : List.Pairwise (· < ·) (List.range (tBL k q).length) :=
        List.pairwise_lt_range
      obtain ⟨as, bs, heq, hall⟩ := (List.find?_eq_some_iff_append.mp hf).2
      have hu : u ∈ as ++ (u + 1) :: bs := by
        rw [← heq, List.mem_range]
        omega
      rw [heq] at hpairs
      rcases List.mem_append.mp hu with hua | hub
      · have hu1' : decide (1 ≤ u) = true := decide_eq_true hu1
        have hok : okT k p q (candM k q u) = false := by
          have h := hall u hua
          simp only [hu1', Bool.true_and] at h
          cases hb : okT k p q (candM k q u)
          · rfl
          · rw [hb] at h
            simp at h
        have hcu : candM k q u = 2 ^ u := by
          unfold candM
          rw [min_eq_left (by omega)]
        rw [hcu] at hok
        exact hok
      · rcases List.mem_cons.mp hub with h | h
        · omega
        · exfalso
          have := (List.pairwise_cons.mp (List.pairwise_append.mp hpairs).2.1).1 u h
          omega

end RingCSP.OS
