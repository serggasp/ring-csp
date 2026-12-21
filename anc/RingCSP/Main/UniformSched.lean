module

public import RingCSP.Main.MainDefs
public import ToTuring.Lib.Unary
public import ToTuring.Lib.Nat2
public import ToTuring.Lib.Nat1b

@[expose] public section

namespace RingCSP.Main

open Groundwork UniformInK

private theorem schU_log_le_size (m : ℕ) : Nat.log 2 m ≤ Nat.size m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have h1 : 2 ^ Nat.log 2 m ≤ m := Nat.pow_log_le_self 2 hm.ne'
    have h2 : Nat.log 2 m < Nat.size m := Nat.lt_size.mpr h1
    omega

/-- **K07a.** -/
theorem schU_ge (k n : ℕ) : s0U k ≤ schU k n := by
  unfold schU
  exact le_max_left _ _

/-- **K07a.** -/
theorem schU_le (k n : ℕ) : schU k n ≤ s0U k + n := by
  unfold schU
  apply max_le
  · omega
  · have h1 : Nat.log 2 (Nat.log 2 n) / (1000 * k) ≤ Nat.log 2 (Nat.log 2 n) :=
      Nat.div_le_self _ _
    have h2 : Nat.log 2 (Nat.log 2 n) ≤ n :=
      le_trans (Nat.log_le_self 2 _) (Nat.log_le_self 2 n)
    omega

/-- **K07a.** -/
theorem schU_unary (k : ℕ) : Unary (schU k) := by
  have hb : PolyT (fun n : ℕ => Nat.bits n) := by fun_prop
  have hsize : Unary (fun n : ℕ => Nat.size n) := by
    rw [show (fun n : ℕ => Nat.size n) = fun n => (Nat.bits n).length from
      funext fun n => (Nat.size_eq_bits_len n).symm]
    exact Unary.of_length hb
  have hsize' : Unary (fun n : ℕ => s0U k + Nat.size n) :=
    Unary.add (Unary.const _) hsize
  have hl : PolyT fun n : ℕ => Nat.log 2 (Nat.log 2 n) := by
    have h : PolyT fun n : ℕ => Nat.log2 (Nat.log2 n) := by fun_prop
    simpa only [Nat.log2_eq_log_two] using h
  refine Unary.of_le hsize' ?_ ?_
  · unfold schU
    exact PolyT.max' (f := fun _ : ℕ => s0U k)
      (g := fun n : ℕ => Nat.log 2 (Nat.log 2 n) / (1000 * k))
      (PolyT.const _)
      (PolyT.div (f := fun n : ℕ => Nat.log 2 (Nat.log 2 n)) (g := fun _ : ℕ => 1000 * k)
        hl (PolyT.const _))
  · intro c
    unfold schU
    apply max_le
    · exact Nat.le_add_right _ _
    · have h1 : Nat.log 2 (Nat.log 2 c) / (1000 * k) ≤ Nat.log 2 (Nat.log 2 c) :=
        Nat.div_le_self _ _
      have h2 : Nat.log 2 (Nat.log 2 c) ≤ Nat.size c :=
        le_trans (Nat.log_le_self 2 _) (schU_log_le_size c)
      omega

/-- **K07a.** The clause factor of the leaves grows at most linearly (in fact like `log n`). -/
theorem gammaU_le (k n : ℕ) (hk : 1 ≤ k) :
    2 ^ betaU k (schU k n) ≤ 2 ^ betaU k (s0U k) * (n + 1) := by
  have hpow : 2 ^ Nat.log 2 (Nat.log 2 n) ≤ n + 1 := by
    rcases Nat.eq_zero_or_pos (Nat.log 2 n) with h | h
    · rw [h]; simp
    · have h1 := Nat.pow_log_le_self 2 (show Nat.log 2 n ≠ 0 by omega)
      have h2 := Nat.log_le_self 2 n
      omega
  have h34 : 2 ^ (34 * k) ≤ 2 ^ betaU k (s0U k) := by
    apply Nat.pow_le_pow_right (by norm_num)
    have e : betaU k (s0U k) = 8 * k * s0U k + 34 * k := by unfold betaU; ring
    rw [e]
    exact Nat.le_add_left _ _
  unfold schU
  rcases le_total (s0U k) (Nat.log 2 (Nat.log 2 n) / (1000 * k)) with h | h
  · rw [max_eq_right h]
    have h8 : 8 * k ≤ 1000 * k := by omega
    have hq : 8 * k * (Nat.log 2 (Nat.log 2 n) / (1000 * k)) ≤ Nat.log 2 (Nat.log 2 n) :=
      le_trans (Nat.mul_le_mul_right _ h8) (Nat.mul_div_le _ _)
    have hexp : betaU k (Nat.log 2 (Nat.log 2 n) / (1000 * k))
        = 8 * k * (Nat.log 2 (Nat.log 2 n) / (1000 * k)) + 34 * k := by
      unfold betaU; ring
    rw [hexp, pow_add]
    calc 2 ^ (8 * k * (Nat.log 2 (Nat.log 2 n) / (1000 * k))) * 2 ^ (34 * k)
        ≤ (n + 1) * 2 ^ (34 * k) :=
          Nat.mul_le_mul_right _ (le_trans (Nat.pow_le_pow_right (by norm_num) hq) hpow)
      _ = 2 ^ (34 * k) * (n + 1) := mul_comm _ _
      _ ≤ 2 ^ betaU k (s0U k) * (n + 1) := Nat.mul_le_mul_right _ h34
  · rw [max_eq_left h]
    exact le_mul_of_one_le_right (Nat.zero_le _) (by omega)

end RingCSP.Main
