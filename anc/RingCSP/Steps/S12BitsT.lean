module

public import RingCSP.Steps.BitsDefs
public import RingCSP.Rcsp.PcB3Coord
public import RingCSP.Rcsp.PcB2Basis

@[expose] public section

namespace RingCSP.Steps

open Finset MvPolynomial RingCSPSpecSteps RingCSP.Rcsp RingCSP.Rcsp.Pc

/-- `ℓ¹` seminorm: subadditivity. -/
private theorem FILE_el1_add (E : ℕ) (a b : V) : el1 E (a + b) ≤ el1 E a + el1 E b := by
  unfold el1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun β _ => ?_
  rw [map_add]
  exact abs_add_le _ _

/-- `ℓ¹` seminorm: homogeneity. -/
private theorem FILE_el1_smul (E : ℕ) (c : ℚ) (a : V) : el1 E (c • a) = |c| * el1 E a := by
  unfold el1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [map_smul, smul_eq_mul, abs_mul]

private theorem FILE_el1_sub (E : ℕ) (a b : V) : el1 E (a - b) ≤ el1 E a + el1 E b := by
  have h : a - b = a + (-1 : ℚ) • b := by rw [neg_one_smul, sub_eq_add_neg]
  rw [h]
  refine (FILE_el1_add E a _).trans ?_
  rw [FILE_el1_smul]
  simp

private theorem FILE_el1_sum {ι : Type*} (E : ℕ) (s : Finset ι) (f : ι → V) :
    el1 E (∑ i ∈ s, f i) ≤ ∑ i ∈ s, el1 E (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [el1]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (FILE_el1_add E _ _).trans (add_le_add_right ih _)

/-- The partition `m ::ₘ ν` for `m > 0`. -/
private def FILE_cons {m E : ℕ} (hm : 0 < m) (ν : Nat.Partition E) : Nat.Partition (m + E) where
  parts := m ::ₘ ν.parts
  parts_pos := by
    intro i hi
    rcases Multiset.mem_cons.1 hi with rfl | hi
    · exact hm
    · exact ν.parts_pos hi
  parts_sum := by
    rw [Multiset.sum_cons, ν.parts_sum]

private theorem FILE_eP_cons {m E : ℕ} (hm : 0 < m) (ν : Nat.Partition E) :
    eP (FILE_cons hm ν) = eN m * eP ν := by
  unfold eP eM
  show (((m ::ₘ ν.parts).map eN).prod) = eN m * ((ν.parts.map eN).prod)
  rw [Multiset.map_cons, Multiset.prod_cons]

/-- Multiplying by `e_m` (`m > 0`) does not increase the `ℓ¹` norm of coordinates. -/
private theorem FILE_el1_eN_mul {m E : ℕ} (hm : 0 < m) (q : V) (hq : q ∈ VE E) :
    el1 (m + E) (eN m * q) ≤ el1 E q := by
  have hprod : eN m * q = ∑ ν : Nat.Partition E, coordE E ν q • eP (FILE_cons hm ν) := by
    conv_lhs => rw [coordE_expand E q hq]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [FILE_eP_cons, mul_smul_comm]
  have hcoord : ∀ μ : Nat.Partition (m + E),
      coordE (m + E) μ (∑ ν : Nat.Partition E, coordE E ν q • eP (FILE_cons hm ν)) =
        ∑ ν : Nat.Partition E, coordE E ν q * (if FILE_cons hm ν = μ then 1 else 0) := by
    intro μ
    rw [map_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [map_smul, coordE_eP, smul_eq_mul]
  unfold el1
  rw [hprod]
  calc ∑ μ : Nat.Partition (m + E),
        |coordE (m + E) μ (∑ ν : Nat.Partition E, coordE E ν q • eP (FILE_cons hm ν))|
      = ∑ μ : Nat.Partition (m + E),
          |∑ ν : Nat.Partition E, coordE E ν q * (if FILE_cons hm ν = μ then 1 else 0)| := by
        simp only [hcoord]
    _ ≤ ∑ μ : Nat.Partition (m + E), ∑ ν : Nat.Partition E,
          |coordE E ν q| * (if FILE_cons hm ν = μ then 1 else 0) := by
        refine Finset.sum_le_sum fun μ _ => ?_
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun ν _ => ?_))
        split_ifs <;> simp
    _ = ∑ ν : Nat.Partition E, |coordE E ν q| := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ν _ => ?_
        rw [← Finset.mul_sum]
        simp

/-- `e_m ≤ 1` in `ℓ¹` for `m > 0` (it is a single basis vector). -/
private theorem FILE_el1_eN {m : ℕ} (hm : 0 < m) : el1 m (eN m) ≤ 1 := by
  let ρ : Nat.Partition m :=
    ⟨{m}, fun {i} hi => by rw [Multiset.mem_singleton] at hi; omega, by simp⟩
  have hρ : eN m = eP ρ := by
    unfold eP eM
    show eN m = ((({m} : Multiset ℕ)).map eN).prod
    simp
  rw [hρ]
  unfold el1
  simp only [coordE_eP]
  have habs : ∀ x : Nat.Partition m, |(if ρ = x then (1 : ℚ) else 0)| =
      (if ρ = x then 1 else 0) := fun x => by split_ifs <;> simp
  simp only [habs]
  simp

private theorem FILE_t_mem (i : ℕ) : t (i + 1) ∈ VE (i + 1) := by
  rw [VE, mem_weightedHomogeneousSubmodule]
  unfold t
  simp only [Nat.add_sub_cancel]
  exact isWeightedHomogeneous_X ℚ wt i

/-- Newton's identity `k e_k = ∑_{j=1}^{k} (-1)^{j-1} t_j e_{k-j}` (in the form of `eN_succ`). -/
private theorem FILE_newton (n : ℕ) :
    ((n : ℚ) + 1) • eN (n + 1) =
      ∑ i ∈ Finset.range (n + 1), ((-1 : ℚ) ^ i) • (t (i + 1) * eN (n - i)) := by
  rw [eN_succ, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
  exact Fin.sum_univ_eq_sum_range (fun i => ((-1 : ℚ) ^ i) • (t (i + 1) * eN (n - i))) (n + 1)

/-- Solving Newton's identity for `t_{n+1}`. -/
private theorem FILE_t_rec (n : ℕ) :
    t (n + 1) = ((-1 : ℚ) ^ n) • (((n : ℚ) + 1) • eN (n + 1) -
      ∑ i ∈ Finset.range n, ((-1 : ℚ) ^ i) • (t (i + 1) * eN (n - i))) := by
  have h := FILE_newton n
  rw [Finset.sum_range_succ, Nat.sub_self, eN_zero, mul_one] at h
  have hs : ((-1 : ℚ) ^ n) * ((-1 : ℚ) ^ n) = 1 := by
    rw [← mul_pow]; norm_num
  have h2 : ((-1 : ℚ) ^ n) • t (n + 1) =
      ((n : ℚ) + 1) • eN (n + 1) - ∑ i ∈ Finset.range n, ((-1 : ℚ) ^ i) • (t (i + 1) * eN (n - i)) := by
    rw [h, add_sub_cancel_left]
  calc t (n + 1) = ((-1 : ℚ) ^ n * (-1 : ℚ) ^ n) • t (n + 1) := by rw [hs, one_smul]
    _ = ((-1 : ℚ) ^ n) • (((-1 : ℚ) ^ n) • t (n + 1)) := by rw [smul_smul]
    _ = _ := by rw [h2]

/-- One step of the recursion for the `ℓ¹` norms. -/
private theorem FILE_step (k : ℕ) :
    el1 (k + 1) (t (k + 1)) ≤ ((k : ℚ) + 1) + ∑ i ∈ Finset.range k, el1 (i + 1) (t (i + 1)) := by
  rw [FILE_t_rec k, FILE_el1_smul]
  simp only [abs_pow, abs_neg, abs_one, one_pow, one_mul]
  refine (FILE_el1_sub _ _ _).trans ?_
  have hA : el1 (k + 1) (((k : ℚ) + 1) • eN (k + 1)) ≤ (k : ℚ) + 1 := by
    rw [FILE_el1_smul, abs_of_nonneg (by positivity)]
    have := FILE_el1_eN (m := k + 1) (Nat.succ_pos k)
    nlinarith [this, (by positivity : (0 : ℚ) ≤ (k : ℚ) + 1)]
  have hB : el1 (k + 1) (∑ i ∈ Finset.range k, ((-1 : ℚ) ^ i) • (t (i + 1) * eN (k - i))) ≤
      ∑ i ∈ Finset.range k, el1 (i + 1) (t (i + 1)) := by
    refine (FILE_el1_sum _ _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    have hi' : i < k := Finset.mem_range.1 hi
    rw [FILE_el1_smul, mul_comm (t (i + 1)) (eN (k - i)), abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have h := FILE_el1_eN_mul (m := k - i) (E := i + 1) (by omega) (t (i + 1)) (FILE_t_mem i)
    have hk : k - i + (i + 1) = k + 1 := by omega
    rw [hk] at h
    exact h
  linarith

/-- Summed form: `∑_{i<k} ℓ¹(t_{i+1}) ≤ 4^k - 1`. -/
private theorem FILE_sum_le (k : ℕ) :
    ∑ i ∈ Finset.range k, el1 (i + 1) (t (i + 1)) ≤ (4 : ℚ) ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hstep := FILE_step k
    have hlt : (k : ℚ) < (4 : ℚ) ^ k := by
      have : k < 4 ^ k := Nat.lt_pow_self (by norm_num)
      exact_mod_cast this
    have hpow : (4 : ℚ) ^ (k + 1) = 4 * 4 ^ k := by ring
    rw [hpow]
    linarith

theorem bits_t : ∃ c : ℕ, ∀ k : ℕ, 1 ≤ k → el1 k (t k) ≤ 2 ^ ((k + 1) ^ c) := by
  refine ⟨2, fun k hk => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h1 := FILE_step j
  have h2 := FILE_sum_le j
  have hlt : (j : ℚ) < (4 : ℚ) ^ j := by
    have : j < 4 ^ j := Nat.lt_pow_self (by norm_num)
    exact_mod_cast this
  have h4 : el1 (j + 1) (t (j + 1)) ≤ (4 : ℚ) ^ (j + 1) := by
    rw [pow_succ]
    linarith
  refine h4.trans ?_
  rw [show (4 : ℚ) ^ (j + 1) = (2 : ℚ) ^ (2 * (j + 1)) by
    rw [pow_mul]; norm_num]
  exact pow_le_pow_right₀ (by norm_num) (by nlinarith)

end RingCSP.Steps
