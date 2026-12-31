/-
Generic tools for the batch 4 reductions: values of `ocOfLt` constraints, comparisons, and a
crude polynomial bound on `OrderInst.encLenBy` (`encLenBy_le_gen`, `pow_bound`).
-/
import PaperII.Spec.Batch4

namespace PaperII.Batch4.OrderEnc

open PaperII.Batch1 PaperII.Batch2 Polynomial

lemma ocOfLt_f {N : ℕ} {R : Type} (s : Finset (Fin N)) (g : (Fin N → Fin N → Bool) → R)
    (a : Fin N → ℤ) :
    (ocOfLt s g).f (fun x => a x) =
      g (fun u v => if u ∈ s ∧ v ∈ s then decide (a u < a v) else false) := by
  show g (ltOn s _) = _
  congr 1

lemma ltC_holds {N : ℕ} (u v : Fin N) (a : Fin N → ℤ) : (ltC u v).holds a ↔ a u < a v := by
  simp [ltC, Comparison.holds]

lemma size_le_self (n : ℕ) : Nat.size n ≤ n := Nat.size_le.2 Nat.lt_two_pow_self

lemma card_box_le {N : ℕ} (s : Finset (Fin N)) (lo hi : Fin N → ℕ) (M B : ℕ) (hs : s.card ≤ B)
    (hhi : ∀ x, hi x ≤ M) :
    (Fintype.piFinset fun x : ↥s => Finset.Icc (lo x : ℤ) (hi x)).card ≤ (M + 1) ^ B := by
  rw [Fintype.card_piFinset]
  calc ∏ x : ↥s, (Finset.Icc (lo x : ℤ) (hi x)).card ≤ ∏ _x : ↥s, (M + 1) :=
        Finset.prod_le_prod fun x _ => by
          rw [Int.card_Icc]; have := hhi x; omega
    _ = (M + 1) ^ s.card := by simp
    _ ≤ (M + 1) ^ B := Nat.pow_le_pow_right (by omega) hs

/-- A crude bound on the encoding length. -/
lemma encLenBy_le_gen {R : Type} (b : R → ℕ) (I : OrderInst R) (B M : ℕ) (hn : I.n0 ≤ M)
    (hlo : ∀ x, I.lo x ≤ M) (hhi : ∀ x, I.hi x ≤ M) (hm : I.m0 ≤ M) (hr : I.r ≤ M)
    (hc : ∀ c ∈ I.further, c.scope.card ≤ B ∧
      ∀ a ∈ Fintype.piFinset (fun x : ↥c.scope => Finset.Icc (I.lo x : ℤ) (I.hi x)), b (c.f a) ≤ M) :
    OrderInst.encLenBy b I ≤ (B + 6) * (M + 1) ^ (B + 3) := by
  unfold OrderInst.encLenBy
  set P := (M + 1) ^ (B + 3) with hP
  have hM1 : 1 ≤ M + 1 := by omega
  have p1 : M + 1 ≤ P := by
    calc M + 1 = (M + 1) ^ 1 := (pow_one _).symm
      _ ≤ P := Nat.pow_le_pow_right hM1 (by omega)
  have p2 : (M + 1) ^ 2 ≤ P := Nat.pow_le_pow_right hM1 (by omega)
  have p3 : (M + 1) * (M + 1) ^ (B + 1) ≤ P := by
    rw [← pow_succ']; exact Nat.pow_le_pow_right hM1 (by omega)
  have hsz : Nat.size I.n0 ≤ M := (size_le_self _).trans hn
  -- the variables
  have h1 : ∑ x, (Nat.size (I.lo x) + Nat.size (I.hi x)) ≤ 2 * P := by
    calc ∑ x, (Nat.size (I.lo x) + Nat.size (I.hi x)) ≤ ∑ _x : Fin I.n0, 2 * M :=
          Finset.sum_le_sum fun x _ => by
            have := (size_le_self (I.lo x)).trans (hlo x)
            have := (size_le_self (I.hi x)).trans (hhi x); omega
      _ = I.n0 * (2 * M) := by simp
      _ ≤ (M + 1) * (2 * (M + 1)) := Nat.mul_le_mul (by omega) (by omega)
      _ = 2 * (M + 1) ^ 2 := by ring
      _ ≤ 2 * P := by omega
  have h2 : I.m0 * (Nat.size I.n0 + 2) ≤ 2 * P := by
    calc I.m0 * (Nat.size I.n0 + 2) ≤ (M + 1) * (2 * (M + 1)) := Nat.mul_le_mul (by omega) (by omega)
      _ = 2 * (M + 1) ^ 2 := by ring
      _ ≤ 2 * P := by omega
  have h3 : (I.further.map fun (c : OrderConstraint I.n0 R) => c.scope.card * (Nat.size I.n0 + 1) +
      ∑ a ∈ Fintype.piFinset (fun x : ↥c.scope => Finset.Icc (I.lo x : ℤ) (I.hi x)),
        b (c.f a)).sum ≤ I.r * (B * (M + 1) + (M + 1) ^ B * M) := by
    unfold OrderInst.r
    generalize I.further = L at hc
    induction L with
    | nil => simp
    | cons c L ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have ih' := ih fun c' hc' => hc c' (List.mem_cons_of_mem _ hc')
      obtain ⟨hcB, hcv⟩ := hc c List.mem_cons_self
      have e1 : c.scope.card * (Nat.size I.n0 + 1) ≤ B * (M + 1) := Nat.mul_le_mul hcB (by omega)
      have e2 : ∑ a ∈ Fintype.piFinset (fun x : ↥c.scope => Finset.Icc (I.lo x : ℤ) (I.hi x)),
          b (c.f a) ≤ (M + 1) ^ B * M := by
        calc _ ≤ ∑ _a ∈ Fintype.piFinset (fun x : ↥c.scope => Finset.Icc (I.lo x : ℤ) (I.hi x)), M :=
              Finset.sum_le_sum hcv
          _ = _ * M := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ (M + 1) ^ B * M := Nat.mul_le_mul_right _ (card_box_le _ _ _ M B hcB hhi)
      rw [add_mul]
      omega
  have h4 : I.r * (B * (M + 1) + (M + 1) ^ B * M) ≤ B * P + P := by
    calc I.r * (B * (M + 1) + (M + 1) ^ B * M) ≤ (M + 1) * (B * (M + 1) + (M + 1) ^ B * (M + 1)) :=
          Nat.mul_le_mul (by omega) (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _)
      _ = B * (M + 1) ^ 2 + (M + 1) * (M + 1) ^ (B + 1) := by ring
      _ ≤ B * P + P := Nat.add_le_add (Nat.mul_le_mul_left _ p2) p3
  have : I.n0 ≤ P := by omega
  calc _ ≤ P + 2 * P + 2 * P + (B * P + P) := by omega
    _ = (B + 6) * P := by ring

/-- `(B + 6) (N^d + 1)^{B+3} ≤ N^{B + 6 + (d+1)(B+3)}` for `N ≥ 2`. -/
lemma pow_bound (N B d : ℕ) (hN : 2 ≤ N) :
    (B + 6) * (N ^ d + 1) ^ (B + 3) ≤ N ^ (B + 6 + (d + 1) * (B + 3)) := by
  have h1 : B + 6 ≤ N ^ (B + 6) :=
    (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hN _)
  have h2 : N ^ d + 1 ≤ N ^ (d + 1) := by
    rw [pow_succ]
    have : 1 ≤ N ^ d := Nat.one_le_pow _ _ (by omega)
    nlinarith
  calc (B + 6) * (N ^ d + 1) ^ (B + 3) ≤ N ^ (B + 6) * (N ^ (d + 1)) ^ (B + 3) :=
        Nat.mul_le_mul h1 (Nat.pow_le_pow_left h2 _)
    _ = _ := by rw [← pow_mul, ← pow_add]

lemma ratBits_zero : ratBits (0 : ℚ) = 2 := by simp [ratBits, intBits]
lemma ratBits_one : ratBits (1 : ℚ) = 3 := by simp [ratBits, intBits]
lemma ratBits_neg_one : ratBits (-1 : ℚ) = 3 := by simp [ratBits, intBits]

lemma polyBits_C (q : ℚ) : polyBits (C q) = ratBits q := by
  simp [polyBits]

lemma polyBits_zero : polyBits (0 : ℚ[X]) = 2 := by
  rw [← C_0, polyBits_C, ratBits_zero]
lemma polyBits_one : polyBits (1 : ℚ[X]) = 3 := by
  rw [← C_1, polyBits_C, ratBits_one]
lemma polyBits_neg_one : polyBits (-1 : ℚ[X]) = 3 := by
  rw [← C_1, ← C_neg, polyBits_C, ratBits_neg_one]

lemma polyBits_X_sub_one : polyBits (X - 1 : ℚ[X]) = 6 := by
  have hd : (X - 1 : ℚ[X]).natDegree = 1 := by
    rw [← C_1]; exact natDegree_X_sub_C 1
  unfold polyBits
  rw [hd, Finset.sum_range_succ, Finset.sum_range_one]
  rw [← C_1, coeff_sub, coeff_sub, coeff_X_zero, coeff_X_one, coeff_C_zero, coeff_C_succ]
  norm_num [ratBits, intBits]

end PaperII.Batch4.OrderEnc
