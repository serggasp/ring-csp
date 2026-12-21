module

public import RingCSP.SpecLastB

@[expose] public section

namespace RingCSP.LastB

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecA3 RingCSPSpecSpace RingCSPSpecSpaceLogW RingCSPSpecSpaceLogW2 RingCSPSpecLastB

theorem tPow_add (s : ℕ) (a b : ℤ) : tPow s a * tPow s b = tPow s (a + b) := by
  unfold tPow
  rw [AddMonoidAlgebra.single_mul_single, mul_one, ← add_smul]

theorem tPow_zero (s : ℕ) : tPow s 0 = 1 := by
  unfold tPow
  rw [zero_smul, AddMonoidAlgebra.one_def]

theorem tPow_pow (s : ℕ) (k : ℤ) (n : ℕ) : tPow s k ^ n = tPow s ((n : ℤ) * k) := by
  induction n with
  | zero => simp [tPow_zero]
  | succ n ih =>
    rw [pow_succ, ih, tPow_add]
    congr 1
    push_cast
    ring

theorem tPow_neg_mul (s : ℕ) (k : ℤ) : tPow s (-k) * tPow s k = 1 := by
  rw [tPow_add, neg_add_cancel, tPow_zero]

/-- The monomial term of `shiftUp`: `toLaurent` sends `c t^e` (with `e ≥ −W`) to `c t^{e+W·1}`
(the truncation `toNat` is harmless because `e i + W ≥ 0`), which is `tPow W` times `c t^e`. -/
theorem NegShiftUp_term {s W : ℕ} (e : Fin s →₀ ℤ) (he : ∀ i, -(W : ℤ) ≤ e i) (a : ℤ) :
    toLaurent s (MvPolynomial.monomial (Finsupp.mapRange Int.toNat Int.toNat_zero (e + (W : ℤ) • onesZ s)) a)
      = tPow s W * AddMonoidAlgebra.single e a := by
  have hnn : ∀ i, 0 ≤ (e + (W : ℤ) • onesZ s) i := by
    intro i
    simp [onesZ]
    linarith [he i]
  have hcoe : Finsupp.mapRange (Nat.cast : ℕ → ℤ) (Nat.cast_zero)
      (Finsupp.mapRange Int.toNat Int.toNat_zero (e + (W : ℤ) • onesZ s)) = e + (W : ℤ) • onesZ s := by
    ext i
    simp only [Finsupp.mapRange_apply]
    exact Int.toNat_of_nonneg (hnn i)
  have h1 : toLaurent s (MvPolynomial.monomial (Finsupp.mapRange Int.toNat Int.toNat_zero (e + (W : ℤ) • onesZ s)) a)
      = AddMonoidAlgebra.single (e + (W : ℤ) • onesZ s) a := by
    rw [show MvPolynomial.monomial (Finsupp.mapRange Int.toNat Int.toNat_zero (e + (W : ℤ) • onesZ s)) a
        = AddMonoidAlgebra.single (Finsupp.mapRange Int.toNat Int.toNat_zero (e + (W : ℤ) • onesZ s)) a from rfl]
    unfold toLaurent
    rw [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single]
    congr 1
  rw [h1]
  unfold tPow
  rw [AddMonoidAlgebra.single_mul_single, one_mul, add_comm]

theorem toLaurent_shiftUp {s W : ℕ} (q : MvLaurent s) (hq : NegExpLe W q) :
    toLaurent s (shiftUp W q) = tPow s W * q := by
  conv_rhs => rw [← AddMonoidAlgebra.sum_coeff_single q]
  unfold shiftUp
  simp only [Finsupp.sum]
  rw [map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun e he => NegShiftUp_term e (hq e he) (q.coeff e)

end RingCSP.LastB
