module

public import RingCSP.A3.A3Defs
public import RingCSP.Rcsp.PcA4Card
public import RingCSP.Rcsp.PcA0Choice
public import RingCSP.Rcsp.PartHRU

@[expose] public section

namespace RingCSP.A3

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecA3 Algolean.Algorithms
open RingCSP.Rcsp RingCSP.Rcsp.Pc

/-- `p(n) ≤ e^{π√(2n/3)}` as reals. -/
private theorem sqbh_pcount_le_exp (n : ℕ) :
    (pcount n : ℝ) ≤ Real.exp (Real.pi * Real.sqrt (2 * n / 3)) := by
  have hpos : (0 : ℝ) < pcount n := by
    have := one_le_pcount n
    exact_mod_cast (show 0 < pcount n by omega)
  calc (pcount n : ℝ) = Real.exp (Real.log (pcount n)) := (Real.exp_log hpos).symm
    _ ≤ _ := Real.exp_le_exp.mpr (hr_upper n)

/-- `√(2a/3) + √(2b/3) ≤ 4√(h/3)` when `a + b = 4h`. -/
private theorem sqbh_sqrt_add (a b h : ℕ) (hab : a + b = 4 * h) :
    Real.sqrt (2 * a / 3) + Real.sqrt (2 * b / 3) ≤ 4 * Real.sqrt (h / 3) := by
  have habR : (a : ℝ) + b = 4 * h := by exact_mod_cast hab
  set s := Real.sqrt (2 * a / 3) with hs
  set t := Real.sqrt (2 * b / 3) with ht
  set w := Real.sqrt (h / 3) with hw
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have hw0 : 0 ≤ w := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = 2 * a / 3 := Real.sq_sqrt (by positivity)
  have ht2 : t ^ 2 = 2 * b / 3 := Real.sq_sqrt (by positivity)
  have hw2 : w ^ 2 = h / 3 := Real.sq_sqrt (by positivity)
  have hsq : (s + t) ^ 2 ≤ (4 * w) ^ 2 := by
    nlinarith [sq_nonneg (s - t)]
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp hsq

/-- One piece: `kPc λ θ ≤ (2h+1) e^{2π√(h/3)}` for `θ ≤ 4h`. -/
private theorem sqbh_kPc_le (lam θ : ℕ) (hθ : θ ≤ 4 * hch lam) :
    (kPc lam θ : ℝ) ≤ (2 * hch lam + 1) * Real.exp (2 * Real.pi * Real.sqrt (hch lam / 3)) := by
  set h := hch lam with hh
  have hs1 : -(2 * (h : ℤ)) ≤ sθ lam θ := by unfold sθ; omega
  have hs2 : sθ lam θ ≤ 2 * (h : ℤ) := by unfold sθ; omega
  have hR := card_RowIdx_le h (sθ lam θ) hs1 hs2
  have hC := card_ColIdx_le h (sθ lam θ) hs1 hs2
  have e1 : (2 * (h : ℤ) + sθ lam θ).toNat = θ := by unfold sθ; omega
  have e2 : (2 * (h : ℤ) - sθ lam θ).toNat = 4 * h - θ := by unfold sθ; omega
  rw [e1] at hR
  rw [e2] at hC
  set A := Fintype.card (RowIdx h (sθ lam θ))
  set B := Fintype.card (ColIdx h (sθ lam θ))
  have hk : kPc lam θ = min A B := rfl
  have hRr : (A : ℝ) ≤ (2 * h + 1) * Real.exp (Real.pi * Real.sqrt (2 * (θ : ℕ) / 3)) := by
    calc (A : ℝ) ≤ ((2 * h + 1) * pcount θ : ℕ) := by exact_mod_cast hR
      _ = (2 * h + 1) * (pcount θ : ℝ) := by push_cast; ring
      _ ≤ _ := by gcongr; exact sqbh_pcount_le_exp θ
  have hCr : (B : ℝ) ≤ (2 * h + 1) *
      Real.exp (Real.pi * Real.sqrt (2 * ((4 * h - θ : ℕ) : ℝ) / 3)) := by
    calc (B : ℝ) ≤ ((2 * h + 1) * pcount (4 * h - θ) : ℕ) := by exact_mod_cast hC
      _ = (2 * h + 1) * (pcount (4 * h - θ) : ℝ) := by push_cast; ring
      _ ≤ _ := by gcongr; exact sqbh_pcount_le_exp _
  have hsum := sqbh_sqrt_add θ (4 * h - θ) h (by omega)
  set E1 := Real.exp (Real.pi * Real.sqrt (2 * (θ : ℕ) / 3))
  set E2 := Real.exp (Real.pi * Real.sqrt (2 * ((4 * h - θ : ℕ) : ℝ) / 3))
  set E := Real.exp (2 * Real.pi * Real.sqrt (h / 3))
  have hE : E1 * E2 ≤ E ^ 2 := by
    rw [← Real.exp_add, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have := Real.pi_pos
    push_cast
    nlinarith
  have hc0 : (0 : ℝ) ≤ 2 * h + 1 := by positivity
  have hm : ((min A B : ℕ) : ℝ) ^ 2 ≤ ((2 * h + 1) * E) ^ 2 := by
    have h1 : ((min A B : ℕ) : ℝ) ^ 2 ≤ (A : ℝ) * B := by
      push_cast
      rw [sq]
      exact mul_le_mul (min_le_left _ _) (min_le_right _ _) (by positivity) (by positivity)
    calc ((min A B : ℕ) : ℝ) ^ 2 ≤ (A : ℝ) * B := h1
      _ ≤ ((2 * h + 1) * E1) * ((2 * h + 1) * E2) :=
          mul_le_mul hRr hCr (by positivity) (by positivity)
      _ = (2 * h + 1) ^ 2 * (E1 * E2) := by ring
      _ ≤ (2 * h + 1) ^ 2 * E ^ 2 := by gcongr
      _ = _ := by ring
  rw [hk]
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp hm

theorem hLam_eq_hch (lam : ℕ) : hLam lam = hch lam := by
  rfl

theorem sum_kPc_le_bound (lam : ℕ) (hlam : 1 ≤ lam) :
    ((∑ θ ∈ Finset.range (4 * hch lam + 1), kPc lam θ : ℕ) : ℝ) ≤ sosBound lam := by
  unfold sosBound
  rw [hLam_eq_hch]
  push_cast
  calc ∑ θ ∈ Finset.range (4 * hch lam + 1), (kPc lam θ : ℝ)
      ≤ ∑ _θ ∈ Finset.range (4 * hch lam + 1),
          (2 * hch lam + 1) * Real.exp (2 * Real.pi * Real.sqrt (hch lam / 3)) := by
        refine Finset.sum_le_sum fun θ hθ => sqbh_kPc_le lam θ ?_
        have := Finset.mem_range.mp hθ
        omega
    _ = _ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring

end RingCSP.A3
