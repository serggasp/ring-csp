module

public import RingCSP.Zamir.ZDefs

@[expose] public section

namespace RingCSP.Zamir

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecCont RingCSPSpecZamir RingCSP.Cont RingCSP.Cont.SC

/-- Real AM–GM for a nonempty list of naturals: `Π xᵢ ≤ (Σ xᵢ / n)^n`. -/
private theorem ZAMGM_real_le (l : List ℕ) (hpos : 0 < l.length) :
    (l.prod : ℝ) ≤ ((l.sum : ℝ) / (l.length : ℝ)) ^ l.length := by
  have hnR : (0 : ℝ) < (l.length : ℝ) := by exact_mod_cast hpos
  have hn0 : (l.length : ℝ) ≠ 0 := ne_of_gt hnR
  have amgm := Real.geom_mean_le_arith_mean (Finset.univ : Finset (Fin l.length))
    (fun _ => (1 : ℝ)) (fun i => ((l[i] : ℕ) : ℝ))
    (fun _ _ => zero_le_one) (by simp [hpos]) (fun i _ => Nat.cast_nonneg _)
  simp only [Real.rpow_one, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at amgm
  have h1 : ∏ i : Fin l.length, l[i] = l.prod := by
    rw [← List.prod_ofFn]; simp
  have h2 : ∑ i : Fin l.length, l[i] = l.sum := by
    rw [← List.sum_ofFn]; simp
  have hP : (∏ i : Fin l.length, ((l[i] : ℕ) : ℝ)) = ((l.prod : ℕ) : ℝ) := by
    rw [← h1, Nat.cast_prod]
  have hS : (∑ i : Fin l.length, ((l[i] : ℕ) : ℝ)) = ((l.sum : ℕ) : ℝ) := by
    rw [← h2, Nat.cast_sum]
  rw [hP, hS] at amgm
  have hPnn : (0 : ℝ) ≤ (l.prod : ℝ) := Nat.cast_nonneg _
  have h3 := pow_le_pow_left₀ (Real.rpow_nonneg hPnn _) amgm l.length
  rwa [Real.rpow_inv_natCast_pow hPnn (Nat.pos_iff_ne_zero.mp hpos)] at h3

/-- AM–GM over `ℕ`: `Π xᵢ ≤ (⌊Σ xᵢ / n⌋ + 1)^n`. -/
theorem list_prod_le_avg_pow (l : List ℕ) : l.prod ≤ (l.sum / l.length + 1) ^ l.length := by
  rcases Nat.eq_zero_or_pos l.length with h0 | hpos
  · have hnil : l = [] := List.eq_nil_of_length_eq_zero h0
    subst hnil
    simp
  · have hnR : (0 : ℝ) < (l.length : ℝ) := by exact_mod_cast hpos
    have key := ZAMGM_real_le l hpos
    have hlt : l.sum < (l.sum / l.length + 1) * l.length := by
      have := Nat.lt_div_mul_add (a := l.sum) (b := l.length) hpos
      nlinarith
    have hltR : (l.sum : ℝ) < ((l.sum / l.length + 1 : ℕ) : ℝ) * (l.length : ℝ) := by
      exact_mod_cast hlt
    have hdiv : (l.sum : ℝ) / (l.length : ℝ) ≤ ((l.sum / l.length + 1 : ℕ) : ℝ) := by
      rw [div_le_iff₀ hnR]
      exact le_of_lt hltR
    have hnn : (0 : ℝ) ≤ (l.sum : ℝ) / (l.length : ℝ) := by positivity
    have h4 := pow_le_pow_left₀ hnn hdiv l.length
    have final : ((l.prod : ℕ) : ℝ) ≤ (((l.sum / l.length + 1) ^ l.length : ℕ) : ℝ) := by
      rw [Nat.cast_pow]
      exact le_trans key h4
    exact_mod_cast final

end RingCSP.Zamir
