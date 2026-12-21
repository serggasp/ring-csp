module

public import RingCSP.A3.A3Defs
public import RingCSP.A3.HoeffAvg
public import RingCSP.A3.PowersetSplit

@[expose] public section

namespace RingCSP.A3

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecA3 Algolean.Algorithms

theorem mgf_wor {ι : Type} [DecidableEq ι] (x : ι → ℝ) (R : ℝ) (hx0 : ∀ b, 0 ≤ x b)
    (hxR : ∀ b, x b ≤ R) (s : ℝ) :
    ∀ (m : ℕ) (T : Finset ι), m ≤ T.card →
      ∑ U ∈ T.powersetCard m,
          Real.exp (s * (∑ b ∈ U, x b - m * ((∑ b ∈ T, x b) / T.card))) ≤
        (T.card.choose m : ℝ) * Real.exp (m * s ^ 2 * R ^ 2 / 8) := by
  intro m
  induction m with
  | zero => intro T _; simp
  | succ m ih =>
    intro T hT
    have hg1 : 1 ≤ T.card := by omega
    have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
    set g := T.card with hg
    set μ : ℝ := (∑ b ∈ T, x b) / g with hμ
    set c : ℝ := ((g : ℝ) - 1 - m) / ((g : ℝ) - 1) with hc
    have hgR : (1 : ℝ) ≤ g := by exact_mod_cast hg1
    have hmg : (m : ℝ) + 1 ≤ g := by exact_mod_cast hT
    have hc0 : 0 ≤ c := div_nonneg (by linarith) (by linarith)
    have hc1 : c ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
    have hc2 : c ^ 2 ≤ 1 := by nlinarith
    set E : ℝ := Real.exp (m * s ^ 2 * R ^ 2 / 8) with hE
    have hcardE : ∀ b ∈ T, (T.erase b).card = g - 1 := fun b hb => Finset.card_erase_of_mem hb
    have hcardR : ∀ b ∈ T, ((T.erase b).card : ℝ) = (g : ℝ) - 1 := by
      intro b hb; rw [hcardE b hb, Nat.cast_sub hg1]; simp
    -- per-term identity
    have hterm : ∀ b ∈ T, ∀ U ∈ (T.erase b).powersetCard m,
        Real.exp (s * (∑ i ∈ insert b U, x i - ((m + 1 : ℕ) : ℝ) * μ)) =
          Real.exp ((s * c) * (x b - μ)) *
            Real.exp (s * (∑ i ∈ U, x i - m * ((∑ i ∈ T.erase b, x i) / (T.erase b).card))) := by
      intro b hb U hU
      rw [Finset.mem_powersetCard] at hU
      have hbU : b ∉ U := fun h => by simpa using hU.1 h
      rw [Finset.sum_insert hbU, ← Real.exp_add, hcardR b hb]
      congr 1
      have hS := Finset.add_sum_erase T x hb
      rcases eq_or_lt_of_le hg1 with h1 | h1
      · have hm0 : m = 0 := by omega
        have hE0 : T.erase b = ∅ := by
          rw [← Finset.card_eq_zero, hcardE b hb]; omega
        rw [hE0] at hS
        simp only [Finset.sum_empty, add_zero] at hS
        subst hm0
        rw [hμ, ← h1, ← hS]; simp
      · have h1' : (1 : ℝ) < g := by exact_mod_cast h1
        have hne : (g : ℝ) - 1 ≠ 0 := by linarith
        have hne' : (g : ℝ) ≠ 0 := by linarith
        rw [hμ, hc, ← hS]
        push_cast
        field_simp
        ring
    have hpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    refine le_of_mul_le_mul_left ?_ hpos
    rw [sum_powersetCard_succ]
    have hchoose : (g : ℝ) * ((g - 1).choose m : ℝ) = ((m + 1 : ℕ) : ℝ) * (g.choose (m + 1) : ℝ) := by
      have := Nat.add_one_mul_choose_eq (g - 1) m
      rw [Nat.sub_add_cancel hg1] at this
      rw [mul_comm ((m + 1 : ℕ) : ℝ)]
      exact_mod_cast this
    calc ∑ b ∈ T, ∑ U ∈ (T.erase b).powersetCard m,
            Real.exp (s * (∑ i ∈ insert b U, x i - ((m + 1 : ℕ) : ℝ) * μ))
        = ∑ b ∈ T, Real.exp ((s * c) * (x b - μ)) * ∑ U ∈ (T.erase b).powersetCard m,
            Real.exp (s * (∑ i ∈ U, x i - m * ((∑ i ∈ T.erase b, x i) / (T.erase b).card))) := by
          refine Finset.sum_congr rfl (fun b hb => ?_)
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun U hU => hterm b hb U hU)
      _ ≤ ∑ b ∈ T, Real.exp ((s * c) * (x b - μ)) * (((g - 1).choose m : ℝ) * E) := by
          refine Finset.sum_le_sum (fun b hb => ?_)
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          have := ih (T.erase b) (by rw [hcardE b hb]; omega)
          rw [hcardE b hb] at this ⊢
          exact this
      _ = (∑ b ∈ T, Real.exp ((s * c) * (x b - μ))) * (((g - 1).choose m : ℝ) * E) := by
          rw [Finset.sum_mul]
      _ ≤ (g * Real.exp (s ^ 2 * R ^ 2 / 8)) * (((g - 1).choose m : ℝ) * E) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          calc ∑ b ∈ T, Real.exp ((s * c) * (x b - μ))
              ≤ g * Real.exp ((s * c) ^ 2 * R ^ 2 / 8) :=
                hoeff_avg T hTne x R (fun b _ => hx0 b) (fun b _ => hxR b) (s * c)
            _ ≤ g * Real.exp (s ^ 2 * R ^ 2 / 8) := by
                refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
                rw [mul_pow]
                have : 0 ≤ s ^ 2 * R ^ 2 := by positivity
                have : s ^ 2 * c ^ 2 * R ^ 2 ≤ s ^ 2 * R ^ 2 := by nlinarith
                linarith
      _ = ((m + 1 : ℕ) : ℝ) * ((g.choose (m + 1) : ℝ) * Real.exp (((m + 1 : ℕ) : ℝ) * s ^ 2 * R ^ 2 / 8)) := by
          rw [hE, ← mul_assoc ((m + 1 : ℕ) : ℝ), ← hchoose]
          have : Real.exp (((m + 1 : ℕ) : ℝ) * s ^ 2 * R ^ 2 / 8) =
              Real.exp (s ^ 2 * R ^ 2 / 8) * Real.exp (m * s ^ 2 * R ^ 2 / 8) := by
            rw [← Real.exp_add]; push_cast; ring_nf
          rw [this]; ring

end RingCSP.A3
