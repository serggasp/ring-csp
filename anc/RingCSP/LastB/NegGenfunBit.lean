module

public import RingCSP.SpecLastB
public import RingCSP.LastB.NegBounded
public import RingCSP.LastB.NegLaurent
public import RingCSP.Prog.CorGenfunBit

@[expose] public section

namespace RingCSP.LastB

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecA3 RingCSPSpecSpace RingCSPSpecSpaceLogW RingCSPSpecSpaceLogW2 RingCSPSpecLastB

theorem NegGenfunBit_real (L : ℝ) (hL : 0 ≤ L) (q c₀ : ℝ) (hc₀ : 0 < c₀) (s W : ℕ)
    (hW : 1 ≤ W) :
    (2 : ℝ) ^ (c₀ * L / Real.sqrt q) * (L + ((2 * W : ℕ) : ℝ) + 2) ^ (c₀ * (s : ℝ))
      ≤ (2 : ℝ) ^ (2 * c₀ * L / Real.sqrt q) * (L + (W : ℝ) + 2) ^ (2 * c₀ * (s : ℝ)) := by
  have hW1 : (1 : ℝ) ≤ W := by exact_mod_cast hW
  have ha : (3 : ℝ) ≤ L + W + 2 := by linarith
  have hbase : L + ((2 * W : ℕ) : ℝ) + 2 ≤ (L + W + 2) ^ 2 := by
    push_cast
    nlinarith [mul_nonneg hL hL]
  have hpos : 0 ≤ c₀ * (s : ℝ) := by positivity
  have h1 : (L + ((2 * W : ℕ) : ℝ) + 2) ^ (c₀ * (s : ℝ)) ≤ ((L + W + 2) ^ 2) ^ (c₀ * (s : ℝ)) :=
    Real.rpow_le_rpow (by push_cast; linarith) hbase hpos
  have h2 : ((L + W + 2) ^ 2) ^ (c₀ * (s : ℝ)) = (L + W + 2) ^ (2 * c₀ * (s : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    congr 1
    push_cast
    ring
  have h3 : (2 : ℝ) ^ (c₀ * L / Real.sqrt q) ≤ (2 : ℝ) ^ (2 * c₀ * L / Real.sqrt q) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    nlinarith [mul_nonneg hc₀.le hL]
  have hc : 0 ≤ (L + ((2 * W : ℕ) : ℝ) + 2) ^ (c₀ * (s : ℝ)) :=
    Real.rpow_nonneg (by push_cast; linarith) _
  have hd : 0 ≤ (2 : ℝ) ^ (2 * c₀ * L / Real.sqrt q) := by positivity
  exact mul_le_mul h3 (h1.trans_eq h2) hc hd

theorem remNegCostsGenfunBit : RemNegCostsGenfunBit := by
  obtain ⟨c₀, hc₀, A₀, out₀, hA⟩ := RingCSP.Prog.Bit.cor_genfun_bit
  refine ⟨2 * c₀, by linarith, fun S s W => A₀ S s (2 * W),
    fun S s W => out₀ S s (2 * W), ?_⟩
  intro S hS s W hs hW g hg
  dsimp only
  have H := hA S hS s (2 * W) hs (by omega) (fun c y => shiftUp W (g c y))
    (fun c y => shiftUp_bounded (g c y) (hg c y))
  dsimp only at H
  obtain ⟨hdec, hcost⟩ := H
  have hneg : ∀ c y, NegExpLe W (g c y) := fun c y e he i => ((hg c y).1 e he i).1
  refine ⟨?_, ?_⟩
  · have hk : ((S.m * W : ℕ) : ℤ) = (S.m : ℤ) * (W : ℤ) := by push_cast; ring
    rw [hdec, (remNegCostsLaurent S s W g hneg).2, hk, ← mul_assoc, tPow_neg_mul, one_mul]
  · refine hcost.trans ?_
    exact NegGenfunBit_real S.totalWidth (RingCSP.Group2.totalWidth_nonneg S) _ c₀ hc₀ s W hW

end RingCSP.LastB
