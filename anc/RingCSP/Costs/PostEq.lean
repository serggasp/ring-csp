module

public import RingCSP.Costs.CostDefs
public import RingCSP.Costs.ParseP
public import RingCSP.Costs.ZBound
public import RingCSP.Costs.NatsLen
public import RingCSP.Costs.BalDigits
public import RingCSP.Costs.KronExpand
public import RingCSP.Costs.OfBits
public import RingCSP.Group3.Decode

@[expose] public section

namespace RingCSP.Costs

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecGroup3 RingCSPSpecCosts

private theorem PostEq_bound (s : ℕ) (I : PInst) (hI : I.WellFormed s) (e : Fin s →₀ ℕ) :
    2 * |(I.Z s).coeff e| < 2 ^ kβ s (encNats I.nats) := by
  have h1 := Z_coeff_le s I hI e
  have hl := nats_length_ge I
  set ℓ := (encNats I.nats).length with hℓ
  have hW : (I.W + 1 : ℤ) ^ s ≤ 2 ^ (s * I.W) := by
    have : (I.W + 1 : ℤ) ≤ 2 ^ I.W := by
      have := Nat.lt_two_pow_self (n := I.W)
      exact_mod_cast this
    calc (I.W + 1 : ℤ) ^ s ≤ (2 ^ I.W) ^ s := pow_le_pow_left₀ (by positivity) this s
      _ = 2 ^ (s * I.W) := by rw [← pow_mul]; ring_nf
  have h2 : |(I.Z s).coeff e| ≤ 2 ^ (I.n + I.C.length * (s * I.W + I.W)) := by
    refine h1.trans ?_
    have : ((I.W + 1 : ℕ) ^ s * 2 ^ I.W : ℤ) ≤ 2 ^ (s * I.W + I.W) := by
      rw [pow_add]; push_cast
      exact mul_le_mul_of_nonneg_right hW (by positivity)
    calc (2 : ℤ) ^ I.n * (((I.W + 1 : ℕ) : ℤ) ^ s * 2 ^ I.W) ^ I.C.length
        ≤ 2 ^ I.n * ((2 : ℤ) ^ (s * I.W + I.W)) ^ I.C.length := by
          gcongr
      _ = 2 ^ (I.n + I.C.length * (s * I.W + I.W)) := by
          rw [← pow_mul, ← pow_add]; ring_nf
  have h3 : I.n + I.C.length * (s * I.W + I.W) + 1 < kβ s (encNats I.nats) := by
    unfold kβ
    have hn : I.n ≤ ℓ := by omega
    have hW' : I.W ≤ ℓ := by omega
    have hm : I.C.length ≤ ℓ := by omega
    have : I.C.length * (s * I.W + I.W) ≤ ℓ * (s * ℓ + ℓ) := by gcongr
    nlinarith [Nat.zero_le s, Nat.zero_le ℓ, Nat.zero_le (s * ℓ), Nat.zero_le (s * ℓ * ℓ)]
  calc 2 * |(I.Z s).coeff e| ≤ 2 * 2 ^ (I.n + I.C.length * (s * I.W + I.W)) := by linarith
    _ = 2 ^ (I.n + I.C.length * (s * I.W + I.W) + 1) := by ring
    _ < 2 ^ kβ s (encNats I.nats) := pow_lt_pow_right₀ (by norm_num) h3

theorem postC_eq (s : ℕ) (I : PInst) (hI : I.WellFormed s) :
    postC s (encNats I.nats,
      intWord (MvPolynomial.eval (kpt s (kβ s (encNats I.nats)) I.deg) (I.Z s))) =
      encNats (I.outNats s) := by
  unfold postC
  simp only [RingCSP.Group3.decNats_encNats]
  rw [parseP_nats s I hI]
  have hD : (toPT I).2.2.2.length * (toPT I).2.1 = I.deg := by
    simp [toPT, PInst.deg]
  simp only [hD]
  rw [ofBitsZ_intWord, eval_kpt s _ I.deg (I.Z s) (Z_degreeOf_le s I hI)]
  have hβ : 1 ≤ kβ s (encNats I.nats) := by
    unfold kβ
    have : 0 < (s + 2) * ((encNats I.nats).length + 1) ^ 2 := by positivity
    omega
  rw [digitsZ_sum _ _ hβ (fun r => (I.Z s).coeff (boxExp s I.deg r))
    (fun r _ => PostEq_bound s I hI _)]
  congr 1
  unfold PInst.outNats
  rw [List.flatMap_map]
  rfl

end RingCSP.Costs
