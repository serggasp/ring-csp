module

public import RingCSP.Costs.CostDefs

@[expose] public section

namespace RingCSP.Costs

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecGroup3 RingCSPSpecCosts

open Finset
private theorem BalDigits_listSum {M : Type*} [AddCommMonoid M] (f : ℕ → M) (K : ℕ) :
    ((List.range K).map f).sum = ∑ r ∈ range K, f r := by
  induction K with
  | zero => simp
  | succ K ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

private theorem BalDigits_lt (B K : ℕ) (d : ℕ → ℕ) (hd : ∀ r < K, d r < B) :
    ∑ r ∈ range K, d r * B ^ r < B ^ K := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ, pow_succ]
    have h1 := ih (fun r hr => hd r (by omega))
    have h2 : d K + 1 ≤ B := hd K (by omega)
    have h3 := Nat.mul_le_mul_left (B ^ K) h2
    nlinarith

private theorem BalDigits_digit (B K : ℕ) (hB : 0 < B) (d : ℕ → ℕ) (hd : ∀ r < K, d r < B) :
    ∀ j < K, (∑ r ∈ range K, d r * B ^ r) / B ^ j % B = d j := by
  induction K with
  | zero => intro j hj; omega
  | succ K ih =>
    intro j hj
    rw [sum_range_succ]
    have hlt := BalDigits_lt B K d (fun r hr => hd r (by omega))
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · obtain ⟨t, rfl⟩ : ∃ t, K = j + 1 + t := ⟨K - (j + 1), by omega⟩
      have : d (j + 1 + t) * B ^ (j + 1 + t) = (d (j + 1 + t) * B ^ t * B) * B ^ j := by ring
      rw [this, Nat.add_mul_div_right _ _ (by positivity), Nat.add_mul_mod_self_right]
      exact ih (fun r hr => hd r (by omega)) j hj
    · rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlt, zero_add,
        Nat.mod_eq_of_lt (hd _ (by omega))]

theorem digitsZ_sum (β K : ℕ) (hβ : 1 ≤ β) (c : ℕ → ℤ) (hc : ∀ r < K, 2 * |c r| < 2 ^ β) :
    digitsZ β K (∑ r ∈ Finset.range K, c r * 2 ^ (β * r)) = (List.range K).map c := by
  set B : ℕ := 2 ^ β with hBdef
  set h : ℕ := 2 ^ (β - 1) with hhdef
  have hBh : B = 2 * h := by
    rw [hBdef, hhdef, ← pow_succ']; congr 1; omega
  have hcr : ∀ r < K, 0 ≤ c r + h ∧ c r + h < B := by
    intro r hr
    have := hc r hr
    have hB' : ((2 : ℤ) ^ β) = 2 * (h : ℤ) := by exact_mod_cast hBh
    rw [hB'] at this
    have := abs_lt.mp (show |c r| < h by linarith)
    push_cast [hBh]; constructor <;> linarith [abs_nonneg (c r), le_abs_self (c r), neg_abs_le (c r)]
  set d : ℕ → ℕ := fun r => (c r + h).toNat with hd
  have hdB : ∀ r < K, d r < B := by
    intro r hr; have := hcr r hr; simp only [hd]; omega
  have hdc : ∀ r < K, (d r : ℤ) = c r + h := by
    intro r hr; simp only [hd]; exact Int.toNat_of_nonneg (hcr r hr).1
  have hsum : (∑ r ∈ range K, c r * 2 ^ (β * r)) + (hOff β K : ℤ)
      = ((∑ r ∈ range K, d r * B ^ r : ℕ) : ℤ) := by
    rw [hOff, BalDigits_listSum]
    push_cast
    rw [← sum_add_distrib]
    refine sum_congr rfl fun r hr => ?_
    rw [hdc r (mem_range.mp hr), hBdef, hhdef]; push_cast; rw [pow_mul]; ring
  unfold digitsZ
  refine List.map_congr_left fun j hj => ?_
  have hj' : j < K := List.mem_range.mp hj
  rw [hsum, Int.toNat_natCast]
  have : (2 : ℕ) ^ (β * j) = B ^ j := by rw [hBdef, pow_mul]
  rw [this, BalDigits_digit B K (by positivity) d hdB j hj', hdc j hj']
  rw [hhdef]; push_cast; ring

end RingCSP.Costs
