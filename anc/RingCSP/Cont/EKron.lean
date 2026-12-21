module

public import RingCSP.Cont.EDefs

@[expose] public section

namespace RingCSP.Cont

/-- Digits of a base-`B` sum with digits `< B`. -/
theorem ekron_digit (B : ℕ) (hB : 0 < B) (n : ℕ) : ∀ (f : ℕ → ℕ), (∀ e < n, f e < B) →
    ∀ j < n, (∑ e ∈ Finset.range n, f e * B ^ e) / B ^ j % B = f j := by
  induction n with
  | zero => intro f _ j hj; omega
  | succ n ih =>
    intro f hf j hj
    have hX : ∑ e ∈ Finset.range (n + 1), f e * B ^ e
        = f 0 + B * ∑ e ∈ Finset.range n, f (e + 1) * B ^ e := by
      rw [Finset.sum_range_succ', Finset.mul_sum]
      simp only [pow_zero, mul_one, pow_succ]
      rw [add_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro e _
      ring
    have hf0 : f 0 < B := hf 0 (by omega)
    rw [hX]
    rcases j with _ | j
    · simp only [pow_zero, Nat.div_one]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hf0]
    · have hdiv : (f 0 + B * ∑ e ∈ Finset.range n, f (e + 1) * B ^ e) / B
          = ∑ e ∈ Finset.range n, f (e + 1) * B ^ e := by
        rw [Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt hf0, zero_add]
      rw [pow_succ', ← Nat.div_div_eq_div_mul, hdiv]
      exact ih (fun e => f (e + 1)) (fun e he => hf (e + 1) (by omega)) j (by omega)

/-- **E01.** -/
theorem digitsK_eq (K D' E : ℕ) (c : ℕ → ℕ) (hc : ∀ e ≤ D', c e < 2 ^ K)
    (hE : ∀ e, E ≤ e → c e = 0) (Z : ℕ)
    (hZ : Z % 2 ^ (K * (D' + 1)) =
      (∑ e ∈ Finset.range E, c e * 2 ^ (K * e)) % 2 ^ (K * (D' + 1))) :
    digitsK K D' Z = (List.range (D' + 1)).map c := by
  set W := 2 ^ (K * (D' + 1)) with hW
  set g : ℕ → ℕ := fun e => c e * 2 ^ (K * e) with hg
  -- the sum over `range E` is congruent to the sum over `range (D' + 1)`
  have hkey : (∑ e ∈ Finset.range E, g e) % W
      = (∑ e ∈ Finset.range (D' + 1), g e) % W := by
    rcases le_total E (D' + 1) with h | h
    · congr 1
      apply Finset.sum_subset (Finset.range_subset_range.2 h)
      intro x hx hx'
      have : E ≤ x := by simpa [Finset.mem_range] using hx'
      simp [hg, hE x this]
    · rw [← Finset.sum_range_add_sum_Ico _ h]
      have hdvd : W ∣ ∑ e ∈ Finset.Ico (D' + 1) E, g e := by
        apply Finset.dvd_sum
        intro e he
        rw [Finset.mem_Ico] at he
        apply Dvd.dvd.mul_left
        rw [hW]
        apply Nat.pow_dvd_pow
        exact Nat.mul_le_mul_left K (by omega)
      obtain ⟨t, ht⟩ := hdvd
      rw [ht, Nat.add_mul_mod_self_left]
  have hmod : ∀ x a k t : ℕ, x % (a * (k * t)) / a % k = x / a % k := by
    intro x a k t
    rw [Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (Dvd.intro t rfl)]
  have hZmod : Z % W = (∑ e ∈ Finset.range (D' + 1), g e) % W := hZ.trans hkey
  have hA : ∑ e ∈ Finset.range (D' + 1), g e
      = ∑ e ∈ Finset.range (D' + 1), c e * (2 ^ K) ^ e :=
    Finset.sum_congr rfl (fun e _ => by simp [hg, pow_mul])
  have hdig : ∀ j ≤ D', Z / 2 ^ (K * j) % 2 ^ K = c j := by
    intro j hj
    obtain ⟨r, hr⟩ : ∃ r, D' = j + r := ⟨D' - j, by omega⟩
    have hWe : W = 2 ^ (K * j) * (2 ^ K * 2 ^ (K * r)) := by
      rw [hW, ← pow_add, ← pow_add]
      congr 1
      subst hr
      ring
    have h1 : Z / 2 ^ (K * j) % 2 ^ K = (Z % W) / 2 ^ (K * j) % 2 ^ K := by
      rw [hWe, hmod]
    have h2 : (∑ e ∈ Finset.range (D' + 1), g e) % W / 2 ^ (K * j) % 2 ^ K
        = (∑ e ∈ Finset.range (D' + 1), g e) / 2 ^ (K * j) % 2 ^ K := by
      rw [hWe, hmod]
    rw [h1, hZmod, h2, hA, pow_mul]
    exact ekron_digit (2 ^ K) (by positivity) (D' + 1) c (fun e he => hc e (by omega)) j (by omega)
  unfold digitsK
  apply List.map_congr_left
  intro e he
  rw [List.mem_range] at he
  exact hdig e (by omega)

end RingCSP.Cont
