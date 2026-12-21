module

public import RingCSP.WFree.Orth

@[expose] public section

namespace RingCSP.WFree

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecCont RingCSP.Unif RingCSP.UnifSeg RingCSP.Cont RingCSP.ContSp
  RingCSP.Value

/-- **N4.** The discrete Fourier sum over the Teichmüller points returns the coefficient
`c e'` of a polynomial of degree `< E ≤ q − 1` (as `ptSumM`, `ptFin` compute it: each term
reduced modulo `q^K`, the sum not reduced). -/
theorem fourier_coef (q K E e' : ℕ) (c : ℕ → ℕ) (hq : q.Prime) (hK : 1 ≤ K) (hE : E ≤ q - 1)
    (he : e' < E) (hc : c e' < q ^ K) :
    invQm1 q K * (∑ j ∈ Finset.range (q - 1),
        powMod (teich q K (j + 1)) ((q - 2) * e') (q ^ K) *
          ((∑ i ∈ Finset.range E, c i * teich q K (j + 1) ^ i) % q ^ K) % q ^ K) % q ^ K = c e' := by
  have hq2 : 2 ≤ q := hq.two_le
  obtain ⟨r, hr⟩ : ∃ r, q = r + 2 := ⟨q - 2, by omega⟩
  have hq1 : q - 1 = r + 1 := by omega
  have hq2' : q - 2 = r := by omega
  have hEr : E ≤ r + 1 := by omega
  -- the exponents `(q−2)e' + i` with `i ≠ e'` are not multiples of `q − 1`
  have N4_nd : ∀ i, i < E → i ≠ e' → ¬ (q - 1) ∣ (q - 2) * e' + i := by
    intro i hi hne hd
    obtain ⟨k, hk⟩ := hd
    rw [hq1, hq2'] at hk
    have hi' : i ≤ r := by omega
    have he' : e' ≤ r := by omega
    rcases lt_trichotomy k e' with h | h | h
    · have h1 : r * (k + 1) ≤ r * e' := Nat.mul_le_mul_left r h
      nlinarith
    · subst h
      apply hne
      nlinarith
    · have h1 : r * (e' + 1) ≤ r * k := Nat.mul_le_mul_left r h
      nlinarith
  -- the Fourier sum of the cast
  have hterm : ∀ j : ℕ, ((powMod (teich q K (j + 1)) ((q - 2) * e') (q ^ K) *
          ((∑ i ∈ Finset.range E, c i * teich q K (j + 1) ^ i) % q ^ K) % q ^ K : ℕ) : ZMod (q ^ K)) =
        ∑ i ∈ Finset.range E, (c i : ZMod (q ^ K)) *
          ((teich q K (j + 1) : ℕ) : ZMod (q ^ K)) ^ ((q - 2) * e' + i) := by
    intro j
    simp only [ZMod.natCast_mod, Nat.cast_mul, powMod_eq, Nat.cast_sum, Nat.cast_pow]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pow_add]
    ring
  have horth : ∀ i : ℕ, (∑ j ∈ Finset.range (q - 1),
      ((teich q K (j + 1) : ℕ) : ZMod (q ^ K)) ^ ((q - 2) * e' + i)) =
        if (q - 1) ∣ (q - 2) * e' + i then ((q - 1 : ℕ) : ZMod (q ^ K)) else 0 :=
    fun i => orth_sum q K _ hq hK
  have hfin : ((invQm1 q K * (∑ j ∈ Finset.range (q - 1),
        powMod (teich q K (j + 1)) ((q - 2) * e') (q ^ K) *
          ((∑ i ∈ Finset.range E, c i * teich q K (j + 1) ^ i) % q ^ K) % q ^ K) : ℕ) : ZMod (q ^ K))
      = ((c e' : ℕ) : ZMod (q ^ K)) := by
    rw [Nat.cast_mul, Nat.cast_sum]
    simp only [hterm]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, horth]
    rw [Finset.sum_eq_single e']
    · have hdvd : (q - 1) ∣ (q - 2) * e' + e' := ⟨e', by rw [hq1, hq2']; ring⟩
      simp only [hdvd, ↓reduceIte]
      linear_combination ((c e' : ℕ) : ZMod (q ^ K)) * invQm1_spec q K hq2 hK
    · intro b hb hne
      simp only [N4_nd b (Finset.mem_range.1 hb) hne, ↓reduceIte, mul_zero]
    · intro h
      exact absurd (Finset.mem_range.2 he) h
  have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).1 hfin
  rwa [Nat.mod_eq_of_lt hc] at hmod

end RingCSP.WFree
