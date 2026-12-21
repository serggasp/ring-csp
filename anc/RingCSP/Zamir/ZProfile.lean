module

public import RingCSP.Zamir.ZDefs

@[expose] public section

namespace RingCSP.Zamir

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecCont RingCSPSpecZamir RingCSP.Cont RingCSP.Cont.SC

/-- The load profile of a good bucketing: exponents `e_i = size t_i` with `t_i < 2^{e_i}`,
`e_i ≤ E` and `Σ_i 4^{e_i} ≤ Λ`. -/
theorem zProfile_good (m : ℕ) (ts : List ℕ) (hlen : ts.length = zBm m) (hsum : ts.sum = 2 * m)
    (hsq : zBm m * (ts.map (· ^ 2)).sum ≤ zBm m * (2 * m) + 2 * (2 * m) * (2 * m - 1)) :
    ((ts.map Nat.size).map fun e => 4 ^ min e (zEm m)).sum ≤ zLamm m ∧
      ∀ x ∈ ts, Nat.size x ≤ zEm m ∧ x < 2 ^ Nat.size x := by
  have hBpos : 0 < zBm m := by
    unfold zBm
    exact Nat.succ_pos _
  have hs : 1 ≤ zSm m := by
    unfold zSm
    have h0 : (0 : ℕ) ∈ (List.range (zLg m + 1)).filter fun k => decide (k ^ 4 ≤ zLg m) := by
      simp
    have := List.length_pos_of_mem h0
    omega
  -- `2m < s B`, from `B = 2m / s + 1`
  have h2m : 2 * m < zSm m * zBm m := by
    unfold zBm
    exact Nat.lt_mul_div_succ (2 * m) (show 0 < zSm m by omega)
  have hX : 2 * m - 1 ≤ zSm m * zBm m := le_trans (Nat.sub_le _ _) h2m.le
  have hX2 : m * (2 * m - 1) ≤ m * (zSm m * zBm m) := Nat.mul_le_mul (le_refl m) hX
  -- the quadratic budget: `4 Σ x² ≤ 8m + 16 s m`
  have hQ : 4 * (ts.map (· ^ 2)).sum ≤ 8 * m + 16 * zSm m * m := by
    have hmul : zBm m * (4 * (ts.map (· ^ 2)).sum) ≤ zBm m * (8 * m + 16 * zSm m * m) := by
      nlinarith [hsq, hX2]
    exact Nat.le_of_mul_le_mul_left hmul hBpos
  -- pointwise: `4^{size x} ≤ 1 + 4 x²`
  have hpt : ∀ x : ℕ, 4 ^ Nat.size x ≤ 1 + 4 * x ^ 2 := by
    intro x
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · simp
    · have hpos : 0 < Nat.size x := Nat.size_pos.mpr hx
      obtain ⟨k, hk⟩ : ∃ k, Nat.size x = k + 1 := ⟨Nat.size x - 1, by omega⟩
      have h1 : 2 ^ k ≤ x := Nat.lt_size.mp (by omega)
      have h4 : (4 : ℕ) ^ k = (2 ^ k) ^ 2 := by
        rw [sq, ← mul_pow]
        norm_num
      have h5 : (2 ^ k) ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left h1 2
      rw [hk, pow_succ, h4]
      nlinarith [h5]
  -- the sum over the list
  have key : ∀ l : List ℕ, (∀ x ∈ l, Nat.size x ≤ zEm m) →
      ((l.map Nat.size).map fun e => 4 ^ min e (zEm m)).sum ≤
        l.length + 4 * (l.map fun x => x ^ 2).sum := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a l ih =>
      intro h
      have ha : Nat.size a ≤ zEm m := h a (by simp)
      have hl := ih (fun x hx => h x (by simp [hx]))
      simp only [List.map_cons, List.sum_cons, List.length_cons, min_eq_left ha]
      have := hpt a
      linarith
  have hsize : ∀ x ∈ ts, Nat.size x ≤ zEm m := by
    intro x hx
    have hx2 : x ≤ 2 * m := by
      have := List.le_sum_of_mem hx
      omega
    unfold zEm
    exact Nat.size_le_size hx2
  refine ⟨?_, fun x hx => ⟨hsize x hx, Nat.lt_size_self x⟩⟩
  have h1 := key ts hsize
  rw [hlen] at h1
  unfold zLamm
  linarith

end RingCSP.Zamir
