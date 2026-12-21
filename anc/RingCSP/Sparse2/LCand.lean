module

public import RingCSP.Sparse2.LDefs
public import RingCSP.Sparse2.LGfPoly

@[expose] public section

namespace RingCSP.Sparse2

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecSpace2 RingCSPSpecSparsify RingCSPSpecSparsify2 RingCSP.ContSp RingCSP.WFree

theorem LCand_aux : ∀ (n : ℕ) (x : List Bool), x.length = n →
    ∃ t < 2 ^ n, Nat.bits (2 ^ n + t) = x ++ [true] := by
  intro n
  induction n with
  | zero =>
    intro x hx
    rw [List.length_eq_zero_iff] at hx
    subst hx
    exact ⟨0, by norm_num, by norm_num⟩
  | succ n ih =>
    intro x hx
    cases x with
    | nil => simp at hx
    | cons b xs =>
      have hxs : xs.length = n := by simpa using hx
      obtain ⟨t, ht, hbits⟩ := ih xs hxs
      have hpos : 0 < 2 ^ n := by positivity
      refine ⟨2 * t + (if b then 1 else 0), ?_, ?_⟩
      · rw [pow_succ]
        cases b <;> simp <;> omega
      · have e : 2 ^ (n + 1) + (2 * t + (if b then 1 else 0))
            = 2 * (2 ^ n + t) + (if b then 1 else 0) := by
          rw [pow_succ]
          cases b <;> simp <;> ring
        rw [e]
        cases b with
        | false =>
          simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
          rw [Nat.bit0_bits _ (by omega), hbits]
          simp
        | true =>
          simp only [ite_true]
          rw [Nat.bit1_bits, hbits]
          simp

theorem LCand_length (μ t : ℕ) (ht : t < 2 ^ μ) : (candOf μ t).length = μ := by
  unfold candOf
  rw [List.length_dropLast, Nat.size_eq_bits_len]
  have h1 : (2 ^ μ + t).size ≤ μ + 1 := Nat.size_le.mpr (by rw [pow_succ]; omega)
  have h2 : μ < (2 ^ μ + t).size := Nat.lt_size.mpr (by omega)
  omega

theorem LCand_surj (μ : ℕ) (x : List Bool) (hx : x.length = μ) : ∃ t < 2 ^ μ, candOf μ t = x := by
  obtain ⟨t, ht, hb⟩ := LCand_aux μ x hx
  exact ⟨t, ht, by unfold candOf; rw [hb, List.dropLast_concat]⟩

theorem LCand_polyOf_range (fl : List Bool) :
    polyOf fl = Polynomial.X ^ fl.length +
      ∑ i ∈ Finset.range fl.length,
        (if fl.getD i false then 1 else 0 : Polynomial (ZMod 2)) * Polynomial.X ^ i := by
  unfold polyOf
  rw [Finset.sum_range]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp

theorem LCand_coef (a : ZMod 2) :
    (if decide (a = 1) = true then (1 : Polynomial (ZMod 2)) else 0) = Polynomial.C a := by
  have key : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
  rcases key a with rfl | rfl <;> simp

theorem LCand_monic (p : Polynomial (ZMod 2)) (hp : p.Monic) :
    ∃ t < 2 ^ p.natDegree, polyOf (candOf p.natDegree t) = p := by
  obtain ⟨t, ht, hc⟩ := LCand_surj p.natDegree
    (List.ofFn fun i : Fin p.natDegree => decide (p.coeff i = 1)) (List.length_ofFn ..)
  refine ⟨t, ht, ?_⟩
  rw [hc, LCand_polyOf_range, List.length_ofFn]
  conv_rhs => rw [hp.as_sum]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i < p.natDegree := Finset.mem_range.mp hi
  have hget : (List.ofFn fun j : Fin p.natDegree => decide (p.coeff j = 1)).getD i false
      = decide (p.coeff i = 1) := by
    simp [List.getD_eq_getElem?_getD, hi']
  rw [hget, LCand_coef]

end RingCSP.Sparse2
