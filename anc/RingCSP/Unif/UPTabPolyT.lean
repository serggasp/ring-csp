module

public import RingCSP.Unif.UPDefs
public import RingCSP.Unif.PcCSize
public import ToTuring.Lib.Unary
public import ToTuring.Lib.Int
public import ToTuring.Lib.Nat2
public import RingCSP.Unif.UPTabEqTop
public import RingCSP.Unif.UPTabPolyPieces

@[expose] public section

namespace RingCSP.Unif

open RingCSPSpec RingCSPSpecUniform RingCSP.Rcsp RingCSP.Alg Groundwork

/-- **P10.** -/
theorem polyT_tab (c1 : ℕ) : ∃ cp : ℕ,
    PolyT fun p : List Unit × ℕ => if 2 ^ (cp * p.2) ≤ p.1.length then piecesTab c1 p.2 else default := by
  obtain ⟨cQ, cq, hcq, heq⟩ := piecesTabQ_eq c1
  refine ⟨cq, ?_⟩
  have hL : PolyT fun p : List Unit × ℕ => p.1.length := by fun_prop
  have hU : Groundwork.Unary fun p : List Unit × ℕ => cq * min p.2 p.1.length :=
    Groundwork.Unary.mul (Groundwork.Unary.const cq)
      (Groundwork.PolyT.unary_min_length (by fun_prop) (by fun_prop))
  have hc : PolyT fun p : List Unit × ℕ => decide (2 ^ (cq * min p.2 p.1.length) ≤ p.1.length) :=
    Groundwork.PolyT.decide_le (Groundwork.PolyT.two_pow hU) hL
  have h1 : PolyT fun p : List Unit × ℕ =>
      if 2 ^ (cq * min p.2 p.1.length) ≤ p.1.length then piecesTabQ c1 cQ p.1 p.2 else default :=
    Groundwork.PolyT.ite' (c := fun p : List Unit × ℕ => 2 ^ (cq * min p.2 p.1.length) ≤ p.1.length)
      hc (polyT_piecesTabQ c1 cQ) (Groundwork.PolyT.const _)
  refine h1.congr fun p => ?_
  by_cases hk : p.2 ≤ p.1.length
  · rw [min_eq_left hk]
    by_cases h : 2 ^ (cq * p.2) ≤ p.1.length
    · rw [if_pos h, if_pos h]
      exact heq p.1 p.2 h
    · rw [if_neg h, if_neg h]
  · have hlt : p.1.length < p.2 := by omega
    rw [min_eq_right hlt.le]
    have hA : ¬ 2 ^ (cq * p.1.length) ≤ p.1.length := by
      have h1 : p.1.length ≤ cq * p.1.length := Nat.le_mul_of_pos_left _ (by omega)
      have h2 : p.1.length < 2 ^ p.1.length := Nat.lt_two_pow_self
      have h3 : 2 ^ p.1.length ≤ 2 ^ (cq * p.1.length) := Nat.pow_le_pow_right (by norm_num) h1
      omega
    have hB : ¬ 2 ^ (cq * p.2) ≤ p.1.length := by
      have h4 : p.2 ≤ cq * p.2 := Nat.le_mul_of_pos_left _ (by omega)
      have h5 : 2 ^ p.2 ≤ 2 ^ (cq * p.2) := Nat.pow_le_pow_right (by norm_num) h4
      have h6 : p.2 < 2 ^ p.2 := Nat.lt_two_pow_self
      omega
    rw [if_neg hA, if_neg hB]

end RingCSP.Unif
