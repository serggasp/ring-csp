module

public import RingCSP.Costs.LinBitDefs

@[expose] public section

namespace RingCSP.Costs.Lin

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecCosts RingCSP.Group2.Mps

theorem coeff_decode {s N D : ℕ} (t : Exps s D → ZMod (2 ^ N)) (e : Exps s D) :
    (decode t).coeff (expOf e) = (t e).valMinAbs := by
  unfold decode
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  have hinj : ∀ e' : Exps s D, expOf e' = expOf e ↔ e' = e := by
    intro e'
    constructor
    · intro h
      funext i
      have := congrArg (fun f => f i) h
      simp [expOf] at this
      exact Fin.ext this
    · rintro rfl; rfl
  simp [hinj]

theorem val_of_valMinAbs {N : ℕ} (x : ZMod (2 ^ N)) (k : ℕ) (h : x.valMinAbs = k) :
    x.val = k := by
  have h1 : ((x.valMinAbs : ℤ) : ZMod (2 ^ N)) = x := ZMod.coe_valMinAbs x
  have h2 : (x.valMinAbs : ℤ) ≤ (2 ^ N : ℕ) / 2 := by
    have := ZMod.natAbs_valMinAbs_le x
    have := Int.le_natAbs (a := x.valMinAbs)
    omega
  rw [h] at h1 h2
  rw [← h1, Int.cast_natCast, ZMod.val_natCast]
  have : k < 2 ^ N := by
    have : (k : ℤ) < 2 ^ N := by
      have : (0:ℤ) < 2 ^ N := by positivity
      push_cast at h2
      omega
    exact_mod_cast this
  exact Nat.mod_eq_of_lt this

end RingCSP.Costs.Lin
