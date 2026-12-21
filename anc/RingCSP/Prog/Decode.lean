module

public import RingCSP.Prog.TruncCoef

@[expose] public section

namespace RingCSP.Prog.Bit

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg

private lemma decode_tcoef_expOf_inj {s D : ℕ} {e e' : Exps s D} (h : expOf e = expOf e') :
    e = e' := by
  funext i
  apply Fin.ext
  have := congrArg (fun f : Fin s →₀ ℕ => f i) h
  simpa [expOf] using this

theorem decode_tcoef_truncMap {s N D : ℕ} (hN : 1 ≤ N) (Z : MvPolynomial (Fin s) ℤ)
    (hZ : Z ∈ Box s D (2 ^ (N - 1))) :
    decode (fun e : Exps s D => tcoef (truncMap s N D Z) e) = Z := by
  have hZ' : (∀ i, Z.degreeOf i ≤ D) ∧ ∀ e, |Z.coeff e| < (2:ℤ) ^ (N - 1) := hZ
  haveI : NeZero (2 ^ N) := ⟨by positivity⟩
  have hN2 : (2:ℤ) ^ N = 2 * 2 ^ (N - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have hcoef : ∀ e : Exps s D,
      ((Z.coeff (expOf e) : ℤ) : ZMod (2 ^ N)).valMinAbs = Z.coeff (expOf e) := by
    intro e
    obtain ⟨h1, h2⟩ := abs_lt.mp (hZ'.2 (expOf e))
    rw [ZMod.valMinAbs_spec]
    refine ⟨rfl, Set.mem_Ioc.mpr ⟨?_, ?_⟩⟩ <;> push_cast <;> linarith [hN2]
  have hdec : decode (fun e : Exps s D => tcoef (truncMap s N D Z) e)
      = ∑ e : Exps s D, MvPolynomial.monomial (expOf e) (Z.coeff (expOf e)) := by
    unfold decode
    refine Finset.sum_congr rfl fun e _ => ?_
    show MvPolynomial.monomial (expOf e) ((tcoef (truncMap s N D Z) e).valMinAbs) = _
    rw [tcoef_truncMap, hcoef e]
  rw [hdec]
  ext m
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  by_cases hm : ∃ e : Exps s D, expOf e = m
  · obtain ⟨e0, rfl⟩ := hm
    rw [Finset.sum_eq_single e0]
    · rw [if_pos rfl]
    · intro e _ hne
      have hne' : ¬ (expOf e = expOf e0) := fun h => hne (decode_tcoef_expOf_inj h)
      rw [if_neg hne']
    · intro h
      exact absurd (Finset.mem_univ _) h
  · have hz : Z.coeff m = 0 := by
      by_contra hne
      apply hm
      have hmem : m ∈ Z.support := MvPolynomial.mem_support_iff.mpr hne
      have hlt : ∀ i, m i < D + 1 := fun i => by
        have h1 := MvPolynomial.monomial_le_degreeOf i hmem
        have h2 := hZ'.1 i
        omega
      refine ⟨fun i => ⟨m i, hlt i⟩, ?_⟩
      exact Finsupp.ext fun i => by simp [expOf]
    rw [hz]
    apply Finset.sum_eq_zero
    intro e _
    have hne' : ¬ (expOf e = m) := fun h => hm ⟨e, h⟩
    rw [if_neg hne']

end RingCSP.Prog.Bit
