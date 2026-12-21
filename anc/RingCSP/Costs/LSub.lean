module

public import RingCSP.Costs.LinBitDefs
public import RingCSP.Prog.Translate

@[expose] public section

namespace RingCSP.Costs.Lin

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecCosts RingCSP.Group2.Mps

theorem runO_subQ (n s D N : ℕ) (F : List (List (ℕ × Bool))) (a : Fin s → Fin n → ℕ)
    (q : CoefIdx (lP n (occ F)) s D) :
    (runO (ZMod (2 ^ N)) (lOracle (ZMod (2 ^ N)) n s F a) (subQ n s D (occ F) q)).getLast? =
      some (coefOracle (lP n (occ F)) s N D
        (fP (lM n (occ F)) (lM_p_pos n (occ F)) _ (lH n s (occ F) (polOf F) a)) q) := by
  unfold coefOracle fP subQ
  generalize toQuery (lM n (occ F)) (lM_p_pos n (occ F)) q.1 q.2.1 = tq
  obtain ⟨c, i, ℓ, y, ℓ'⟩ := tq
  simp only [lH]
  have hexp : ∀ x : Fin n, colE a x = expOf q.2.2 ↔ (fun j => a j x) = fun j => ((q.2.2 j : Fin (D + 1)) : ℕ) := by
    intro x
    unfold colE expOf
    exact Equiv.apply_eq_iff_eq _
  have hz : (0 : Fin s →₀ ℕ) = expOf q.2.2 ↔ q.2.2 = 0 := by
    unfold expOf
    rw [Finsupp.ext_iff, funext_iff]
    simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.equivFunOnFinite_symm_apply_apply,
      Pi.zero_apply]
    refine forall_congr' fun j => ?_
    rw [eq_comm, ← Fin.val_eq_val]
    rfl
  by_cases hc : (c : ℕ) < n
  · rw [dif_pos hc, dif_pos hc]
    by_cases hy : (y : ℕ) = 1
    · simp only [hy, if_true, MvPolynomial.coeff_monomial, runO, List.foldl_cons, List.foldl_nil,
        List.nil_append, List.getLast?_singleton, lOracle, Option.some.injEq]
      simp only [hexp]
      split_ifs <;> simp
    · simp only [hy, if_false, MvPolynomial.coeff_one, hz]
      by_cases h0 : q.2.2 = 0
      · simp [h0, runO]
      · simp [h0, runO]
  · rw [dif_neg hc, dif_neg hc]
    have hp : lOracle (ZMod (2 ^ N)) n s F a (.inl (c - n, i)) =
        if polOf F (c - n) i = true then 1 else 0 := rfl
    by_cases h0 : q.2.2 = 0
    · have h2 := hz.2 h0
      rw [← h2]
      simp only [ne_eq, h0, not_true_eq_false, if_false]
      cases hb : polOf F (c - n) i <;>
        split_ifs <;> simp_all [runO, MvPolynomial.coeff_one] <;> tauto
    · have h1 : ¬ (0 : Fin s →₀ ℕ) = expOf q.2.2 := fun h => h0 (hz.1 h)
      simp only [ne_eq, h0, not_false_eq_true, if_true, runO, List.foldl_cons, List.foldl_nil,
        List.nil_append, List.getLast?_singleton, Option.some.injEq]
      split_ifs <;> simp [MvPolynomial.coeff_one, h1]

theorem cost_subQ (n s D : ℕ) (sh : List (List ℕ)) (cm co : ℕ) (q : CoefIdx (lP n sh) s D) :
    ((subQ n s D sh q).map (RingCSP.Prog.iCost cm co)).sum ≤ 4 * co := by
  unfold subQ
  split
  split_ifs <;> simp [RingCSP.Prog.iCost] <;> omega

end RingCSP.Costs.Lin
