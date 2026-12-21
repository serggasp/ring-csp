module

public import RingCSP.Space4.Defs
public import RingCSP.Space2.RSubst
public import RingCSP.Costs.LSub

@[expose] public section

namespace RingCSP.Space4

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecSpace RingCSPSpecSpace2 RingCSPSpecCosts RingCSP.Space
  RingCSP.Space2 RingCSP.Group2.Mps RingCSP.Costs.Lin

variable (n s D : ℕ) (sh : List (List ℕ))

/-- `rsubQ` computes `rsubQV` into register `r`, from any start registers, over every ring. -/
theorem rsubQ_correct (q : CoefIdx (lP n sh) s D) :
    RCorrectAt (rsubQ n s D sh q) (fun _ _ => True) (rsubQV n s D sh q) := by
  intro r R _ _ h regs
  unfold rsubQ rsubQV
  generalize toQuery (lM n sh) (lM_p_pos n sh) q.1 q.2.1 = tq
  obtain ⟨c, i, ℓ, y, ℓ'⟩ := tq
  dsimp only
  split_ifs <;> simp [rrunFrom, rstep, Function.update_apply] <;> ring

/-- `rsubQ … q r` names only the registers `r` and `r + 1`. -/
theorem rsubQ_regs (q : CoefIdx (lP n sh) s D) : RRegsIn (rsubQ n s D sh q) 2 := by
  intro r ins hins i hi
  unfold rsubQ at hins
  generalize toQuery (lM n sh) (lM_p_pos n sh) q.1 q.2.1 = tq at hins
  obtain ⟨c, i', ℓ, y, ℓ'⟩ := tq
  dsimp only at hins
  split_ifs at hins <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hins <;> rcases hins with rfl | rfl | rfl | rfl <;>
    simp [RInstr.regs] at hi <;> omega

/-- `rsubQ` has no multiplication and at most four instructions. -/
theorem rBitCost_rsubQ_le (cm co : ℕ) (q : CoefIdx (lP n sh) s D) (r : ℕ) :
    rBitCost cm co (rsubQ n s D sh q r) ≤ 4 * co := by
  unfold rsubQ
  generalize toQuery (lM n sh) (lM_p_pos n sh) q.1 q.2.1 = tq
  obtain ⟨c, i, ℓ, y, ℓ'⟩ := tq
  dsimp only
  split_ifs <;> simp [rBitCost] <;> omega

/-- On the oracle of the formula and the matrix, `rsubQV` is the coefficient oracle of the
expanded shape (`runO_subQ` for the register version). -/
theorem rsubQV_lOracle (N : ℕ) (F : List (List (ℕ × Bool))) (a : Fin s → Fin n → ℕ)
    (q : CoefIdx (lP n (occ F)) s D) :
    rsubQV n s D (occ F) q (ZMod (2 ^ N)) (lOracle (ZMod (2 ^ N)) n s F a) =
      coefOracle (lP n (occ F)) s N D
        (fP (lM n (occ F)) (lM_p_pos n (occ F)) _ (lH n s (occ F) (polOf F) a)) q := by
  unfold coefOracle fP rsubQV
  generalize toQuery (lM n (occ F)) (lM_p_pos n (occ F)) q.1 q.2.1 = tq
  obtain ⟨c, i, ℓ, y, ℓ'⟩ := tq
  simp only [lH]
  have hexp : ∀ x : Fin n, colE a x = expOf q.2.2 ↔
      (fun j => a j x) = fun j => ((q.2.2 j : Fin (D + 1)) : ℕ) := by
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
    · simp only [hy, if_true, MvPolynomial.coeff_monomial, lOracle]
      simp only [hexp]
      split_ifs <;> simp_all
    · simp only [hy, if_false, MvPolynomial.coeff_one, hz]
      by_cases h0 : q.2.2 = 0
      · simp [h0]
      · simp [h0]
  · rw [dif_neg hc, dif_neg hc]
    have hp : lOracle (ZMod (2 ^ N)) n s F a (.inl (c - n, i)) =
        if polOf F (c - n) i = true then 1 else 0 := rfl
    by_cases h0 : q.2.2 = 0
    · have h2 := hz.2 h0
      rw [← h2]
      simp only [ne_eq, h0, not_true_eq_false, if_false]
      cases hb : polOf F (c - n) i <;>
        split_ifs <;> simp_all [MvPolynomial.coeff_one] <;> tauto
    · have h1 : ¬ (0 : Fin s →₀ ℕ) = expOf q.2.2 := fun h => h0 (hz.1 h)
      simp only [ne_eq, h0, not_false_eq_true, if_true, lOracle]
      split_ifs <;> simp_all [MvPolynomial.coeff_one, h1]

end RingCSP.Space4
