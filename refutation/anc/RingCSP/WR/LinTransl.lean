module

public import RingCSP.WR.LinDefs
public import RingCSP.Prog.TruncCoef
public import RingCSP.Prog.Translate

@[expose] public section

namespace RingCSP.WR.Lin

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecWRate RingCSP.Prog.Bit Algolean.Algorithms

theorem runSLP_map_toIns {n : ℕ} {F : Clauses n} (R : Type) [CommRing R] (g : Fns (linShape n) R)
    (P : List (OInstr (linI n F).Query)) :
    runSLP (linShape n) R g (P.map toIns) =
      runO R ((linI n F).oracle fun c x => g c fun y => (if x y then (1 : Fin 2) else 0 : Fin 2)) P := by
  unfold runSLP runO
  rw [List.foldl_map]
  congr 1
  funext regs ins
  cases ins <;> rfl

theorem runO_map_postQ {n s W : ℕ} (a : Fin s → Fin n → Fin (W + 1))
    (P : List (OInstr (CoefIdx (linShape n) s (n * W)))) :
    runO (ZMod (2 ^ (n + 1))) (linOracle a (n + 1)) (P.map (postQ n s W)) =
      runO (ZMod (2 ^ (n + 1))) (fun q => tcoef (linG a q.1 q.2.1) q.2.2) P := by
  unfold runO
  rw [List.foldl_map]
  congr 1
  funext regs ins
  cases ins with
  | zero => rfl
  | one => rfl
  | neg i => rfl
  | add i j => rfl
  | mul i j => rfl
  | query q =>
    obtain ⟨c, y, e⟩ := q
    have hiff : (Finsupp.equivFunOnFinite.symm fun j => (a j c : ℕ)) = expOf e ↔
        ∀ j, (e j : ℕ) = (a j c : ℕ) := by
      simp [expOf, funext_iff, eq_comm]
    simp only [postQ, linG]
    by_cases hy : ((y ⟨c, Finset.mem_singleton_self c⟩ : Fin 2) : ℕ) = 1
    · simp only [hy, ite_true]
      by_cases he : ∀ j, (e j : ℕ) ≤ W
      · rw [dite_eq_left he]
        congr 1
        simp only [tcoef_truncMap, MvPolynomial.coeff_monomial, tPow, linOracle, hiff]
        split_ifs <;> simp_all
      · have hv : tcoef (truncMap s (n + 1) (n * W) (tPow a c)) e = 0 := by
          have hne : ¬ ((Finsupp.equivFunOnFinite.symm fun j => (a j c : ℕ)) = expOf e) := by
            rw [hiff]
            push_neg at he
            obtain ⟨j, hj⟩ := he
            intro h
            have := h j
            have := (a j c).isLt
            omega
          rw [tcoef_truncMap]
          simp only [tPow, MvPolynomial.coeff_monomial]
          rw [if_neg hne]
          simp
        rw [dite_eq_right he, hv]
    · simp only [hy, ite_false]
      rw [tcoef_one]
      by_cases h : e = 0 <;> simp [h]

theorem iCost_postQ {n s W : ℕ} (cm co : ℕ) (ins : OInstr (CoefIdx (linShape n) s (n * W))) :
    RingCSP.Prog.iCost cm co (postQ n s W ins) = RingCSP.Prog.iCost cm co ins := by
  cases ins with
  | zero => rfl
  | one => rfl
  | neg i => rfl
  | add i j => rfl
  | mul i j => rfl
  | query q =>
    simp only [postQ]
    split_ifs <;> rfl

end RingCSP.WR.Lin
