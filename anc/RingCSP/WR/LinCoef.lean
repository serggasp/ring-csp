module

public import RingCSP.WR.LinTransl
public import RingCSP.Prog.CompileRun

@[expose] public section

namespace RingCSP.WR.Lin

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecWRate RingCSP.Prog.Bit Algolean.Algorithms

theorem linProg_correct (A : WRAlg) {n s W : ℕ} (F : Clauses n) (a : Fin s → Fin n → Fin (W + 1))
    (hA : ∀ (R : Type) [CommRing R], (2 : R) ^ (n + 1) = 0 → ∀ f : (linI n F).Vals R,
      (runO R ((linI n F).oracle f) (A (linI n F) (n + 1))).getLast? = some ((linI n F).Z R f))
    (v : Exps s (n * W)) :
    (runO (ZMod (2 ^ (n + 1))) (linOracle a (n + 1)) (linProg A n s W F)).getD (linOut A n s W F v) 0 =
      (numV F a v : ZMod (2 ^ (n + 1))) := by
  set T := TruncRing s (n + 1) (n * W)
  set P := A (linI n F) (n + 1) with hPdef
  set f : (linI n F).Vals T := fun c x => linG a c fun y => (if x y then (1 : Fin 2) else 0 : Fin 2)
    with hf
  have h2 : (2 : T) ^ (n + 1) = 0 := by
    have e1 : (2 : T) ^ (n + 1) = ((2 ^ (n + 1) : ℕ) : T) := by push_cast; ring
    rw [e1, ← map_natCast (algebraMap (ZMod (2 ^ (n + 1))) T), ZMod.natCast_self, map_zero]
  have hA' := hA T h2 f
  have hrun := runSLP_map_toIns (F := F) T (linG a) P
  have hlen : (runO T ((linI n F).oracle f) P).length = P.length := by
    rw [RingCSP.Prog.runO_eq_foldl, length_foldl_oStep]; simp
  have hL : 1 ≤ P.length := by
    rcases Nat.eq_zero_or_pos P.length with h | h
    · rw [List.length_eq_zero_iff] at h
      rw [h] at hA'
      simp [runO] at hA'
    · exact h
  have hlast : (runO T ((linI n F).oracle f) P).getD (P.length - 1) 0 = (linI n F).Z T f := by
    rw [List.getLast?_eq_getElem?, hlen] at hA'
    rw [List.getD_eq_getElem?_getD, hA']
    rfl
  have hc := compile_run (linG a) (P.map toIns) (fun q => tcoef (linG a q.1 q.2.1) q.2.2)
    (fun _ _ _ => rfl) (P.length - 1) (by simp; omega) v
  rw [List.length_map] at hc
  unfold linProg linOut
  rw [runO_map_postQ, ← hPdef, hc, hrun, hlast]
  have hZ : (linI n F).Z T f = truncMap s (n + 1) (n * W)
      (∑ φ : Fin n → Bool, if (∀ cl ∈ F, ∃ l ∈ cl, φ l.1 = l.2) then
        MvPolynomial.monomial (∑ c, if φ c then
          Finsupp.equivFunOnFinite.symm (fun j => (a j c : ℕ)) else 0) (1 : ℤ) else 0) := by
    rw [WRInst.Z, map_sum]
    refine Finset.sum_congr rfl fun (φ : Fin n → Bool) _ => ?_
    split_ifs with h1 h2 h2
    · rw [MvPolynomial.monomial_sum_one, map_prod]
      refine Finset.prod_congr rfl fun c _ => ?_
      simp only [hf, linG, tPow]
      rcases Bool.eq_false_or_eq_true (φ c) with h | h <;> simp [h]
    · exact absurd h1 h2
    · exact absurd h2 h1
    · rw [map_zero]
  rw [hZ, tcoef_truncMap]
  have hiff : ∀ φ : Fin n → Bool, ((∑ c, if φ c then
      Finsupp.equivFunOnFinite.symm (fun j => (a j c : ℕ)) else 0) = expOf v ↔
      ∀ j, (∑ i, if φ i then (a j i : ℕ) else 0) = (v j : ℕ)) := by
    intro φ
    rw [Finsupp.ext_iff]
    refine forall_congr' fun j => ?_
    rw [Finsupp.finsetSum_apply]
    simp only [expOf]
    refine Eq.congr_left (Finset.sum_congr rfl fun i _ => ?_)
    split_ifs <;> simp
  have hcoef : (∑ φ : Fin n → Bool,
      if (∀ cl ∈ F, ∃ l ∈ cl, φ l.1 = l.2) then
        MvPolynomial.monomial (∑ c, if φ c then
          Finsupp.equivFunOnFinite.symm (fun j => (a j c : ℕ)) else 0) (1 : ℤ) else 0).coeff (expOf v) =
      (numV F a v : ℤ) := by
    rw [MvPolynomial.coeff_sum, numV, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun φ _ => ?_
    simp only [← hiff φ]
    split_ifs with h1 h2 h2 <;> simp_all [MvPolynomial.coeff_monomial]
  rw [hcoef, Int.cast_natCast]

end RingCSP.WR.Lin
