module

public import RingCSP.Par.PreRun
public import RingCSP.Par.SubstRun
public import RingCSP.Par.ZSum
public import RingCSP.Par.RShapeZ
public import RingCSP.Prog.RunO

@[expose] public section

namespace RingCSP.Par

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecWRate RingCSPSpecParity

/-- The inner program of a route is nonempty: its last result is the last result of the whole. -/
private lemma p11_getLastD_append {R : Type} [CommRing R] (A B : List R) (x : R)
    (h : B.getLast? = some x) : (A ++ B).getLastD 0 = x := by
  simp [List.getLastD_eq_getLast?, h]

/-- Register `1` of `pre n` is `1`. -/
private lemma p11_pre_one (n D : ℕ) (w : Fin n → ℕ) (ω : Fin n → Fin (2 * n)) :
    (runO (PRing D) (dOracle D w ω) (pre n)).getD 1 0 = 1 := by
  have hP : runO (PRing D) (dOracle D w ω) (pre n) =
      ((List.finRange n).flatMap fun v : Fin n =>
        blockV (Bp n) (2 + (v : ℕ) * (Bp n + 2)) v).foldl
        (RingCSP.Prog.oStep (dOracle D w ω)) [0, 1] := by
    show List.foldl (RingCSP.Prog.oStep (dOracle D w ω)) [] (pre n) = _
    unfold pre
    rw [List.foldl_append]
    rfl
  rw [hP, RingCSP.Prog.Bit.getD_foldl_oStep (dOracle D w ω) _ [0, 1] (i := 1) (by simp)]
  rfl

/-- `2 = 0` in `PRing D`. -/
private lemma p11_two (D : ℕ) : (2 : PRing D) ^ 1 = 0 := by
  have e : (2 : MvPolynomial (Fin 1) (ZMod (2 ^ 1))) = 0 := by
    rw [← map_ofNat (MvPolynomial.C) 2, show (2 : ZMod (2 ^ 1)) = 0 from rfl, map_zero]
  have e2 : (2 : PRing D) = Ideal.Quotient.mk _ 2 := (map_ofNat _ 2).symm
  rw [pow_one, e2, e, map_zero]

theorem length_progWR (AW : WRAlg) {n : ℕ} (I : PInst n) :
    (progWR AW I).length = (pre n).length + (AW (toWR I) 1).length := by
  unfold progWR
  rw [List.length_append, length_substQ]

theorem length_progS (AS : Alg) {n : ℕ} (I : PInst n) :
    (progS AS I).length = (pre n).length + (AS (rShape I)).length := by
  unfold progS
  rw [List.length_append, length_substQ, List.length_map]

theorem progWR_last (AW : WRAlg) {n : ℕ} (I : PInst n) (D : ℕ) (w : Fin n → ℕ)
    (ω : Fin n → Fin (2 * n))
    (hAW : ∀ (R : Type) [CommRing R], (2 : R) ^ 1 = 0 → ∀ f : (toWR I).Vals R,
      (runO R ((toWR I).oracle f) (AW (toWR I) 1)).getLast? = some ((toWR I).Z R f)) :
    (runO (PRing D) (dOracle D w ω) (progWR AW I)).getLastD 0 = (∑ X : Finset (Fin n), (I.extCount X : PRing D) * tT D ^ eSum (eExp n w ω) X) := by
  have hpos : 0 < (pre n).length := by rw [length_pre]; positivity
  have hσ : ∀ (q : (toWR I).Query) (r : ℕ), sigWR I q = .reg r → r < (pre n).length := by
    intro q r hq
    unfold sigWR at hq
    split_ifs at hq with h
    · cases hq
      exact uIdx_lt n q.1
  have hor : (fun q : (toWR I).Query => (sigWR I q).val (runO (PRing D) (dOracle D w ω) (pre n)))
      = (toWR I).oracle (uVals I (fun v => tT D ^ eExp n w ω v)) := by
    funext q
    obtain ⟨v, a⟩ := q
    unfold sigWR WRInst.oracle uVals QRef.val
    split_ifs with h
    · exact (pre_run n D w ω).2 v
    · rfl
  have hB := hAW (PRing D) (p11_two D) (uVals I (fun v => tT D ^ eExp n w ω v))
  unfold progWR
  rw [runO_append_substQ (dOracle D w ω) (pre n) (sigWR I) (AW (toWR I) 1) hpos
    (pre_run n D w ω).1 hσ, hor]
  rw [p11_getLastD_append _ _ _ hB, wrZ_eq]
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [eSum, Finset.prod_pow_eq_pow_sum]

theorem progS_last (AS : Alg) {n : ℕ} (I : PInst n) (D : ℕ) (w : Fin n → ℕ)
    (ω : Fin n → Fin (2 * n))
    (hAS : ∀ (R : Type) [CommRing R] (f : Fns (rShape I) R),
      (runSLP (rShape I) R f (AS (rShape I))).getLast? = some (partitionFn (rShape I) R f)) :
    (runO (PRing D) (dOracle D w ω) (progS AS I)).getLastD 0 = (∑ X : Finset (Fin n), (I.extCount X : PRing D) * tT D ^ eSum (eExp n w ω) X) := by
  have hpos : 0 < (pre n).length := by rw [length_pre]; positivity
  have hσ : ∀ (q : EvalIdx (rShape I)) (r : ℕ), sigS I q = .reg r → r < (pre n).length := by
    have key : ∀ (c : Fin (rShape I).m) (y : (rShape I).Assign ((rShape I).scope c)) (r : ℕ),
        sigS I ⟨c, y⟩ = .reg r → r < (pre n).length := by
      intro c
      induction c using Fin.addCases with
      | left c' =>
        induction c' using Fin.addCases with
        | left c'' =>
          intro y r hq
          unfold sigS at hq
          erw [Fin.addCases_left, Fin.addCases_left] at hq
          split_ifs at hq
        | right v =>
          intro y r hq
          unfold sigS at hq
          erw [Fin.addCases_left, Fin.addCases_right] at hq
          split_ifs at hq with h
          · cases hq
            exact uIdx_lt n v
      | right x =>
        intro y r hq
        unfold sigS at hq
        erw [Fin.addCases_right] at hq
        cases hq
    intro q r hq
    exact key q.1 q.2 r hq
  have hz := (pre_run n D w ω).1
  set regs := runO (PRing D) (dOracle D w ω) (pre n) with hregs
  have hM : runO (PRing D) (fun q => (sigS I q).val regs)
      ((AS (rShape I)).map (RingCSPSpecProg.ofInstr _)) =
      runSLP (rShape I) (PRing D) (fun c y => (sigS I ⟨c, y⟩).val regs) (AS (rShape I)) :=
    RingCSP.Prog.runO_map_ofInstr (rShape I) (PRing D) (fun c y => (sigS I ⟨c, y⟩).val regs) (AS (rShape I))
  have hS := hAS (PRing D) (fun c y => (sigS I ⟨c, y⟩).val regs)
  unfold progS
  rw [runO_append_substQ (dOracle D w ω) (pre n) (sigS I) _ hpos hz hσ, hM]
  rw [p11_getLastD_append _ _ _ hS, partitionFn_rShape I regs (fun v => tT D ^ eExp n w ω v) hz
    (p11_pre_one n D w ω)]
  · rw [wrZ_eq]
    refine Finset.sum_congr rfl fun X _ => ?_
    rw [eSum, Finset.prod_pow_eq_pow_sum]
  · intro v
    exact (pre_run n D w ω).2 v

end RingCSP.Par
