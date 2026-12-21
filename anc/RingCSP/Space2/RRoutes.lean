module

public import RingCSP.Space2.RPre
public import RingCSP.Par.Routes

@[expose] public section

namespace RingCSP.Space2

section

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecWRate RingCSPSpecParity RingCSPSpecSpace RingCSPSpecSpace2
open RingCSP.Space RingCSP.Par

/-! ## Helpers -/

private theorem P2_two (D : ℕ) : (2 : PRing D) ^ 1 = 0 := by
  have e : (2 : MvPolynomial (Fin 1) (ZMod (2 ^ 1))) = 0 := by
    rw [← map_ofNat (MvPolynomial.C) 2, show (2 : ZMod (2 ^ 1)) = 0 from rfl, map_zero]
  have e2 : (2 : PRing D) = Ideal.Quotient.mk _ 2 := (map_ofNat _ 2).symm
  rw [pow_one, e2, e, map_zero]

private theorem P2_foldr_le (k : ℕ) : ∀ l : List ℕ, (∀ i ∈ l, i < k) →
    (l.map (· + 1)).foldr max 0 ≤ k
  | [], _ => by simp
  | x :: xs, h => by
    simp only [List.map_cons, List.foldr_cons]
    exact max_le (by have := h x (by simp); omega)
      (P2_foldr_le k xs fun i hi => h i (by simp [hi]))

private theorem P2_rNumRegs_le {Q : Type} (P : List (RInstr Q)) (k : ℕ)
    (h : ∀ ins ∈ P, ∀ i ∈ ins.regs, i < k) : rNumRegs P ≤ k := by
  unfold rNumRegs
  apply P2_foldr_le
  intro i hi
  obtain ⟨ins, hins, hr⟩ := List.mem_flatMap.1 hi
  exact h ins hins i hr

private theorem P2_rrun_append {Q R : Type} [CommRing R] (env : Q → R) (P B : List (RInstr Q)) :
    rrun env (P ++ B) = B.foldl (rstep env) (rrun env P) := by
  unfold rrun
  rw [List.foldl_append]

/-- Two copies at the end: the output is the value of register `m`. -/
private theorem P2_tail {Q R : Type} [CommRing R] (env : Q → R) (P : List (RInstr Q)) (m : ℕ) :
    rrun env (P ++ [RInstr.neg 0 m, RInstr.neg 0 0]) 0 = rrun env P m := by
  rw [P2_rrun_append]
  simp [rstep]

private theorem P2_rBitCost_append {Q : Type} (cm co : ℕ) (A B : List (RInstr Q)) :
    rBitCost cm co (A ++ B) = rBitCost cm co A + rBitCost cm co B := by
  unfold rBitCost
  simp [List.map_append, List.sum_append]

private theorem P2_sigWR_lt {n : ℕ} (I : PInst n) :
    ∀ (q : (toWR I).Query) (u : ℕ), rsigWR I q = .reg u → u < n + 1 := by
  intro q u hq
  unfold rsigWR at hq
  split_ifs at hq with h <;> cases hq <;> exact Nat.lt_succ_of_lt q.1.isLt

private theorem P2_sigS_lt {n : ℕ} (I : PInst n) :
    ∀ (q : EvalIdx (rShape I)) (u : ℕ), rsigS I q = .reg u → u < n + 1 := by
  have key : ∀ (c : Fin (rShape I).m) (y : (rShape I).Assign ((rShape I).scope c)) (u : ℕ),
      rsigS I ⟨c, y⟩ = .reg u → u < n + 1 := by
    intro c
    induction c using Fin.addCases with
    | left c' =>
      induction c' using Fin.addCases with
      | left c'' =>
        intro y u hq
        unfold rsigS at hq
        erw [Fin.addCases_left, Fin.addCases_left] at hq
        split_ifs at hq <;> cases hq
      | right v =>
        intro y u hq
        unfold rsigS at hq
        erw [Fin.addCases_left, Fin.addCases_right] at hq
        split_ifs at hq with h <;> cases hq <;> exact Nat.lt_succ_of_lt v.isLt
    | right x =>
      intro y u hq
      unfold rsigS at hq
      erw [Fin.addCases_right] at hq
      cases hq
  intro q u hq
  exact key q.1 q.2 u hq

/-! ## The partition function from register values (copy of `partitionFn_rShape`) -/

private lemma P2_scope_xv {n : ℕ} (I : PInst n) (v : Fin n) :
    (rShape I).scope (Fin.castAdd I.N (Fin.natAdd I.F.length v)) = {I.xv v} := by
  unfold rShape; dsimp only
  erw [Fin.addCases_left, Fin.addCases_right]

private lemma P2_scope_cl {n : ℕ} (I : PInst n) (c : Fin I.F.length) :
    (rShape I).scope (Fin.castAdd I.N (Fin.castAdd n c)) = ((I.F.get c).map Prod.fst).toFinset := by
  unfold rShape; dsimp only
  erw [Fin.addCases_left, Fin.addCases_left]

private lemma P2_val_xv {n : ℕ} (I : PInst n) {R : Type} [CommRing R] (regs : ℕ → R)
    (φ : (rShape I).FullAssign) (v : Fin n) :
    qrefVal regs (rsigS I ⟨(Fin.castAdd I.N (Fin.natAdd I.F.length v) : Fin (rShape I).m),
      fun y => φ y⟩) = if (φ (I.xv v) : ℕ) = 1 then regs (v : ℕ) else 1 := by
  unfold rsigS
  erw [Fin.addCases_left, Fin.addCases_right]
  dsimp only
  have hm : I.xv v ∈ (rShape I).scope (Fin.castAdd I.N (Fin.natAdd I.F.length v)) := by
    rw [P2_scope_xv]; exact Finset.mem_singleton_self _
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (by obtain ⟨⟨x, hx⟩, e, h⟩ := h1; simp only at e; subst e; exact h) h2
  · exact absurd ⟨⟨I.xv v, hm⟩, rfl, h2⟩ h1
  · rfl

private lemma P2_val_cl {n : ℕ} (I : PInst n) {R : Type} [CommRing R] (regs : ℕ → R)
    (φ : (rShape I).FullAssign) (c : Fin I.F.length) :
    qrefVal regs (rsigS I ⟨(Fin.castAdd I.N (Fin.castAdd n c) : Fin (rShape I).m),
      fun y => φ y⟩) = if ∃ l ∈ I.F.get c, decide ((φ l.1 : ℕ) = 1) = l.2 then 1 else 0 := by
  unfold rsigS
  erw [Fin.addCases_left, Fin.addCases_left]
  dsimp only
  have : (∃ x : ((rShape I).scope (Fin.castAdd I.N (Fin.castAdd n c))),
          (x.val, decide ((φ x : ℕ) = 1)) ∈ I.F.get c) ↔
      ∃ l ∈ I.F.get c, decide ((φ l.1 : ℕ) = 1) = l.2 := by
    constructor
    · rintro ⟨x, hx⟩; exact ⟨_, hx, rfl⟩
    · rintro ⟨l, hl, h⟩
      refine ⟨⟨l.1, ?_⟩, ?_⟩
      · rw [P2_scope_cl]
        exact List.mem_toFinset.2 (List.mem_map.2 ⟨l, hl, rfl⟩)
      · simp only [h]; exact hl
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (this.1 h1) h2
  · exact absurd (this.2 h2) h1
  · rfl

private lemma P2_val_x {n : ℕ} (I : PInst n) {R : Type} [CommRing R] (regs : ℕ → R)
    (φ : (rShape I).FullAssign) (x : Fin I.N) :
    qrefVal regs (rsigS I ⟨(Fin.natAdd (I.F.length + n) x : Fin (rShape I).m),
      fun y => φ y⟩) = 1 := by
  unfold rsigS
  erw [Fin.addCases_right]
  rfl

private lemma P2_finTwoEquiv_eq (a : Fin 2) : finTwoEquiv a = decide ((a : ℕ) = 1) := by
  fin_cases a <;> rfl

private theorem P2_partition {n : ℕ} (I : PInst n) {R : Type} [CommRing R] (regs : ℕ → R)
    (u : Fin n → R) (hu : ∀ v : Fin n, regs (v : ℕ) = u v) :
    partitionFn (rShape I) R (fun c y => qrefVal regs (rsigS I ⟨c, y⟩)) =
      (toWR I).Z R (uVals I u) := by
  classical
  unfold partitionFn WRInst.Z
  let e : (rShape I).FullAssign ≃ (Fin I.N → Bool) :=
    Equiv.piCongrRight (fun _ : Fin I.N => finTwoEquiv)
  refine Fintype.sum_equiv e _ _ (fun φ => ?_)
  have he : ∀ x, e φ x = decide ((φ x : ℕ) = 1) := fun x => P2_finTwoEquiv_eq _
  have hprod : ∏ c : Fin (rShape I).m, qrefVal regs (rsigS I ⟨c, fun x => φ x⟩) =
      (∏ c : Fin I.F.length, qrefVal regs (rsigS I
        ⟨(Fin.castAdd I.N (Fin.castAdd n c) : Fin (rShape I).m), fun x => φ x⟩)) *
      (∏ v : Fin n, qrefVal regs (rsigS I
        ⟨(Fin.castAdd I.N (Fin.natAdd I.F.length v) : Fin (rShape I).m), fun x => φ x⟩)) *
      ∏ x : Fin I.N, qrefVal regs (rsigS I
        ⟨(Fin.natAdd (I.F.length + n) x : Fin (rShape I).m), fun y => φ y⟩) := by
    erw [Fin.prod_univ_add, Fin.prod_univ_add]
  rw [hprod]
  simp only [P2_val_cl, P2_val_xv, P2_val_x, Finset.prod_const_one, mul_one, Finset.prod_boole,
    hu]
  have hsat : (∀ i ∈ (Finset.univ : Finset (Fin I.F.length)),
      ∃ l ∈ I.F.get i, decide ((φ l.1 : ℕ) = 1) = l.2) ↔ (toWR I).Sat (e φ) := by
    simp only [Finset.mem_univ, true_implies, WRInst.Sat]
    constructor
    · intro h cl hcl
      obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hcl
      exact h i
    · intro h i
      exact h _ (List.get_mem _ _)
  have hu' : ∀ c : Fin n, uVals I u c (fun x : (toWR I).scope c => e φ x.1) =
      if (φ (I.xv c) : ℕ) = 1 then u c else 1 := by
    intro c
    simp only [uVals, he, decide_eq_true_eq]
  by_cases h : (toWR I).Sat (e φ)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (hsat.2 h)), ite_eq_left_of_eq_true _ _ (eq_true h),
      one_mul]
    exact (Finset.prod_congr rfl (fun c _ => hu' c)).symm
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h' => h (hsat.1 h'))),
      ite_eq_right_of_eq_false _ _ (eq_false h), zero_mul]

/-! ## Values -/

theorem rprogWR_value (AW : WRRAlg) {n : ℕ} (I : PInst n) (D : ℕ) (w : Fin n → ℕ)
    (ω : Fin n → Fin (2 * n))
    (hAW : ∀ (R : Type) [CommRing R], (2 : R) ^ 1 = 0 → ∀ f : (toWR I).Vals R,
      rrun ((toWR I).oracle f) (AW (toWR I) 1) 0 = (toWR I).Z R f) :
    rrun (dOracle D w ω) (rprogWR AW I) 0 =
      ∑ X : Finset (Fin n), (I.extCount X : PRing D) * tT D ^ eSum (eExp n w ω) X := by
  have hP0 : ∀ ins ∈ rpre n, ∀ j ∈ ins.regs, j < n + 1 :=
    fun ins hins j hj => Nat.lt_succ_of_le (rpre_regs n ins hins j hj)
  have hval := rsubstQ_run (dOracle D w ω) (rpre n) (n + 1) (rsigWR I) (AW (toWR I) 1) hP0
    (P2_sigWR_lt I) 0
  rw [zero_add] at hval
  have hor : (fun q : (toWR I).Query => qrefVal (rrun (dOracle D w ω) (rpre n)) (rsigWR I q)) =
      (toWR I).oracle (uVals I (fun v => tT D ^ eExp n w ω v)) := by
    funext q
    obtain ⟨v, a⟩ := q
    unfold rsigWR WRInst.oracle uVals
    split_ifs with h
    · exact rpre_run n D w ω v
    · rfl
  have hB := hAW (PRing D) (P2_two D) (uVals I (fun v => tT D ^ eExp n w ω v))
  calc rrun (dOracle D w ω) (rprogWR AW I) 0
      = rrun (dOracle D w ω) (rpre n ++ rsubstQ (n + 1) (rsigWR I) (AW (toWR I) 1)) (n + 1) := by
        unfold rprogWR
        rw [P2_tail]
    _ = rrun (fun q => qrefVal (rrun (dOracle D w ω) (rpre n)) (rsigWR I q))
          (AW (toWR I) 1) 0 := hval
    _ = (toWR I).Z (PRing D) (uVals I (fun v => tT D ^ eExp n w ω v)) := by
        rw [hor]; exact hB
    _ = ∑ X : Finset (Fin n), (I.extCount X : PRing D) * tT D ^ eSum (eExp n w ω) X := by
        rw [wrZ_eq]
        refine Finset.sum_congr rfl fun X _ => ?_
        rw [eSum, Finset.prod_pow_eq_pow_sum]

theorem rprogS_value (AS : RAlg) {n : ℕ} (I : PInst n) (D : ℕ) (w : Fin n → ℕ)
    (ω : Fin n → Fin (2 * n))
    (hAS : ∀ (R : Type) [CommRing R] (env : SQuery (rShape I) → R),
      rrun env (AS (rShape I)) 0 = partitionFn (rShape I) R (fun c y => env ⟨c, y⟩)) :
    rrun (dOracle D w ω) (rprogS AS I) 0 =
      ∑ X : Finset (Fin n), (I.extCount X : PRing D) * tT D ^ eSum (eExp n w ω) X := by
  have hP0 : ∀ ins ∈ rpre n, ∀ j ∈ ins.regs, j < n + 1 :=
    fun ins hins j hj => Nat.lt_succ_of_le (rpre_regs n ins hins j hj)
  have hval := rsubstQ_run (dOracle D w ω) (rpre n) (n + 1) (rsigS I) (AS (rShape I)) hP0
    (P2_sigS_lt I) 0
  rw [zero_add] at hval
  have hS := hAS (PRing D) (fun q => qrefVal (rrun (dOracle D w ω) (rpre n)) (rsigS I q))
  calc rrun (dOracle D w ω) (rprogS AS I) 0
      = rrun (dOracle D w ω) (rpre n ++ rsubstQ (n + 1) (rsigS I) (AS (rShape I))) (n + 1) := by
        unfold rprogS
        rw [P2_tail]
    _ = rrun (fun q => qrefVal (rrun (dOracle D w ω) (rpre n)) (rsigS I q))
          (AS (rShape I)) 0 := hval
    _ = partitionFn (rShape I) (PRing D)
          (fun c y => qrefVal (rrun (dOracle D w ω) (rpre n)) (rsigS I ⟨c, y⟩)) := hS
    _ = (toWR I).Z (PRing D) (uVals I (fun v => tT D ^ eExp n w ω v)) :=
        P2_partition I _ _ (fun v => rpre_run n D w ω v)
    _ = ∑ X : Finset (Fin n), (I.extCount X : PRing D) * tT D ^ eSum (eExp n w ω) X := by
        rw [wrZ_eq]
        refine Finset.sum_congr rfl fun X _ => ?_
        rw [eSum, Finset.prod_pow_eq_pow_sum]

/-! ## Register counts -/

theorem rNumRegs_rprogWR_le (AW : WRRAlg) {n : ℕ} (I : PInst n) :
    rNumRegs (rprogWR AW I) ≤ n + 2 + rNumRegs (AW (toWR I) 1) := by
  apply P2_rNumRegs_le
  intro ins hins i hi
  simp only [rprogWR, List.mem_append] at hins
  rcases hins with (h | h) | h
  · have := rpre_regs n ins h i hi
    omega
  · have := rsubstQ_regs (n + 1) (rsigWR I) (AW (toWR I) 1) (P2_sigWR_lt I) ins h i hi
    omega
  · have h' : ins = RInstr.neg 0 (n + 1) ∨ ins = RInstr.neg 0 0 := by simpa using h
    rcases h' with rfl | rfl <;> simp [RInstr.regs] at hi <;> omega

theorem rNumRegs_rprogS_le (AS : RAlg) {n : ℕ} (I : PInst n) :
    rNumRegs (rprogS AS I) ≤ n + 2 + rNumRegs (AS (rShape I)) := by
  apply P2_rNumRegs_le
  intro ins hins i hi
  simp only [rprogS, List.mem_append] at hins
  rcases hins with (h | h) | h
  · have := rpre_regs n ins h i hi
    omega
  · have := rsubstQ_regs (n + 1) (rsigS I) (AS (rShape I)) (P2_sigS_lt I) ins h i hi
    omega
  · have h' : ins = RInstr.neg 0 (n + 1) ∨ ins = RInstr.neg 0 0 := by simpa using h
    rcases h' with rfl | rfl <;> simp [RInstr.regs] at hi <;> omega

/-! ## Bit costs -/

theorem rBitCost_rprogWR_le (cm co : ℕ) (AW : WRRAlg) {n : ℕ} (I : PInst n) :
    rBitCost cm co (rprogWR AW I) ≤
      rBitCost cm co (rpre n) + 2 * rBitCost cm co (AW (toWR I) 1) + 2 * co := by
  have h1 := rsubstQ_cost (Q₂ := DQ n) cm co (n + 1) (rsigWR I) (AW (toWR I) 1)
  have h2 : rBitCost cm co ([RInstr.neg 0 (n + 1), RInstr.neg 0 0] : List (RInstr (DQ n))) =
      2 * co := by
    simp [rBitCost]
    ring
  unfold rprogWR
  rw [P2_rBitCost_append, P2_rBitCost_append, h2]
  omega

theorem rBitCost_rprogS_le (cm co : ℕ) (AS : RAlg) {n : ℕ} (I : PInst n) :
    rBitCost cm co (rprogS AS I) ≤
      rBitCost cm co (rpre n) + 2 * rBitCost cm co (AS (rShape I)) + 2 * co := by
  have h1 := rsubstQ_cost (Q₂ := DQ n) cm co (n + 1) (rsigS I) (AS (rShape I))
  have h2 : rBitCost cm co ([RInstr.neg 0 (n + 1), RInstr.neg 0 0] : List (RInstr (DQ n))) =
      2 * co := by
    simp [rBitCost]
    ring
  unfold rprogS
  rw [P2_rBitCost_append, P2_rBitCost_append, h2]
  omega

theorem rBitCost_le_length (cm co : ℕ) (hc : co ≤ cm) {Q : Type} (P : List (RInstr Q)) :
    rBitCost cm co P ≤ cm * P.length := by
  induction P with
  | nil => simp [rBitCost]
  | cons a t ih =>
    unfold rBitCost at ih ⊢
    rw [List.map_cons, List.sum_cons, List.length_cons]
    cases a <;> simp only [] <;> linarith

end

end RingCSP.Space2
