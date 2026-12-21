module

public import RingCSP.SpaceLogW.RFourier
public import RingCSP.SpaceLogW.GalCoef
public import RingCSP.SpaceLogW.GAlgLemmas
public import RingCSP.Space2.CorParSpace
public import RingCSP.SpaceLogW.ConnLogW

@[expose] public section

namespace RingCSP.SpaceLogW

open RingCSPSpecSpaceLogW RingCSPSpecSpace2 RingCSPSpecSpace RingCSPSpecParity RingCSPSpec RingCSP.Par RingCSP.Space2
open RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecWRate

/-! ## The value of a run over `𝔽₂[t]` -/

/-- Helper: the oracle over `𝔽₂[t]` (untruncated). -/
private noncomputable def ParLogW_polyOr {n : ℕ} (w : Fin n → ℕ) (ω : Fin n → Fin (2 * n)) :
    DQ n → Polynomial (ZMod (2 ^ 1))
  | .t => Polynomial.X
  | .tw v => Polynomial.X ^ w v
  | .tr v => Polynomial.X ^ (ω v : ℕ)

/-- Helper: the reduction `𝔽₂[t] → 𝔽₂[t]/(t^{D+1})`. -/
private noncomputable def ParLogW_psi (D : ℕ) : Polynomial (ZMod (2 ^ 1)) →+* PRing D :=
  (Ideal.Quotient.mk _ : MvPolynomial (Fin 1) (ZMod (2 ^ 1)) →+* PRing D).comp
    (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0))

private theorem ParLogW_eval₂_coeff (P : Polynomial (ZMod (2 ^ 1))) (i : ℕ) :
    (P.eval₂ MvPolynomial.C (MvPolynomial.X (0 : Fin 1))).coeff (Finsupp.single 0 i) =
      P.coeff i := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.eval₂_add, MvPolynomial.coeff_add, hp, hq, Polynomial.coeff_add]
  | monomial k a =>
    rw [Polynomial.eval₂_monomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial,
      MvPolynomial.coeff_monomial, mul_one]
    by_cases h : k = i
    · subst h; simp
    · have h' : Finsupp.single (0 : Fin 1) k ≠ Finsupp.single 0 i := fun h' =>
        h (by simpa using congrArg (fun g => g 0) h')
      simp [h', Polynomial.coeff_monomial, h]

private theorem ParLogW_psi_coef (D : ℕ) (P : Polynomial (ZMod (2 ^ 1))) {i : ℕ} (hi : i ≤ D) :
    coefT (ParLogW_psi D P) i = P.coeff i := by
  unfold ParLogW_psi
  rw [RingHom.comp_apply, coefT_mk D _ hi]
  exact ParLogW_eval₂_coeff P i

private theorem ParLogW_psi_X (D : ℕ) : ParLogW_psi D Polynomial.X = tT D := by
  simp [ParLogW_psi, tT]

private theorem ParLogW_psi_or {n : ℕ} (D : ℕ) (w : Fin n → ℕ) (ω : Fin n → Fin (2 * n)) (q : DQ n) :
    ParLogW_psi D (ParLogW_polyOr w ω q) = dOracle D w ω q := by
  cases q <;> simp only [ParLogW_polyOr, dOracle, map_pow, ParLogW_psi_X]

/-- Helper: the closed form over `𝔽₂[t]`. -/
private noncomputable def ParLogW_Zp {n : ℕ} (I : PInst n) (w : Fin n → ℕ) (ω : Fin n → Fin (2 * n)) :
    Polynomial (ZMod (2 ^ 1)) :=
  ∑ X : Finset (Fin n), (I.extCount X : Polynomial (ZMod (2 ^ 1))) *
    Polynomial.X ^ eSum (eExp n w ω) X

private theorem ParLogW_psi_Zp {n : ℕ} (D : ℕ) (I : PInst n) (w : Fin n → ℕ) (ω : Fin n → Fin (2 * n)) :
    ParLogW_psi D (ParLogW_Zp I w ω) =
      ∑ X : Finset (Fin n), (I.extCount X : PRing D) * tT D ^ eSum (eExp n w ω) X := by
  simp only [ParLogW_Zp, map_sum, map_mul, map_natCast, map_pow, ParLogW_psi_X]

/-- The value over `𝔽₂[t]`, from the values over all truncations. -/
private theorem ParLogW_poly_val {n : ℕ} (I : PInst n) (w : Fin n → ℕ) (ω : Fin n → Fin (2 * n))
    (P : List (RInstr (DQ n)))
    (hval : ∀ D, rrun (dOracle D w ω) P 0 =
      ∑ X : Finset (Fin n), (I.extCount X : PRing D) * tT D ^ eSum (eExp n w ω) X) :
    rrun (ParLogW_polyOr w ω) P 0 = ParLogW_Zp I w ω := by
  ext i
  have h1 := ParLogW_psi_coef i (rrun (ParLogW_polyOr w ω) P 0) le_rfl
  have h2 := ParLogW_psi_coef i (ParLogW_Zp I w ω) le_rfl
  rw [← h1, ← h2, ← rrun_map, ParLogW_psi_Zp, ← hval i]
  congr 2
  funext q
  exact ParLogW_psi_or i w ω q

private theorem ParLogW_eSum_lt {n W : ℕ} (w : Fin n → ℕ) (hw : ∀ v, w v ≤ W)
    (ω : Fin n → Fin (2 * n)) (X : Finset (Fin n)) : eSum (eExp n w ω) X < Dp n W + 1 := by
  have hcard : X.card ≤ n := by simpa using Finset.card_le_univ X
  have h1 : ∑ v ∈ X, w v ≤ n * W := by
    have := Finset.sum_le_sum (s := X) fun v _ => hw v
    rw [Finset.sum_const, smul_eq_mul] at this
    nlinarith
  have h2 : ∑ v ∈ X, (ω v : ℕ) ≤ X.card * (2 * n) := by
    have := Finset.sum_le_sum (s := X) fun v _ => (Nat.le_of_lt_succ (Nat.lt_succ_of_lt (ω v).isLt))
    rw [Finset.sum_const, smul_eq_mul] at this
    exact this
  have h3 : ∑ v ∈ X, (ω v : ℕ) < Bp n := by
    unfold Bp
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0
      have : X = ∅ := Finset.eq_empty_of_isEmpty X
      subst this; simp
    · have : ∑ v ∈ X, (ω v : ℕ) ≤ ∑ _v ∈ X, (2 * n - 1) :=
        Finset.sum_le_sum fun v _ => by have := (ω v).isLt; omega
      rw [Finset.sum_const, smul_eq_mul] at this
      have h4 : X.card * (2 * n - 1) ≤ n * (2 * n - 1) := Nat.mul_le_mul_right _ hcard
      have h5 : n * (2 * n - 1) < 2 * n ^ 2 + 1 := by
        have : n * (2 * n - 1) ≤ n * (2 * n) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
        nlinarith
      omega
  have hs : eSum (eExp n w ω) X = Bp n * ∑ v ∈ X, w v + ∑ v ∈ X, (ω v : ℕ) := by
    unfold eSum eExp
    rw [Finset.sum_add_distrib, Finset.mul_sum]
  rw [hs]
  unfold Dp
  have := Nat.mul_le_mul_left (Bp n) h1
  nlinarith

private theorem ParLogW_Zp_deg {n W : ℕ} (I : PInst n) (w : Fin n → ℕ) (hw : ∀ v, w v ≤ W)
    (ω : Fin n → Fin (2 * n)) : (ParLogW_Zp I w ω).natDegree ≤ Dp n W := by
  unfold ParLogW_Zp
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro X _
  refine (Polynomial.natDegree_mul_le).trans ?_
  have := ParLogW_eSum_lt w hw ω X
  have h1 : (I.extCount X : Polynomial (ZMod (2 ^ 1))).natDegree = 0 := Polynomial.natDegree_natCast _
  rw [h1, zero_add]
  exact (Polynomial.natDegree_X_pow_le _).trans (by omega)

/-! ## The runs -/

/-- Helper: the Fourier run of the coefficient of `t^i` of the program `P`, label `i / B`. -/
private noncomputable def ParLogW_run {n : ℕ} (β B : ℕ) (P : List (RInstr (DQ n))) (i : ℕ) : GRun n :=
  ⟨i / B, rFourier (max 1 (rNumRegs P)) (2 ^ β - 1) i (invOdd 1 (2 ^ β - 1))
    (fun p => rMapQ (fun q => (q, p)) P) (fun p => (DQ.t, p))⟩

/-- Helper: the runs of all coefficients `i ≤ D`. -/
private noncomputable def ParLogW_runs {n : ℕ} (D β B : ℕ) (P : List (RInstr (DQ n))) : GAlg n :=
  (List.range (D + 1)).map (ParLogW_run β B P)

private theorem ParLogW_oracle_eq {n : ℕ} (β : ℕ) (f : Polynomial ℤ) (w : Fin n → ℕ)
    (ω : Fin n → Fin (2 * n)) (p : ℕ) :
    (fun q => dOracleG β f w ω (q, p)) =
      fun q => (Polynomial.aeval (teichPt 2 1 β f p)).toRingHom (ParLogW_polyOr w ω q) := by
  funext q
  cases q <;> simp [dOracleG, ParLogW_polyOr]

private theorem ParLogW_run_val {n : ℕ} (D B : ℕ) (f : Polynomial ℤ)
    (hf : IsGaloisModulus 2 (betaFor 1 D) f) (w : Fin n → ℕ) (ω : Fin n → Fin (2 * n))
    (P : List (RInstr (DQ n))) (hdeg : (rrun (ParLogW_polyOr w ω) P 0).natDegree ≤ D)
    {i : ℕ} (hi : i ≤ D) :
    rrun (dOracleG (betaFor 1 D) f w ω) (ParLogW_run (betaFor 1 D) B P i).prog 0 =
      algebraMap (ZMod (2 ^ 1)) (GalRing 2 1 f) ((rrun (ParLogW_polyOr w ω) P 0).coeff i) := by
  rw [← galCoef_zmod D 1 f le_rfl hf _ hdeg i hi]
  unfold ParLogW_run
  dsimp only
  rw [rFourier_run _ _ _ _ _ _ _ (le_max_left _ _)
    (fun p _ => by rw [rNumRegs_rMapQ]; exact le_max_right _ _)]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [rrun_rMapQ, ParLogW_oracle_eq, rrun_map]
  rfl

/-- Helper: `foldr min` of the labels of the nonzero coefficients. -/
private theorem ParLogW_foldr_eq (B : ℕ) (g : ℕ → Prop) [DecidablePred g] (L : ℕ) :
    ((List.range L).map fun i => if g i then (⊤ : WithTop ℕ) else ((i / B : ℕ) : WithTop ℕ)).foldr
        min ⊤ = WithTop.map (fun i => i / B) ((Finset.range L).filter fun i => ¬ g i).min := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [List.range_succ, List.map_append, GAlgLemmas_foldr_append min ⊤
      (fun a b c => min_assoc a b c) (fun a => min_eq_right le_top), ih, Finset.range_add_one,
      Finset.filter_insert]
    by_cases hL : g L
    · simp [hL]
    · simp only [hL, ite_false, not_false_eq_true, ite_true, List.map_cons, List.map_nil,
        List.foldr_cons, List.foldr_nil, Finset.min_insert]
      rw [min_eq_left le_top]
      induction hm : ((Finset.range L).filter fun i => ¬ g i).min using WithTop.recTopCoe with
      | top => simp
      | coe j =>
        rcases le_total L j with h | h
        · rw [min_eq_left (WithTop.coe_le_coe.mpr h)]
          simp [Nat.div_le_div_right h]
        · rw [min_eq_right (WithTop.coe_le_coe.mpr h)]
          simp [Nat.div_le_div_right h]

/-- The output of the runs: the order of the closed form, divided by `B`. -/
private theorem ParLogW_output {n : ℕ} (I : PInst n) (D B : ℕ) (f : Polynomial ℤ)
    (hf : IsGaloisModulus 2 (betaFor 1 D) f) (w : Fin n → ℕ) (ω : Fin n → Fin (2 * n))
    (P : List (RInstr (DQ n)))
    (hval : ∀ D', rrun (dOracle D' w ω) P 0 =
      ∑ X : Finset (Fin n), (I.extCount X : PRing D') * tT D' ^ eSum (eExp n w ω) X)
    (hdeg : (ParLogW_Zp I w ω).natDegree ≤ D) :
    GAlg.output (betaFor 1 D) f (ParLogW_runs D (betaFor 1 D) B P) w ω =
      WithTop.map (fun i => i / B)
        (ordT (∑ X : Finset (Fin n), (I.extCount X : PRing D) * tT D ^ eSum (eExp n w ω) X)) := by
  classical
  have hpv := ParLogW_poly_val I w ω P hval
  have hinj := galRing_injective 2 1 (betaFor 1 D) f Nat.prime_two (betaFor_pos 1 D) hf
  set Z := ∑ X : Finset (Fin n), (I.extCount X : PRing D) * tT D ^ eSum (eExp n w ω) X with hZ
  have hres : ∀ i ∈ List.range (D + 1),
      GRun.result (betaFor 1 D) f (ParLogW_run (betaFor 1 D) B P i) w ω =
        if coefT Z i = 0 then (⊤ : WithTop ℕ) else ((i / B : ℕ) : WithTop ℕ) := by
    intro i hi
    have hi' : i ≤ D := Nat.lt_succ_iff.mp (List.mem_range.mp hi)
    have hc : coefT Z i = (ParLogW_Zp I w ω).coeff i := by
      rw [hZ, ← ParLogW_psi_Zp D I w ω, ParLogW_psi_coef D _ hi']
    unfold GRun.result
    rw [ParLogW_run_val D B f hf w ω P (by rw [hpv]; exact hdeg) hi', hpv, hc]
    have : algebraMap (ZMod (2 ^ 1)) (GalRing 2 1 f) ((ParLogW_Zp I w ω).coeff i) = 0 ↔
        (ParLogW_Zp I w ω).coeff i = 0 := by
      constructor
      · intro h
        exact hinj (h.trans (map_zero _).symm)
      · intro h; rw [h, map_zero]
    by_cases h0 : (ParLogW_Zp I w ω).coeff i = 0
    · rw [if_pos (this.mpr h0), if_pos h0]
    · rw [if_neg (fun h => h0 (this.mp h)), if_neg h0]
      rfl
  unfold GAlg.output ParLogW_runs
  rw [List.map_map, List.map_congr_left (fun i hi => by exact hres i hi),
    ParLogW_foldr_eq B (fun i => coefT Z i = 0) (D + 1)]
  unfold ordT
  congr 2

/-! ## Cost and space of the runs -/

private theorem ParLogW_run_cost {n : ℕ} (D β B : ℕ) (hr : 2 ^ β - 1 < 2 * (D + 1))
    (P : List (RInstr (DQ n))) (i : ℕ) :
    gCost 1 β (ParLogW_run β B P i).prog ≤
      8 * (D + 1) ^ 4 * (P.length + 2 * max 1 (rNumRegs P) + 32) := by
  set r := 2 ^ β - 1 with hrdef
  set R := max 1 (rNumRegs P) with hRdef
  set u := invOdd 1 r with hu
  set cm := (β + 1) ^ 2 with hcm
  set co := β + 1 with hco
  set len := P.length with hlen
  have hg : gCost 1 β (ParLogW_run β B P i).prog =
      rBitCost cm co (rFourier R r i u (fun p => rMapQ (fun q => (q, p)) P) (fun p => (DQ.t, p))) := by
    simp [gCost, gBits, ParLogW_run, hcm, hco, hrdef, hRdef, hu]
  rw [hg]
  have h1 := rFourier_cost cm co R r i u (fun p => rMapQ (fun q => (q, p)) P) (fun p => (DQ.t, p))
  have h2 : ∑ p ∈ Finset.range r, rBitCost cm co (rMapQ (fun q => ((q, p) : DQG n)) P) =
      r * rBitCost cm co P := by
    simp [rBitCost_rMapQ]
  have hcoc : co ≤ cm := by rw [hco, hcm]; nlinarith
  have h3 : rBitCost cm co P ≤ cm * len := rBitCost_le_length cm co hcoc P
  have hβ : β < 2 ^ β := Nat.lt_two_pow_self
  have h4 : Nat.size r ≤ β := Nat.size_le.mpr (by omega)
  have hu2 : u < 2 := by
    have := ZMod.val_lt ((r : ZMod (2 ^ 1))⁻¹)
    simpa [hu, invOdd] using this
  have h5 : Nat.size u ≤ 1 := Nat.size_le.mpr (by simpa using hu2)
  have hβr : β + 1 ≤ 2 * (D + 1) := by omega
  have hr1 : r + 1 ≤ 2 * (D + 1) := by omega
  have hcmD : cm ≤ 4 * (D + 1) ^ 2 := by
    rw [hcm]
    calc (β + 1) ^ 2 ≤ (2 * (D + 1)) ^ 2 := Nat.pow_le_pow_left hβr 2
      _ = 4 * (D + 1) ^ 2 := by ring
  have hstep1 : rBitCost cm co (rFourier R r i u (fun p => rMapQ (fun q => (q, p)) P)
      (fun p => (DQ.t, p))) ≤ (r + 1) * cm * (len + 2 * R + 4 * β + 24) := by
    have e1 : (r + 1) * (R + 2 * Nat.size r + 2 * Nat.size u + 10) * (cm + co) ≤
        (r + 1) * (R + 2 * β + 12) * (2 * cm) := by
      apply Nat.mul_le_mul
      · apply Nat.mul_le_mul_left; omega
      · omega
    have e2 : r * rBitCost cm co P ≤ r * (cm * len) := Nat.mul_le_mul_left _ h3
    have e3 : r * (cm * len) + (r + 1) * (R + 2 * β + 12) * (2 * cm) ≤
        (r + 1) * cm * (len + 2 * R + 4 * β + 24) := by nlinarith
    omega
  have hX : len + 2 * R + 4 * β + 24 ≤ (D + 1) * (len + 2 * R + 32) := by nlinarith
  calc rBitCost cm co (rFourier R r i u (fun p => rMapQ (fun q => (q, p)) P) (fun p => (DQ.t, p)))
      ≤ (r + 1) * cm * (len + 2 * R + 4 * β + 24) := hstep1
    _ ≤ (2 * (D + 1)) * (4 * (D + 1) ^ 2) * ((D + 1) * (len + 2 * R + 32)) :=
        Nat.mul_le_mul (Nat.mul_le_mul hr1 hcmD) hX
    _ = 8 * (D + 1) ^ 4 * (len + 2 * R + 32) := by ring

private theorem ParLogW_cost_le {n : ℕ} (D β B : ℕ) (hr : 2 ^ β - 1 < 2 * (D + 1))
    (P : List (RInstr (DQ n))) :
    GAlg.cost β (ParLogW_runs D β B P) ≤
      8 * (D + 1) ^ 5 * (P.length + 2 * max 1 (rNumRegs P) + 32) := by
  unfold GAlg.cost ParLogW_runs
  rw [List.map_map]
  have : ∀ x ∈ (List.range (D + 1)).map ((fun p : GRun n => gCost 1 β p.prog) ∘ ParLogW_run β B P),
      x ≤ 8 * (D + 1) ^ 4 * (P.length + 2 * max 1 (rNumRegs P) + 32) := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact ParLogW_run_cost D β B hr P i
  have h := List.sum_le_length_nsmul _ _ this
  rw [List.length_map, List.length_range, smul_eq_mul] at h
  calc _ ≤ (D + 1) * (8 * (D + 1) ^ 4 * (P.length + 2 * max 1 (rNumRegs P) + 32)) := h
    _ = 8 * (D + 1) ^ 5 * (P.length + 2 * max 1 (rNumRegs P) + 32) := by ring

private theorem ParLogW_space_le {n : ℕ} (D β B : ℕ) (P : List (RInstr (DQ n))) :
    GAlg.space β (ParLogW_runs D β B P) ≤ (β + 1) * (max 1 (rNumRegs P) + 4) := by
  rw [gAlg_space_le_iff]
  intro q hq
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hq
  unfold gSpace gBits ParLogW_run
  dsimp only
  rw [one_mul]
  apply Nat.mul_le_mul_left
  exact rFourier_regs _ _ _ _ _ _ (fun p _ => by rw [rNumRegs_rMapQ]; exact le_max_right _ _)

/-! ## Real bounds -/

/-- Helper: `8 (D+1)^5 Y ≤ tBound c r W` when `Y ≤ C (n+1)^a 2^{C r}`. -/
private theorem ParLogW_cost_shape (C : ℝ) (hC : 0 < C) (a : ℕ) : ∃ c : ℝ, 0 < c ∧ ∀ (n W : ℕ) (r Y : ℝ),
    rateS n ≤ r → Y ≤ C * ((n : ℝ) + 1) ^ a * (2 : ℝ) ^ (C * r) →
    8 * ((Dp n W : ℝ) + 1) ^ 5 * Y ≤ tBound c r W := by
  obtain ⟨C9, hC9, h9⟩ := poly_le_rateS (15 + a)
  refine ⟨max (max (8192 * C * C9) (C9 + C)) 5, by positivity, ?_⟩
  intro n W r Y hr hY
  set c := max (max (8192 * C * C9) (C9 + C)) 5 with hc
  have hc1 : 8192 * C * C9 ≤ c := le_trans (le_max_left _ _) (le_max_left _ _)
  have hc2 : C9 + C ≤ c := le_trans (le_max_right _ _) (le_max_left _ _)
  have hc3 : (5 : ℝ) ≤ c := le_max_right _ _
  have hr0 : 0 ≤ r := (rateS_nonneg n).trans hr
  have hW1 : (1 : ℝ) ≤ (W : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) W; linarith
  have hD : ((Dp n W : ℝ) + 1) ^ 5 ≤ 1024 * ((n : ℝ) + 1) ^ 15 * ((W : ℝ) + 1) ^ 5 := by
    have h := Dp_succ_le n W
    have h0 : (0 : ℝ) ≤ (Dp n W : ℝ) + 1 := by positivity
    calc ((Dp n W : ℝ) + 1) ^ 5 ≤ (4 * ((n : ℝ) + 1) ^ 3 * ((W : ℝ) + 1)) ^ 5 :=
          pow_le_pow_left₀ h0 h 5
      _ = 1024 * ((n : ℝ) + 1) ^ 15 * ((W : ℝ) + 1) ^ 5 := by ring
  have h9n := h9 n
  have hS : (2 : ℝ) ^ (C9 * rateS n) ≤ (2 : ℝ) ^ (C9 * r) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_left hr hC9.le)
  have hWc : ((W : ℝ) + 1) ^ 5 ≤ ((W : ℝ) + 1) ^ c := by
    have := Real.rpow_le_rpow_of_exponent_le hW1 hc3
    simpa using this
  have hEc : (2 : ℝ) ^ ((C9 + C) * r) ≤ (2 : ℝ) ^ (c * r) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_right hc2 hr0)
  unfold tBound
  calc 8 * ((Dp n W : ℝ) + 1) ^ 5 * Y
      ≤ 8 * ((Dp n W : ℝ) + 1) ^ 5 * (C * ((n : ℝ) + 1) ^ a * (2 : ℝ) ^ (C * r)) :=
        mul_le_mul_of_nonneg_left hY (by positivity)
    _ ≤ 8 * (1024 * ((n : ℝ) + 1) ^ 15 * ((W : ℝ) + 1) ^ 5) *
          (C * ((n : ℝ) + 1) ^ a * (2 : ℝ) ^ (C * r)) := by gcongr
    _ = 8192 * C * ((n : ℝ) + 1) ^ (15 + a) * (2 : ℝ) ^ (C * r) * ((W : ℝ) + 1) ^ 5 := by ring
    _ ≤ 8192 * C * (C9 * (2 : ℝ) ^ (C9 * r)) * (2 : ℝ) ^ (C * r) * ((W : ℝ) + 1) ^ 5 := by
        gcongr
        exact h9n.trans (mul_le_mul_of_nonneg_left hS hC9.le)
    _ = 8192 * C * C9 * (2 : ℝ) ^ ((C9 + C) * r) * ((W : ℝ) + 1) ^ 5 := by
        rw [add_mul, Real.rpow_add (by norm_num)]; ring
    _ ≤ c * (2 : ℝ) ^ (c * r) * ((W : ℝ) + 1) ^ c := by
        gcongr

/-- Helper: the factor `len + 2R + 32`. -/
private theorem ParLogW_Y (n E : ℕ) (len R A K r : ℝ) (hA : 0 < A) (hK : 0 ≤ K) (hr : 0 ≤ r)
    (hlen : len + 1 ≤ A * ((n : ℝ) + 1) ^ 3 * (2 : ℝ) ^ (A * r))
    (hR : R ≤ K * ((n : ℝ) + 1) ^ E) :
    len + 2 * R + 32 ≤
      (A + 2 * K + 32) * ((n : ℝ) + 1) ^ (E + 3) * (2 : ℝ) ^ ((A + 2 * K + 32) * r) := by
  have hx1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
  have h3 : ((n : ℝ) + 1) ^ 3 ≤ ((n : ℝ) + 1) ^ (E + 3) := pow_le_pow_right₀ hx1 (by omega)
  have hE : ((n : ℝ) + 1) ^ E ≤ ((n : ℝ) + 1) ^ (E + 3) := pow_le_pow_right₀ hx1 (by omega)
  have hx : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ (E + 3) := one_le_pow₀ hx1
  have hT : (2 : ℝ) ^ (A * r) ≤ (2 : ℝ) ^ ((A + 2 * K + 32) * r) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_right (by linarith) hr)
  have hT1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((A + 2 * K + 32) * r) :=
    Real.one_le_rpow (by norm_num) (mul_nonneg (by linarith) hr)
  set x := ((n : ℝ) + 1) ^ (E + 3)
  set T := (2 : ℝ) ^ ((A + 2 * K + 32) * r)
  have e1 : A * ((n : ℝ) + 1) ^ 3 * (2 : ℝ) ^ (A * r) ≤ A * x * T := by
    have : 0 ≤ (2 : ℝ) ^ (A * r) := by positivity
    have : 0 ≤ ((n : ℝ) + 1) ^ 3 := by positivity
    gcongr
  have e2 : K * ((n : ℝ) + 1) ^ E ≤ K * x * T := by
    have : K * ((n : ℝ) + 1) ^ E ≤ K * x := mul_le_mul_of_nonneg_left hE hK
    have : K * x ≤ K * x * T := le_mul_of_one_le_right (by positivity) hT1
    linarith
  have e3 : (1 : ℝ) ≤ x * T := by nlinarith
  nlinarith

/-- Helper: the space of the runs as `parSpace`. -/
private theorem ParLogW_space_real (K : ℝ) (E : ℕ) (hK : 3 ≤ K) (cs : ℝ) (hcs1 : 16 * (K + 4) ≤ cs)
    (hcs2 : ((E + 1 : ℕ) : ℝ) ≤ cs) (n W R : ℕ) (hR : (R : ℝ) ≤ K * ((n : ℝ) + 1) ^ E) :
    (((parBeta n W + 1) * (max 1 R + 4) : ℕ) : ℝ) ≤ parSpace cs n W := by
  have hβ := ConnLogW_beta_real n W
  have hx1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
  have hxE : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ E := one_le_pow₀ hx1
  have hL1 := ConnLogW_L_one W
  have hM : max (1 : ℝ) R + 4 ≤ (K + 4) * ((n : ℝ) + 1) ^ E := by
    have : max (1 : ℝ) R ≤ K * ((n : ℝ) + 1) ^ E := max_le (by nlinarith) hR
    nlinarith
  have hcs1' : (1 : ℝ) ≤ cs := by linarith
  have hNp : ((n : ℝ) + 1) ^ (E + 1) ≤ ((n : ℝ) + 1) ^ cs := by
    have := Real.rpow_le_rpow_of_exponent_le hx1 hcs2
    rwa [Real.rpow_natCast] at this
  have hLp : Real.logb 2 ((W : ℝ) + 2) ≤ (Real.logb 2 ((W : ℝ) + 2)) ^ cs := by
    have := Real.rpow_le_rpow_of_exponent_le hL1 hcs1'
    rwa [Real.rpow_one] at this
  have hb0 : (0 : ℝ) ≤ ((parBeta n W : ℕ) : ℝ) + 1 := by positivity
  push_cast
  unfold parSpace
  calc (((parBeta n W : ℕ) : ℝ) + 1) * (max (1 : ℝ) R + 4)
      ≤ (16 * (((n : ℝ) + 1) * Real.logb 2 ((W : ℝ) + 2))) * ((K + 4) * ((n : ℝ) + 1) ^ E) :=
        mul_le_mul hβ hM (by positivity) (by positivity)
    _ = 16 * (K + 4) * ((n : ℝ) + 1) ^ (E + 1) * Real.logb 2 ((W : ℝ) + 2) := by ring
    _ ≤ cs * ((n : ℝ) + 1) ^ cs * (Real.logb 2 ((W : ℝ) + 2)) ^ cs := by
        have : 0 ≤ ((n : ℝ) + 1) ^ cs := Real.rpow_nonneg (by linarith) _
        gcongr

/-! ## Copies of private length helpers of `Space2/CorParSpace.lean` -/

private theorem ParLogW_lenWR (AW : WRRAlg) {n : ℕ} (I : PInst n) :
    (rprogWR AW I).length ≤ n * (Bp n + 3) + 2 * (AW (toWR I) 1).length + 2 := by
  unfold rprogWR
  have := length_rsubstQ_le (Q₂ := DQ n) (n + 1) (rsigWR I) (AW (toWR I) 1)
  simp only [List.length_append, length_rpre, List.length_cons, List.length_nil]
  omega

private theorem ParLogW_lenS (AS : RAlg) {n : ℕ} (I : PInst n) :
    (rprogS AS I).length ≤ n * (Bp n + 3) + 2 * (AS (rShape I)).length + 2 := by
  unfold rprogS
  have := length_rsubstQ_le (Q₂ := DQ n) (n + 1) (rsigS I) (AS (rShape I))
  simp only [List.length_append, length_rpre, List.length_cons, List.length_nil]
  omega

private theorem ParLogW_rpre_le (n : ℕ) : ((n * (Bp n + 3) : ℕ) : ℝ) ≤ 4 * ((n : ℝ) + 1) ^ 3 := by
  unfold Bp; push_cast
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith [sq_nonneg (n : ℝ), mul_nonneg hn (sq_nonneg (n : ℝ))]

private theorem ParLogW_len_shape (n len : ℕ) (X A r : ℝ) (hA : 0 < A) (hr : 0 ≤ r)
    (hlen : (len : ℝ) ≤ ((n * (Bp n + 3) : ℕ) : ℝ) + 2 * X + 2) (hX : X ≤ A * (2 : ℝ) ^ (A * r)) :
    (len : ℝ) + 1 ≤ (7 + 2 * A) * ((n : ℝ) + 1) ^ 3 * (2 : ℝ) ^ ((7 + 2 * A) * r) := by
  have h1 := ParLogW_rpre_le n
  have hn1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 3 :=
    one_le_pow₀ (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
  have hE : (2 : ℝ) ^ (A * r) ≤ (2 : ℝ) ^ ((7 + 2 * A) * r) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_right (by linarith) hr)
  have hE1 : (1 : ℝ) ≤ (2 : ℝ) ^ (A * r) := Real.one_le_rpow (by norm_num) (by positivity)
  set E := (2 : ℝ) ^ ((7 + 2 * A) * r)
  set y := ((n : ℝ) + 1) ^ 3
  have hX' : X ≤ A * E := hX.trans (mul_le_mul_of_nonneg_left hE hA.le)
  have hE1' : 1 ≤ E := hE1.trans hE
  have p1 : y ≤ y * E := by nlinarith
  have p2 : 1 ≤ y * E := by nlinarith
  have p3 : A * E ≤ A * y * E := by
    have : 0 ≤ A * E := by positivity
    nlinarith
  have : 4 * y + 2 * (A * E) + 3 ≤ (7 + 2 * A) * y * E := by nlinarith
  linarith

private theorem ParLogW_two_rpow_mono {C C' r : ℝ} (hr : 0 ≤ r) (hC : 0 ≤ C) (hCC : C ≤ C') :
    C * (2 : ℝ) ^ (C * r) ≤ C' * (2 : ℝ) ^ (C' * r) := by
  have h2 : (2 : ℝ) ^ (C * r) ≤ (2 : ℝ) ^ (C' * r) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_right hCC hr)
  exact mul_le_mul hCC h2 (by positivity) (hC.trans hCC)

private theorem ParLogW_foldr_max_le (l : List ℕ) (S : ℝ) (hS : 0 ≤ S) (h : ∀ x ∈ l, (x : ℝ) ≤ S) :
    ((l.foldr max 0 : ℕ) : ℝ) ≤ S := by
  induction l with
  | nil => simpa using hS
  | cons a l ih =>
    simp only [List.foldr_cons, Nat.cast_max]
    exact max_le (h a (by simp)) (ih fun x hx => h x (by simp [hx]))

private theorem ParLogW_numRegs_le {Q : Type} (P : List (RInstr Q)) (Sp : ℝ) (hSp : 0 ≤ Sp)
    (h : ∀ ins ∈ P, ∀ i ∈ ins.regs, (i : ℝ) < Sp) : (rNumRegs P : ℝ) ≤ Sp + 1 := by
  unfold rNumRegs
  refine ParLogW_foldr_max_le _ _ (by linarith) ?_
  intro x hx
  simp only [List.mem_map, List.mem_flatMap] at hx
  obtain ⟨i, ⟨ins, hins, hi⟩, rfl⟩ := hx
  have := h ins hins i hi
  push_cast
  linarith

/-! ## The algorithm -/

/-- Helper: the program of the single old run of `rparAlg`. -/
private noncomputable def ParLogW_prog (AW : WRRAlg) (AS : RAlg) (n : ℕ) (I : PInst n) :
    List (RInstr (DQ n)) := by
  classical
  exact if [] ∈ I.F then [.zero 0]
    else if (rShape I).Reduced ∧ (rprogS AS I).length < (rprogWR AW I).length ∧
        (rShape I).totalWidth ≤ (n + 1) ^ 2
      then rprogS AS I
      else rprogWR AW I

/-- Helper: the algorithm, one Fourier run for each coefficient `i ≤ D` of the old program. -/
private noncomputable def ParLogW_alg (AW : WRRAlg) (AS : RAlg) (n W : ℕ) (I : PInst n) : GAlg n :=
  ParLogW_runs (Dp n W) (parBeta n W) (Bp n) (ParLogW_prog AW AS n I)

private theorem ParLogW_parBeta (n W : ℕ) : parBeta n W = betaFor 1 (Dp n W) := rfl

private theorem ParLogW_r_lt (n W : ℕ) : 2 ^ parBeta n W - 1 < 2 * (Dp n W + 1) := by
  have := betaFor_lt 1 (Dp n W)
  rw [pow_one] at this
  rw [ParLogW_parBeta]
  exact this

/-- Helper: the length of the program in the sparse case (as in `Space2/CorParSpace.lean`). -/
private theorem ParLogW_sparse_len (AW : WRRAlg) (AS : RAlg) {n : ℕ} (I : PInst n) (k b b' : ℕ)
    (Cw A' : ℝ) (hA'0 : 0 < A')
    (hlenWR : ((AW (toWR I) 1).length : ℝ) ≤ Cw * (2 : ℝ) ^ (Cw * rateLL n))
    (hsmall : n < k * b' + 1 + b → Cw * (2 : ℝ) ^ (Cw * rateLL n) ≤ A')
    (hmonoW : Cw * (2 : ℝ) ^ (Cw * rateS n) ≤ A' * (2 : ℝ) ^ (A' * rateS n))
    (hlenS : [] ∉ I.F → (rShape I).Reduced →
      ((AS (rShape I)).length : ℝ) ≤ A' * (2 : ℝ) ^ (A' * rateS n))
    (hLa : (rShape I).totalWidth ≤ ((k * b' + 1 + b : ℕ) : ℝ) * n) :
    ((ParLogW_prog AW AS n I).length : ℝ) + 1 ≤
      (7 + 2 * A') * ((n : ℝ) + 1) ^ 3 * (2 : ℝ) ^ ((7 + 2 * A') * rateS n) := by
  have hr0 := rateS_nonneg n
  unfold ParLogW_prog
  split_ifs with hne h
  · refine ParLogW_len_shape n _ 0 A' _ hA'0 hr0 ?_ (by positivity)
    have := Nat.cast_nonneg (α := ℝ) (n * (Bp n + 3))
    simp only [List.length_singleton, Nat.cast_one]
    linarith
  · exact ParLogW_len_shape n _ _ A' _ hA'0 hr0 (by exact_mod_cast ParLogW_lenS AS I)
      (hlenS hne h.1)
  · by_cases hred : (rShape I).Reduced
    · by_cases hg : (rShape I).totalWidth ≤ ((n : ℝ) + 1) ^ 2
      · have hle : (rprogWR AW I).length ≤ (rprogS AS I).length := by
          by_contra hlt
          exact h ⟨hred, by omega, by exact_mod_cast hg⟩
        have h2 := ParLogW_lenS AS I
        exact ParLogW_len_shape n _ _ A' _ hA'0 hr0 (by exact_mod_cast hle.trans h2)
          (hlenS hne hred)
      · have hn : n < k * b' + 1 + b := by
          by_contra hn
          push Not at hn
          have hn' : ((k * b' + 1 + b : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
          apply hg
          have : ((k * b' + 1 + b : ℕ) : ℝ) * n ≤ n * n :=
            mul_le_mul_of_nonneg_right hn' (Nat.cast_nonneg n)
          have hsq : (n : ℝ) * n ≤ ((n : ℝ) + 1) ^ 2 := by
            have := Nat.cast_nonneg (α := ℝ) n
            nlinarith
          linarith
        have hX : ((AW (toWR I) 1).length : ℝ) ≤ A' * (2 : ℝ) ^ (A' * rateS n) := by
          have h3 := hsmall hn
          have h4 : A' ≤ A' * (2 : ℝ) ^ (A' * rateS n) :=
            le_mul_of_one_le_right hA'0.le (Real.one_le_rpow (by norm_num) (by positivity))
          linarith
        exact ParLogW_len_shape n _ _ A' _ hA'0 hr0 (by exact_mod_cast ParLogW_lenWR AW I) hX
    · have hN0 : I.N = 0 := by
        by_contra hN0
        exact hred (rShape_reduced I hne (Nat.pos_of_ne_zero hN0))
      have hn : n = 0 := by
        rcases Nat.eq_zero_or_pos n with h0 | h0
        · exact h0
        · exact absurd (Fin.pos (I.xv ⟨0, h0⟩)) (by omega)
      have hrr : rateLL n = rateS n := by
        subst hn
        simp [rateLL, rateS]
      have hX : ((AW (toWR I) 1).length : ℝ) ≤ A' * (2 : ℝ) ^ (A' * rateS n) := by
        have := hlenWR
        rw [hrr] at this
        linarith
      exact ParLogW_len_shape n _ _ A' _ hA'0 hr0 (by exact_mod_cast ParLogW_lenWR AW I) hX

/-- **R5.** `cor:parity-isolation` in space `poly(n, log W)`, from the register statements. -/
theorem corParityIsolationLogW_of (hW : ThmWeightedRateSpace) (hS : RingCSPSpecSpace.SpaceRcspSqrt) :
    CorParityIsolationLogW := by
  classical
  intro k b hk hb
  obtain ⟨cW, hcW, a, d, AW, hAW⟩ := hW k hk
  obtain ⟨cS, hcS, aS, dS, AS, hAS⟩ := hS
  obtain ⟨Cw, hCw, hrw⟩ := rate_wr b cW hcW
  set K : ℝ := 3 + (a : ℝ) * ((b : ℝ) + 2) ^ d + (aS : ℝ) * 2 ^ dS with hK
  set E : ℕ := d + 2 * dS + 1 with hE
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  have hK3 : (3 : ℝ) ≤ K := by
    have : (0:ℝ) ≤ (a : ℝ) * ((b : ℝ) + 2) ^ d := by positivity
    have : (0:ℝ) ≤ (aS : ℝ) * 2 ^ dS := by positivity
    rw [hK]; linarith
  have hWR : ∀ {n : ℕ} (I : PInst n), I.IsKCNF k →
      WRRComputesWithin AW (toWR I) 1 (wrBound cW (toWR I).size 1 + 2 * (toWR I).m)
        ((a : ℝ) * (((toWR I).size : ℝ) + ((1 : ℕ) : ℝ) + 1) ^ d) := by
    intro n I hI
    refine hAW (toWR I) 1 le_rfl hI ?_
    intro v
    simp [toWR]
    omega
  have hsize : ∀ {n : ℕ} (I : PInst n), I.N ≤ b * n → (toWR I).size ≤ (b + 1) * n := by
    intro n I hN
    simp [WRInst.size, WRInst.totalWidth, toWR]
    change I.N + (Finset.univ : Finset (Fin n)).card ≤ _
    rw [Finset.card_fin]
    nlinarith
  have hlenWR : ∀ {n : ℕ} (I : PInst n), I.IsKCNF k → I.N ≤ b * n →
      ((AW (toWR I) 1).length : ℝ) ≤ Cw * (2 : ℝ) ^ (Cw * rateLL n) := by
    intro n I hI hN
    have h1 := (hWR I hI).1
    have h2 := hrw n _ (hsize I hN)
    have hm : (toWR I).m = n := rfl
    rw [hm] at h1
    linarith
  have hx1 : ∀ n : ℕ, (1 : ℝ) ≤ (n : ℝ) + 1 := fun n => by
    have := Nat.cast_nonneg (α := ℝ) n; linarith
  have hxE : ∀ (n e : ℕ), e ≤ E → ((n : ℝ) + 1) ^ e ≤ ((n : ℝ) + 1) ^ E :=
    fun n e he => pow_le_pow_right₀ (hx1 n) he
  have hregWR : ∀ {n : ℕ} (I : PInst n), I.IsKCNF k → I.N ≤ b * n →
      (rNumRegs (rprogWR AW I) : ℝ) ≤ K * ((n : ℝ) + 1) ^ E := by
    intro n I hI hN
    have h1 : (rNumRegs (rprogWR AW I) : ℝ) ≤ n + 2 + rNumRegs (AW (toWR I) 1) := by
      exact_mod_cast rNumRegs_rprogWR_le AW I
    have h2 := ParLogW_numRegs_le _ _ (by positivity) (hWR I hI).2.1
    have hs : (((toWR I).size : ℕ) : ℝ) ≤ ((b + 1) * n : ℕ) := by exact_mod_cast hsize I hN
    push_cast at hs
    have hs2 : (((toWR I).size : ℝ) + ((1 : ℕ) : ℝ) + 1) ≤ ((b : ℝ) + 2) * ((n : ℝ) + 1) := by
      push_cast
      have : (0 : ℝ) ≤ b := Nat.cast_nonneg b
      nlinarith
    have hs3 : (((toWR I).size : ℝ) + ((1 : ℕ) : ℝ) + 1) ^ d ≤
        ((b : ℝ) + 2) ^ d * ((n : ℝ) + 1) ^ d := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hs2 d
    have hd := hxE n d (by omega)
    have h1E := hxE n 1 (by omega)
    rw [pow_one] at h1E
    have hxp : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ E := one_le_pow₀ (hx1 n)
    have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    have hb2 : (0 : ℝ) ≤ ((b : ℝ) + 2) ^ d := by positivity
    have hS0 : (0 : ℝ) ≤ (aS : ℝ) * 2 ^ dS := by positivity
    have e1 : (a : ℝ) * (((toWR I).size : ℝ) + ((1 : ℕ) : ℝ) + 1) ^ d ≤
        (a : ℝ) * ((b : ℝ) + 2) ^ d * ((n : ℝ) + 1) ^ E := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hs3.trans (mul_le_mul_of_nonneg_left hd hb2)) ha
    have e2 : (aS : ℝ) * 2 ^ dS * 0 ≤ (aS : ℝ) * 2 ^ dS * ((n : ℝ) + 1) ^ E := by
      exact mul_le_mul_of_nonneg_left (by positivity) hS0
    rw [hK]
    nlinarith
  have hregS : ∀ {n : ℕ} (I : PInst n), (rShape I).Reduced →
      (rShape I).totalWidth ≤ ((n : ℝ) + 1) ^ 2 →
      (rNumRegs (rprogS AS I) : ℝ) ≤ K * ((n : ℝ) + 1) ^ E := by
    intro n I hred hg
    have h1 : (rNumRegs (rprogS AS I) : ℝ) ≤ n + 2 + rNumRegs (AS (rShape I)) := by
      exact_mod_cast rNumRegs_rprogS_le AS I
    have hL0 : (0 : ℝ) ≤ (rShape I).totalWidth :=
      (Nat.cast_nonneg n).trans (rShape_totalWidth_ge I)
    have h2 := ParLogW_numRegs_le _ _ (by positivity) (hAS (rShape I) hred).2.1
    have hx2 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := one_le_pow₀ (hx1 n)
    have hs2 : (rShape I).totalWidth + 1 ≤ 2 * ((n : ℝ) + 1) ^ 2 := by linarith
    have hs3 : ((rShape I).totalWidth + 1) ^ dS ≤ 2 ^ dS * ((n : ℝ) + 1) ^ (2 * dS) := by
      rw [pow_mul, ← mul_pow]; exact pow_le_pow_left₀ (by positivity) hs2 dS
    have hd := hxE n (2 * dS) (by omega)
    have h1E := hxE n 1 (by omega)
    rw [pow_one] at h1E
    have hxp : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ E := one_le_pow₀ (hx1 n)
    have ha : (0 : ℝ) ≤ aS := Nat.cast_nonneg aS
    have e1 : (aS : ℝ) * ((rShape I).totalWidth + 1) ^ dS ≤
        (aS : ℝ) * 2 ^ dS * ((n : ℝ) + 1) ^ E := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hs3.trans (mul_le_mul_of_nonneg_left hd (by positivity))) ha
    have e2 : (a : ℝ) * ((b : ℝ) + 2) ^ d * 0 ≤ (a : ℝ) * ((b : ℝ) + 2) ^ d * ((n : ℝ) + 1) ^ E := by
      exact mul_le_mul_of_nonneg_left (by positivity) (by positivity)
    rw [hK]
    nlinarith
  -- registers of the program
  have hreg : ∀ {n : ℕ} (I : PInst n), I.IsKCNF k → I.N ≤ b * n →
      (rNumRegs (ParLogW_prog AW AS n I) : ℝ) ≤ K * ((n : ℝ) + 1) ^ E := by
    intro n I hI hN
    unfold ParLogW_prog
    split_ifs with h0 h
    · have h1 : rNumRegs ([.zero 0] : List (RInstr (DQ n))) = 1 := by
        simp [rNumRegs, RInstr.regs]
      rw [h1]
      have hxp : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ E := one_le_pow₀ (hx1 n)
      push_cast
      exact le_trans (by linarith) (le_mul_of_one_le_right hK0 hxp)
    · exact hregS I h.1 h.2.2
    · exact hregWR I hI hN
  -- values of the program over every truncation
  have hval : ∀ {n : ℕ} (I : PInst n) (w : Fin n → ℕ) (ω : Fin n → Fin (2 * n)), I.IsKCNF k →
      ∀ D', rrun (dOracle D' w ω) (ParLogW_prog AW AS n I) 0 =
        ∑ X : Finset (Fin n), (I.extCount X : PRing D') * tT D' ^ eSum (eExp n w ω) X := by
    intro n I w ω hI D'
    unfold ParLogW_prog
    split_ifs with h0 h
    · have hcnt : ∀ X, I.extCount X = 0 := by
        intro X
        unfold PInst.extCount
        simp only [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro φ _ hφ
        obtain ⟨l, hl, _⟩ := hφ.2 [] h0
        simp at hl
      simp [hcnt, rrun, rstep]
    · exact rprogS_value AS I D' w ω (fun R _ env => (hAS (rShape I) h.1).2.2 R env)
    · exact rprogWR_value AW I D' w ω (hWR I hI).2.2
  -- lengths
  have hlen : ∀ {n : ℕ} (I : PInst n), I.IsKCNF k → I.N ≤ b * n →
      ((ParLogW_prog AW AS n I).length : ℝ) + 1 ≤
        (7 + 2 * Cw) * ((n : ℝ) + 1) ^ 3 * (2 : ℝ) ^ ((7 + 2 * Cw) * rateLL n) := by
    intro n I hI hN
    have hLL : 0 ≤ rateLL n := (rateS_nonneg n).trans (rateS_le_rateLL n)
    have hWlen : ((rprogWR AW I).length : ℝ) + 1 ≤
        (7 + 2 * Cw) * ((n : ℝ) + 1) ^ 3 * (2 : ℝ) ^ ((7 + 2 * Cw) * rateLL n) :=
      ParLogW_len_shape n _ _ Cw _ hCw hLL (by exact_mod_cast ParLogW_lenWR AW I) (hlenWR I hI hN)
    unfold ParLogW_prog
    split_ifs with h0 h
    · refine ParLogW_len_shape n _ 0 Cw _ hCw hLL ?_ (by positivity)
      have := Nat.cast_nonneg (α := ℝ) (n * (Bp n + 3))
      simp only [List.length_singleton, Nat.cast_one]
      linarith
    · refine ParLogW_len_shape n _ _ Cw _ hCw hLL ?_ (hlenWR I hI hN)
      have h1 := h.2.1
      have h2 := ParLogW_lenWR AW I
      exact_mod_cast (h1.le.trans h2)
    · exact hWlen
  have hLLn : ∀ n : ℕ, 0 ≤ rateLL n := fun n => (rateS_nonneg n).trans (rateS_le_rateLL n)
  -- the generic time bound of the runs of a program
  have htime : ∀ {n : ℕ} (W : ℕ) (P : List (RInstr (DQ n))) (A' r c' : ℝ), 0 < A' →
      rateS n ≤ r →
      (∀ Y : ℝ, Y ≤ (A' + 2 * K + 32) * ((n : ℝ) + 1) ^ (E + 3) *
          (2 : ℝ) ^ ((A' + 2 * K + 32) * r) →
        8 * ((Dp n W : ℝ) + 1) ^ 5 * Y ≤ tBound c' r W) →
      (rNumRegs P : ℝ) ≤ K * ((n : ℝ) + 1) ^ E →
      (P.length : ℝ) + 1 ≤ A' * ((n : ℝ) + 1) ^ 3 * (2 : ℝ) ^ (A' * r) →
      (((ParLogW_runs (Dp n W) (parBeta n W) (Bp n) P).cost (parBeta n W) : ℕ) : ℝ) ≤
        tBound c' r W := by
    intro n W P A' r c' hA' hr hshape hR hP
    have hnat := ParLogW_cost_le (Dp n W) (parBeta n W) (Bp n) (ParLogW_r_lt n W) P
    have hcast : (((ParLogW_runs (Dp n W) (parBeta n W) (Bp n) P).cost (parBeta n W) : ℕ) : ℝ) ≤
        8 * ((Dp n W : ℝ) + 1) ^ 5 * ((P.length : ℝ) + 2 * max (1 : ℝ) (rNumRegs P) + 32) := by
      have := (Nat.cast_le (α := ℝ)).mpr hnat
      push_cast at this
      exact this
    have hxp : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ E := one_le_pow₀ (hx1 n)
    have hR' : max (1 : ℝ) (rNumRegs P) ≤ K * ((n : ℝ) + 1) ^ E := max_le (le_trans (by linarith) (le_mul_of_one_le_right hK0 hxp)) hR
    have hr0 : 0 ≤ r := (rateS_nonneg n).trans hr
    exact hcast.trans (hshape _ (ParLogW_Y n E _ _ A' K r hA' hK0 hr0 hP hR'))
  obtain ⟨c1, hc1, hcost1⟩ := ParLogW_cost_shape (7 + 2 * Cw + 2 * K + 32) (by linarith) (E + 3)
  set cs : ℝ := max (16 * (K + 4)) ((E + 1 : ℕ) : ℝ) with hcs
  set c := max c1 cs with hc
  have hc1c : c1 ≤ c := le_max_left _ _
  have hcsc : cs ≤ c := le_max_right _ _
  have hcs1 : 16 * (K + 4) ≤ cs := le_max_left _ _
  have hcs2 : ((E + 1 : ℕ) : ℝ) ≤ cs := le_max_right _ _
  have hcs0 : 0 ≤ cs := by linarith
  have hc0 : 0 < c := lt_of_lt_of_le hc1 hc1c
  refine ⟨c, hc0, ParLogW_alg AW AS, ?_, ?_⟩
  · intro n W I hI hN
    refine ⟨?_, ?_, ?_⟩
    · intro 𝓕 w hw h𝓕 f hf
      have hout : ∀ ω, (ParLogW_alg AW AS n W I).output (parBeta n W) f w ω =
          WithTop.map (fun i => i / Bp n) (ordT (∑ X : Finset (Fin n),
            (I.extCount X : PRing (Dp n W)) * tT (Dp n W) ^ eSum (eExp n w ω) X)) := fun ω =>
        ParLogW_output I (Dp n W) (Bp n) f hf w ω _ (hval I w ω hI) (ParLogW_Zp_deg I w hw ω)
      have hge : ∀ ω, wStar 𝓕 w ≤ (ParLogW_alg AW AS n W I).output (parBeta n W) f w ω := by
        intro ω
        rw [hout ω]
        exact decode_ge I 𝓕 h𝓕 w hw ω
      refine ⟨hge, ?_⟩
      rcases 𝓕.eq_empty_or_nonempty with h0 | hne𝓕
      · have hws : wStar 𝓕 w = ⊤ := by
          subst h0
          simp [wStar]
        rw [prob_of_forall (fun ω => le_antisymm (by rw [hws]; exact le_top) (hge ω))]
        norm_num
      · obtain ⟨X, hX, hXeq⟩ := Finset.exists_mem_eq_inf 𝓕 hne𝓕
          (fun X => ((wsum w X : ℕ) : WithTop ℕ))
        have hmin : (minFam 𝓕 w).Nonempty := by
          refine ⟨X, ?_⟩
          simp [minFam, hX, wStar, hXeq]
        refine (prob_isoUnique _ hmin).trans (prob_mono fun ω hiso => ?_)
        rw [hout ω]
        exact decode_eq I 𝓕 h𝓕 w hw ω hiso
    · exact htime W (ParLogW_prog AW AS n I) (7 + 2 * Cw) (rateLL n) c (by linarith)
        (rateS_le_rateLL n)
        (fun Y hY => (hcost1 n W (rateLL n) Y (rateS_le_rateLL n) hY).trans
          (tBound_mono c1 c _ hc1 hc1c (hLLn n) W))
        (hreg I hI hN) (hlen I hI hN)
    · have hnat := ParLogW_space_le (Dp n W) (parBeta n W) (Bp n) (ParLogW_prog AW AS n I)
      unfold ParLogW_alg
      refine ((Nat.cast_le (α := ℝ)).mpr hnat).trans ?_
      refine (ParLogW_space_real K E hK3 cs hcs1 hcs2 n W _ (hreg I hI hN)).trans ?_
      exact ConnLogW_parSpace_mono hcs0 hcsc n W
  · intro b'
    obtain ⟨Cs, hCs, hrs⟩ := rate_sqrt (k * b' + 1 + b) k (by omega) cS hcS
    set M : ℝ := ∑ j ∈ Finset.range (k * b' + 1 + b), (2 : ℝ) ^ (Cw * rateLL j) with hM
    have hM0 : 0 ≤ M := Finset.sum_nonneg fun j _ => by positivity
    have hMj : ∀ j < k * b' + 1 + b, (2 : ℝ) ^ (Cw * rateLL j) ≤ M := fun j hj =>
      Finset.single_le_sum (f := fun j => (2 : ℝ) ^ (Cw * rateLL j)) (fun j _ => by positivity)
        (Finset.mem_range.2 hj)
    have hCwM : 0 ≤ Cw * M := by positivity
    set A' : ℝ := Cw + Cs + Cw * M + 1 with hA'
    have hA'0 : 0 < A' := by rw [hA']; linarith
    obtain ⟨c2, hc2, hcost2⟩ :=
      ParLogW_cost_shape (7 + 2 * A' + 2 * K + 32) (by linarith) (E + 3)
    refine ⟨c2, hc2, ?_⟩
    intro n W I hI hN hF
    have hr0 := rateS_nonneg n
    have hmonoS : Cs * (2 : ℝ) ^ (Cs * rateS n) ≤ A' * (2 : ℝ) ^ (A' * rateS n) :=
      ParLogW_two_rpow_mono hr0 hCs.le (by rw [hA']; linarith)
    have hLa : (rShape I).totalWidth ≤ ((k * b' + 1 + b : ℕ) : ℝ) * n := by
      refine (rShape_totalWidth_le I k hI).trans ?_
      have hF' : (I.F.length : ℝ) ≤ (b' : ℝ) * n := by exact_mod_cast hF
      have hN' : (I.N : ℝ) ≤ (b : ℝ) * n := by exact_mod_cast hN
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      push_cast
      nlinarith
    have hlenS : [] ∉ I.F → (rShape I).Reduced →
        ((AS (rShape I)).length : ℝ) ≤ Cs * (2 : ℝ) ^ (Cs * rateS n) := by
      intro hne hred
      have h1 := (hAS (rShape I) hred).1
      have hN0 : 0 < I.N := by
        obtain ⟨hm, hsc, -, -⟩ := hred
        obtain ⟨x, -⟩ := hsc ⟨0, hm⟩
        exact Fin.pos x
      have hB := rShape_maxWidth_pos I hne hN0
      have hBk := rShape_maxWidth_le I k hI (by omega)
      have hL1 := rShape_totalWidth_ge I
      have := hrs n _ _ hL1 hLa hB hBk
      linarith
    have hlenP := ParLogW_sparse_len AW AS I k b b' Cw A' hA'0 (hlenWR I hI hN)
      (fun hn => (mul_le_mul_of_nonneg_left (hMj n hn) hCw.le).trans (by rw [hA']; linarith))
      (ParLogW_two_rpow_mono hr0 hCw.le (by rw [hA']; linarith))
      (fun hne hred => (hlenS hne hred).trans hmonoS) hLa
    exact htime W (ParLogW_prog AW AS n I) (7 + 2 * A') (rateS n) c2 (by linarith) le_rfl
      (fun Y hY => hcost2 n W (rateS n) Y le_rfl hY) (hreg I hI hN) hlenP

end RingCSP.SpaceLogW
