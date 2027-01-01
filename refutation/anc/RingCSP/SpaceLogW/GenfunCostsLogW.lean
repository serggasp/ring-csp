module

public import RingCSP.SpaceLogW.RFourier
public import RingCSP.SpaceLogW.GalCoef
public import RingCSP.Space.SpaceSqrt
public import RingCSP.Group2.GenfunNat

@[expose] public section

namespace RingCSP.SpaceLogW

open RingCSPSpec RingCSPSpecSpace RingCSPSpecSpace2 RingCSPSpecSpaceLogW

/-- The generating polynomial `Z = Σ_φ Π_j t^{cost_j}` (`0` for `∞`). -/
private noncomputable def GenfunCostsLogW_g (S : Shape) (cost : Costs S) :
    Fns S (Polynomial ℤ) := fun c y =>
  match cost c y with
  | none => 0
  | some b => Polynomial.X ^ b

private theorem GenfunCostsLogW_prod (S : Shape) (cost : Costs S) (φ : S.FullAssign) :
    ∏ c : Fin S.m, GenfunCostsLogW_g S cost c (fun x => φ x) =
      if (∀ j, cost j (fun x => φ x) ≠ none) then
        Polynomial.X ^ (∑ j, (cost j (fun x => φ x)).getD 0) else 0 := by
  split_ifs with h
  · rw [← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_congr rfl
    intro j _
    have hj := h j
    unfold GenfunCostsLogW_g
    revert hj
    cases cost j (fun x => φ x) with
    | none => intro hj; exact absurd rfl hj
    | some b => intro _; rfl
  · push Not at h
    obtain ⟨j, hj⟩ := h
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    unfold GenfunCostsLogW_g
    rw [hj]

private theorem GenfunCostsLogW_coeff (S : Shape) (cost : Costs S) (a : ℕ) :
    (partitionFn S (Polynomial ℤ) (GenfunCostsLogW_g S cost)).coeff a =
      (costCount S cost a : ℤ) := by
  classical
  unfold partitionFn costCount
  rw [Polynomial.finsetSum_coeff]
  simp only [GenfunCostsLogW_prod]
  rw [Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro φ _
  split_ifs with h1 h2 h2 <;> simp_all [Polynomial.coeff_X_pow]
  · omega

private theorem GenfunCostsLogW_deg (S : Shape) (cost : Costs S) (W : ℕ)
    (hc : ∀ j y b, cost j y = some b → b ≤ W) :
    (partitionFn S (Polynomial ℤ) (GenfunCostsLogW_g S cost)).natDegree ≤ S.m * W := by
  unfold partitionFn
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro φ _
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  have : ∀ j ∈ (Finset.univ : Finset (Fin S.m)),
      (GenfunCostsLogW_g S cost j (fun x => φ x)).natDegree ≤ W := by
    intro j _
    unfold GenfunCostsLogW_g
    rcases h : cost j (fun x => φ x) with _ | b
    · simp
    · simp only [Polynomial.natDegree_X_pow]; exact hc j _ b h
  refine (Finset.sum_le_sum this).trans ?_
  simp

private theorem GenfunCostsLogW_cost_le_len {Q : Type} (cm co : ℕ) (L : List (RInstr Q)) :
    rBitCost cm co L ≤ L.length * (cm + co) := by
  induction L with
  | nil => simp [rBitCost]
  | cons ins L ih =>
    rw [← List.singleton_append, rBitCost_append, List.length_append, List.length_singleton]
    have : rBitCost cm co [ins] ≤ cm + co := by
      cases ins <;> simp [rBitCost]
    nlinarith

/-- `rNumRegs P` is below `Sp + 1` when every register is below `Sp`. -/
private theorem GenfunCostsLogW_rNumRegs_lt {Q : Type} (P : List (RInstr Q)) (Sp : ℝ)
    (h0 : 0 ≤ Sp) (h : ∀ ins ∈ P, ∀ i ∈ ins.regs, (i : ℝ) < Sp) :
    (rNumRegs P : ℝ) ≤ Sp + 1 := by
  unfold rNumRegs
  generalize hl : (P.flatMap RInstr.regs).map (· + 1) = l
  have hmem : ∀ x ∈ l, (x : ℝ) ≤ Sp + 1 := by
    intro x hx
    rw [← hl] at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    obtain ⟨ins, hins, hi⟩ := List.mem_flatMap.mp hy
    have := h ins hins y hi
    push_cast; linarith
  clear hl
  induction l with
  | nil => simp; linarith
  | cons x l ih =>
    simp only [List.foldr_cons]
    have h1 := hmem x List.mem_cons_self
    have h2 := ih fun y hy => hmem y (List.mem_cons_of_mem _ hy)
    rcases le_total x (l.foldr max 0) with hle | hle
    · rw [max_eq_right hle]; exact h2
    · rw [max_eq_left hle]; exact h1

private theorem GenfunCostsLogW_nu_le (S : Shape) (hS : S.Reduced) :
    (costNu S : ℝ) ≤ S.totalWidth + 1 := by
  have hL0 : (0 : ℝ) ≤ S.totalWidth :=
    le_trans (Nat.cast_nonneg _) (RingCSP.m_le_totalWidth hS)
  have hcard : (Fintype.card S.FullAssign : ℝ) ≤ (2 : ℝ) ^ S.totalWidth := by
    rw [RingCSP.card_fullAssign, RingCSP.prod_dom_eq]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (RingCSP.sum_width_le_totalWidth hS.2.2.2)
  have hlt : (2 : ℝ) ^ S.totalWidth < (2 : ℝ) ^ ((⌊S.totalWidth⌋₊ + 1 : ℕ) : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by
      push_cast; exact Nat.lt_floor_add_one _)
  rw [Real.rpow_natCast] at hlt
  have hn : Fintype.card S.FullAssign < 2 ^ (⌊S.totalWidth⌋₊ + 1) := by
    exact_mod_cast hcard.trans_lt hlt
  have hsz : costNu S ≤ ⌊S.totalWidth⌋₊ + 1 := Nat.size_le.mpr hn
  have : (costNu S : ℝ) ≤ ((⌊S.totalWidth⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast hsz
  push_cast at this
  linarith [Nat.floor_le hL0]

private theorem GenfunCostsLogW_log_le (m W : ℕ) :
    Real.logb 2 ((m * W : ℕ) + 2 : ℝ) ≤ m + Real.logb 2 ((W : ℝ) + 2) := by
  rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity), Real.rpow_add (by norm_num),
    Real.rpow_natCast, Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
  have h2 : ((m : ℝ) + 1) ≤ 2 ^ m := by exact_mod_cast Nat.lt_two_pow_self
  have hW : (0 : ℝ) ≤ W := Nat.cast_nonneg W
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right h2 (by linarith : (0 : ℝ) ≤ (W : ℝ) + 2)]

private theorem GenfunCostsLogW_beta_le (S : Shape) (hS : S.Reduced) (W : ℕ) :
    (costBeta S W : ℝ) ≤ S.totalWidth + Real.logb 2 ((W : ℝ) + 2) + 2 := by
  have h := betaFor_le_real 1 (S.m * W)
  have hl := GenfunCostsLogW_log_le S.m W
  have hmL := RingCSP.m_le_totalWidth hS
  unfold costBeta
  push_cast at h hl ⊢
  linarith

private theorem GenfunCostsLogW_space_arith (L ℓ Nu Bt Rr c : ℝ) (a₀ d₀ : ℕ) (hL : 0 ≤ L)
    (hℓ : 1 ≤ ℓ) (_hN0 : 0 ≤ Nu) (hN : Nu ≤ L + 1) (hB0 : 0 ≤ Bt) (hB : Bt ≤ L + ℓ + 2)
    (hR0 : 0 ≤ Rr) (hR : Rr ≤ a₀ * (L + 1) ^ d₀ + 1) (hc1 : ((5 * (a₀ + 5) : ℕ) : ℝ) ≤ c)
    (hc2 : ((d₀ + 2 : ℕ) : ℝ) ≤ c) :
    (Nu * Bt + 1) * (Rr + 4) ≤ c * (L + 1) ^ c * ℓ ^ c := by
  have hY : (1 : ℝ) ≤ (L + 1) ^ d₀ := one_le_pow₀ (by linarith)
  have ha0 : (0 : ℝ) ≤ a₀ := Nat.cast_nonneg _
  have hR' : Rr + 4 ≤ ((a₀ : ℝ) + 5) * (L + 1) ^ d₀ := by nlinarith
  have hNB : Nu * Bt ≤ (L + 1) * (L + ℓ + 2) := mul_le_mul hN hB hB0 (by linarith)
  have hLl : (L + 1) * (L + ℓ + 2) + 1 ≤ 5 * ((L + 1) ^ 2 * ℓ) := by
    have hu : (1 : ℝ) ≤ L + 1 := by linarith
    have hu2 : L + 1 ≤ (L + 1) ^ 2 := by nlinarith
    have e1 : (L + 1) ^ 2 ≤ (L + 1) ^ 2 * ℓ := by nlinarith
    have e2 : (L + 1) * ℓ ≤ (L + 1) ^ 2 * ℓ := by nlinarith
    have e3 : (1 : ℝ) ≤ L + 1 := hu
    nlinarith
  have hfirst : Nu * Bt + 1 ≤ 5 * ((L + 1) ^ 2 * ℓ) := by linarith
  have hc0 : (0 : ℝ) ≤ c := le_trans (Nat.cast_nonneg _) hc1
  have hc1' : (1 : ℝ) ≤ c := le_trans (by push_cast; linarith) hc2
  have hpowL : (L + 1) ^ (d₀ + 2) ≤ (L + 1) ^ c := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) hc2
  have hpowl : ℓ ≤ ℓ ^ c := by
    calc ℓ = ℓ ^ (1 : ℝ) := (Real.rpow_one ℓ).symm
      _ ≤ ℓ ^ c := Real.rpow_le_rpow_of_exponent_le hℓ hc1'
  have hA : (5 * ((a₀ : ℝ) + 5)) ≤ c := by push_cast at hc1; linarith
  calc (Nu * Bt + 1) * (Rr + 4) ≤ (5 * ((L + 1) ^ 2 * ℓ)) * (((a₀ : ℝ) + 5) * (L + 1) ^ d₀) :=
        mul_le_mul hfirst hR' (by linarith) (by positivity)
    _ = (5 * ((a₀ : ℝ) + 5)) * (L + 1) ^ (d₀ + 2) * ℓ := by ring
    _ ≤ c * (L + 1) ^ c * ℓ ^ c := by
        have h0 : (0 : ℝ) ≤ (L + 1) ^ (d₀ + 2) := by positivity
        have h1 : (0 : ℝ) ≤ (L + 1) ^ c := Real.rpow_nonneg (by linarith) _
        gcongr

private theorem GenfunCostsLogW_time_arith (X T Ln Rr Bt Nu D1 r1 : ℝ) (a₀ d₀ : ℕ)
    (hX : 4 ≤ X) (hT : 1 ≤ T) (hLn0 : 0 ≤ Ln) (hLn : Ln ≤ T) (hR0 : 0 ≤ Rr)
    (hR : Rr ≤ a₀ * X ^ d₀ + 1) (hB0 : 0 ≤ Bt) (hB : Bt ≤ 2 * X) (hN0 : 0 ≤ Nu) (hN : Nu ≤ X)
    (_hD0 : 0 ≤ D1) (hD : D1 ≤ X ^ 2) (hr0 : 0 ≤ r1) (hr : r1 ≤ 2 * X ^ 2) :
    D1 * (r1 * (Ln + Rr + 2 * Bt + 2 * Nu + 10) * (2 * (Nu * Bt + 1) ^ 2)) ≤
      T * X ^ (d₀ + 9 + 36 * (a₀ + 18)) := by
  have hXd : (1 : ℝ) ≤ X ^ d₀ := one_le_pow₀ (by linarith)
  have ha0 : (0 : ℝ) ≤ a₀ := Nat.cast_nonneg _
  set P := X ^ d₀ with hP
  have hPX : 1 ≤ P * X := by nlinarith
  have hTP : 1 ≤ T * (P * X) := by nlinarith
  have hinner : Ln + Rr + 2 * Bt + 2 * Nu + 10 ≤ ((a₀ : ℝ) + 18) * (T * (P * X)) := by
    have h1 : P ≤ T * (P * X) := by nlinarith
    have h2 : X ≤ T * (P * X) := by nlinarith
    have h3 : (a₀ : ℝ) * P ≤ a₀ * (T * (P * X)) := mul_le_mul_of_nonneg_left h1 ha0
    nlinarith
  have hsq : (Nu * Bt + 1) ^ 2 ≤ (3 * X ^ 2) ^ 2 := by
    have : Nu * Bt ≤ X * (2 * X) := mul_le_mul hN hB hB0 (by linarith)
    have h0 : 0 ≤ Nu * Bt + 1 := by positivity
    gcongr
    nlinarith
  have hK : ((36 * (a₀ + 18) : ℕ) : ℝ) ≤ X ^ (36 * (a₀ + 18)) := by
    have h1 : ((36 * (a₀ + 18) : ℕ) : ℝ) ≤ 2 ^ (36 * (a₀ + 18)) := by
      exact_mod_cast (Nat.lt_two_pow_self).le
    exact le_trans h1 (pow_le_pow_left₀ (by norm_num) (by linarith) _)
  have hI0 : 0 ≤ Ln + Rr + 2 * Bt + 2 * Nu + 10 := by positivity
  calc D1 * (r1 * (Ln + Rr + 2 * Bt + 2 * Nu + 10) * (2 * (Nu * Bt + 1) ^ 2))
      ≤ X ^ 2 * (2 * X ^ 2 * (((a₀ : ℝ) + 18) * (T * (P * X))) * (2 * (3 * X ^ 2) ^ 2)) := by
        gcongr
    _ = T * (P * X ^ 9) * ((36 * (a₀ + 18) : ℕ) : ℝ) := by push_cast; ring
    _ ≤ T * (P * X ^ 9) * X ^ (36 * (a₀ + 18)) := by
        have : 0 ≤ T * (P * X ^ 9) := by positivity
        gcongr
    _ = T * X ^ (d₀ + 9 + 36 * (a₀ + 18)) := by rw [hP]; ring

theorem corGenfunCostsLogW : CorGenfunCostsLogW := by
  obtain ⟨c₀, hc₀, a₀, d₀, A₀, hA⟩ := RingCSP.Space.spaceRcspSqrt
  set N : ℕ := d₀ + 9 + 36 * (a₀ + 18) + 5 * (a₀ + 5) + 1 with hN
  refine ⟨c₀ + N, by positivity, fun S W a =>
    rFourier (max 1 (rNumRegs (A₀ S))) (2 ^ costBeta S W - 1) a
      (invOdd (costNu S) (2 ^ costBeta S W - 1))
      (fun p => rMapQ (fun q => ((some q : Option (SQuery S)), p)) (A₀ S)) (fun p => (none, p)),
    ?_⟩
  intro S hS W hW
  obtain ⟨hlen, hregs, hrun⟩ := hA S hS
  set R := max 1 (rNumRegs (A₀ S)) with hR
  have hR1 : 1 ≤ R := le_max_left _ _
  have hPR : ∀ p < 2 ^ costBeta S W - 1,
      rNumRegs (rMapQ (fun q => ((some q : Option (SQuery S)), p)) (A₀ S)) ≤ R :=
    fun p _ => by rw [rNumRegs_rMapQ]; exact le_max_right _ _
  -- real facts
  have hmL : (S.m : ℝ) ≤ S.totalWidth := RingCSP.m_le_totalWidth hS
  have hm1 : (1 : ℝ) ≤ S.m := Nat.one_le_cast.mpr hS.1
  have hL1 : (1 : ℝ) ≤ S.totalWidth := le_trans hm1 hmL
  have hL0 : (0 : ℝ) ≤ S.totalWidth := by linarith
  have hW1 : (1 : ℝ) ≤ W := Nat.one_le_cast.mpr hW
  have hW0 : (0 : ℝ) ≤ W := by linarith
  have hℓ1 : (1 : ℝ) ≤ Real.logb 2 ((W : ℝ) + 2) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_one]
    linarith
  have hℓW : Real.logb 2 ((W : ℝ) + 2) ≤ W + 2 := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity)]
    have : ((W + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (W + 2) := by exact_mod_cast (Nat.lt_two_pow_self).le
    rw [show ((W : ℝ) + 2) = ((W + 2 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    exact this
  have hνle := GenfunCostsLogW_nu_le S hS
  have hβle := GenfunCostsLogW_beta_le S hS W
  have hRr : (R : ℝ) ≤ a₀ * (S.totalWidth + 1) ^ d₀ + 1 := by
    rw [hR, Nat.cast_max, Nat.cast_one]
    have h0 : (0 : ℝ) ≤ a₀ * (S.totalWidth + 1) ^ d₀ := by positivity
    exact max_le (by linarith) (GenfunCostsLogW_rNumRegs_lt _ _ h0 hregs)
  have hc1 : ((5 * (a₀ + 5) : ℕ) : ℝ) ≤ c₀ + N := by
    have : 5 * (a₀ + 5) ≤ N := by omega
    have : ((5 * (a₀ + 5) : ℕ) : ℝ) ≤ N := by exact_mod_cast this
    linarith
  have hc2 : ((d₀ + 2 : ℕ) : ℝ) ≤ c₀ + N := by
    have : d₀ + 2 ≤ N := by omega
    have : ((d₀ + 2 : ℕ) : ℝ) ≤ N := by exact_mod_cast this
    linarith
  refine ⟨?_, ?_, ?_⟩
  · intro cost hcost f hf a ha
    have hν : 1 ≤ costNu S := by
      unfold costNu
      rw [Nat.one_le_iff_ne_zero, Ne, Nat.size_eq_zero]
      have : Nonempty S.FullAssign := ⟨fun x => ⟨0, S.dom_pos x⟩⟩
      exact Fintype.card_ne_zero
    set Z := partitionFn S (Polynomial ℤ) (GenfunCostsLogW_g S cost) with hZdef
    have hZ := GenfunCostsLogW_deg S cost W hcost
    have hcoef : ((invOdd (costNu S) (2 ^ costBeta S W - 1) : ℕ) : GalRing 2 (costNu S) f) *
        ∑ p ∈ Finset.range (2 ^ costBeta S W - 1),
          teichPt 2 (costNu S) (costBeta S W) f p ^ (2 ^ costBeta S W - 1 - a) *
            Polynomial.aeval (teichPt 2 (costNu S) (costBeta S W) f p) Z =
        (Z.coeff a : GalRing 2 (costNu S) f) :=
      galCoef_one (S.m * W) (costNu S) f hν hf Z hZ a ha
    have hval : ∀ p, rrun (costOracleG S cost (costNu S) (costBeta S W) f)
        (rMapQ (fun q => ((some q : Option (SQuery S)), p)) (A₀ S)) 0 =
        Polynomial.aeval (teichPt 2 (costNu S) (costBeta S W) f p) Z := by
      intro p
      rw [rrun_rMapQ, hrun]
      have := RingCSP.Group2.map_partitionFn
        (Polynomial.aeval (teichPt 2 (costNu S) (costBeta S W) f p)).toRingHom
        (GenfunCostsLogW_g S cost)
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at this
      rw [hZdef, this]
      show partitionFn S _ _ = _
      congr 1
      funext c y
      simp only [GenfunCostsLogW_g, costOracleG]
      cases cost c y <;> simp
    refine ⟨(costCount S cost a : ZMod (2 ^ costNu S)), ?_, ?_⟩
    · rw [rFourier_run _ _ _ _ _ _ _ hR1 hPR]
      simp only [hval]
      have hpt : ∀ p, costOracleG S cost (costNu S) (costBeta S W) f (none, p) =
          teichPt 2 (costNu S) (costBeta S W) f p := fun p => rfl
      simp only [hpt]
      rw [hcoef, hZdef, GenfunCostsLogW_coeff, map_natCast, Int.cast_natCast]
    · have : NeZero (2 ^ costNu S) := ⟨pow_ne_zero _ two_ne_zero⟩
      rw [ZMod.val_natCast]
      apply Nat.mod_eq_of_lt
      calc costCount S cost a ≤ Fintype.card S.FullAssign := by
            unfold costCount; exact Finset.card_filter_le _ _
        _ < 2 ^ costNu S := Nat.lt_size_self _
  · -- time
    have hper : ∀ a, gCost (costNu S) (costBeta S W)
        (rFourier R (2 ^ costBeta S W - 1) a (invOdd (costNu S) (2 ^ costBeta S W - 1))
          (fun p => rMapQ (fun q => ((some q : Option (SQuery S)), p)) (A₀ S))
          (fun p => ((none : Option (SQuery S)), p))) ≤
        (2 ^ costBeta S W - 1 + 1) *
          ((A₀ S).length + R + 2 * costBeta S W + 2 * costNu S + 10) *
          (2 * (costNu S * costBeta S W + 1) ^ 2) := by
      intro a
      unfold gCost gBits
      refine (rFourier_cost _ _ _ _ _ _ _ _).trans ?_
      simp only [rBitCost_rMapQ, Finset.sum_const, Finset.card_range, smul_eq_mul]
      have h1 := GenfunCostsLogW_cost_le_len ((costNu S * costBeta S W + 1) ^ 2)
        (costNu S * costBeta S W + 1) (A₀ S)
      have h2 : Nat.size (2 ^ costBeta S W - 1) ≤ costBeta S W :=
        Nat.size_le.mpr (by have := Nat.one_le_two_pow (n := costBeta S W); omega)
      have h3 : Nat.size (invOdd (costNu S) (2 ^ costBeta S W - 1)) ≤ costNu S := by
        have : NeZero (2 ^ costNu S) := ⟨pow_ne_zero _ two_ne_zero⟩
        exact Nat.size_le.mpr (by unfold invOdd; exact ZMod.val_lt _)
      generalize costNu S * costBeta S W + 1 = x at h1 ⊢
      generalize rBitCost _ _ (A₀ S) = b at h1 ⊢
      generalize (A₀ S).length = len at h1 ⊢
      generalize Nat.size (invOdd (costNu S) (2 ^ costBeta S W - 1)) = su at h3 ⊢
      generalize 2 ^ costBeta S W - 1 = r at h2 ⊢
      have h4 : x ^ 2 + x ≤ 2 * x ^ 2 := by nlinarith
      calc r * b + (r + 1) * (R + 2 * Nat.size r + 2 * su + 10) * (x ^ 2 + x)
          ≤ (r + 1) * (len * (x ^ 2 + x)) +
              (r + 1) * (R + 2 * costBeta S W + 2 * costNu S + 10) * (x ^ 2 + x) := by
            exact add_le_add (Nat.mul_le_mul (Nat.le_succ r) h1) (by gcongr)
        _ = (r + 1) * (len + R + 2 * costBeta S W + 2 * costNu S + 10) * (x ^ 2 + x) := by ring
        _ ≤ (r + 1) * (len + R + 2 * costBeta S W + 2 * costNu S + 10) * (2 * x ^ 2) := by
            gcongr
    refine le_trans (Finset.sum_le_sum (fun a _ => (Nat.cast_le (α := ℝ)).mpr (hper a))) ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hr1 : 2 ^ costBeta S W - 1 + 1 ≤ 2 * (S.m * W + 1) := by
      have := betaFor_lt 1 (S.m * W)
      unfold costBeta
      rw [pow_one] at this
      omega
    generalize 2 ^ costBeta S W - 1 + 1 = r1 at hr1 ⊢
    have hr1' : (r1 : ℝ) ≤ 2 * ((S.m : ℝ) * W + 1) := by exact_mod_cast hr1
    push_cast
    set X : ℝ := S.totalWidth + W + 2 with hX
    have hX4 : (4 : ℝ) ≤ X := by rw [hX]; linarith
    have hX1 : (1 : ℝ) ≤ X := by linarith
    have hexp0 : 0 ≤ c₀ * S.totalWidth /
        Real.sqrt (Real.logb 2 (2 + S.totalWidth / S.maxWidth)) := by positivity
    have hT1 : (1 : ℝ) ≤ (2 : ℝ) ^ (c₀ * S.totalWidth /
        Real.sqrt (Real.logb 2 (2 + S.totalWidth / S.maxWidth))) :=
      Real.one_le_rpow (by norm_num) hexp0
    have hRX : (R : ℝ) ≤ a₀ * X ^ d₀ + 1 := by
      have : (S.totalWidth + 1) ^ d₀ ≤ X ^ d₀ := pow_le_pow_left₀ (by linarith) (by linarith) d₀
      have ha0 : (0 : ℝ) ≤ a₀ := Nat.cast_nonneg _
      nlinarith
    have hDX : (S.m : ℝ) * W + 1 ≤ X ^ 2 := by
      have := mul_le_mul_of_nonneg_right hmL hW0
      nlinarith
    have key := GenfunCostsLogW_time_arith X _ ((A₀ S).length : ℝ) (R : ℝ) (costBeta S W : ℝ)
      (costNu S : ℝ) ((S.m : ℝ) * W + 1) (r1 : ℝ) a₀ d₀ hX4 hT1 (Nat.cast_nonneg _) hlen
      (Nat.cast_nonneg _) hRX (Nat.cast_nonneg _) (by linarith) (Nat.cast_nonneg _)
      (by linarith) (by positivity) hDX (Nat.cast_nonneg _) (by linarith)
    refine le_trans key (mul_le_mul ?_ ?_ (by positivity) (Real.rpow_nonneg (by norm_num) _))
    · apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
      gcongr
      linarith
    · rw [← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le hX1
      have : d₀ + 9 + 36 * (a₀ + 18) ≤ N := by omega
      have : ((d₀ + 9 + 36 * (a₀ + 18) : ℕ) : ℝ) ≤ N := by exact_mod_cast this
      linarith
  · -- space
    intro a _
    have hreg := rFourier_regs R (2 ^ costBeta S W - 1) a
      (invOdd (costNu S) (2 ^ costBeta S W - 1))
      (fun p => rMapQ (fun q => ((some q : Option (SQuery S)), p)) (A₀ S))
      (fun p => ((none : Option (SQuery S)), p)) hPR
    unfold gSpace gBits
    rw [Nat.cast_mul]
    have hreg' : ((rNumRegs (rFourier R (2 ^ costBeta S W - 1) a
        (invOdd (costNu S) (2 ^ costBeta S W - 1))
        (fun p => rMapQ (fun q => ((some q : Option (SQuery S)), p)) (A₀ S))
        (fun p => ((none : Option (SQuery S)), p))) : ℕ) : ℝ) ≤ (R : ℝ) + 4 := by
      exact_mod_cast hreg
    refine le_trans (mul_le_mul_of_nonneg_left hreg' (by positivity)) ?_
    push_cast
    exact GenfunCostsLogW_space_arith _ _ _ _ _ _ a₀ d₀ hL0 hℓ1 (Nat.cast_nonneg _) hνle
      (Nat.cast_nonneg _) hβle (Nat.cast_nonneg _) hRr hc1 hc2

end RingCSP.SpaceLogW
