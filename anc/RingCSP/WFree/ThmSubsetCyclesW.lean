module

public import RingCSP.WFree.WYTop
public import RingCSP.WFree.WYPolyT
public import RingCSP.WFree.BridgeW
public import RingCSP.ContSp.ThmSubsetCyclesSp

@[expose] public section

namespace RingCSP.WFree

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecCont RingCSPSpecSpace2 RingCSPSpecSpace3 RingCSP.Cont
  RingCSP.ContSp RingCSP.Cont.TM RingCSP.Cont.Y RingCSP.Unif RingCSP.Space2

/-! ## Helpers -/

/-- The time arithmetic (as `F3_arith_time`): `T ≤ c (Λ² (P+2))^e` with `Λ ≤ cL 2^{c₀ r}`
gives the `io_bridge_space2` time form with constant `c (2cL²+2)^e` and rate `(2e+1) c₀`. -/
private theorem F2_arith_time (c cL e : ℕ) (c₀ r : ℝ) (hr : 0 ≤ r) (hc₀ : 0 < c₀)
    (Λ P T : ℕ) (hT : T ≤ c * (Λ ^ 2 * (P + 2)) ^ e)
    (hΛ : (Λ : ℝ) ≤ (cL : ℝ) * (2 : ℝ) ^ (c₀ * r)) :
    T ≤ c * (2 * cL ^ 2 + 2) ^ e * ⌈(2 : ℝ) ^ (((2 * e + 1 : ℕ) : ℝ) * c₀ * r)⌉₊ * (P + 1) ^ e := by
  obtain ⟨A, hA_def⟩ : ∃ A : ℝ, A = (2 : ℝ) ^ (c₀ * r) := ⟨_, rfl⟩
  rw [← hA_def] at hΛ
  have hA1 : 1 ≤ A := by
    rw [hA_def]; exact Real.one_le_rpow (by norm_num) (by nlinarith [mul_nonneg hc₀.le hr])
  have hΛ0 : (0 : ℝ) ≤ (Λ : ℝ) := Nat.cast_nonneg Λ
  have hP0 : (0 : ℝ) ≤ (P : ℝ) := Nat.cast_nonneg P
  have hT' : (T : ℝ) ≤ (c : ℝ) * (((Λ : ℝ) ^ 2) * ((P : ℝ) + 2)) ^ e := by
    have := hT
    exact_mod_cast this
  have hΛ2 : (Λ : ℝ) ^ 2 ≤ ((cL : ℝ) * A) ^ 2 := pow_le_pow_left₀ hΛ0 hΛ 2
  have hX : ((Λ : ℝ) ^ 2) * ((P : ℝ) + 2) ≤ (2 * (cL : ℝ) ^ 2) * A ^ 2 * ((P : ℝ) + 1) := by
    have hP : (P : ℝ) + 2 ≤ 2 * ((P : ℝ) + 1) := by linarith
    calc ((Λ : ℝ) ^ 2) * ((P : ℝ) + 2) ≤ ((cL : ℝ) * A) ^ 2 * (2 * ((P : ℝ) + 1)) :=
          mul_le_mul hΛ2 hP (by positivity) (by positivity)
      _ = (2 * (cL : ℝ) ^ 2) * A ^ 2 * ((P : ℝ) + 1) := by ring
  have hT1 : (T : ℝ) ≤ (c : ℝ) * ((2 * (cL : ℝ) ^ 2) * A ^ 2 * ((P : ℝ) + 1)) ^ e :=
    hT'.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hX e) (by positivity))
  have hD : (2 * (cL : ℝ) ^ 2) ≤ 2 * (cL : ℝ) ^ 2 + 2 := by linarith
  have hT2 : (T : ℝ) ≤ (c : ℝ) * (2 * (cL : ℝ) ^ 2 + 2) ^ e * (A ^ (2 * e)) * ((P : ℝ) + 1) ^ e := by
    calc (T : ℝ) ≤ (c : ℝ) * ((2 * (cL : ℝ) ^ 2) * A ^ 2 * ((P : ℝ) + 1)) ^ e := hT1
      _ = (c : ℝ) * (2 * (cL : ℝ) ^ 2) ^ e * (A ^ (2 * e)) * ((P : ℝ) + 1) ^ e := by
        rw [mul_pow, mul_pow, ← pow_mul]; ring
      _ ≤ (c : ℝ) * (2 * (cL : ℝ) ^ 2 + 2) ^ e * (A ^ (2 * e)) * ((P : ℝ) + 1) ^ e := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact pow_le_pow_left₀ (by positivity) hD e
  have hAe : A ^ (2 * e) ≤ (2 : ℝ) ^ (((2 * e + 1 : ℕ) : ℝ) * c₀ * r) := by
    rw [hA_def, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    nlinarith [mul_nonneg hc₀.le hr]
  have hAc : (2 : ℝ) ^ (((2 * e + 1 : ℕ) : ℝ) * c₀ * r) ≤
      (⌈(2 : ℝ) ^ (((2 * e + 1 : ℕ) : ℝ) * c₀ * r)⌉₊ : ℝ) := Nat.le_ceil _
  have hT3 : (T : ℝ) ≤ (c : ℝ) * (2 * (cL : ℝ) ^ 2 + 2) ^ e *
      (⌈(2 : ℝ) ^ (((2 * e + 1 : ℕ) : ℝ) * c₀ * r)⌉₊ : ℝ) * ((P : ℝ) + 1) ^ e := by
    refine hT2.trans ?_
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact hAe.trans hAc
  exact_mod_cast hT3

/-- The space arithmetic (as `F3_arith_space`): `S ≤ c (P+2)^e` gives `S ≤ c D^e (P+1)^e` for `2 ≤ D`. -/
private theorem F2_arith_space (cc D e P S : ℕ) (hD : 2 ≤ D) (hS : S ≤ cc * (P + 2) ^ e) :
    S ≤ cc * D ^ e * (P + 1) ^ e := by
  have h1 : P + 2 ≤ D * (P + 1) := by nlinarith
  calc S ≤ cc * (P + 2) ^ e := hS
    _ ≤ cc * (D * (P + 1)) ^ e := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 e)
    _ = cc * D ^ e * (P + 1) ^ e := by rw [mul_pow]; ring

private theorem F2_rate_nonneg (n : ℕ) : 0 ≤ tspRate n := by
  unfold tspRate
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg n) (sq_nonneg _)) (Real.sqrt_nonneg _)

/-- One machine per mode (the template `F3_machine`, with the W-free bridge `io_bridge_space2`). -/
private theorem F2_machine (mode : YMode) : ∃ c₀ : ℝ, 0 < c₀ ∧
    ∃ (Γ : Type) (_ : Inhabited Γ) (_ : Fintype Γ) (_ : DecidableEq Γ) (_ : Nontrivial Γ)
      (M : Cslib.Turing.SingleTapeTM Γ) (enc : Bool → Γ) (c e : ℕ),
      Function.Injective enc ∧
      ∀ (b : ℕ) (I : VDigraph), I.WellFormed →
        OutputsWithinTimeSpace M ((yInput mode b I).map enc)
          ((optWord (yAnswerM I mode (yB mode b))).map enc)
          (tspBound c₀ c e I.G.n I.G.W (yInput mode b I).length)
          (wfSpace c e I.G.n (yInput mode b I).length) := by
  obtain ⟨c1, hc1⟩ := RingCSP.Unif.exists_C1OK
  obtain ⟨cp, htab⟩ := RingCSP.Unif.polyT_tab c1
  obtain ⟨x0, hx, c', hc', c, e, hrun⟩ := yTopW_runs c1 hc1 cp
  obtain ⟨c₀, hc₀, cL, hlam⟩ := yLam_le c' hc'
  obtain ⟨hP⟩ := yTopW_isPolyT mode c1 cp x0 hx htab
  have hc₀' : 0 < ((2 * e + 1 : ℕ) : ℝ) * c₀ := by positivity
  obtain ⟨c₀'', hc₀'', Γ, i1, i2, i3, i4, TM, enc, c'', e'', hinj, hTM⟩ :=
    io_bridge_space2 (yTopW mode c1 cp x0) (((2 * e + 1 : ℕ) : ℝ) * c₀) hc₀'
      (c * (2 * cL ^ 2 + 2) ^ e) e
  refine ⟨c₀'', hc₀'', Γ, i1, i2, i3, i4, TM, enc, c'', e'', hinj, ?_⟩
  intro b I hwf
  obtain ⟨T, S, hr, hT, hS⟩ := hrun mode b I hwf
  have hL := hlam I mode hwf
  have hrate := F2_rate_nonneg I.G.n
  have hT' := F2_arith_time c cL e c₀ (tspRate I.G.n) hrate hc₀ (yLam c' I mode)
    (I.G.n + I.G.W + (yInput mode b I).length) T hT hL
  have hS' := F2_arith_space c (2 * cL ^ 2 + 2) e (I.G.n + (yInput mode b I).length) S
    (by omega) hS
  have hfin := hTM (yInput mode b I) (optWord (yAnswerM I mode (yB mode b))) (tspRate I.G.n)
    (I.G.n + I.G.W + (yInput mode b I).length) (I.G.n + (yInput mode b I).length) T S hrate
    (by omega) (by omega) hr hT' hS'
  have hB : I.G.n + (yInput mode b I).length + I.G.W + 1 =
      I.G.n + I.G.W + (yInput mode b I).length + 1 := by omega
  unfold tspBound wfSpace
  rw [hB]
  exact hfin

/-- **F2.** Longest Cycle in W-free polynomial space. -/
theorem thm_longest_cycle_spaceW : ThmLongestCycleSpaceW := by
  obtain ⟨c₀, hc₀, Γ, i1, i2, i3, i4, M, enc, c, e, hinj, hM⟩ := F2_machine .long
  refine ⟨c₀, hc₀, Γ, i1, i2, i3, i4, M, enc, c, e, hinj, ?_⟩
  intro I hwf
  refine ⟨yAnswerM I .long 0, (yAnswerM_correct I hwf 0).1, ?_⟩
  have hB : yB .long 0 = 0 := by simp [yB]
  have hI : yInput .long 0 I = encNats I.nats := by simp [yInput]
  have h := hM 0 I hwf
  rw [hB, hI] at h
  exact h

/-- **F2.** Prize-Collecting TSP in W-free polynomial space. -/
theorem thm_pctsp_spaceW : ThmPCTspSpaceW := by
  obtain ⟨c₀, hc₀, Γ, i1, i2, i3, i4, M, enc, c, e, hinj, hM⟩ := F2_machine .pc
  refine ⟨c₀, hc₀, Γ, i1, i2, i3, i4, M, enc, c, e, hinj, ?_⟩
  intro I hwf
  refine ⟨yAnswerM I .pc 0, (yAnswerM_correct I hwf 0).2.1, ?_⟩
  have hB : yB .pc 0 = 0 := by simp [yB]
  have hI : yInput .pc 0 I = encNats I.nats := by simp [yInput]
  have h := hM 0 I hwf
  rw [hB, hI] at h
  exact h

/-- **F2.** Orienteering in W-free polynomial space. -/
theorem thm_orienteering_spaceW : ThmOrienteeringSpaceW := by
  obtain ⟨c₀, hc₀, Γ, i1, i2, i3, i4, M, enc, c, e, hinj, hM⟩ := F2_machine .orient
  refine ⟨c₀, hc₀, Γ, i1, i2, i3, i4, M, enc, c, e, hinj, ?_⟩
  intro b I hwf
  refine ⟨yAnswerM I .orient b, (yAnswerM_correct I hwf b).2.2, ?_⟩
  have hB : yB .orient b = b := by simp [yB]
  have hI : yInput .orient b I = encNats (b :: I.nats) := by simp [yInput]
  have h := hM b I hwf
  rw [hB, hI] at h
  exact h

/-- **F2.** `thm:subset-cycles` with W-free space. -/
theorem thm_subset_cycles_spaceW : ThmSubsetCyclesSpaceW :=
  ⟨thm_longest_cycle_spaceW, thm_pctsp_spaceW, thm_orienteering_spaceW⟩

end RingCSP.WFree
