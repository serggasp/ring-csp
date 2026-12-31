module

public import RingCSP.SpaceLogW.GAlgLemmas
public import RingCSP.Space2.CorConnSpace
public import RingCSP.SpaceLogW.GalBasic
public import RingCSP.SpaceLogW.BetaFor
public import RingCSP.Par.ConnAssembly
public import RingCSP.Par.RateS
public import RingCSP.Par.CostLemmas

@[expose] public section

namespace RingCSP.SpaceLogW

open RingCSPSpecSpaceLogW RingCSPSpecSpace RingCSPSpecSpace2 RingCSPSpecParity RingCSPSpec RingCSP.Par

open Classical in
/-- Helper: the solutions containing the root `r`. -/
private noncomputable def ConnLogW_fam {n : ℕ} (G : SimpleGraph (Fin n)) (p : ConnProb n)
    (r : Fin n) : Finset (Finset (Fin n)) :=
  Finset.univ.filter fun X => r ∈ X ∧ IsSolution G p X

/-- Helper: the algorithm, the constant run when `∅` is a solution, else the runs of the roots. -/
noncomputable def ConnLogW_alg (AP : (n W : ℕ) → RingCSPSpecParity.PInst n → GAlg n) (n W : ℕ)
    (G : SimpleGraph (Fin n)) (p : ConnProb n) : GAlg n := by
  classical
  exact if IsSolution G p ∅ then [⟨0, [.one 0]⟩]
    else (List.finRange n).flatMap fun r => AP n W (kForm G r p)

/-- Helper: the constant run outputs `0` (register `0` ends at `1 ≠ 0`). -/
theorem ConnLogW_output_one {n : ℕ} (β : ℕ) (f : Polynomial ℤ) [Nontrivial (GalRing 2 1 f)]
    (w : Fin n → ℕ) (ω : Fin n → Fin (2 * n)) :
    GAlg.output β f ([⟨0, [.one 0]⟩] : GAlg n) w ω = 0 := by
  have h1 : rrun (dOracleG β f w ω) ([.one 0] : List (RInstr (DQG n))) 0 = 1 := by
    simp [rrun, rstep]
  simp [GAlg.output, GRun.result, h1]

/-- Helper: cost of the constant run. -/
theorem ConnLogW_cost_one {n : ℕ} (β : ℕ) :
    GAlg.cost β ([⟨0, [.one 0]⟩] : GAlg n) = β + 1 := by
  simp [GAlg.cost, gCost, rBitCost, gBits]

/-- Helper: space of the constant run. -/
theorem ConnLogW_space_one {n : ℕ} (β : ℕ) :
    GAlg.space β ([⟨0, [.one 0]⟩] : GAlg n) = β + 1 := by
  simp [GAlg.space, gSpace, gBits, rNumRegs, RInstr.regs]

/-- Helper: `√`-free bound `log₂ x ≤ 2x` for `x ≥ 1`. -/
theorem ConnLogW_logb_le {x : ℝ} (hx : 1 ≤ x) : Real.logb 2 x ≤ 2 * x := by
  have hl : (0.69 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    norm_num at this ⊢
    linarith
  have hpos : 0 < Real.log 2 := by linarith
  have hlog : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos (by linarith)
  unfold Real.logb
  rw [div_le_iff₀ hpos]
  nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ x) (by linarith : (0:ℝ) ≤ Real.log 2 - 0.69)]

/-- Helper: `log₂(W+2) ≥ 1`. -/
theorem ConnLogW_L_one (W : ℕ) : 1 ≤ Real.logb 2 ((W : ℝ) + 2) := by
  have hW : (0 : ℝ) ≤ W := Nat.cast_nonneg W
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_one]
  linarith

/-- Helper: `β + 1 ≤ 16 (n+1) log₂(W+2)` for the parity width `β = parBeta n W`. -/
theorem ConnLogW_beta_real (n W : ℕ) :
    ((parBeta n W : ℕ) : ℝ) + 1 ≤ 16 * (((n : ℝ) + 1) * Real.logb 2 ((W : ℝ) + 2)) := by
  have hb := betaFor_le_real 1 ((2 * n ^ 2 + 1) * (n * W + 1))
  rw [Nat.cast_one, one_mul] at hb
  have ha : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hw : (0 : ℝ) ≤ W := Nat.cast_nonneg W
  have hD : (((2 * n ^ 2 + 1) * (n * W + 1) : ℕ) : ℝ) + 2 ≤ 3 * ((n : ℝ) + 1) ^ 3 * ((W : ℝ) + 2) := by
    push_cast
    nlinarith [pow_nonneg ha 3, mul_nonneg (pow_nonneg ha 3) hw, mul_nonneg (pow_nonneg ha 2) hw,
      mul_nonneg ha hw, pow_nonneg ha 2]
  have hN1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
  have hL1 := ConnLogW_L_one W
  have hpos : (0 : ℝ) < (((2 * n ^ 2 + 1) * (n * W + 1) : ℕ) : ℝ) + 2 := by positivity
  have hmono := (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) hpos
    (by positivity : (0 : ℝ) < 3 * ((n : ℝ) + 1) ^ 3 * ((W : ℝ) + 2))).mpr hD
  have hsplit : Real.logb 2 (3 * ((n : ℝ) + 1) ^ 3 * ((W : ℝ) + 2))
      = Real.logb 2 3 + 3 * Real.logb 2 ((n : ℝ) + 1) + Real.logb 2 ((W : ℝ) + 2) := by
    unfold Real.logb
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow]
    push_cast
    ring
  have h3 := ConnLogW_logb_le (x := 3) (by norm_num)
  have hN2 := ConnLogW_logb_le hN1
  have hNL : 1 ≤ ((n : ℝ) + 1) * Real.logb 2 ((W : ℝ) + 2) := by nlinarith
  have hNa : ((n : ℝ) + 1) * 1 ≤ ((n : ℝ) + 1) * Real.logb 2 ((W : ℝ) + 2) :=
    mul_le_mul_of_nonneg_left hL1 (by linarith)
  have hLa : 1 * Real.logb 2 ((W : ℝ) + 2) ≤ ((n : ℝ) + 1) * Real.logb 2 ((W : ℝ) + 2) :=
    mul_le_mul_of_nonneg_right hN1 (by linarith)
  unfold parBeta
  linarith

/-- Helper: the time bound of the constant run, in the form `tBound`. -/
theorem ConnLogW_beta_time (C0 cf r : ℝ) (hC0 : 0 ≤ C0)
    (hC0' : ∀ n : ℕ, ((n : ℝ) + 1) ^ 1 ≤ C0 * (2 : ℝ) ^ (C0 * rateS n))
    (hcf : 64 * C0 ≤ cf) (hcf1 : 1 ≤ cf) (n W : ℕ) (hr : rateS n ≤ r) :
    ((parBeta n W : ℕ) : ℝ) + 1 ≤ tBound cf r W := by
  have hβ := ConnLogW_beta_real n W
  have hW0 : (0 : ℝ) ≤ W := Nat.cast_nonneg W
  have hL2 := ConnLogW_logb_le (x := (W : ℝ) + 2) (by linarith)
  have hL4 : Real.logb 2 ((W : ℝ) + 2) ≤ 4 * ((W : ℝ) + 1) := by linarith
  have hrs := rateS_nonneg n
  have hC0cf : C0 ≤ cf := by linarith
  have hexp : C0 * rateS n ≤ cf * r := by nlinarith
  have hpow : (2 : ℝ) ^ (C0 * rateS n) ≤ (2 : ℝ) ^ (cf * r) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
  have hN : (n : ℝ) + 1 ≤ C0 * (2 : ℝ) ^ (cf * r) := by
    have h := hC0' n
    rw [pow_one] at h
    exact h.trans (mul_le_mul_of_nonneg_left hpow hC0)
  have hWp : (W : ℝ) + 1 ≤ ((W : ℝ) + 1) ^ cf := by
    have := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ (W : ℝ) + 1) hcf1
    rwa [Real.rpow_one] at this
  have hT : (0 : ℝ) ≤ (2 : ℝ) ^ (cf * r) := by positivity
  have hN0 : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  have hbeta : ((parBeta n W : ℕ) : ℝ) + 1 ≤ 64 * (((n : ℝ) + 1) * ((W : ℝ) + 1)) := by
    calc ((parBeta n W : ℕ) : ℝ) + 1 ≤ 16 * (((n : ℝ) + 1) * Real.logb 2 ((W : ℝ) + 2)) := hβ
      _ ≤ 16 * (((n : ℝ) + 1) * (4 * ((W : ℝ) + 1))) := by gcongr
      _ = 64 * (((n : ℝ) + 1) * ((W : ℝ) + 1)) := by ring
  have h1 : 64 * (((n : ℝ) + 1) * ((W : ℝ) + 1)) ≤ 64 * ((C0 * (2 : ℝ) ^ (cf * r)) * ((W : ℝ) + 1)) := by
    gcongr
  have h2 : 64 * ((C0 * (2 : ℝ) ^ (cf * r)) * ((W : ℝ) + 1))
      ≤ cf * (2 : ℝ) ^ (cf * r) * ((W : ℝ) + 1) := by
    nlinarith [mul_le_mul_of_nonneg_right hcf (mul_nonneg hT hW0)]
  have h3 : cf * (2 : ℝ) ^ (cf * r) * ((W : ℝ) + 1)
      ≤ cf * (2 : ℝ) ^ (cf * r) * ((W : ℝ) + 1) ^ cf :=
    mul_le_mul_of_nonneg_left hWp (by positivity)
  unfold tBound
  linarith

/-- Helper: the space of the constant run, in the form `parSpace`. -/
theorem ConnLogW_beta_space (cf : ℝ) (hcf16 : 16 ≤ cf) (hcf1 : 1 ≤ cf) (n W : ℕ) :
    ((parBeta n W : ℕ) : ℝ) + 1 ≤ parSpace cf n W := by
  have hβ := ConnLogW_beta_real n W
  have hN1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hL1 := ConnLogW_L_one W
  have hNp : ((n : ℝ) + 1) ≤ ((n : ℝ) + 1) ^ cf := by
    have := Real.rpow_le_rpow_of_exponent_le hN1 hcf1
    rwa [Real.rpow_one] at this
  have hLp : Real.logb 2 ((W : ℝ) + 2) ≤ (Real.logb 2 ((W : ℝ) + 2)) ^ cf := by
    have := Real.rpow_le_rpow_of_exponent_le hL1 hcf1
    rwa [Real.rpow_one] at this
  have hNL : ((n : ℝ) + 1) * Real.logb 2 ((W : ℝ) + 2)
      ≤ ((n : ℝ) + 1) ^ cf * (Real.logb 2 ((W : ℝ) + 2)) ^ cf :=
    mul_le_mul hNp hLp (by linarith) (by positivity)
  have hX : 0 ≤ ((n : ℝ) + 1) ^ cf * (Real.logb 2 ((W : ℝ) + 2)) ^ cf :=
    mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (by linarith) _)
  unfold parSpace
  nlinarith [mul_le_mul_of_nonneg_left hNL (by norm_num : (0 : ℝ) ≤ 16),
    mul_le_mul_of_nonneg_right hcf16 hX]

/-- Helper: `parSpace` is monotone in the constant. -/
theorem ConnLogW_parSpace_mono {c c' : ℝ} (hc : 0 ≤ c) (hcc : c ≤ c') (n W : ℕ) :
    parSpace c n W ≤ parSpace c' n W := by
  have hN1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hL1 := ConnLogW_L_one W
  unfold parSpace
  have hA : ((n : ℝ) + 1) ^ c ≤ ((n : ℝ) + 1) ^ c' := Real.rpow_le_rpow_of_exponent_le hN1 hcc
  have hB : (Real.logb 2 ((W : ℝ) + 2)) ^ c ≤ (Real.logb 2 ((W : ℝ) + 2)) ^ c' :=
    Real.rpow_le_rpow_of_exponent_le hL1 hcc
  have hA0 : 0 ≤ ((n : ℝ) + 1) ^ c := Real.rpow_nonneg (by linarith) _
  have hB0 : 0 ≤ (Real.logb 2 ((W : ℝ) + 2)) ^ c := Real.rpow_nonneg (by linarith) _
  have hc' : 0 ≤ c' := hc.trans hcc
  exact mul_le_mul (mul_le_mul hcc hA hA0 hc') hB hB0
    (mul_nonneg hc' (Real.rpow_nonneg (by linarith) _))

/-- Helper: `tBound` is nonnegative. -/
theorem ConnLogW_tBound_nonneg (c r : ℝ) (hc : 0 < c) (W : ℕ) : 0 ≤ tBound c r W := by
  unfold tBound
  positivity

/-- Helper: `foldr min` is at least a common lower bound. -/
private theorem ConnLogW_le_foldr_min {l : List (WithTop ℕ)} {a : WithTop ℕ}
    (h : ∀ x ∈ l, a ≤ x) : a ≤ l.foldr min ⊤ := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.foldr_cons]
    exact le_min (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

/-- Helper: `foldr min` is at most each member. -/
private theorem ConnLogW_foldr_min_le {l : List (WithTop ℕ)} {x : WithTop ℕ} (hx : x ∈ l) :
    l.foldr min ⊤ ≤ x := by
  induction l with
  | nil => simp at hx
  | cons y l ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih hx)

/-- Helper: a sum of natural numbers bounded termwise. -/
private theorem ConnLogW_sum_cast_le {α : Type} (l : List α) (f : α → ℕ) (T : ℝ)
    (h : ∀ a ∈ l, (f a : ℝ) ≤ T) : (((l.map f).sum : ℕ) : ℝ) ≤ l.length * T := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_succ]
    have h1 := h a (by simp)
    have h2 := ih fun b hb => h b (by simp [hb])
    linarith

/-- **R6.** The connected row of `tab:further` in space `poly(n, log W)`, from `R5`. -/
theorem corConnectedLogW_of (hP : CorParityIsolationLogW) : CorConnectedLogW := by
  classical
  obtain ⟨c, hc, AP, hmain, hsparse⟩ := hP 4 3 (by norm_num) (by norm_num)
  obtain ⟨C1, hC1, hC1'⟩ := absorb_rateLL c hc
  obtain ⟨C0, hC0, hC0'⟩ := poly_le_rateS 1
  obtain ⟨cf, hcf_c, hcf_C1, hcf_64⟩ : ∃ cf : ℝ, c ≤ cf ∧ C1 ≤ cf ∧ 64 * C0 + 16 ≤ cf :=
    ⟨max (max c C1) (64 * C0 + 16), (le_max_left _ _).trans (le_max_left _ _),
      (le_max_right _ _).trans (le_max_left _ _), le_max_right _ _⟩
  have hcf16 : 16 ≤ cf := by linarith
  have hcf1 : 1 ≤ cf := by linarith
  have hcf0 : 0 < cf := by linarith
  have hC0le : 64 * C0 ≤ cf := by linarith
  have hLL : ∀ n : ℕ, 0 ≤ rateLL n := fun n => (rateS_nonneg n).trans (rateS_le_rateLL n)
  have hfam : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (p : ConnProb n) (r : Fin n) (X : Finset (Fin n)),
      Odd ((kForm G r p).extCount X) ↔ X ∈ ConnLogW_fam G p r := by
    intro n G p r X
    rw [odd_extCount_iff]
    simp [ConnLogW_fam]
  -- cost and space of one root
  have hRcs : ∀ (n W : ℕ) (G : SimpleGraph (Fin n)) (p : ConnProb n) (r : Fin n),
      (((AP n W (kForm G r p)).cost (parBeta n W) : ℕ) : ℝ) ≤ tBound c (rateLL n) W ∧
      (((AP n W (kForm G r p)).space (parBeta n W) : ℕ) : ℝ) ≤ parSpace c n W :=
    fun n W G p r =>
      ⟨(hmain n W (kForm G r p) (kForm_isKCNF G r p) (kForm_N_le G r p)).2.1,
        (hmain n W (kForm G r p) (kForm_isKCNF G r p) (kForm_N_le G r p)).2.2⟩
  -- correctness of one root
  have hRcorr : ∀ (n W : ℕ) (G : SimpleGraph (Fin n)) (p : ConnProb n) (w : Fin n → ℕ),
      (∀ v, w v ≤ W) → ∀ f : Polynomial ℤ, IsGaloisModulus 2 (parBeta n W) f → ∀ r : Fin n,
      (∀ ω, wStar (ConnLogW_fam G p r) w ≤ GAlg.output (parBeta n W) f (AP n W (kForm G r p)) w ω) ∧
      1 / 2 ≤ prob (fun ω => GAlg.output (parBeta n W) f (AP n W (kForm G r p)) w ω
        = wStar (ConnLogW_fam G p r) w) :=
    fun n W G p w hw f hf r =>
      (hmain n W (kForm G r p) (kForm_isKCNF G r p) (kForm_N_le G r p)).1
        (ConnLogW_fam G p r) w hw (hfam n G p r) f hf
  have hspace : ∀ (n W : ℕ) (G : SimpleGraph (Fin n)) (p : ConnProb n),
      (((ConnLogW_alg AP n W G p).space (parBeta n W) : ℕ) : ℝ) ≤ parSpace cf n W := by
    intro n W G p
    have hS : 0 ≤ parSpace cf n W := by
      have hL := ConnLogW_L_one W
      have hN : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
      unfold parSpace
      exact mul_nonneg (mul_nonneg hcf0.le (Real.rpow_nonneg hN _))
        (Real.rpow_nonneg (by linarith) _)
    have hnat : (ConnLogW_alg AP n W G p).space (parBeta n W) ≤ ⌊parSpace cf n W⌋₊ := by
      unfold ConnLogW_alg
      split_ifs with h0
      · rw [ConnLogW_space_one]
        exact Nat.le_floor (by push_cast; exact ConnLogW_beta_space cf hcf16 hcf1 n W)
      · refine (gAlg_space_le_iff _ _ _).mpr ?_
        intro q hq
        obtain ⟨r, _, hq⟩ := List.mem_flatMap.mp hq
        refine (gAlg_space_le_iff _ _ _).mp ?_ q hq
        exact Nat.le_floor ((hRcs n W G p r).2.trans (ConnLogW_parSpace_mono hc.le hcf_c n W))
    exact (Nat.cast_le.mpr hnat).trans (Nat.floor_le hS)
  refine ⟨cf, hcf0, ConnLogW_alg AP, ?_, ?_⟩
  · intro n W G p
    refine ⟨?_, ?_, ?_⟩
    · intro w hw f hf
      have : Nontrivial (GalRing 2 1 f) :=
        galRing_nontrivial 2 1 (parBeta n W) f Nat.prime_two le_rfl (betaFor_pos _ _) hf
      have hsub : ∀ r, optW G p w ≤ wStar (ConnLogW_fam G p r) w := by
        intro r
        unfold optW wStar
        apply Finset.inf_mono
        intro X hX
        simp only [ConnLogW_fam, Finset.mem_filter, Finset.mem_univ, true_and] at hX
        simpa using hX.2
      refine ⟨?_, ?_⟩
      · intro ω
        unfold ConnLogW_alg
        split_ifs with h0
        · rw [ConnLogW_output_one]
          unfold optW wStar
          refine (Finset.inf_le (by simpa using h0)).trans ?_
          simp [wsum]
        · rw [gAlg_output_flatMap]
          apply ConnLogW_le_foldr_min
          intro x hx
          obtain ⟨r, _, rfl⟩ := List.mem_map.mp hx
          exact (hsub r).trans ((hRcorr n W G p w hw f hf r).1 ω)
      · unfold ConnLogW_alg
        split_ifs with h0
        · have hopt : optW G p w = 0 := by
            apply le_antisymm
            · unfold optW wStar
              refine (Finset.inf_le (by simpa using h0)).trans ?_
              simp [wsum]
            · exact zero_le
          have : ∀ ω, GAlg.output (parBeta n W) f ([⟨0, [.one 0]⟩] : GAlg n) w ω
              = optW G p w := by
            intro ω
            rw [ConnLogW_output_one, hopt]
          rw [prob_of_forall this]
          norm_num
        · have hlow : ∀ ω, optW G p w ≤
              GAlg.output (parBeta n W) f ((List.finRange n).flatMap fun r => AP n W (kForm G r p)) w ω := by
            intro ω
            rw [gAlg_output_flatMap]
            apply ConnLogW_le_foldr_min
            intro x hx
            obtain ⟨r, _, rfl⟩ := List.mem_map.mp hx
            exact (hsub r).trans ((hRcorr n W G p w hw f hf r).1 ω)
          by_cases hne : (Finset.univ.filter (IsSolution G p)).Nonempty
          · obtain ⟨X0, hX0, hX0eq⟩ := Finset.exists_mem_eq_inf _ hne
              (fun X => ((wsum w X : ℕ) : WithTop ℕ))
            have hopt : optW G p w = (wsum w X0 : WithTop ℕ) := by
              unfold optW wStar
              convert hX0eq
            have hX0s : IsSolution G p X0 := by simpa using hX0
            have hX0ne : X0.Nonempty := by
              rw [Finset.nonempty_iff_ne_empty]
              rintro rfl
              exact h0 hX0s
            obtain ⟨r, hr⟩ := hX0ne
            have hFr : wStar (ConnLogW_fam G p r) w = optW G p w := by
              apply le_antisymm
              · rw [hopt]
                unfold wStar
                apply Finset.inf_le
                simp [ConnLogW_fam, hr, hX0s]
              · exact hsub r
            refine (hRcorr n W G p w hw f hf r).2.trans (prob_mono ?_)
            intro ω hω
            apply le_antisymm _ (hlow ω)
            rw [gAlg_output_flatMap]
            refine (ConnLogW_foldr_min_le ?_).trans_eq (hω.trans hFr)
            exact List.mem_map.mpr ⟨r, List.mem_finRange r, rfl⟩
          · have hopt : optW G p w = ⊤ := by
              unfold optW wStar
              rw [Finset.not_nonempty_iff_eq_empty] at hne
              convert Finset.inf_empty
            have : ∀ ω, GAlg.output (parBeta n W) f
                ((List.finRange n).flatMap fun r => AP n W (kForm G r p)) w ω = optW G p w := by
              intro ω
              have := hlow ω
              rw [hopt] at this ⊢
              exact top_le_iff.mp this
            rw [prob_of_forall this]
            norm_num
    · unfold ConnLogW_alg
      split_ifs with h0
      · rw [ConnLogW_cost_one]
        push_cast
        exact ConnLogW_beta_time C0 cf (rateLL n) hC0.le hC0' hC0le hcf1 n W (rateS_le_rateLL n)
      · rw [gAlg_cost_flatMap]
        have hs := ConnLogW_sum_cast_le (List.finRange n)
          (fun r => GAlg.cost (parBeta n W) (AP n W (kForm G r p)))
          (tBound c (rateLL n) W) (fun r _ => (hRcs n W G p r).1)
        rw [List.length_finRange] at hs
        refine hs.trans ?_
        have hT := ConnLogW_tBound_nonneg c (rateLL n) hc W
        have h1 := hC1' n W
        have h2 := tBound_mono C1 cf (rateLL n) (by linarith) hcf_C1 (hLL n) W
        nlinarith
    · exact hspace n W G p
  · intro a
    obtain ⟨c', hc', hc'b⟩ := hsparse (4 * a + 4)
    obtain ⟨C2, hC2, hC2'⟩ := absorb_rateS c' hc'
    obtain ⟨C, hC_2, hC_64⟩ : ∃ C : ℝ, C2 ≤ C ∧ 64 * C0 + 16 ≤ C :=
      ⟨max C2 (64 * C0 + 16), le_max_left _ _, le_max_right _ _⟩
    have hCone : 1 ≤ C := by linarith
    refine ⟨C, by linarith, ?_⟩
    intro n W G p hm
    unfold ConnLogW_alg
    split_ifs with h0
    · rw [ConnLogW_cost_one]
      push_cast
      exact ConnLogW_beta_time C0 C (rateS n) hC0.le hC0' (by linarith) hCone n W le_rfl
    · rw [gAlg_cost_flatMap]
      have hs := ConnLogW_sum_cast_le (List.finRange n)
        (fun r => GAlg.cost (parBeta n W) (AP n W (kForm G r p)))
        (tBound c' (rateS n) W) (fun r _ => by
          apply hc'b n W (kForm G r p) (kForm_isKCNF G r p) (kForm_N_le G r p)
          have h1 := kForm_length_le G r p
          have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (Fin.pos r).ne'
          have h2 : (4 * a + 4) * n = 4 * (a * n) + 4 * n := by ring
          omega)
      rw [List.length_finRange] at hs
      refine hs.trans ?_
      have hT := ConnLogW_tBound_nonneg c' (rateS n) hc' W
      have h1 := hC2' n W
      have h2 := tBound_mono C2 C (rateS n) (by linarith) hC_2 (rateS_nonneg n) W
      nlinarith

end RingCSP.SpaceLogW
