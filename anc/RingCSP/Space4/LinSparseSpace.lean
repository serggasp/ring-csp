module

public import RingCSP.Space4.GenfunBitSpace
public import RingCSP.Space4.RSubQ
public import RingCSP.Space4.RSubstRun
public import RingCSP.Space4.LinSpArith
public import RingCSP.Costs.CorLinSparse

@[expose] public section

namespace RingCSP.Space4

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecSpace RingCSPSpecSpace2 RingCSPSpecCosts RingCSPSpecSpace4
  RingCSP.Space RingCSP.Space2 RingCSP.Group2.Mps RingCSP.Costs.Lin

/-- A register that `P` never names reads `0` after `P`. -/
private theorem LinSparseSpace_rrun_ge {Q R : Type} [CommRing R] (env : Q → R)
    (P : List (RInstr Q)) (d : ℕ) (hd : rNumRegs P ≤ d) : rrun env P d = 0 := by
  rw [rrun_eq_rrunFrom]
  apply rrunFrom_of_ne
  intro ins hins hdest
  have := lt_rNumRegs P ins hins _ (dest_mem_regs ins)
  omega

/-- Clamping the output register to `rNumRegs P` does not change the value read. -/
private theorem LinSparseSpace_rrun_min {Q R : Type} [CommRing R] (env : Q → R)
    (P : List (RInstr Q)) (d : ℕ) : rrun env P (min d (rNumRegs P)) = rrun env P d := by
  rcases le_total d (rNumRegs P) with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, LinSparseSpace_rrun_ge env P _ le_rfl, LinSparseSpace_rrun_ge env P _ h]

private theorem LinSparseSpace_four_le_pow (x : ℝ) (hx : 2 ≤ x) (y : ℝ) (hy : 2 ≤ y) :
    (4 : ℝ) ≤ x ^ y := by
  calc (4 : ℝ) = 2 ^ (2 : ℝ) := by norm_num
    _ ≤ x ^ (2 : ℝ) := Real.rpow_le_rpow (by norm_num) hx (by norm_num)
    _ ≤ x ^ y := Real.rpow_le_rpow_of_exponent_le (by linarith) hy

/-- **`cor:linear-constraints`(`it:linear-sparse`)** with bit costs, in polynomial space. -/
theorem corLinearSparseBitSpace : CorLinearSparseBitSpace := by
  intro c₀ hc₀
  obtain ⟨cg, hcg, Ag, outg, hG⟩ := corGenfunBitSpace
  obtain ⟨c, hc, har⟩ := linSp_arith c₀ hc₀ cg hcg
  classical
  refine ⟨c, by linarith, lNb,
    fun n s W sh => if Good n sh then
        rSubstAt (rsubQ n s ((lP n sh).m * W) sh) (Ag (lP n sh) s W) 0
      else if ∃ cl ∈ sh, cl = [] then [.zero 0] else [.zero 0, .one 0],
    fun n s W sh v => if Good n sh then
        min (outg (lP n sh) s W fun j => ⟨min (v j) ((lP n sh).m * W), by omega⟩)
          (rNumRegs (Ag (lP n sh) s W))
      else 0, ?_⟩
  intro n s W hs hW F a hv hnd hlen ha
  have hc2 : (4 : ℝ) ≤ ((n * W + 2 : ℕ) : ℝ) ^ (c * s) :=
    LinSparseSpace_four_le_pow _ (by push_cast; nlinarith [Nat.zero_le (n * W)])
      _ (by have : (1 : ℝ) ≤ s := by exact_mod_cast hs
            nlinarith)
  have hRHS : (4 : ℝ) ≤
      (2 : ℝ) ^ (c * n / Real.sqrt (Real.logb 2 (2 + n))) * ((n * W + 2 : ℕ) : ℝ) ^ (c * s) := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (c * n / Real.sqrt (Real.logb 2 (2 + n))) :=
      Real.one_le_rpow (by norm_num) (by positivity)
    nlinarith
  have hRHS' : (4 : ℝ) ≤ ((n : ℝ) + 2) ^ c * ((n * W + 2 : ℕ) : ℝ) ^ (c * s) := by
    have h1 : (1 : ℝ) ≤ ((n : ℝ) + 2) ^ c := Real.one_le_rpow (by linarith [(n.cast_nonneg : (0:ℝ) ≤ n)]) (by linarith)
    nlinarith
  by_cases hgood : Good n (occ F)
  · -- the main case
    have hn : 0 < n := hgood.1
    have hne : ∀ cl ∈ F, cl ≠ [] := by
      intro cl hcl h0
      exact hgood.2 (cl.map Prod.fst) (List.mem_map_of_mem hcl) (by simp [h0])
    set S := lP n (occ F) with hS
    set D := S.m * W with hD
    set N := genN S s W with hN
    have hNb : lNb n s W (occ F) = N := by simp [lNb, hgood, hN, hS]
    simp only [hgood, ite_true]
    rw [hNb]
    set f := fP (lM n (occ F)) (lM_p_pos n (occ F)) (MvPolynomial (Fin s) ℤ)
      (lH n s (occ F) (polOf F) a) with hf
    obtain ⟨hdec, htime, hbits⟩ := hG S (lP_reduced n F hn hv hnd hne) s W hs hW f
      (lP_bounded n s W (occ F) (polOf F) a ha)
    have hSm : S.m = n + (F.map List.length).sum := lP_m n F hv hnd
    set P := Ag S s W with hP
    set σ := rsubQ n s D (occ F) with hσdef
    set h := lOracle (ZMod (2 ^ N)) n s F a with hh
    set w := coefOracle S s N D f with hw
    have hσ : ∀ q r (regs : ℕ → ZMod (2 ^ N)), rrunFrom h regs (σ q r) r = w q := by
      intro q r regs
      rw [hσdef, rsubQ_correct n s D (occ F) q r (ZMod (2 ^ N)) trivial h regs, hh,
        rsubQV_lOracle]
    refine ⟨fun v hv' => ?_, ?_⟩
    · -- correctness
      rw [rSubstAt_run σ P 2 (rsubQ_regs n s D (occ F)) h w hσ _ (min_le_right _ _),
        LinSparseSpace_rrun_min]
      set e : Exps s D := fun j => ⟨min (v j) D, by omega⟩ with he
      have hco := congrArg (fun P : MvPolynomial (Fin s) ℤ => P.coeff (expOf e)) hdec
      simp only [coeff_decode] at hco
      have hvD : ∀ j, v j ≤ D := fun j => by
        rw [hD, hSm]
        exact (hv' j).trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
      have hexp : expOf e = Finsupp.equivFunOnFinite.symm v := by
        ext j
        simp [expOf, he, Nat.min_eq_left (hvD j)]
      rw [hexp, hf, partitionFn_plusShape_eq_sum, sum_qOf_eq,
        lM_partitionFn n s F a hv hnd hne, coeff_lsum] at hco
      exact val_of_valMinAbs _ _ hco
    · -- cost and bits: the arithmetic
      have hL1 := lP_totalWidth_ge n F hn hv hnd hne
      have hL2 := lP_totalWidth_le n F hn hv hnd hne
      have hB := lP_maxWidth n F hn hv hnd hne
      have hL2' : S.totalWidth ≤ 3 * (c₀ + 1) * n := by
        have h3 : (n : ℝ) + (((F.map List.length).sum : ℕ) : ℝ) ≤ (c₀ + 1) * n := by
          have : n + (F.map List.length).sum ≤ (c₀ + 1) * n := by nlinarith
          exact_mod_cast this
        linarith
      have key := har n s W S.m S.totalWidth S.maxWidth _ (((N + 1) * rNumRegs P : ℕ) : ℝ)
        (by omega) hs hW hL1 hL2' hB.1 hB.2 (by rw [hSm]; nlinarith) htime hbits
      have hN' : N = ⌊S.totalWidth⌋₊ + S.m * (W + s * Nat.clog 2 (W + 1)) + 2 := by
        rw [hN]; rfl
      have hsub := rBitCost_rSubstAt_le σ P ((N + 1) ^ 2) (N + 1) 4
        (fun q r => rBitCost_rsubQ_le n s D (occ F) _ _ q r)
      have hcast : ((⌊S.totalWidth⌋₊ + S.m * (W + s * Nat.clog 2 (W + 1)) + 2 + 1 : ℕ) : ℝ) =
          ((N + 1 : ℕ) : ℝ) := by rw [hN']
      rw [hcast] at key
      obtain ⟨k1, k2⟩ := key
      have hregs := rNumRegs_rSubstAt_le σ P 2 (rsubQ_regs n s D (occ F)) (by norm_num)
      generalize rNumRegs (rSubstAt σ P 0) = RS at hregs ⊢
      generalize rBitCost ((N + 1) ^ 2) (N + 1) (rSubstAt σ P 0) = TS at hsub ⊢
      generalize rBitCost ((N + 1) ^ 2) (N + 1) P = TP at hsub k1 k2 ⊢
      generalize rNumRegs P = RP at hsub hregs k1 k2 ⊢
      have hsubR : (TS : ℝ) ≤ (((N + 1) * RP : ℕ) : ℝ) + ((N + 1 : ℕ) : ℝ) + 6 * (TP : ℝ) := by
        have : TS ≤ (N + 1) * RP + (N + 1) + 6 * TP := by
          calc TS ≤ (RP + 1) * (N + 1) + (4 + 2) * TP := hsub
            _ = _ := by ring
        exact_mod_cast this
      have hN0 : (0 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      refine ⟨by linarith, ?_⟩
      have : (N + 1) * RS ≤ (N + 1) * RP + 3 * (N + 1) := by
        calc (N + 1) * RS ≤ (N + 1) * (RP + 1 + 2) := Nat.mul_le_mul_left _ hregs
          _ = _ := by ring
      have : (((N + 1) * RS : ℕ) : ℝ) ≤ (((N + 1) * RP : ℕ) : ℝ) + 3 * ((N + 1 : ℕ) : ℝ) := by
        exact_mod_cast this
      linarith
  · -- the trivial cases
    have hNb : lNb n s W (occ F) = 1 := by simp [lNb, hgood]
    simp only [hgood, ite_false]
    rw [hNb]
    by_cases hemp : ∃ cl ∈ occ F, cl = []
    · simp only [hemp, ite_true]
      obtain ⟨cl', hcl', h0⟩ := hemp
      obtain ⟨cl, hcl, rfl⟩ := List.mem_map.1 hcl'
      have hcl0 : cl = [] := List.map_eq_nil_iff.1 h0
      refine ⟨fun v _ => ?_, ?_, ?_⟩
      · have hz : numV n s F a v = 0 := by
          unfold numV
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          rintro φ - ⟨hsat, -⟩
          obtain ⟨l, hl, -⟩ := hsat cl hcl
          simp [hcl0] at hl
        rw [hz]
        simp [rrun, rstep]
      · simp [rBitCost]
        norm_num at hRHS ⊢
        linarith
      · simp [rNumRegs, RInstr.regs]
        norm_num at hRHS' ⊢
        linarith
    · simp only [hemp, ite_false]
      have hn0 : n = 0 := by
        by_contra h
        exact hgood ⟨Nat.pos_of_ne_zero h, fun cl hcl h0 => hemp ⟨cl, hcl, h0⟩⟩
      subst hn0
      have hF : F = [] := by
        rcases F with _ | ⟨cl, F⟩
        · rfl
        · exfalso
          rcases cl with _ | ⟨l, cl⟩
          · exact hemp ⟨[], by simp [occ], rfl⟩
          · exact absurd (hv _ (List.mem_cons_self ..) l (List.mem_cons_self ..)) (Nat.not_lt_zero _)
      subst hF
      refine ⟨fun v hv' => ?_, ?_, ?_⟩
      · have hone : numV 0 s [] a v = 1 := by
          unfold numV
          rw [Finset.card_eq_one]
          refine ⟨fun i => i.elim0, ?_⟩
          ext φ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro _; funext i; exact i.elim0
          · intro _
            refine ⟨fun cl hcl => by simp at hcl, fun j => ?_⟩
            have := hv' j
            simp at this
            simp [this]
        rw [hone]
        simp [rrun, rstep]
        rfl
      · simp [rBitCost]
        norm_num at hRHS ⊢
        linarith
      · simp [rNumRegs, RInstr.regs]
        norm_num at hRHS' ⊢
        linarith

end RingCSP.Space4
