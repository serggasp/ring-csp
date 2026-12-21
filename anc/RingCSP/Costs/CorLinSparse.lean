module

public import RingCSP.Costs.Subst
public import RingCSP.Costs.LMSum
public import RingCSP.Costs.LMCoeff
public import RingCSP.Costs.LSub
public import RingCSP.Costs.LWidth
public import RingCSP.Costs.LArith
public import RingCSP.Costs.LBounded
public import RingCSP.Costs.LGlue
public import RingCSP.Prog.CorGenfunBit
public import RingCSP.Group2.MpsReindex
public import RingCSP.Group2.MpsSum

@[expose] public section

namespace RingCSP.Costs.Lin

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecCosts RingCSP.Group2.Mps Algolean.Algorithms

/-- The structures handled by the main program: `n ≥ 1` and no empty clause. -/
def Good (n : ℕ) (sh : List (List ℕ)) : Prop := 0 < n ∧ ∀ cl ∈ sh, cl ≠ []

instance (n : ℕ) (sh : List (List ℕ)) : Decidable (Good n sh) := by
  unfold Good; infer_instance

/-- The modulus exponent. -/
noncomputable def lNb (n s W : ℕ) (sh : List (List ℕ)) : ℕ :=
  if Good n sh then genN (lP n sh) s W else 1

private theorem CorLinSparse_one_le_pow (x : ℝ) (hx : 2 ≤ x) (y : ℝ) (hy : 2 ≤ y) :
    (4 : ℝ) ≤ x ^ y := by
  calc (4 : ℝ) = 2 ^ (2 : ℝ) := by norm_num
    _ ≤ x ^ (2 : ℝ) := Real.rpow_le_rpow (by norm_num) hx (by norm_num)
    _ ≤ x ^ y := Real.rpow_le_rpow_of_exponent_le (by linarith) hy

/-- **`cor:linear-constraints`(c)** with bit costs. -/
theorem cor_linear_sparse_bit : CorLinearSparseBit := by
  intro c₀ hc₀
  obtain ⟨cg, hcg, Ag, outg, hG⟩ := RingCSP.Prog.Bit.cor_genfun_bit
  obtain ⟨c, hc, har⟩ := lin_arith c₀ hc₀ cg hcg
  classical
  refine ⟨c, by linarith, lNb,
    fun n s W sh => if Good n sh then
        (substP (subQ n s ((lP n sh).m * W) sh) (Ag (lP n sh) s W)).1
      else if ∃ cl ∈ sh, cl = [] then [.zero] else [.zero, .one],
    fun n s W sh v => if Good n sh then
        (substP (subQ n s ((lP n sh).m * W) sh) (Ag (lP n sh) s W)).2.getD
          (outg (lP n sh) s W fun j => ⟨min (v j) ((lP n sh).m * W), by omega⟩) 0
      else if ∃ cl ∈ sh, cl = [] then 0 else 1, ?_⟩
  intro n s W hs hW F a hv hnd hlen ha
  dsimp only
  -- the right-hand side of the time bound is at least 4 (`c ≥ 2`, `s ≥ 1`)
  have hRHS : (4 : ℝ) ≤
      (2 : ℝ) ^ (c * n / Real.sqrt (Real.logb 2 (2 + n))) * ((n * W + 2 : ℕ) : ℝ) ^ (c * s) := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (c * n / Real.sqrt (Real.logb 2 (2 + n))) :=
      Real.one_le_rpow (by norm_num) (by positivity)
    have h2 : (4 : ℝ) ≤ ((n * W + 2 : ℕ) : ℝ) ^ (c * s) :=
      CorLinSparse_one_le_pow _ (by push_cast; nlinarith [Nat.zero_le (n * W)])
        _ (by have : (1 : ℝ) ≤ s := by exact_mod_cast hs
              nlinarith)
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
    obtain ⟨hdec, htime⟩ := hG S (lP_reduced n F hn hv hnd hne) s W hs hW f
      (lP_bounded n s W (occ F) (polOf F) a ha)
    have hSm : S.m = n + (F.map List.length).sum := lP_m n F hv hnd
    refine ⟨fun v hv' => ?_, ?_⟩
    · -- correctness
      rw [RingCSP.Prog.toProg_eval,
        runO_substP _ _ _ _ (fun q => runO_subQ n s D N F a q)]
      rw [RingCSP.Prog.toProg_eval] at hdec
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
    · -- cost
      rw [RingCSP.Prog.toProg_time]
      rw [RingCSP.Prog.toProg_time] at htime
      have hsub := cost_substP ((N + 1) ^ 2) (N + 1) 4 (by norm_num)
        (subQ n s D (occ F)) (fun q => cost_subQ n s D (occ F) _ _ q) (Ag S s W)
      have hL1 := lP_totalWidth_ge n F hn hv hnd hne
      have hL2 := lP_totalWidth_le n F hn hv hnd hne
      have hB := lP_maxWidth n F hn hv hnd hne
      have hlenR : ((F.map List.length).sum : ℝ) ≤ c₀ * n := by exact_mod_cast hlen
      have hL2' : S.totalWidth ≤ 3 * (c₀ + 1) * n := by
        have h3 : (n : ℝ) + (((F.map List.length).sum : ℕ) : ℝ) ≤ (c₀ + 1) * n := by
          have : n + (F.map List.length).sum ≤ (c₀ + 1) * n := by nlinarith
          exact_mod_cast this
        linarith
      have key := har n s W S.m S.totalWidth S.maxWidth _ (by omega) hs hW hL1
        hL2' hB.1 hB.2 (by rw [hSm]; nlinarith) htime
      have hN' : N = ⌊S.totalWidth⌋₊ + S.m * (W + s * Nat.clog 2 (W + 1)) + 2 := by
        rw [hN]; rfl
      calc (((substP (subQ n s D (occ F)) (Ag S s W)).1.map
              (RingCSP.Prog.iCost ((N + 1) ^ 2) (N + 1))).sum : ℝ)
          ≤ ((N + 1 + 4 * ((Ag S s W).map
              (RingCSP.Prog.iCost ((N + 1) ^ 2) (N + 1))).sum : ℕ) : ℝ) := by
            exact_mod_cast hsub
        _ = ((⌊S.totalWidth⌋₊ + S.m * (W + s * Nat.clog 2 (W + 1)) + 2 + 1 : ℕ) : ℝ) +
              4 * (((Ag S s W).map (RingCSP.Prog.iCost ((N + 1) ^ 2) (N + 1))).sum : ℝ) := by
            rw [hN']; push_cast; ring
        _ ≤ _ := key
  · -- the trivial cases
    have hNb : lNb n s W (occ F) = 1 := by simp [lNb, hgood]
    simp only [hgood, ite_false]
    rw [hNb]
    by_cases hemp : ∃ cl ∈ occ F, cl = []
    · simp only [hemp, ite_true]
      obtain ⟨cl', hcl', h0⟩ := hemp
      obtain ⟨cl, hcl, rfl⟩ := List.mem_map.1 hcl'
      have hcl0 : cl = [] := List.map_eq_nil_iff.1 h0
      refine ⟨fun v _ => ?_, ?_⟩
      · rw [RingCSP.Prog.toProg_eval]
        have hz : numV n s F a v = 0 := by
          unfold numV
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          rintro φ - ⟨hsat, -⟩
          obtain ⟨l, hl, -⟩ := hsat cl hcl
          simp [hcl0] at hl
        rw [hz]
        simp [runO]
      · rw [RingCSP.Prog.toProg_time]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, RingCSP.Prog.iCost]
        push_cast at hRHS ⊢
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
      refine ⟨fun v hv' => ?_, ?_⟩
      · rw [RingCSP.Prog.toProg_eval]
        have hone : numV 0 s [] a v = 1 := by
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
        simp [runO]
        exact rfl
      · rw [RingCSP.Prog.toProg_time]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, RingCSP.Prog.iCost]
        push_cast at hRHS ⊢
        linarith

end RingCSP.Costs.Lin
