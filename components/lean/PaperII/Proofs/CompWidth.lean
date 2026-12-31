/-
Proof of `cor:components-width`, reduction form (`PaperII.Batch5.CorComponentsWidthR`).
Does not depend on `TandonHyp`.
-/
import PaperII.Proofs.Components
import PaperII.Spec.Batch5

namespace PaperII.Batch5.CompWidthProof

open PaperII PaperII.Batch1 PaperII.Batch2 PaperII.Batch2.Comp PaperII.Batch2.ComponentsProof
  PaperII.VEWide PaperII.Batch5.CW

/-- The fibre sum of `𝓘_q` over a Boolean assignment (`step` of `Z_inst`). -/
lemma step_fibre {t : ℕ} (D : ComponentRCSPInstance t) (q : Fin t → ℕ) (φ : Fin D.I.nX → Bool) :
    ∑ a ∈ (Comp.inst D q).assignments.filter (fun a => phiOf D a = φ),
      (Comp.inst D q).weight a = D.weight φ * ∏ i, (q i : ℚ) ^ D.kSel φ i := by
  have : ∑ col ∈ Valid D q φ, (Comp.inst D q).weight (asm D q φ col) =
      ∑ a ∈ (Comp.inst D q).assignments.filter (fun a => phiOf D a = φ),
        (Comp.inst D q).weight a := by
    refine Finset.sum_bij_ne_zero (fun col _ _ => asm D q φ col) ?_ ?_ ?_ ?_
    · intro col hcol _
      exact Finset.mem_filter.2 ⟨asm_mem D q φ col hcol, phiOf_asm D q φ col⟩
    · intro c1 _ _ c2 _ _ h
      funext i v
      have := congrFun h (ixSm D (hb D) i v)
      rwa [asm_Sm, asm_Sm] at this
    · intro a ha hw
      obtain ⟨ha1, hφ⟩ := Finset.mem_filter.1 ha
      subst hφ
      obtain ⟨h1, h2⟩ := back D q a ha1 hw
      exact ⟨_, h1, by rw [h2]; exact hw, h2⟩
    · intro _ _ _; rfl
  rw [← this, Finset.sum_congr rfl fun col hcol => weight_asm D q φ col hcol,
    Finset.sum_const, card_Valid, nsmul_eq_mul, mul_comm]
  push_cast
  rfl

/-- Weighted `Z(𝓘_q)`: a factor depending only on the Boolean assignment read off. -/
lemma Z_weighted {t : ℕ} (D : ComponentRCSPInstance t) (q : Fin t → ℕ) (g : (Fin D.I.nX → Bool) → ℚ) :
    ∑ a ∈ (Comp.inst D q).assignments, (Comp.inst D q).weight a * g (phiOf D a) =
      ∑ φ : Fin D.I.nX → Bool, D.weight φ * (∏ i, (q i : ℚ) ^ D.kSel φ i) * g φ := by
  refine (Finset.sum_fiberwise _ (phiOf D) _).symm.trans ?_
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [← step_fibre D q φ]
  refine Eq.trans ?_ (Finset.sum_mul _ _ _).symm
  exact Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.1 ha).2]

/-- `encLen_le` of `Components.lean` with the hypothesis on the encoding of the data relative to
`n0 + 1` instead of `S`. -/
theorem encLen_le' {t : ℕ} (D : ComponentRCSPInstance t) (q : Fin t → ℕ) (B c : ℕ) (hB : D.Arity B)
    (ht : 1 ≤ t) (hS : ComponentRCSPInstance.encLen D ≤ (n0 D + 1) ^ c) (hq : ∀ i, 1 ≤ q i ∧ q i ≤ D.nv i + 1) :
    (inst D q).encLen ≤ (n0 D) ^ (2 * (B + c + 10)) := by
  obtain ⟨E, hEdef⟩ : ∃ E, E = ComponentRCSPInstance.encLen D := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = n0 D + 1 := ⟨_, rfl⟩
  have hN2 : 2 ≤ n0 D := by
    have : n0 D = 2 * D.I.nX + 1 + t + 2 * D.n + D.S := rfl
    omega
  have hA3 : 3 ≤ A := by omega
  have hEc : E ≤ A ^ c := by
    rw [hEdef, hA]
    exact hS
  -- the four terms
  have T2 : (∑ x : Fin (n0 D), (Nat.size (baseLo D q x) + Nat.size (baseHi D q x))) ≤ 2 * A ^ 2 := by
    calc (∑ x : Fin (n0 D), (Nat.size (baseLo D q x) + Nat.size (baseHi D q x)))
        ≤ ∑ _x : Fin (n0 D), 2 * A := Finset.sum_le_sum fun x _ => by
          have h1 := hi_le D q hq x
          have h2 := lo_le_hi D q hq x
          have h3 := Nat.size_le_size (show baseLo D q x ≤ n0 D by omega)
          have h4 := Nat.size_le_size h1
          have h5 : Nat.size (n0 D) ≤ n0 D := Nat.size_le.2 Nat.lt_two_pow_self
          omega
      _ ≤ 2 * A ^ 2 := by simp [hA]; nlinarith
  have T3 : (inst D q).m0 * (Nat.size (n0 D) + 2) ≤ 6 * A ^ (c + 1) := by
    rw [m0_eq]
    have h1 := m_le D
    have h2 := sum_sq_le D
    have h3 := clauses_le D
    have h5 : Nat.size (n0 D) + 2 ≤ 2 * A := by
      have : Nat.size (n0 D) ≤ n0 D := Nat.size_le.2 Nat.lt_two_pow_self
      omega
    calc (D.clauses.length + 2 * D.m) * (Nat.size (n0 D) + 2) ≤ (3 * A ^ c) * (2 * A) :=
          Nat.mul_le_mul (by omega) h5
      _ = 6 * A ^ (c + 1) := by ring
  have hper : ∀ cc ∈ (inst D q).further, cc.scope.card * (Nat.size (inst D q).n0 + 1) +
      ∑ a ∈ Fintype.piFinset (fun x : ↥cc.scope => Finset.Icc ((inst D q).lo x : ℤ)
        ((inst D q).hi x)), ratBits (cc.f a) ≤ 2 * A ^ (B + 6) + A ^ (B + c + 5) := by
    intro cc hcc
    have hcard' : cc.scope.card ≤ B + 5 :=
      (card_scope_le D B hB cc hcc).trans (max_le (by omega) (by omega))
    have hval := value_le D cc hcc
    have hbox := box_card_le D q hq cc.scope
    have hs : Nat.size (n0 D) + 1 ≤ A := by
      have : Nat.size (n0 D) ≤ n0 D := Nat.size_le.2 Nat.lt_two_pow_self
      omega
    have hB5 : B + 5 ≤ A ^ (B + 5) := lt_two_pow_le _ _ (by omega)
    have hpow : (n0 D + 1) ^ cc.scope.card ≤ A ^ (B + 5) := by
      rw [← hA]; exact Nat.pow_le_pow_right (by omega) hcard'
    have e1 : cc.scope.card * (Nat.size (n0 D) + 1) ≤ A ^ (B + 6) :=
      calc cc.scope.card * (Nat.size (n0 D) + 1) ≤ A ^ (B + 5) * A :=
            Nat.mul_le_mul (hcard'.trans hB5) hs
        _ = A ^ (B + 6) := by ring
    have e2 : ∑ a ∈ Fintype.piFinset (fun x : ↥cc.scope => Finset.Icc ((inst D q).lo x : ℤ)
        ((inst D q).hi x)), ratBits (cc.f a) ≤ A ^ (B + 6) + A ^ (B + c + 5) :=
      calc _ ≤ ∑ _a ∈ Fintype.piFinset (fun x : ↥cc.scope => Finset.Icc ((inst D q).lo x : ℤ)
            ((inst D q).hi x)), (E + 3) := Finset.sum_le_sum fun a _ => (hval a).trans (by omega)
        _ = (Fintype.piFinset (fun x : ↥cc.scope => Finset.Icc (baseLo D q x : ℤ)
            (baseHi D q x))).card * (E + 3) := by rw [Finset.sum_const, smul_eq_mul]; rfl
        _ ≤ A ^ (B + 5) * (A ^ c + A) := Nat.mul_le_mul (hbox.trans hpow) (by omega)
        _ = A ^ (B + 6) + A ^ (B + c + 5) := by ring
    exact add_le_add e1 e2 |>.trans (by omega)
  have T4 := sum_map_le _ _ _ hper
  have hr : (inst D q).further.length ≤ A := by
    have := r_le D q; have := S_le_n0 D
    show (inst D q).r ≤ A
    omega
  have T4' : ((inst D q).further.map fun (cc : OrderConstraint (inst D q).n0 ℚ) => cc.scope.card * (Nat.size (inst D q).n0 + 1) +
      ∑ a ∈ Fintype.piFinset (fun x : ↥cc.scope => Finset.Icc ((inst D q).lo x : ℤ)
        ((inst D q).hi x)), ratBits (cc.f a)).sum ≤ 2 * A ^ (B + 7) + A ^ (B + c + 6) :=
    T4.trans (by
      calc (inst D q).further.length * (2 * A ^ (B + 6) + A ^ (B + c + 5))
          ≤ A * (2 * A ^ (B + 6) + A ^ (B + c + 5)) := Nat.mul_le_mul_right _ hr
        _ = 2 * A ^ (B + 7) + A ^ (B + c + 6) := by ring)
  -- assemble
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = A ^ (B + c + 7) := ⟨_, rfl⟩
  have hA1 : 1 ≤ A := by omega
  have z1 : A ≤ Z := by
    rw [hZ]
    calc A = A ^ 1 := (pow_one A).symm
      _ ≤ _ := Nat.pow_le_pow_right hA1 (by omega)
  have z2 : A ^ 2 ≤ Z := by rw [hZ]; exact Nat.pow_le_pow_right hA1 (by omega)
  have z3 : A ^ (c + 1) ≤ Z := by rw [hZ]; exact Nat.pow_le_pow_right hA1 (by omega)
  have z4 : A ^ (B + 7) ≤ Z := by rw [hZ]; exact Nat.pow_le_pow_right hA1 (by omega)
  have z5 : A ^ (B + c + 6) ≤ Z := by rw [hZ]; exact Nat.pow_le_pow_right hA1 (by omega)
  have hsum : (inst D q).encLen ≤ 12 * Z := by
    unfold OrderInst.encLen
    have h0 : (inst D q).n0 ≤ A := by rw [hA]; exact Nat.le_succ _
    have hT3 : (inst D q).m0 * (Nat.size (inst D q).n0 + 2) ≤ 6 * A ^ (c + 1) := T3
    have hT2 : (∑ x : Fin (inst D q).n0, (Nat.size ((inst D q).lo x) + Nat.size ((inst D q).hi x))) ≤
      2 * A ^ 2 := T2
    omega
  have h27 : 12 ≤ A ^ 3 := by
    calc 12 ≤ 3 ^ 3 := by norm_num
      _ ≤ A ^ 3 := Nat.pow_le_pow_left hA3 3
  calc (inst D q).encLen ≤ 12 * Z := hsum
    _ ≤ A ^ 3 * Z := Nat.mul_le_mul_right _ h27
    _ = A ^ (B + c + 10) := by rw [hZ, ← pow_add]; ring_nf
    _ ≤ (n0 D ^ 2) ^ (B + c + 10) := Nat.pow_le_pow_left (by nlinarith) _
    _ = n0 D ^ (2 * (B + c + 10)) := by rw [← pow_mul]



variable {t : ℕ} (A : WComponentRCSPInstance t)

/-- The sum over the auxiliary variables of the wide constraint values. -/
noncomputable def G (φ : Fin A.nX → Bool) : ℚ :=
  ∑ b : (y : Fin A.na) → Fin (A.adom y), (A.wide.map fun c => A.cval c φ b).prod

lemma term_eq (q : Fin t → ℕ) (φ : Fin A.D0.I.nX → Bool) (b : (y : Fin A.na) → Fin (A.adom y)) :
    A.D0.weight φ * (∏ i, (q i : ℚ) ^ A.D0.kSel φ i) * (A.wide.map fun c => A.cval c φ b).prod =
      A.weight φ b * ∏ i, (q i : ℚ) ^ A.kSel φ i := by
  simp only [ComponentRCSPInstance.weight, BoolInst.weight, WComponentRCSPInstance.D0, WComponentRCSPInstance.weight,
    List.map_nil, List.prod_nil, mul_one, ComponentRCSPInstance.kSel, WComponentRCSPInstance.kSel]
  rw [mul_right_comm]
  congr 2

lemma wideWeight_eq (q : Fin t → ℕ) (a : Fin (A.inst q).ord.n0 → ℤ)
    (b : (y : Fin (A.inst q).na) → Fin ((A.inst q).adom y)) :
    (A.inst q).wideWeight a b = (A.wide.map fun c => A.cval c (phiOf A.D0 a) b).prod := by
  unfold WideInst.wideWeight WComponentRCSPInstance.inst
  simp only [List.map_map]
  rfl

theorem Z_eq (q : Fin t → ℕ) :
    (A.inst q).Z = MvPolynomial.eval (fun i => (q i : ℚ)) A.P := by
  have h1 : (A.inst q).Z = ∑ a ∈ (Comp.inst A.D0 q).assignments,
      (Comp.inst A.D0 q).weight a * G A (phiOf A.D0 a) := by
    unfold WideInst.Z G
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [wideWeight_eq]
    rfl
  rw [h1, Z_weighted A.D0 q (G A)]
  unfold WComponentRCSPInstance.P
  simp only [map_sum, map_mul, MvPolynomial.eval_C, map_prod, map_pow, MvPolynomial.eval_X]
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [← Finset.sum_mul]
  unfold G
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  exact term_eq A q φ b

/-- The coefficient of `φ` in `P`. -/
noncomputable def cw (φ : Fin A.nX → Bool) : ℚ := ∑ b : (y : Fin A.na) → Fin (A.adom y), A.weight φ b

lemma P_form : A.P = ∑ φ : Fin A.nX → Bool, MvPolynomial.C (cw A φ) * ∏ i, MvPolynomial.X i ^ A.kSel φ i := by
  unfold WComponentRCSPInstance.P cw
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [map_sum, Finset.sum_mul]

lemma eval_P (q : Fin t → ℕ) : MvPolynomial.eval (fun i => (q i : ℚ)) A.P =
    ∑ φ : Fin A.nX → Bool, cw A φ * ∏ i, (q i : ℚ) ^ A.kSel φ i := by
  rw [P_form]; simp [map_sum, map_prod]

theorem P_eq : A.P = mvInterp A.nv (fun q => (A.inst q).Z) := by
  simp_rw [Z_eq, eval_P]
  have lin : mvInterp A.nv (fun q => ∑ φ : Fin A.nX → Bool, cw A φ *
      ∏ i, (q i : ℚ) ^ A.kSel φ i) = ∑ φ : Fin A.nX → Bool, MvPolynomial.C (cw A φ) *
      mvInterp A.nv (fun q => ∏ i, (q i : ℚ) ^ A.kSel φ i) := by
    unfold mvInterp
    simp_rw [map_sum, Finset.sum_mul, Finset.mul_sum, map_mul, mul_assoc]
    exact Finset.sum_comm
  rw [lin, P_form]
  refine Finset.sum_congr rfl fun φ _ => ?_
  exact (congrArg _ (mvInterp_monomial (t := t) A.nv (fun i => A.kSel φ i)
    (fun i => kSel_le A.D0 φ i))).symm

/-! ## Sizes and widths -/

lemma clauses_len_le {nX : ℕ} (l : List (Clause nX)) (hN : l.Nodup) : l.length ≤ 4 * nX ^ 2 := by
  let f : Clause nX → Fin nX × Bool × Fin nX × Bool := fun c => (c.x, c.p, c.x', c.p')
  have hf : Function.Injective f := by
    rintro ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩ h
    simp only [f, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    rfl
  have h1 := (hN.map hf).length_le_card
  rw [List.length_map] at h1
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at h1
  nlinarith

lemma S_D0 : A.D0.S = A.S := by
  simp only [ComponentRCSPInstance.S, WComponentRCSPInstance.S, WComponentRCSPInstance.D0, BoolInst.totalWidth, List.map_nil,
    List.sum_nil, ComponentRCSPInstance.n, WComponentRCSPInstance.n]
  omega

lemma n0_D0 : n0 A.D0 = 3 * A.S + t + 1 := by
  have h := S_D0 A
  show base A.D0 + A.D0.S = _
  rw [h]
  simp only [base, WComponentRCSPInstance.S, WComponentRCSPInstance.D0, ComponentRCSPInstance.n, WComponentRCSPInstance.n]
  ring

lemma sum_sq_le_n {t : ℕ} (nv : Fin t → ℕ) : ∑ i, nv i ^ 2 ≤ (∑ i, nv i) ^ 2 := by
  rw [sq, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => by
    rw [sq]; exact Nat.mul_le_mul_left _ (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i))

lemma encD0_le (hN : A.clauses.Nodup) (M : ℕ) (ht : t ≤ M) (hX : A.nX + 2 ≤ M) (hn : A.n ≤ M) :
    ComponentRCSPInstance.encLen A.D0 ≤ 13 * M ^ 3 := by
  have hcl := clauses_len_le A.clauses hN
  have hsz : Nat.size A.nX ≤ A.nX := Nat.size_le.2 Nat.lt_two_pow_self
  have hsq := sum_sq_le_n A.nv
  have hM2 : 2 ≤ M := by omega
  have e1 : ∑ i, (A.nv i + A.nv i ^ 2 + A.nv i * (Nat.size A.nX + 1)) ≤ M + M ^ 2 + M * M := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul]
    have : (∑ i, A.nv i) = A.n := rfl
    rw [this]
    have h2 : A.n ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left hn 2
    have h3 : A.n * (Nat.size A.nX + 1) ≤ M * M := Nat.mul_le_mul hn (by omega)
    have : ∑ i, A.nv i ^ 2 ≤ A.n ^ 2 := hsq
    omega
  have e2 : A.clauses.length * (2 * Nat.size A.nX + 4) ≤ 4 * M ^ 2 * (2 * M) := by
    have : A.nX ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left (by omega) 2
    exact Nat.mul_le_mul (by omega) (by omega)
  have hE : ComponentRCSPInstance.encLen A.D0 = t + A.nX + 0 + A.clauses.length * (2 * Nat.size A.nX + 4) +
      ∑ i, (A.nv i + A.nv i ^ 2 + A.nv i * (Nat.size A.nX + 1)) := rfl
  rw [hE]
  have h1 : M ≤ M ^ 3 := by nlinarith
  have h2 : M ^ 2 ≤ M ^ 3 := by nlinarith
  have h3 : M * M = M ^ 2 := by ring
  have h4 : 4 * M ^ 2 * (2 * M) = 8 * M ^ 3 := by ring
  omega

lemma ixX_inj {N : ℕ} (h : base A.D0 ≤ N) : Function.Injective (ixX A.D0 h) := by
  intro x y hxy
  exact Fin.ext (by simpa using congrArg Fin.val hxy)

lemma cwidth_wideOf (q : Fin t → ℕ) (c : WCons A.nX A.na A.adom) :
    (A.inst q).cwidth (A.wideOf (Nat.le_add_right _ _) c) = A.cwidth c := by
  show ((c.bscope.image (ixX A.D0 (Nat.le_add_right _ _))).card : ℝ) +
    ∑ y ∈ c.ascope, Real.logb 2 (A.adom y) = _
  unfold WComponentRCSPInstance.cwidth
  congr 1
  exact_mod_cast Finset.card_image_of_injective c.bscope (ixX_inj A (Nat.le_add_right _ _))

lemma map_cwidth (q : Fin t → ℕ) :
    (A.inst q).wide.map (A.inst q).cwidth = A.wide.map A.cwidth := by
  refine Eq.trans (List.map_map (f := A.wideOf (Nat.le_add_right _ _)) (g := (A.inst q).cwidth)
    (l := A.wide)) ?_
  exact List.map_congr_left fun c _ => cwidth_wideOf A q c

lemma filter_len (y : Fin A.na) :
    ((A.wide.map (A.wideOf (Nat.le_add_right (base A.D0) A.D0.S))).filter
        fun c => decide (y ∈ c.ascope)).length =
      (A.wide.filter fun c => decide (y ∈ c.ascope)).length := by
  rw [List.filter_map, List.length_map]
  rfl

theorem wellFormed (q : Fin t → ℕ) : (A.inst q).WellFormed := by
  intro c hc x hx
  obtain ⟨c0, -, rfl⟩ := List.mem_map.1 hc
  obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hx
  exact ⟨lo_X A.D0 q y, hi_X A.D0 q y⟩

theorem determined (q : Fin t → ℕ) (hD : A.Determined) : (A.inst q).Determined := by
  intro a _ b b' hb hb' y hy
  refine hD (phiOf A.D0 a) b b' (fun c hc => ?_) (fun c hc => ?_) y
    (le_of_le_of_eq hy (filter_len A y))
  · exact hb _ (List.mem_map.2 ⟨c, hc, rfl⟩)
  · exact hb' _ (List.mem_map.2 ⟨c, hc, rfl⟩)

theorem auxUsed (q : Fin t → ℕ) (hU : A.AuxUsed) : ∀ y, ∃ c ∈ (A.inst q).wide, y ∈ c.ascope := by
  intro y
  obtain ⟨c, hc, hy⟩ := hU y
  exact ⟨_, List.mem_map.2 ⟨c, hc, rfl⟩, hy⟩

theorem r_eq (q : Fin t → ℕ) : (A.inst q).ord.r = A.S + 1 := by
  show (baseFurther A.D0 (hb A.D0)).length = _
  unfold baseFurther
  simp only [List.length_append, List.length_map, List.length_cons, List.length_nil,
    List.length_finRange, List.length_flatMap]
  have h2 : ((List.finRange t).map fun i => (A.D0.nv i)).sum = ∑ i, A.D0.nv i :=
    (Fin.sum_univ_def _).symm
  rw [h2]
  simp only [WComponentRCSPInstance.D0, List.filter_nil, List.length_nil, WComponentRCSPInstance.S, WComponentRCSPInstance.n]
  omega

lemma arity_D0 : A.D0.Arity 1 := fun c hc => by cases hc

lemma pow_bound (M : ℕ) (hM : 3 ≤ M) : 13 * M ^ 3 ≤ M ^ 6 := by
  have : 27 ≤ M ^ 3 := by
    calc 27 = 3 ^ 3 := by norm_num
      _ ≤ M ^ 3 := Nat.pow_le_pow_left hM 3
  calc 13 * M ^ 3 ≤ M ^ 3 * M ^ 3 := Nat.mul_le_mul_right _ (by omega)
    _ = M ^ 6 := by ring

lemma encD0_le' (ht : 1 ≤ t) (hN : A.clauses.Nodup) :
    ComponentRCSPInstance.encLen A.D0 ≤ (n0 A.D0 + 1) ^ 6 := by
  have h := n0_D0 A
  have hS : A.n + A.nX = A.S := rfl
  refine (encD0_le A hN (n0 A.D0 + 1) (by omega) (by omega) (by omega)).trans ?_
  exact pow_bound _ (by omega)

end PaperII.Batch5.CompWidthProof

namespace PaperII.Batch5

open PaperII.Batch2 PaperII.Batch2.ComponentsProof CompWidthProof in
/-- **cor:components-width**, reduction form. -/
theorem corComponentsWidthR : PaperII.Batch5.CW.CorComponentsWidthR := by
  refine ⟨2 * (1 + 6 + 10), fun t A ht hN => ⟨P_eq A, fun q hq => ?_, ?_⟩⟩
  · refine ⟨Z_eq A q, wellFormed A q, determined A q, auxUsed A q,
      ⟨fun x => ?_, fun cc hcc => ?_⟩, ?_, n0_D0 A, r_eq A q, m0_eq A.D0 q, ?_, ?_⟩
    · rw [pow_one]; exact hi_le A.D0 q hq x
    · exact (card_scope_le A.D0 1 (arity_D0 A) cc hcc).trans (by norm_num)
    · exact encLen_le' A.D0 q 1 6 (arity_D0 A) ht (encD0_le' A ht hN) hq
    · unfold WideInst.totalWidth; rw [map_cwidth]; rfl
    · unfold TW.Bw; rw [map_cwidth]; rfl
  · rw [← S_D0]; exact grid_le A.D0

end PaperII.Batch5

#print axioms PaperII.Batch5.corComponentsWidthR
