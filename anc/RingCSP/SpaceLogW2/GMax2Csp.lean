module

public import RingCSP.SpaceLogW2.GArith
public import RingCSP.SpaceLogW.GenfunCostsLogW
public import RingCSP.SpaceLogW.RHom

@[expose] public section

namespace RingCSP.SpaceLogW2

open RingCSPSpec RingCSPSpecSpace RingCSPSpecSpace2 RingCSPSpecSpaceLogW RingCSPSpecSpaceLogW2

/-! ## The shape, costs and query map -/

/-- The shape: `m + n` constraints, `E j` for `j < m` and `{x}` for the unary constraint of `x`. -/
abbrev GMax2Csp_shape (n m : ℕ) (dom : Fin n → ℕ) (E : Fin m → Fin n × Fin n)
    (hd : ∀ x, 0 < dom x) : Shape where
  n := n
  m := m + n
  dom := dom
  dom_pos := hd
  scope := fun c => Fin.addCases (motive := fun _ => Finset (Fin n))
    (fun j => {(E j).1, (E j).2}) (fun x => {x}) c

/-- The value of `x` in an assignment `y` on `U` (`0` outside `U`). -/
def GMax2Csp_ev {n : ℕ} (dom : Fin n → ℕ) (U : Finset (Fin n))
    (y : (x : U) → Fin (dom x)) (x : Fin n) : ℕ :=
  if h : x ∈ U then ((y ⟨x, h⟩ : Fin (dom x)) : ℕ) else 0

/-- A full assignment restricted to the variables of `U`. -/
def GMax2Csp_restrict {n : ℕ} {dom : Fin n → ℕ} (φ : (x : Fin n) → Fin (dom x))
    (U : Finset (Fin n)) : (x : U) → Fin (dom x) :=
  fun x => φ x.1

/-- The score of constraint `c` at the values `e` of the variables. -/
def GMax2Csp_val {n m : ℕ} (E : Fin m → Fin n × Fin n) (bs : Fin m → ℕ → ℕ → ℕ)
    (us : Fin n → ℕ → ℕ) (c : Fin (m + n)) (e : Fin n → ℕ) : ℕ :=
  Fin.addCases (motive := fun _ => ℕ) (fun j => bs j (e (E j).1) (e (E j).2))
    (fun x => us x (e x)) c

/-- The costs of the shape. -/
def GMax2Csp_cost {n m : ℕ} (dom : Fin n → ℕ) (E : Fin m → Fin n × Fin n)
    (bs : Fin m → ℕ → ℕ → ℕ) (us : Fin n → ℕ → ℕ) (hd : ∀ x, 0 < dom x) :
    Costs (GMax2Csp_shape n m dom E hd) :=
  fun c y => some (GMax2Csp_val E bs us c
    (GMax2Csp_ev dom ((GMax2Csp_shape n m dom E hd).scope c) y))

/-- The query values of constraint `c` at `e`, as queries of `csp2OracleG`. -/
def GMax2Csp_qv {n m : ℕ} (E : Fin m → Fin n × Fin n) (c : Fin (m + n)) (e : Fin n → ℕ) :
    Option ((Fin m × ℕ × ℕ) ⊕ (Fin n × ℕ)) :=
  Fin.addCases (motive := fun _ => Option ((Fin m × ℕ × ℕ) ⊕ (Fin n × ℕ)))
    (fun j => some (Sum.inl (j, e (E j).1, e (E j).2))) (fun x => some (Sum.inr (x, e x))) c

/-- The renaming of the queries of the shape to the queries of the 2-CSP. -/
def GMax2Csp_map {n m : ℕ} (dom : Fin n → ℕ) (E : Fin m → Fin n × Fin n) (hd : ∀ x, 0 < dom x) :
    CQG (GMax2Csp_shape n m dom E hd) → CQ2 n m
  | (none, p) => (none, p)
  | (some q, p) =>
    (GMax2Csp_qv E q.1 (GMax2Csp_ev dom ((GMax2Csp_shape n m dom E hd).scope q.1) q.2), p)

/-- The program of the 2-CSP row: the phase-1 program renamed, or the empty program when some
domain is not positive (excluded by the hypotheses of the row). -/
def GMax2Csp_prog (A₁ : (S : Shape) → ℕ → ℕ → List (RInstr (CQG S))) (n m : ℕ)
    (dom : Fin n → ℕ) (E : Fin m → Fin n × Fin n) (W a : ℕ) : List (RInstr (CQ2 n m)) :=
  if h : ∀ x, 0 < dom x then
    RingCSP.SpaceLogW.rMapQ (GMax2Csp_map dom E h) (A₁ (GMax2Csp_shape n m dom E h) W a)
  else []

theorem GMax2Csp_prog_eq (A₁ : (S : Shape) → ℕ → ℕ → List (RInstr (CQG S))) {n m : ℕ}
    (dom : Fin n → ℕ) (E : Fin m → Fin n × Fin n) (hd : ∀ x, 0 < dom x) (W a : ℕ) :
    GMax2Csp_prog A₁ n m dom E W a =
      RingCSP.SpaceLogW.rMapQ (GMax2Csp_map dom E hd) (A₁ (GMax2Csp_shape n m dom E hd) W a) := by
  unfold GMax2Csp_prog
  rw [dif_pos hd]

theorem GMax2Csp_gCost_map {Q Q' : Type} (g : Q → Q') (ν β : ℕ) (P : List (RInstr Q)) :
    gCost ν β (RingCSP.SpaceLogW.rMapQ g P) = gCost ν β P := by
  unfold gCost
  rw [RingCSP.SpaceLogW.rBitCost_rMapQ]

theorem GMax2Csp_gSpace_map {Q Q' : Type} (g : Q → Q') (ν β : ℕ) (P : List (RInstr Q)) :
    gSpace ν β (RingCSP.SpaceLogW.rMapQ g P) = gSpace ν β P := by
  unfold gSpace
  rw [RingCSP.SpaceLogW.rNumRegs_rMapQ]

/-! ## Oracles, costs and counts -/

theorem GMax2Csp_qval {n m : ℕ} (bs : Fin m → ℕ → ℕ → ℕ) (us : Fin n → ℕ → ℕ) (ν β : ℕ)
    (f : Polynomial ℤ) (E : Fin m → Fin n × Fin n) (p : ℕ) (c : Fin (m + n)) (e : Fin n → ℕ) :
    csp2OracleG bs us ν β f (GMax2Csp_qv E c e, p) =
      teichPt 2 ν β f p ^ GMax2Csp_val E bs us c e := by
  induction c using Fin.addCases with
  | left j =>
    simp only [GMax2Csp_qv, GMax2Csp_val, Fin.addCases_left]
    rfl
  | right x =>
    simp only [GMax2Csp_qv, GMax2Csp_val, Fin.addCases_right]
    rfl

theorem GMax2Csp_oracle_pt {n m : ℕ} (dom : Fin n → ℕ) (E : Fin m → Fin n × Fin n)
    (hd : ∀ x, 0 < dom x) (bs : Fin m → ℕ → ℕ → ℕ) (us : Fin n → ℕ → ℕ) (ν β : ℕ)
    (f : Polynomial ℤ) (q : CQG (GMax2Csp_shape n m dom E hd)) :
    costOracleG (GMax2Csp_shape n m dom E hd) (GMax2Csp_cost dom E bs us hd) ν β f q =
      csp2OracleG bs us ν β f (GMax2Csp_map dom E hd q) := by
  obtain ⟨o, p⟩ := q
  cases o with
  | none => rfl
  | some q =>
    obtain ⟨c, y⟩ := q
    simp only [GMax2Csp_map]
    refine Eq.trans ?_ (GMax2Csp_qval bs us ν β f E p c _).symm
    rfl

theorem GMax2Csp_rrun {n m : ℕ} (dom : Fin n → ℕ) (E : Fin m → Fin n × Fin n)
    (hd : ∀ x, 0 < dom x) (bs : Fin m → ℕ → ℕ → ℕ) (us : Fin n → ℕ → ℕ) (ν β : ℕ)
    (f : Polynomial ℤ) (P : List (RInstr (CQG (GMax2Csp_shape n m dom E hd)))) :
    rrun (csp2OracleG bs us ν β f) (RingCSP.SpaceLogW.rMapQ (GMax2Csp_map dom E hd) P) 0 =
      rrun (costOracleG (GMax2Csp_shape n m dom E hd) (GMax2Csp_cost dom E bs us hd) ν β f) P 0 := by
  have hfun : (fun q => csp2OracleG bs us ν β f (GMax2Csp_map dom E hd q)) =
      costOracleG (GMax2Csp_shape n m dom E hd) (GMax2Csp_cost dom E bs us hd) ν β f :=
    funext fun q => (GMax2Csp_oracle_pt dom E hd bs us ν β f q).symm
  rw [RingCSP.SpaceLogW.rrun_rMapQ, hfun]

theorem GMax2Csp_ev_mem {n : ℕ} (dom : Fin n → ℕ) (U : Finset (Fin n))
    (y : (x : U) → Fin (dom x)) (x : Fin n) (hx : x ∈ U) :
    GMax2Csp_ev dom U y x = ((y ⟨x, hx⟩ : Fin (dom x)) : ℕ) := by
  unfold GMax2Csp_ev
  rw [dif_pos hx]

theorem GMax2Csp_scope_left {n m : ℕ} (dom : Fin n → ℕ) (E : Fin m → Fin n × Fin n)
    (hd : ∀ x, 0 < dom x) (j : Fin m) :
    (GMax2Csp_shape n m dom E hd).scope (Fin.castAdd n j) = {(E j).1, (E j).2} := by
  show Fin.addCases (motive := fun _ => Finset (Fin n)) (fun j => {(E j).1, (E j).2})
    (fun x => {x}) (Fin.castAdd n j) = _
  exact Fin.addCases_left j

theorem GMax2Csp_scope_right {n m : ℕ} (dom : Fin n → ℕ) (E : Fin m → Fin n × Fin n)
    (hd : ∀ x, 0 < dom x) (x : Fin n) :
    (GMax2Csp_shape n m dom E hd).scope (Fin.natAdd m x) = {x} := by
  show Fin.addCases (motive := fun _ => Finset (Fin n)) (fun j => {(E j).1, (E j).2})
    (fun x => {x}) (Fin.natAdd m x) = _
  exact Fin.addCases_right x

theorem GMax2Csp_cost_le {n m : ℕ} (dom : Fin n → ℕ) (E : Fin m → Fin n × Fin n)
    (hd : ∀ x, 0 < dom x) (W : ℕ) (bs : Fin m → ℕ → ℕ → ℕ) (us : Fin n → ℕ → ℕ)
    (hbs : ∀ j α α', bs j α α' ≤ W) (hus : ∀ x α, us x α ≤ W) :
    ∀ (j : Fin (m + n)), ∀ (y : (GMax2Csp_shape n m dom E hd).Assign
      ((GMax2Csp_shape n m dom E hd).scope j)) (b : ℕ),
      GMax2Csp_cost dom E bs us hd j y = some b → b ≤ W := by
  intro j
  induction j using Fin.addCases with
  | left j' =>
    intro y b hb
    simp only [GMax2Csp_cost, GMax2Csp_val, Fin.addCases_left, Option.some.injEq] at hb
    rw [← hb]
    exact hbs _ _ _
  | right x =>
    intro y b hb
    simp only [GMax2Csp_cost, GMax2Csp_val, Fin.addCases_right, Option.some.injEq] at hb
    rw [← hb]
    exact hus _ _

/-- The score of the shape at a full assignment, as a sum over the `m + n` constraints. -/
theorem GMax2Csp_score {n m : ℕ} (dom : Fin n → ℕ) (E : Fin m → Fin n × Fin n)
    (hd : ∀ x, 0 < dom x) (bs : Fin m → ℕ → ℕ → ℕ) (us : Fin n → ℕ → ℕ)
    (φ : (GMax2Csp_shape n m dom E hd).FullAssign) :
    ∑ j : Fin (m + n), (GMax2Csp_cost dom E bs us hd j
      (GMax2Csp_restrict φ ((GMax2Csp_shape n m dom E hd).scope j))).getD 0 =
      csp2Score dom E bs us φ := by
  have h1 : ∀ j : Fin m, GMax2Csp_val E bs us (Fin.castAdd n j)
      (GMax2Csp_ev dom ((GMax2Csp_shape n m dom E hd).scope (Fin.castAdd n j))
        (GMax2Csp_restrict φ ((GMax2Csp_shape n m dom E hd).scope (Fin.castAdd n j))))
        = bs j (φ (E j).1) (φ (E j).2) := by
    intro j
    have h₁ : (E j).1 ∈ (GMax2Csp_shape n m dom E hd).scope (Fin.castAdd n j) := by
      rw [GMax2Csp_scope_left]; exact Finset.mem_insert_self _ _
    have h₂ : (E j).2 ∈ (GMax2Csp_shape n m dom E hd).scope (Fin.castAdd n j) := by
      rw [GMax2Csp_scope_left]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    rw [GMax2Csp_val, Fin.addCases_left, GMax2Csp_ev_mem dom _ _ (E j).1 h₁,
      GMax2Csp_ev_mem dom _ _ (E j).2 h₂]
    rfl
  have h2 : ∀ x : Fin n, GMax2Csp_val E bs us (Fin.natAdd m x)
      (GMax2Csp_ev dom ((GMax2Csp_shape n m dom E hd).scope (Fin.natAdd m x))
        (GMax2Csp_restrict φ ((GMax2Csp_shape n m dom E hd).scope (Fin.natAdd m x))))
        = us x (φ x) := by
    intro x
    have h₁ : x ∈ (GMax2Csp_shape n m dom E hd).scope (Fin.natAdd m x) := by
      rw [GMax2Csp_scope_right]; exact Finset.mem_singleton_self _
    rw [GMax2Csp_val, Fin.addCases_right, GMax2Csp_ev_mem dom _ _ x h₁]
    rfl
  rw [Fin.sum_univ_add]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl (fun j _ => h1 j))
    (Finset.sum_congr rfl (fun x _ => h2 x))

/-- The counts of the shape are the counts of the 2-CSP. -/
theorem GMax2Csp_count {n m : ℕ} (dom : Fin n → ℕ) (E : Fin m → Fin n × Fin n)
    (hd : ∀ x, 0 < dom x) (bs : Fin m → ℕ → ℕ → ℕ) (us : Fin n → ℕ → ℕ) (a : ℕ) :
    costCount (GMax2Csp_shape n m dom E hd) (GMax2Csp_cost dom E bs us hd) a =
      csp2Count dom E bs us a := by
  unfold costCount csp2Count
  congr 1
  ext φ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hs := GMax2Csp_score dom E hd bs us φ
  show _ ↔ csp2Score dom E bs us φ = a
  constructor
  · rintro ⟨-, h⟩
    rw [← hs]
    exact h
  · intro h
    exact ⟨fun j => Option.some_ne_none _, hs.trans h⟩

/-! ## Widths and the number of variables -/

theorem GMax2Csp_width_bounds {n : ℕ} (dom : Fin n → ℕ) (d : ℕ)
    (hdom : ∀ x, 2 ≤ dom x ∧ dom x ≤ d) (x : Fin n) :
    1 ≤ Real.logb 2 (dom x) ∧ Real.logb 2 (dom x) ≤ Real.logb 2 d := by
  have h2 := (hdom x).1
  have hdd := (hdom x).2
  have hx0 : (0 : ℝ) < (dom x : ℝ) := by exact_mod_cast (show 0 < dom x by omega)
  have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hdx : (dom x : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdd
  constructor
  · exact GArith_logb_ge_one (by exact_mod_cast h2)
  · exact (Real.logb_le_logb (by norm_num) hx0 hd0).mpr hdx

theorem GMax2Csp_cwidth {n m : ℕ} (dom : Fin n → ℕ) (E : Fin m → Fin n × Fin n)
    (hd : ∀ x, 0 < dom x) (d : ℕ) (hd2 : 2 ≤ d) (hdom : ∀ x, 2 ≤ dom x ∧ dom x ≤ d)
    (hE : ∀ j, (E j).1 ≠ (E j).2) (c : Fin (m + n)) :
    1 ≤ (GMax2Csp_shape n m dom E hd).cwidth c ∧
      (GMax2Csp_shape n m dom E hd).cwidth c ≤ 2 * Real.logb 2 d := by
  have hℓ : (1 : ℝ) ≤ Real.logb 2 d := GArith_logb_ge_one (by exact_mod_cast hd2)
  induction c using Fin.addCases with
  | left j =>
    have hne : (E j).1 ≠ (E j).2 := hE j
    have hu := GMax2Csp_width_bounds dom d hdom (E j).1
    have hv := GMax2Csp_width_bounds dom d hdom (E j).2
    simp only [Shape.cwidth, GMax2Csp_shape, Fin.addCases_left, Shape.width]
    rw [Finset.sum_pair hne]
    constructor <;> linarith [hu.1, hu.2, hv.1, hv.2]
  | right x =>
    have hx := GMax2Csp_width_bounds dom d hdom x
    simp only [Shape.cwidth, GMax2Csp_shape, Fin.addCases_right, Finset.sum_singleton,
      Shape.width]
    constructor <;> linarith [hx.1, hx.2]

theorem GMax2Csp_card_le {n m : ℕ} (E : Fin m → Fin n × Fin n) (hcov : Covering E) :
    n ≤ 2 * m := by
  have hsub : (Finset.univ : Finset (Fin n)) ⊆
      Finset.univ.biUnion (fun j => ({(E j).1, (E j).2} : Finset (Fin n))) := by
    intro v _
    obtain ⟨j, hj⟩ := hcov v
    rw [Finset.mem_biUnion]
    refine ⟨j, Finset.mem_univ _, ?_⟩
    rcases hj with h | h <;> simp [h]
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_biUnion_le (s := (Finset.univ : Finset (Fin m)))
    (t := fun j => ({(E j).1, (E j).2} : Finset (Fin n)))
  have h3 : ∑ j : Fin m, ({(E j).1, (E j).2} : Finset (Fin n)).card ≤ ∑ _j : Fin m, 2 :=
    Finset.sum_le_sum (fun j _ => Finset.card_le_two)
  calc n = (Finset.univ : Finset (Fin n)).card := by simp
    _ ≤ _ := h1
    _ ≤ _ := h2
    _ ≤ ∑ _j : Fin m, 2 := h3
    _ = 2 * m := by simp [mul_comm]

/-- The monotonicity of `c x^c y^c` in the exponent, for `x, y ≥ 1`. -/
theorem GMax2Csp_pow_mono {c M x y : ℝ} (hc : 0 ≤ c) (hcM : c ≤ M) (hx : 1 ≤ x) (hy : 1 ≤ y) :
    c * x ^ c * y ^ c ≤ M * x ^ M * y ^ M := by
  have h1 : x ^ c ≤ x ^ M := Real.rpow_le_rpow_of_exponent_le hx hcM
  have h2 : y ^ c ≤ y ^ M := Real.rpow_le_rpow_of_exponent_le hy hcM
  have hM0 : 0 ≤ M := le_trans hc hcM
  have hx0 : 0 ≤ x ^ c := Real.rpow_nonneg (by linarith) _
  have hy0 : 0 ≤ y ^ c := Real.rpow_nonneg (by linarith) _
  have hxM0 : 0 ≤ x ^ M := Real.rpow_nonneg (by linarith) _
  exact mul_le_mul (mul_le_mul hcM h1 hx0 hM0) h2 hy0 (mul_nonneg hM0 hxM0)

/-! ## The row -/

/-- Row (G): Max 2-CSP with binary and unary scores. -/
theorem tabGMax2CspLogW : TabGMax2CspLogW := by
  intro d hd
  obtain ⟨c₁, hc₁, A₁, hA₁⟩ := RingCSP.SpaceLogW.corGenfunCostsLogW
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hℓ1 : (1 : ℝ) ≤ Real.logb 2 d := GArith_logb_ge_one hd2
  obtain ⟨C, hC1, hT⟩ := gRow_time (6 * Real.logb 2 d) (2 * Real.logb 2 d)
    (by linarith) (by linarith)
  obtain ⟨c₂, hc₂, hS⟩ := gRow_space (6 * Real.logb 2 d) (by linarith) (max c₁ 1)
    (le_max_right _ _)
  have h1c₂ : (1 : ℝ) ≤ c₂ := le_trans (le_max_right c₁ 1) hc₂
  have hcF : C * c₁ ≤ max (C * c₁) c₂ := le_max_left _ _
  have hc₂F : c₂ ≤ max (C * c₁) c₂ := le_max_right _ _
  refine ⟨max (C * c₁) c₂, lt_of_lt_of_le one_pos (h1c₂.trans hc₂F), GMax2Csp_prog A₁, ?_⟩
  intro n m dom E W hm hW hdom hE hcov
  have hpos : ∀ x, 0 < dom x := fun x => by have := (hdom x).1; omega
  have hν : Nat.size (∏ x, dom x) = costNu (GMax2Csp_shape n m dom E hpos) := by
    unfold costNu
    congr 1
    show ∏ x, dom x = Fintype.card ((x : Fin n) → Fin (dom x))
    rw [Fintype.card_pi]
    simp only [Fintype.card_fin]
  have hcw := GMax2Csp_cwidth dom E hpos d hd hdom hE
  have hn2 : (n : ℝ) ≤ 2 * m := by exact_mod_cast GMax2Csp_card_le E hcov
  set S := GMax2Csp_shape n m dom E hpos with hSdef
  have hL : (m : ℝ) ≤ S.totalWidth := by
    have h := Finset.sum_le_sum (fun c (_ : c ∈ (Finset.univ : Finset (Fin (m + n)))) =>
      (hcw c).1)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one] at h
    unfold Shape.totalWidth
    push_cast at h
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hLa : S.totalWidth ≤ 6 * Real.logb 2 d * m := by
    have h := Finset.sum_le_sum (fun c (_ : c ∈ (Finset.univ : Finset (Fin (m + n)))) =>
      (hcw c).2)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    unfold Shape.totalWidth
    push_cast at h
    have h3 : ((m : ℝ) + n) * (2 * Real.logb 2 d) ≤ 6 * Real.logb 2 d * m := by
      nlinarith [Nat.cast_nonneg (α := ℝ) m]
    linarith
  have hB0 : (0 : ℝ) < S.maxWidth := by
    have h : S.cwidth (Fin.castAdd n (⟨0, by omega⟩ : Fin m)) ≤ ⨆ c, S.cwidth c :=
      le_ciSup (Set.finite_range (fun c => S.cwidth c)).bddAbove _
    have h1 := (hcw (Fin.castAdd n (⟨0, by omega⟩ : Fin m))).1
    unfold Shape.maxWidth
    linarith
  have hB2 : S.maxWidth ≤ 2 * Real.logb 2 d := by
    haveI : Nonempty (Fin (m + n)) := ⟨Fin.castAdd n (⟨0, by omega⟩ : Fin m)⟩
    unfold Shape.maxWidth
    exact ciSup_le (fun c => (hcw c).2)
  have hWW : (W : ℝ) ≤ 6 * Real.logb 2 d * ((m : ℝ) + 1) * W := by
    have h1 : (1 : ℝ) ≤ 6 * Real.logb 2 d * ((m : ℝ) + 1) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) m]
    nlinarith [Nat.cast_nonneg (α := ℝ) W]
  have hLnn : 0 ≤ S.totalWidth := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hlb1 : (1 : ℝ) ≤ Real.logb 2 ((W : ℝ) + 2) :=
    GArith_logb_ge_one (by have : (1 : ℝ) ≤ W := by exact_mod_cast hW
                           linarith)
  have hred : S.Reduced := by
    unfold Shape.Reduced
    refine ⟨by show 0 < m + n; omega, ?_, ?_, ?_⟩
    · intro c
      induction c using Fin.addCases with
      | left j => simp [S, GMax2Csp_shape]
      | right x => simp [S, GMax2Csp_shape]
    · intro x
      exact (hdom x).1
    · intro x
      exact ⟨Fin.natAdd m x, by simp [S, GMax2Csp_shape]⟩
  obtain ⟨hcorr, hsum, hspace⟩ := hA₁ S hred W hW
  have hTime := hT c₁ hc₁.le S.totalWidth S.maxWidth m W W hm hW hL hLa hB0 hB2 hWW
  refine ⟨?_, ?_, ?_⟩
  · intro bs us hbs hus f hf a ha
    obtain ⟨u, hu1, hu2⟩ := hcorr (GMax2Csp_cost dom E bs us hpos)
      (GMax2Csp_cost_le dom E hpos W bs us hbs hus) f hf a ha
    rw [hν]
    refine ⟨u, ?_, ?_⟩
    · rw [GMax2Csp_prog_eq A₁ dom E hpos, GMax2Csp_rrun]
      exact hu1
    · rw [hu2, GMax2Csp_count]
  · simp only [GMax2Csp_prog_eq A₁ dom E hpos, GMax2Csp_gCost_map]
    rw [hν]
    exact hsum.trans (hTime.trans (gBound_mono_c hcF m W))
  · intro a ha
    simp only [GMax2Csp_prog_eq A₁ dom E hpos, GMax2Csp_gSpace_map]
    rw [hν]
    have h1 := hspace a ha
    have h2 := GMax2Csp_pow_mono hc₁.le (le_max_left c₁ 1) (x := S.totalWidth + 1)
      (y := Real.logb 2 ((W : ℝ) + 2)) (by linarith) hlb1
    have h3 := hS S.totalWidth m W W hW hLnn hLa hWW
    have h4 := gSpaceB_mono_c h1c₂ hc₂F m W
    exact h1.trans (h2.trans (h3.trans h4))

end RingCSP.SpaceLogW2
