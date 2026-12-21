module

public import RingCSP.SpaceLogW2.GArith
public import RingCSP.SpaceLogW.GenfunCostsLogW
public import RingCSP.SpaceLogW.RHom

@[expose] public section

namespace RingCSP.SpaceLogW2

open RingCSPSpec RingCSPSpecSpace RingCSPSpecSpace2 RingCSPSpecSpaceLogW RingCSPSpecSpaceLogW2

/-! ### The shape of the encoding -/

/-- Scope pair of constraint `j < m + n`: the edge `E j` for `j < m`, the vertex `j - m` (as the
pair `(v, v)`) for `j ≥ m`. -/
def GBisection_P {n m : ℕ} (E : Fin m → Fin n × Fin n) (j : Fin (m + n)) : Fin n × Fin n :=
  if h : j.val < m then E ⟨j.val, h⟩ else
    (⟨j.val - m, by have := j.isLt; omega⟩, ⟨j.val - m, by have := j.isLt; omega⟩)

/-- `n` Boolean variables and `m + n` constraints, the scope of `j` being `{P j .1, P j .2}`. -/
abbrev GBisection_shape {n m : ℕ} (E : Fin m → Fin n × Fin n) : Shape where
  n := n
  m := m + n
  dom := fun _ => 2
  dom_pos := fun _ => by norm_num
  scope := fun j => {(GBisection_P E j).1, (GBisection_P E j).2}

theorem GBisection_mem1 {n m : ℕ} (E : Fin m → Fin n × Fin n) (j : Fin (m + n)) :
    (GBisection_P E j).1 ∈ (GBisection_shape E).scope j :=
  Finset.mem_insert_self _ _

theorem GBisection_mem2 {n m : ℕ} (E : Fin m → Fin n × Fin n) (j : Fin (m + n)) :
    (GBisection_P E j).2 ∈ (GBisection_shape E).scope j :=
  Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

theorem GBisection_P_castAdd {n m : ℕ} (E : Fin m → Fin n × Fin n) (e : Fin m) :
    GBisection_P E (Fin.castAdd n e) = E e := by
  unfold GBisection_P
  have h : (Fin.castAdd n e).val < m := by simp
  rw [dif_pos h]
  rfl

theorem GBisection_P_natAdd {n m : ℕ} (E : Fin m → Fin n × Fin n) (v : Fin n) :
    GBisection_P E (Fin.natAdd m v) = (v, v) := by
  unfold GBisection_P
  have h : ¬ (Fin.natAdd m v).val < m := by simp
  rw [dif_neg h]
  simp

/-- The weight of constraint `j`: `(n+1) wt_j` for an edge, `0` for a vertex. -/
def GBisection_wt {n m : ℕ} (wt : Fin m → ℕ) (j : Fin (m + n)) : ℕ :=
  if h : j.val < m then (n + 1) * wt ⟨j.val, h⟩ else 0

theorem GBisection_wt_castAdd {n m : ℕ} (wt : Fin m → ℕ) (e : Fin m) :
    GBisection_wt (n := n) wt (Fin.castAdd n e) = (n + 1) * wt e := by
  unfold GBisection_wt
  have h : (Fin.castAdd n e).val < m := by simp
  rw [dif_pos h]
  rfl

/-- The cost of constraint `j`: the edge cost `(n+1) wt_j [y u ≠ y v]` or the vertex cost `y v`.
The cost is `some` of a natural number; `∞` does not occur. -/
def GBisection_cost {n m : ℕ} (E : Fin m → Fin n × Fin n) (wt : Fin m → ℕ) (j : Fin (m + n))
    (y : (GBisection_shape E).Assign ((GBisection_shape E).scope j)) : Option ℕ :=
  some (if (GBisection_P E j).1 = (GBisection_P E j).2 then
      (y ⟨(GBisection_P E j).1, GBisection_mem1 E j⟩).val
    else if (y ⟨(GBisection_P E j).1, GBisection_mem1 E j⟩).val =
        (y ⟨(GBisection_P E j).2, GBisection_mem2 E j⟩).val then 0
    else GBisection_wt wt j)

/-- The value of the cost on a full assignment (by `rfl`, no dependent rewriting needed). -/
theorem GBisection_cost_val {n m : ℕ} (E : Fin m → Fin n × Fin n) (wt : Fin m → ℕ)
    (j : Fin (m + n)) (φ : (GBisection_shape E).FullAssign) :
    (GBisection_cost E wt j (fun x => φ x)).getD 0 =
      if (GBisection_P E j).1 = (GBisection_P E j).2 then (φ (GBisection_P E j).1).val
      else if (φ (GBisection_P E j).1).val = (φ (GBisection_P E j).2).val then 0
      else GBisection_wt wt j := rfl

/-- The query map from the queries of the shape to those of the bisection rows. -/
def GBisection_g {n m : ℕ} (E : Fin m → Fin n × Fin n) (e0 : Fin m) :
    CQG (GBisection_shape E) → WQG m
  | (none, p) => (none, p)
  | (some ⟨j, y⟩, p) =>
    if h : j.val < m then
      (some (⟨j.val, h⟩, decide ((y ⟨(GBisection_P E j).1, GBisection_mem1 E j⟩).val ≠
        (y ⟨(GBisection_P E j).2, GBisection_mem2 E j⟩).val)), p)
    else if (y ⟨(GBisection_P E j).1, GBisection_mem1 E j⟩).val = 1 then (none, p)
    else (some (e0, false), p)

/-- The oracles agree: the mapped bisection oracle is the cost oracle of the shape. -/
theorem GBisection_oracle {n m : ℕ} (E : Fin m → Fin n × Fin n) (hE : ∀ e, (E e).1 ≠ (E e).2)
    (e0 : Fin m) (wt : Fin m → ℕ) (ν β : ℕ) (f : Polynomial ℤ) (q : CQG (GBisection_shape E)) :
    wOracleG (fun e => (n + 1) * wt e) ν β f (GBisection_g E e0 q) =
      costOracleG (GBisection_shape E) (GBisection_cost E wt) ν β f q := by
  rcases q with ⟨o, p⟩
  rcases o with _ | ⟨j, y⟩
  · rfl
  · by_cases h : j.val < m
    · have hP : (GBisection_P E j).1 ≠ (GBisection_P E j).2 := by
        unfold GBisection_P
        rw [dif_pos h]
        exact hE _
      simp only [GBisection_g, dif_pos h, costOracleG, GBisection_cost, if_neg hP,
        GBisection_wt, wOracleG]
      by_cases hv : (y ⟨(GBisection_P E j).1, GBisection_mem1 E j⟩).val =
          (y ⟨(GBisection_P E j).2, GBisection_mem2 E j⟩).val <;> simp [hv]
    · have hP : (GBisection_P E j).1 = (GBisection_P E j).2 := by
        unfold GBisection_P
        rw [dif_neg h]
      simp only [GBisection_g, dif_neg h, costOracleG, GBisection_cost, if_pos hP]
      by_cases hv : (y ⟨(GBisection_P E j).1, GBisection_mem1 E j⟩).val = 1
      · simp [hv, wOracleG]
      · have h0 : (y ⟨(GBisection_P E j).1, GBisection_mem1 E j⟩).val = 0 := by
          have : (y ⟨(GBisection_P E j).1, GBisection_mem1 E j⟩).val < 2 :=
            (y ⟨(GBisection_P E j).1, GBisection_mem1 E j⟩).isLt
          omega
        simp [hv, h0, wOracleG]

/-! ### Counting -/

theorem GBisection_div_eq (n a c s k : ℕ) (hs : s ≤ n) (hk : k ≤ n)
    (h : (n + 1) * c + k = (n + 1) * a + s) : c = a ∧ k = s := by
  have hk' : k = s := by
    have h1 := congrArg (· % (n + 1)) h
    simp only [Nat.mul_add_mod] at h1
    rwa [Nat.mod_eq_of_lt (by omega : k < n + 1), Nat.mod_eq_of_lt (by omega : s < n + 1)] at h1
  subst hk'
  have h2 : (n + 1) * c = (n + 1) * a := Nat.add_right_cancel h
  exact ⟨Nat.eq_of_mul_eq_mul_left (by omega) h2, rfl⟩

theorem GBisection_fin2 (x : ℕ) (hx : x < 2) : x = if x = 1 then 1 else 0 := by
  split_ifs with h <;> omega

theorem GBisection_cost_sum {n m : ℕ} (E : Fin m → Fin n × Fin n) (hE : ∀ e, (E e).1 ≠ (E e).2)
    (wt : Fin m → ℕ) (φ : (GBisection_shape E).FullAssign) :
    ∑ j, (GBisection_cost E wt j (fun x => φ x)).getD 0 =
      (n + 1) * cutW E wt (Finset.univ.filter fun v => (φ v).val = 1) +
        (Finset.univ.filter fun v => (φ v).val = 1).card := by
  rw [Fin.sum_univ_add]
  have hA : ∑ e : Fin m, (GBisection_cost E wt (Fin.castAdd n e) (fun x => φ x)).getD 0 =
      ∑ e : Fin m, (if (φ (E e).1).val = (φ (E e).2).val then 0 else (n + 1) * wt e) := by
    apply Finset.sum_congr rfl
    intro e _
    rw [GBisection_cost_val, GBisection_P_castAdd, if_neg (hE e), GBisection_wt_castAdd]
  have hB : ∑ v : Fin n, (GBisection_cost E wt (Fin.natAdd m v) (fun x => φ x)).getD 0 =
      ∑ v : Fin n, (φ v).val := by
    apply Finset.sum_congr rfl
    intro v _
    rw [GBisection_cost_val, GBisection_P_natAdd]
    simp
  rw [hA, hB]
  unfold cutW
  rw [Finset.mul_sum, Finset.card_filter]
  congr 1
  · apply Finset.sum_congr rfl
    intro e _
    have key : ∀ x y : ℕ, x < 2 → y < 2 → (x = y ↔ (decide (x = 1) = decide (y = 1))) := by
      intro x y hx hy
      interval_cases x <;> interval_cases y <;> decide
    have hu := (φ (E e).1).isLt
    have hv := (φ (E e).2).isLt
    have k := key (φ (E e).1).val (φ (E e).2).val hu hv
    by_cases h1 : (φ (E e).1).val = (φ (E e).2).val
    · have h2 : decide ((E e).1 ∈ Finset.univ.filter fun v => (φ v).val = 1) =
          decide ((E e).2 ∈ Finset.univ.filter fun v => (φ v).val = 1) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact k.mp h1
      rw [if_pos h1, if_pos h2, mul_zero]
    · have h2 : ¬ (decide ((E e).1 ∈ Finset.univ.filter fun v => (φ v).val = 1) =
          decide ((E e).2 ∈ Finset.univ.filter fun v => (φ v).val = 1)) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact fun h => h1 (k.mpr h)
      rw [if_neg h1, if_neg h2]
  · apply Finset.sum_congr rfl
    intro v _
    exact GBisection_fin2 _ (φ v).isLt

theorem GBisection_filter_ite {n : ℕ} (X : Finset (Fin n)) :
    Finset.univ.filter (fun v => ((if v ∈ X then (1 : Fin 2) else 0) : Fin 2).val = 1) = X := by
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs with h <;> simp [h]

theorem GBisection_costCount {n m : ℕ} (E : Fin m → Fin n × Fin n) (hE : ∀ e, (E e).1 ≠ (E e).2)
    (wt : Fin m → ℕ) (a s : ℕ) (hs : s ≤ n) :
    costCount (GBisection_shape E) (GBisection_cost E wt) ((n + 1) * a + s) =
      bisCount E wt a s := by
  unfold costCount bisCount
  apply Finset.card_nbij' (fun φ => Finset.univ.filter fun v => (φ v).val = 1)
    (fun X => fun v => ((if v ∈ X then (1 : Fin 2) else 0) : Fin 2))
  · intro φ hφ
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hφ ⊢
    rw [GBisection_cost_sum E hE wt φ] at hφ
    have hcard : (Finset.univ.filter fun v => (φ v).val = 1).card ≤ n := by
      have := Finset.card_le_univ (Finset.univ.filter fun v => (φ v).val = 1)
      simpa using this
    have := GBisection_div_eq n a _ s _ hs hcard hφ.2
    exact ⟨this.2, this.1⟩
  · intro X hX
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hX ⊢
    refine ⟨fun j => ?_, ?_⟩
    · simp [GBisection_cost]
    · have h := GBisection_cost_sum E hE wt (fun v => ((if v ∈ X then (1 : Fin 2) else 0) : Fin 2))
      beta_reduce at h
      rw [h, GBisection_filter_ite X, hX.1, hX.2]
  · intro φ _
    funext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    apply Fin.ext
    have := (φ v).isLt
    split_ifs with h <;> simp_all <;> omega
  · intro X _
    exact GBisection_filter_ite X

/-! ### Transport and the other shape facts -/

theorem GBisection_costNu {n m : ℕ} (E : Fin m → Fin n × Fin n) :
    costNu (GBisection_shape E) = n + 1 := by
  unfold costNu
  simp [Fintype.card_pi, Nat.size_pow]

theorem GBisection_transport (S : Shape) (cost : Costs S) (ν β : ℕ) (f : Polynomial ℤ)
    (P : List (RInstr (CQG S))) (hν : costNu S = ν) (u : ZMod (2 ^ costNu S))
    (hu : algebraMap (ZMod (2 ^ costNu S)) (GalRing 2 (costNu S) f) u =
      rrun (costOracleG S cost (costNu S) β f) P 0) :
    ∃ u' : ZMod (2 ^ ν), algebraMap (ZMod (2 ^ ν)) (GalRing 2 ν f) u' =
      rrun (costOracleG S cost ν β f) P 0 ∧ u'.val = u.val := by
  subst hν
  exact ⟨u, hu, rfl⟩

theorem GBisection_gCost {n m W : ℕ} (E : Fin m → Fin n × Fin n) (hm : 0 < m)
    (P : List (RInstr (CQG (GBisection_shape E)))) :
    gCost (n + 1) (bisBeta n m W)
        (RingCSP.SpaceLogW.rMapQ (GBisection_g E ⟨0, hm⟩) P) =
      gCost (costNu (GBisection_shape E)) (costBeta (GBisection_shape E) ((n + 1) * W)) P := by
  rw [GBisection_costNu]
  unfold gCost
  rw [RingCSP.SpaceLogW.rBitCost_rMapQ]
  rfl

theorem GBisection_gSpace {n m W : ℕ} (E : Fin m → Fin n × Fin n) (hm : 0 < m)
    (P : List (RInstr (CQG (GBisection_shape E)))) :
    gSpace (n + 1) (bisBeta n m W)
        (RingCSP.SpaceLogW.rMapQ (GBisection_g E ⟨0, hm⟩) P) =
      gSpace (costNu (GBisection_shape E)) (costBeta (GBisection_shape E) ((n + 1) * W)) P := by
  rw [GBisection_costNu]
  unfold gSpace
  rw [RingCSP.SpaceLogW.rNumRegs_rMapQ]
  rfl

/-- The program of target `(n+1) a + s`, mapped to the queries of the bisection row. -/
def GBisection_A (A0 : (S : Shape) → (W a : ℕ) → List (RInstr (CQG S))) (n m : ℕ)
    (E : Fin m → Fin n × Fin n) (W a s : ℕ) : List (RInstr (WQG m)) :=
  if hm : 0 < m then
    RingCSP.SpaceLogW.rMapQ (GBisection_g E ⟨0, hm⟩) (A0 (GBisection_shape E) ((n + 1) * W) ((n + 1) * a + s))
  else []

theorem GBisection_n_le {n m : ℕ} (E : Fin m → Fin n × Fin n) (hcov : Covering E) :
    n ≤ 2 * m := by
  have hs : Function.Surjective
      (fun p : Fin m × Fin 2 => if p.2 = 0 then (E p.1).1 else (E p.1).2) := by
    intro v
    obtain ⟨j, hj | hj⟩ := hcov v
    · exact ⟨(j, 0), by simp [hj]⟩
    · exact ⟨(j, 1), by simp [hj]⟩
  have := Fintype.card_le_of_surjective _ hs
  simp at this
  omega

theorem GBisection_reduced {n m : ℕ} (E : Fin m → Fin n × Fin n) (hm : 0 < m) :
    (GBisection_shape E).Reduced := by
  refine ⟨show 0 < m + n by omega, fun j => Finset.insert_nonempty _ _, fun x => le_refl 2,
    fun x => ⟨Fin.natAdd m x, ?_⟩⟩
  show x ∈ ({(GBisection_P E (Fin.natAdd m x)).1, (GBisection_P E (Fin.natAdd m x)).2} :
    Finset (Fin n))
  rw [GBisection_P_natAdd]
  simp

theorem GBisection_cwidth {n m : ℕ} (E : Fin m → Fin n × Fin n) (j : Fin (m + n)) :
    (GBisection_shape E).cwidth j = (((GBisection_shape E).scope j).card : ℝ) := by
  unfold Shape.cwidth Shape.width
  simp [Real.logb_self_eq_one]

theorem GBisection_card_bounds {n m : ℕ} (E : Fin m → Fin n × Fin n) (j : Fin (m + n)) :
    (1 : ℝ) ≤ (((GBisection_shape E).scope j).card : ℝ) ∧
      (((GBisection_shape E).scope j).card : ℝ) ≤ 2 := by
  have h1 : 0 < ((GBisection_shape E).scope j).card :=
    Finset.card_pos.mpr (Finset.insert_nonempty _ _)
  have h2 : ((GBisection_shape E).scope j).card ≤ 2 := Finset.card_le_two
  constructor
  · exact_mod_cast h1
  · exact_mod_cast h2

theorem GBisection_totalWidth {n m : ℕ} (E : Fin m → Fin n × Fin n) (hn : n ≤ 2 * m) :
    (m : ℝ) ≤ (GBisection_shape E).totalWidth ∧ (GBisection_shape E).totalWidth ≤ 6 * m := by
  unfold Shape.totalWidth
  simp only [GBisection_cwidth]
  have hn' : (n : ℝ) ≤ 2 * m := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  constructor
  · have h1 : ∑ _j : Fin (m + n), (1 : ℝ) ≤
        ∑ j : Fin (m + n), (((GBisection_shape E).scope j).card : ℝ) :=
      Finset.sum_le_sum (fun j _ => (GBisection_card_bounds E j).1)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h1
    push_cast at h1
    linarith
  · have h1 : ∑ j : Fin (m + n), (((GBisection_shape E).scope j).card : ℝ) ≤
        ∑ _j : Fin (m + n), (2 : ℝ) :=
      Finset.sum_le_sum (fun j _ => (GBisection_card_bounds E j).2)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    push_cast at h1
    linarith

theorem GBisection_maxWidth {n m : ℕ} (E : Fin m → Fin n × Fin n) (hm : 0 < m) :
    0 < (GBisection_shape E).maxWidth ∧ (GBisection_shape E).maxWidth ≤ 2 := by
  unfold Shape.maxWidth
  haveI : Nonempty (Fin (m + n)) := ⟨⟨0, by omega⟩⟩
  have hbdd : BddAbove (Set.range fun j : Fin (m + n) => (GBisection_shape E).cwidth j) :=
    (Set.finite_range _).bddAbove
  constructor
  · have h := le_ciSup hbdd (⟨0, by omega⟩ : Fin (m + n))
    have h1 := (GBisection_card_bounds E (⟨0, by omega⟩ : Fin (m + n))).1
    rw [GBisection_cwidth] at h
    simp only at h
    linarith
  · apply ciSup_le
    intro j
    rw [GBisection_cwidth]
    exact (GBisection_card_bounds E j).2

theorem GBisection_Wb {n m W : ℕ} (hn : n ≤ 2 * m) (hW : 1 ≤ W) :
    (((n + 1) * W : ℕ) : ℝ) ≤ 6 * ((m : ℝ) + 1) * W := by
  have hn' : (n : ℝ) ≤ 2 * m := by exact_mod_cast hn
  have hW0 : (0 : ℝ) ≤ W := Nat.cast_nonneg W
  push_cast
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 6 * ((m : ℝ) + 1) - ((n : ℝ) + 1)) hW0]

theorem GBisection_mono_exp (c0 c1 x y : ℝ) (h0 : 0 ≤ c0) (hc : c0 ≤ c1) (hx : 1 ≤ x)
    (hy : 1 ≤ y) : c0 * x ^ c0 * y ^ c0 ≤ c1 * x ^ c1 * y ^ c1 := by
  have hx1 : x ^ c0 ≤ x ^ c1 := Real.rpow_le_rpow_of_exponent_le hx hc
  have hy1 : y ^ c0 ≤ y ^ c1 := Real.rpow_le_rpow_of_exponent_le hy hc
  have hx0 : 0 ≤ x ^ c0 := Real.rpow_nonneg (by linarith) _
  have hy0 : 0 ≤ y ^ c0 := Real.rpow_nonneg (by linarith) _
  have hx1' : 0 ≤ x ^ c1 := Real.rpow_nonneg (by linarith) _
  exact mul_le_mul (mul_le_mul hc hx1 hx0 (by linarith)) hy1 hy0
    (mul_nonneg (by linarith) hx1')

/-- The sum over the targets `(n+1) a + s` is at most the sum over all targets. -/
theorem GBisection_sum_le (G : ℕ → ℝ) (hG : ∀ T, 0 ≤ G T) (n m W : ℕ) (hW : 1 ≤ W) :
    ∑ a ∈ Finset.range (m * W + 1), ∑ s ∈ Finset.range (n + 1), G ((n + 1) * a + s) ≤
      ∑ T ∈ Finset.range ((m + n) * ((n + 1) * W) + 1), G T := by
  have hinj : Set.InjOn (fun p : ℕ × ℕ => (n + 1) * p.1 + p.2)
      ↑(Finset.range (m * W + 1) ×ˢ Finset.range (n + 1)) := by
    intro p hp q hq hpq
    simp only [Finset.coe_product, Set.mem_prod, Finset.coe_range, Set.mem_Iio] at hp hq
    have := GBisection_div_eq n q.1 p.1 q.2 p.2 (by omega) (by omega) hpq
    exact Prod.ext this.1 this.2
  have hsub : (Finset.range (m * W + 1) ×ˢ Finset.range (n + 1)).image
      (fun p : ℕ × ℕ => (n + 1) * p.1 + p.2) ⊆ Finset.range ((m + n) * ((n + 1) * W) + 1) := by
    intro T hT
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range] at hT
    obtain ⟨⟨a, s⟩, ⟨ha, hs⟩, rfl⟩ := hT
    simp only [Finset.mem_range]
    have h1 : (n + 1) * a ≤ (n + 1) * (m * W) := Nat.mul_le_mul_left _ (by omega)
    have h2 : n ≤ n * ((n + 1) * W) := by
      have hk : 1 ≤ (n + 1) * W := by nlinarith
      nlinarith
    have h3 : (m + n) * ((n + 1) * W) = (n + 1) * (m * W) + n * ((n + 1) * W) := by ring
    omega
  calc ∑ a ∈ Finset.range (m * W + 1), ∑ s ∈ Finset.range (n + 1), G ((n + 1) * a + s)
      = ∑ p ∈ Finset.range (m * W + 1) ×ˢ Finset.range (n + 1), G ((n + 1) * p.1 + p.2) :=
        (Finset.sum_product' _ _ _).symm
    _ = ∑ T ∈ (Finset.range (m * W + 1) ×ˢ Finset.range (n + 1)).image
          (fun p : ℕ × ℕ => (n + 1) * p.1 + p.2), G T :=
        (Finset.sum_image hinj).symm
    _ ≤ ∑ T ∈ Finset.range ((m + n) * ((n + 1) * W) + 1), G T :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun T _ _ => hG T)

theorem GBisection_T_le {n m W : ℕ} (hW : 1 ≤ W) (a s : ℕ) (ha : a ≤ m * W) (hs : s ≤ n) :
    (n + 1) * a + s ≤ (m + n) * ((n + 1) * W) := by
  have h1 : (n + 1) * a ≤ (n + 1) * (m * W) := Nat.mul_le_mul_left _ ha
  have h2 : n ≤ n * ((n + 1) * W) := by
    have hk : 1 ≤ (n + 1) * W := by nlinarith
    nlinarith
  have h3 : (m + n) * ((n + 1) * W) = (n + 1) * (m * W) + n * ((n + 1) * W) := by ring
  omega

/-! ### The row -/

/-- Row (G): Minimum and Maximum Bisection with edge weights. -/
theorem tabGBisectionLogW : TabGBisectionLogW := by
  obtain ⟨c0, hc0, A0, hA0⟩ := RingCSP.SpaceLogW.corGenfunCostsLogW
  obtain ⟨C, hC1, hT⟩ := gRow_time 6 2 (by norm_num) (by norm_num)
  obtain ⟨cS, hcS, hSp⟩ := gRow_space 6 (by norm_num) (max c0 1) (le_max_right _ _)
  have hc1 : (1 : ℝ) ≤ max c0 1 := le_max_right _ _
  have hcS1 : (1 : ℝ) ≤ cS := le_trans hc1 hcS
  have hC0 : 0 < C := by linarith
  refine ⟨max (C * c0) cS, lt_of_lt_of_le (mul_pos hC0 hc0) (le_max_left _ _),
    GBisection_A A0, ?_⟩
  intro n m E W hm hW hE hcov
  have hm0 : 0 < m := hm
  have hn := GBisection_n_le E hcov
  have hred := GBisection_reduced E hm0
  have hW' : 1 ≤ (n + 1) * W := by nlinarith
  have hcost_bound : ∀ (wt : Fin m → ℕ), (∀ j, wt j ≤ W) →
      ∀ j y b, GBisection_cost E wt j y = some b → b ≤ (n + 1) * W := by
    intro wt hwt j y b hb
    unfold GBisection_cost at hb
    have hb' := Option.some.inj hb
    rw [← hb']
    split_ifs with h1 h2
    · have : (y ⟨(GBisection_P E j).1, GBisection_mem1 E j⟩).val < 2 :=
        (y ⟨(GBisection_P E j).1, GBisection_mem1 E j⟩).isLt
      omega
    · omega
    · unfold GBisection_wt
      split_ifs with h
      · exact Nat.mul_le_mul_left _ (hwt _)
      · exact Nat.zero_le _
  have hL := GBisection_totalWidth E hn
  have hB := GBisection_maxWidth E hm0
  have hWb := GBisection_Wb hn hW
  refine ⟨?_, ?_, ?_⟩
  · intro wt hwt f hf a s ha hs
    obtain ⟨u, hu1, hu2⟩ := (hA0 (GBisection_shape E) hred ((n + 1) * W) hW').1
      (GBisection_cost E wt) (hcost_bound wt hwt) f hf ((n + 1) * a + s)
      (GBisection_T_le hW a s ha hs)
    obtain ⟨u', hu1', hu2'⟩ := GBisection_transport (GBisection_shape E) (GBisection_cost E wt)
      (n + 1) (costBeta (GBisection_shape E) ((n + 1) * W)) f _ (GBisection_costNu E) u hu1
    refine ⟨u', ?_, ?_⟩
    · unfold GBisection_A
      rw [dif_pos hm0, RingCSP.SpaceLogW.rrun_rMapQ, hu1']
      congr 1
      funext q
      exact (GBisection_oracle E hE ⟨0, hm0⟩ wt (n + 1) (costBeta (GBisection_shape E) ((n + 1) * W))
        f q).symm
    · rw [hu2', hu2, GBisection_costCount E hE wt a s hs]
  · -- time
    have hPh := (hA0 (GBisection_shape E) hred ((n + 1) * W) hW').2.1
    have hT' := hT c0 hc0.le (GBisection_shape E).totalWidth (GBisection_shape E).maxWidth m W
      ((n + 1) * W) hm hW hL.1 hL.2 hB.1 hB.2 hWb
    have hsum := GBisection_sum_le (fun T => ((gCost (costNu (GBisection_shape E))
        (costBeta (GBisection_shape E) ((n + 1) * W)) (A0 (GBisection_shape E) ((n + 1) * W) T) :
        ℕ) : ℝ)) (fun T => Nat.cast_nonneg _) n m W hW
    have hrw : ∑ a ∈ Finset.range (m * W + 1), ∑ s ∈ Finset.range (n + 1),
        ((gCost (n + 1) (bisBeta n m W) (GBisection_A A0 n m E W a s) : ℕ) : ℝ) =
        ∑ a ∈ Finset.range (m * W + 1), ∑ s ∈ Finset.range (n + 1),
          ((gCost (costNu (GBisection_shape E)) (costBeta (GBisection_shape E) ((n + 1) * W))
            (A0 (GBisection_shape E) ((n + 1) * W) ((n + 1) * a + s)) : ℕ) : ℝ) := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro s _
      unfold GBisection_A
      rw [dif_pos hm0, GBisection_gCost E hm0]
    rw [hrw]
    calc _ ≤ _ := hsum
      _ ≤ _ := hPh
      _ ≤ _ := hT'
      _ ≤ gBound (max (C * c0) cS) m W := gBound_mono_c (le_max_left _ _) m W
  · -- space
    intro a s ha hs
    have hT2 := GBisection_T_le hW a s ha hs
    have hsp := (hA0 (GBisection_shape E) hred ((n + 1) * W) hW').2.2 ((n + 1) * a + s) hT2
    have hL0 : 0 ≤ (GBisection_shape E).totalWidth := le_trans (Nat.cast_nonneg m) hL.1
    unfold GBisection_A
    rw [dif_pos hm0, GBisection_gSpace E hm0]
    have hx2 : (2 : ℝ) ≤ (((n + 1) * W : ℕ) : ℝ) + 2 := by
      have := (Nat.cast_nonneg ((n + 1) * W) : (0 : ℝ) ≤ _)
      linarith
    calc _ ≤ _ := hsp
      _ ≤ max c0 1 * ((GBisection_shape E).totalWidth + 1) ^ max c0 1 *
            (Real.logb 2 ((((n + 1) * W : ℕ) : ℝ) + 2)) ^ max c0 1 :=
          GBisection_mono_exp c0 (max c0 1) _ _ hc0.le (le_max_left _ _) (by linarith)
            (GArith_logb_ge_one hx2)
      _ ≤ gSpaceB cS m W := hSp _ m W _ hW hL0 hL.2 hWb
      _ ≤ gSpaceB (max (C * c0) cS) m W := gSpaceB_mono_c hcS1 (le_max_right _ _) m W

end RingCSP.SpaceLogW2
