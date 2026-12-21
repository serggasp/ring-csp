module

public import RingCSP.SpaceLogW2.GArith
public import RingCSP.SpaceLogW.GenfunCostsLogW
public import RingCSP.SpaceLogW.RHom

@[expose] public section

namespace RingCSP.SpaceLogW2

open RingCSPSpec RingCSPSpecSpace RingCSPSpecSpace2 RingCSPSpecSpaceLogW RingCSPSpecSpaceLogW2

/-- The Max-Cut shape: `n` vertices with domain `2`, one constraint per edge with scope `{u, v}`. -/
abbrev GMaxCut_shape (n m : ℕ) (E : Fin m → Fin n × Fin n) : Shape where
  n := n
  m := m
  dom := fun _ => 2
  dom_pos := fun _ => by norm_num
  scope := fun j => {(E j).1, (E j).2}

theorem GMaxCut_mem_fst (n m : ℕ) (E : Fin m → Fin n × Fin n) (j : Fin m) :
    (E j).1 ∈ (GMaxCut_shape n m E).scope j :=
  Finset.mem_insert_self _ _

theorem GMaxCut_mem_snd (n m : ℕ) (E : Fin m → Fin n × Fin n) (j : Fin m) :
    (E j).2 ∈ (GMaxCut_shape n m E).scope j :=
  Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

/-- The cost of constraint `j`: its weight if the two ends of the edge get different values. -/
def GMaxCut_cost (n m : ℕ) (E : Fin m → Fin n × Fin n) (wt : Fin m → ℕ) :
    Costs (GMaxCut_shape n m E) := fun j y =>
  some (if (y ⟨(E j).1, GMaxCut_mem_fst n m E j⟩).val = (y ⟨(E j).2, GMaxCut_mem_snd n m E j⟩).val
    then 0 else wt j)

/-- The query map: a constraint query `(j, y)` becomes `(j, [y u ≠ y v])`. -/
def GMaxCut_q (n m : ℕ) (E : Fin m → Fin n × Fin n) :
    CQG (GMaxCut_shape n m E) → WQG m
  | (none, p) => (none, p)
  | (some ⟨j, y⟩, p) =>
    (some (j, decide ((y ⟨(E j).1, GMaxCut_mem_fst n m E j⟩).val ≠
      (y ⟨(E j).2, GMaxCut_mem_snd n m E j⟩).val)), p)

theorem GMaxCut_reduced (n m : ℕ) (E : Fin m → Fin n × Fin n) (hm : 1 ≤ m)
    (hcov : Covering E) : (GMaxCut_shape n m E).Reduced := by
  refine ⟨hm, fun c => ⟨(E c).1, GMaxCut_mem_fst n m E c⟩, fun _ => le_rfl, fun x => ?_⟩
  obtain ⟨j, hj | hj⟩ := hcov x
  · exact ⟨j, by rw [← hj]; exact GMaxCut_mem_fst n m E j⟩
  · exact ⟨j, by rw [← hj]; exact GMaxCut_mem_snd n m E j⟩

theorem GMaxCut_nu (n m : ℕ) (E : Fin m → Fin n × Fin n) :
    costNu (GMaxCut_shape n m E) = n + 1 := by
  unfold costNu
  rw [RingCSP.card_fullAssign]
  simp [GMaxCut_shape, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.size_pow]

theorem GMaxCut_cost_le (n m : ℕ) (E : Fin m → Fin n × Fin n) (wt : Fin m → ℕ) (W : ℕ)
    (hwt : ∀ j, wt j ≤ W) :
    ∀ (j : Fin (GMaxCut_shape n m E).m) (y : (GMaxCut_shape n m E).Assign ((GMaxCut_shape n m E).scope j))
      (b : ℕ), GMaxCut_cost n m E wt j y = some b → b ≤ W := by
  intro j y b h
  unfold GMaxCut_cost at h
  simp only [Option.some.injEq] at h
  split_ifs at h
  · omega
  · rw [← h]; exact hwt j

theorem GMaxCut_cwidth (n m : ℕ) (E : Fin m → Fin n × Fin n) (hE : ∀ j, (E j).1 ≠ (E j).2)
    (j : Fin m) : (GMaxCut_shape n m E).cwidth j = 2 := by
  have h2 : Real.logb 2 2 = 1 := Real.logb_self_eq_one (by norm_num)
  unfold Shape.cwidth
  rw [show (GMaxCut_shape n m E).scope j = {(E j).1, (E j).2} from rfl,
    Finset.sum_pair (hE j)]
  simp [Shape.width]
  norm_num

theorem GMaxCut_totalWidth (n m : ℕ) (E : Fin m → Fin n × Fin n) (hE : ∀ j, (E j).1 ≠ (E j).2) :
    (GMaxCut_shape n m E).totalWidth = 2 * (m : ℝ) := by
  unfold Shape.totalWidth
  simp only [GMaxCut_cwidth n m E hE, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

theorem GMaxCut_maxWidth (n m : ℕ) (E : Fin m → Fin n × Fin n) (hE : ∀ j, (E j).1 ≠ (E j).2)
    (hm : 1 ≤ m) : (GMaxCut_shape n m E).maxWidth = 2 := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  unfold Shape.maxWidth
  simp only [GMaxCut_cwidth n m E hE]
  exact ciSup_const

theorem GMaxCut_gCost_map {Q Q' : Type} (g : Q → Q') (ν β : ℕ) (P : List (RInstr Q)) :
    gCost ν β (RingCSP.SpaceLogW.rMapQ g P) = gCost ν β P := by
  unfold gCost
  rw [RingCSP.SpaceLogW.rBitCost_rMapQ]

theorem GMaxCut_gSpace_map {Q Q' : Type} (g : Q → Q') (ν β : ℕ) (P : List (RInstr Q)) :
    gSpace ν β (RingCSP.SpaceLogW.rMapQ g P) = gSpace ν β P := by
  unfold gSpace
  rw [RingCSP.SpaceLogW.rNumRegs_rMapQ]

theorem GMaxCut_oracle (n m : ℕ) (E : Fin m → Fin n × Fin n) (wt : Fin m → ℕ) (ν β : ℕ)
    (f : Polynomial ℤ) :
    (fun q => wOracleG wt ν β f (GMaxCut_q n m E q)) =
      costOracleG (GMaxCut_shape n m E) (GMaxCut_cost n m E wt) ν β f := by
  funext q
  rcases q with ⟨_ | ⟨j, y⟩, p⟩
  · rfl
  · simp only [GMaxCut_q, costOracleG, wOracleG, GMaxCut_cost]
    by_cases h : (y ⟨(E j).1, GMaxCut_mem_fst n m E j⟩).val =
        (y ⟨(E j).2, GMaxCut_mem_snd n m E j⟩).val
    · simp [h]
    · simp [h]

theorem GMaxCut_run (n m : ℕ) (E : Fin m → Fin n × Fin n) (wt : Fin m → ℕ) (ν β : ℕ)
    (f : Polynomial ℤ) (P : List (RInstr (CQG (GMaxCut_shape n m E)))) (d : ℕ) :
    rrun (wOracleG wt ν β f) (RingCSP.SpaceLogW.rMapQ (GMaxCut_q n m E) P) d =
      rrun (costOracleG (GMaxCut_shape n m E) (GMaxCut_cost n m E wt) ν β f) P d := by
  rw [RingCSP.SpaceLogW.rrun_rMapQ]
  exact congrArg (fun F => rrun F P d) (GMaxCut_oracle n m E wt ν β f)

theorem GMaxCut_iff (a b : ℕ) (ha : a < 2) (hb : b < 2) : a = b ↔ (a = 1 ↔ b = 1) := by
  constructor <;> intro h <;> omega

/-- The sum of the costs of an assignment is the cut weight of its set of ones. -/
theorem GMaxCut_sum (n m : ℕ) (E : Fin m → Fin n × Fin n) (wt : Fin m → ℕ)
    (φ : (GMaxCut_shape n m E).FullAssign) :
    ∑ j, (GMaxCut_cost n m E wt j (fun x => φ x)).getD 0 =
      cutW E wt (Finset.univ.filter fun x => ((φ x : Fin 2) : ℕ) = 1) := by
  classical
  unfold cutW
  apply Finset.sum_congr rfl
  intro j _
  simp only [GMaxCut_cost, Option.getD_some, Finset.mem_filter, Finset.mem_univ, true_and,
    decide_eq_decide]
  have h1 : ((φ (E j).1 : Fin 2) : ℕ) < 2 := (φ (E j).1).isLt
  have h2 : ((φ (E j).2 : Fin 2) : ℕ) < 2 := (φ (E j).2).isLt
  simp only [GMaxCut_iff _ _ h1 h2]

theorem GMaxCut_card (n m : ℕ) (E : Fin m → Fin n × Fin n) (wt : Fin m → ℕ) (a : ℕ) :
    costCount (GMaxCut_shape n m E) (GMaxCut_cost n m E wt) a = cutCount E wt a := by
  classical
  unfold costCount cutCount
  refine Finset.card_nbij' (fun φ => Finset.univ.filter fun x => ((φ x : Fin 2) : ℕ) = 1)
    (fun X x => (if x ∈ X then 1 else 0 : Fin 2)) ?_ ?_ ?_ ?_
  · intro φ hφ
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hφ ⊢
    rw [← GMaxCut_sum n m E wt φ]
    exact hφ.2
  · intro X hX
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hX ⊢
    refine ⟨fun j => by simp [GMaxCut_cost], ?_⟩
    have hinv : Finset.univ.filter (fun x : Fin n => ((if x ∈ X then 1 else 0 : Fin 2) : ℕ) = 1) = X := by
      ext x
      by_cases h : x ∈ X <;> simp [h]
    have h2 := GMaxCut_sum n m E wt (fun x => (if x ∈ X then 1 else 0 : Fin 2))
    simp only [hinv] at h2
    exact h2.trans hX
  · intro φ _
    funext x
    apply Fin.ext
    have hlt : ((φ x : Fin 2) : ℕ) < 2 := (φ x).isLt
    by_cases h : ((φ x : Fin 2) : ℕ) = 1
    · simp [h]
    · simp [h]
      omega
  · intro X _
    ext x
    by_cases h : x ∈ X <;> simp [h]

theorem GMaxCut_space_mono {c₀ c₁ X Y : ℝ} (h0 : 0 ≤ c₀) (h : c₀ ≤ c₁) (hX : 1 ≤ X)
    (hY : 1 ≤ Y) : c₀ * X ^ c₀ * Y ^ c₀ ≤ c₁ * X ^ c₁ * Y ^ c₁ := by
  have h1 : X ^ c₀ ≤ X ^ c₁ := Real.rpow_le_rpow_of_exponent_le hX h
  have h2 : Y ^ c₀ ≤ Y ^ c₁ := Real.rpow_le_rpow_of_exponent_le hY h
  have hX0 : 0 ≤ X ^ c₀ := Real.rpow_nonneg (by linarith) _
  have hY0 : 0 ≤ Y ^ c₀ := Real.rpow_nonneg (by linarith) _
  have hc1 : 0 ≤ c₁ := le_trans h0 h
  have hXc : 0 ≤ c₁ * X ^ c₁ := mul_nonneg hc1 (Real.rpow_nonneg (by linarith) _)
  exact mul_le_mul (mul_le_mul h h1 hX0 hc1) h2 hY0 hXc

/-- Row (G): Max-Cut with edge weights. -/
theorem tabGMaxCutLogW : TabGMaxCutLogW := by
  obtain ⟨c₀, hc₀, A₀, hA⟩ := RingCSP.SpaceLogW.corGenfunCostsLogW
  obtain ⟨C, _hC1, hCt⟩ := gRow_time 2 2 (by norm_num) (by norm_num)
  obtain ⟨c', hc'1, hcs⟩ := gRow_space 2 (by norm_num) (max c₀ 1) (le_max_right _ _)
  refine ⟨max (C * c₀) c', lt_of_lt_of_le (mul_pos (by linarith) hc₀) (le_max_left _ _),
    fun n m E W a => RingCSP.SpaceLogW.rMapQ (GMaxCut_q n m E) (A₀ (GMaxCut_shape n m E) W a), ?_⟩
  intro n m E W hm hW hE hcov
  have hred := GMaxCut_reduced n m E hm hcov
  have hcostNu := GMaxCut_nu n m E
  obtain ⟨hcorr, htime, hspace⟩ := hA _ hred W hW
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hW0 : (0 : ℝ) ≤ W := Nat.cast_nonneg W
  refine ⟨?_, ?_, ?_⟩
  · intro wt hwt f hf a ha
    have key : ∀ ν : ℕ, costNu (GMaxCut_shape n m E) = ν → ∃ u : ZMod (2 ^ ν),
        algebraMap (ZMod (2 ^ ν)) (GalRing 2 ν f) u =
          rrun (costOracleG (GMaxCut_shape n m E) (GMaxCut_cost n m E wt) ν
            (costBeta (GMaxCut_shape n m E) W) f) (A₀ (GMaxCut_shape n m E) W a) 0 ∧
        u.val = costCount (GMaxCut_shape n m E) (GMaxCut_cost n m E wt) a := by
      intro ν hν
      subst hν
      exact hcorr (GMaxCut_cost n m E wt) (GMaxCut_cost_le n m E wt W hwt) f hf a ha
    obtain ⟨u, hu1, hu2⟩ := key (n + 1) hcostNu
    refine ⟨u, ?_, ?_⟩
    · rw [GMaxCut_run]
      exact hu1
    · rw [hu2, GMaxCut_card]
  · have hsum : ∀ a, gCost (n + 1) (betaFor 1 (m * W))
        (RingCSP.SpaceLogW.rMapQ (GMaxCut_q n m E) (A₀ (GMaxCut_shape n m E) W a)) =
        gCost (costNu (GMaxCut_shape n m E)) (costBeta (GMaxCut_shape n m E) W)
          (A₀ (GMaxCut_shape n m E) W a) := by
      intro a
      rw [GMaxCut_gCost_map, hcostNu]
      rfl
    have hsumEq : (∑ a ∈ Finset.range (m * W + 1),
        ((gCost (n + 1) (betaFor 1 (m * W))
          (RingCSP.SpaceLogW.rMapQ (GMaxCut_q n m E) (A₀ (GMaxCut_shape n m E) W a)) : ℕ) : ℝ)) =
        ∑ a ∈ Finset.range (m * W + 1),
          ((gCost (costNu (GMaxCut_shape n m E)) (costBeta (GMaxCut_shape n m E) W)
            (A₀ (GMaxCut_shape n m E) W a) : ℕ) : ℝ) :=
      Finset.sum_congr rfl (fun a _ => by rw [hsum a])
    have hmL : (m : ℝ) ≤ 2 * (m : ℝ) := by linarith
    have hWle : (W : ℝ) ≤ 2 * ((m : ℝ) + 1) * W := by nlinarith
    have hT := hCt c₀ hc₀.le (2 * (m : ℝ)) 2 m W W hm hW hmL (le_refl _) (by norm_num)
      (le_refl _) hWle
    rw [hsumEq]
    refine le_trans htime ?_
    rw [GMaxCut_totalWidth n m E hE, GMaxCut_maxWidth n m E hE hm]
    exact le_trans hT (gBound_mono_c (le_max_left _ _) m W)
  · intro a ha
    have e : gSpace (n + 1) (betaFor 1 (m * W))
        (RingCSP.SpaceLogW.rMapQ (GMaxCut_q n m E) (A₀ (GMaxCut_shape n m E) W a)) =
        gSpace (costNu (GMaxCut_shape n m E)) (costBeta (GMaxCut_shape n m E) W)
          (A₀ (GMaxCut_shape n m E) W a) := by
      rw [GMaxCut_gSpace_map, hcostNu]
      rfl
    rw [e]
    have h1 := hspace a ha
    rw [GMaxCut_totalWidth n m E hE] at h1
    have hX : (1 : ℝ) ≤ 2 * (m : ℝ) + 1 := by linarith
    have hY : (1 : ℝ) ≤ Real.logb 2 ((W : ℝ) + 2) :=
      GArith_logb_ge_one (by linarith)
    have hL := hcs (2 * (m : ℝ)) m W W hW (by positivity) (le_refl _) (by nlinarith)
    exact le_trans (le_trans h1 (GMaxCut_space_mono hc₀.le (le_max_left _ _) hX hY))
      (le_trans hL (gSpaceB_mono_c (le_trans (le_max_right c₀ 1) hc'1) (le_max_right _ _) m W))

end RingCSP.SpaceLogW2
