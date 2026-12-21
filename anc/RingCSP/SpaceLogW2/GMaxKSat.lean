module

public import RingCSP.SpaceLogW2.GArith
public import RingCSP.SpaceLogW.GenfunCostsLogW
public import RingCSP.SpaceLogW.RHom

@[expose] public section

namespace RingCSP.SpaceLogW2

open RingCSPSpec RingCSPSpecSpace RingCSPSpecSpace2 RingCSPSpecSpaceLogW RingCSPSpecSpaceLogW2

/-- The Max-`k`-SAT shape: `n` Boolean variables, one constraint per clause, with scope the
variables of the clause. -/
abbrev GMaxKSat_shape (n m : ℕ) (F : Fin m → List (Fin n × Bool)) : Shape where
  n := n
  m := m
  dom := fun _ => 2
  dom_pos := fun _ => by norm_num
  scope := fun j => ((F j).map Prod.fst).toFinset

theorem GMaxKSat_mem {n m : ℕ} (F : Fin m → List (Fin n × Bool)) (j : Fin m) (l : Fin n × Bool)
    (hl : l ∈ F j) : l.1 ∈ (GMaxKSat_shape n m F).scope j :=
  List.mem_toFinset.mpr (List.mem_map_of_mem hl)

/-- The value of literal `l` under `y` (false if its variable is outside the scope). -/
def GMaxKSat_lit {n m : ℕ} (F : Fin m → List (Fin n × Bool)) (j : Fin m)
    (y : (GMaxKSat_shape n m F).Assign ((GMaxKSat_shape n m F).scope j)) (l : Fin n × Bool) :
    Bool :=
  if h : l.1 ∈ (GMaxKSat_shape n m F).scope j then
    decide ((y ⟨l.1, h⟩).val = if l.2 then 1 else 0)
  else false

/-- Clause `j` is satisfied by `y`. -/
def GMaxKSat_sat {n m : ℕ} (F : Fin m → List (Fin n × Bool)) (j : Fin m)
    (y : (GMaxKSat_shape n m F).Assign ((GMaxKSat_shape n m F).scope j)) : Bool :=
  (F j).any (fun l => GMaxKSat_lit F j y l)

/-- The cost of clause `j`: its weight if it is satisfied, `0` otherwise. -/
def GMaxKSat_cost {n m : ℕ} (F : Fin m → List (Fin n × Bool)) (wt : Fin m → ℕ) :
    Costs (GMaxKSat_shape n m F) :=
  fun j y => some (if GMaxKSat_sat F j y then wt j else 0)

/-- The query map: a constraint query `(j, y)` becomes `(j, sat_j(y))`. -/
def GMaxKSat_q {n m : ℕ} (F : Fin m → List (Fin n × Bool)) :
    CQG (GMaxKSat_shape n m F) → WQG m
  | (none, p) => (none, p)
  | (some ⟨j, y⟩, p) => (some (j, GMaxKSat_sat F j y), p)

theorem GMaxKSat_reduced {n m : ℕ} (F : Fin m → List (Fin n × Bool)) (hm : 1 ≤ m)
    (hne : ∀ j, F j ≠ []) (hcov : ∀ x, ∃ j, ∃ l ∈ F j, l.1 = x) :
    (GMaxKSat_shape n m F).Reduced := by
  refine ⟨hm, fun j => ?_, fun _ => le_rfl, fun x => ?_⟩
  · obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil _ (hne j)
    exact ⟨l.1, GMaxKSat_mem F j l hl⟩
  · obtain ⟨j, l, hl, rfl⟩ := hcov x
    exact ⟨j, GMaxKSat_mem F j l hl⟩

theorem GMaxKSat_card_le {n m : ℕ} (F : Fin m → List (Fin n × Bool)) (k : ℕ)
    (hlen : ∀ j, (F j).length ≤ k) (j : Fin m) :
    ((GMaxKSat_shape n m F).scope j).card ≤ k :=
  (List.toFinset_card_le _).trans (by simpa using hlen j)

theorem GMaxKSat_card_pos {n m : ℕ} (F : Fin m → List (Fin n × Bool)) (hne : ∀ j, F j ≠ [])
    (j : Fin m) : 0 < ((GMaxKSat_shape n m F).scope j).card := by
  obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil _ (hne j)
  exact Finset.card_pos.mpr ⟨l.1, GMaxKSat_mem F j l hl⟩

theorem GMaxKSat_cwidth {n m : ℕ} (F : Fin m → List (Fin n × Bool)) (j : Fin m) :
    (GMaxKSat_shape n m F).cwidth j = (((GMaxKSat_shape n m F).scope j).card : ℝ) := by
  have h2 : Real.logb 2 ((2 : ℕ) : ℝ) = 1 := by
    rw [Nat.cast_ofNat]
    exact Real.logb_self_eq_one (by norm_num)
  unfold Shape.cwidth Shape.width
  simp [GMaxKSat_shape]

theorem GMaxKSat_totalWidth {n m : ℕ} (F : Fin m → List (Fin n × Bool)) (k : ℕ)
    (hne : ∀ j, F j ≠ []) (hlen : ∀ j, (F j).length ≤ k) :
    (m : ℝ) ≤ (GMaxKSat_shape n m F).totalWidth ∧
      (GMaxKSat_shape n m F).totalWidth ≤ (k : ℝ) * (m : ℝ) := by
  unfold Shape.totalWidth
  simp only [GMaxKSat_cwidth]
  constructor
  · calc (m : ℝ) = ∑ _j : Fin m, (1 : ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum (fun j _ => by
          exact_mod_cast GMaxKSat_card_pos F hne j)
  · calc _ ≤ ∑ _j : Fin m, (k : ℝ) := Finset.sum_le_sum (fun j _ => by
          exact_mod_cast GMaxKSat_card_le F k hlen j)
      _ = (k : ℝ) * (m : ℝ) := by simp [mul_comm]

theorem GMaxKSat_maxWidth {n m : ℕ} (F : Fin m → List (Fin n × Bool)) (k : ℕ) (hm : 1 ≤ m)
    (hne : ∀ j, F j ≠ []) (hlen : ∀ j, (F j).length ≤ k) :
    0 < (GMaxKSat_shape n m F).maxWidth ∧ (GMaxKSat_shape n m F).maxWidth ≤ (k : ℝ) := by
  have hbdd : BddAbove (Set.range (GMaxKSat_shape n m F).cwidth) :=
    (Set.finite_range _).bddAbove
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  constructor
  · have h := le_ciSup hbdd (⟨0, hm⟩ : Fin m)
    have h1 : (1 : ℝ) ≤ (GMaxKSat_shape n m F).cwidth ⟨0, hm⟩ := by
      rw [GMaxKSat_cwidth]
      exact_mod_cast GMaxKSat_card_pos F hne ⟨0, hm⟩
    unfold Shape.maxWidth
    linarith
  · unfold Shape.maxWidth
    apply ciSup_le
    intro j
    rw [GMaxKSat_cwidth]
    exact_mod_cast GMaxKSat_card_le F k hlen j

theorem GMaxKSat_cost_le {n m : ℕ} (F : Fin m → List (Fin n × Bool)) (wt : Fin m → ℕ) (W : ℕ)
    (hwt : ∀ j, wt j ≤ W) :
    ∀ (j : Fin (GMaxKSat_shape n m F).m)
      (y : (GMaxKSat_shape n m F).Assign ((GMaxKSat_shape n m F).scope j)) (b : ℕ),
      GMaxKSat_cost F wt j y = some b → b ≤ W := by
  intro j y b h
  unfold GMaxKSat_cost at h
  simp only [Option.some.injEq] at h
  have := hwt j
  split_ifs at h <;> omega

theorem GMaxKSat_gCost_map {Q Q' : Type} (g : Q → Q') (ν β : ℕ) (P : List (RInstr Q)) :
    gCost ν β (RingCSP.SpaceLogW.rMapQ g P) = gCost ν β P := by
  unfold gCost
  rw [RingCSP.SpaceLogW.rBitCost_rMapQ]

theorem GMaxKSat_gSpace_map {Q Q' : Type} (g : Q → Q') (ν β : ℕ) (P : List (RInstr Q)) :
    gSpace ν β (RingCSP.SpaceLogW.rMapQ g P) = gSpace ν β P := by
  unfold gSpace
  rw [RingCSP.SpaceLogW.rNumRegs_rMapQ]

theorem GMaxKSat_oracle {n m : ℕ} (F : Fin m → List (Fin n × Bool)) (wt : Fin m → ℕ) (ν β : ℕ)
    (f : Polynomial ℤ) :
    (fun q => wOracleG wt ν β f (GMaxKSat_q F q)) =
      costOracleG (GMaxKSat_shape n m F) (GMaxKSat_cost F wt) ν β f := by
  funext q
  rcases q with ⟨_ | ⟨j, y⟩, p⟩
  · rfl
  · simp only [GMaxKSat_q, costOracleG, wOracleG, GMaxKSat_cost]

theorem GMaxKSat_run {n m : ℕ} (F : Fin m → List (Fin n × Bool)) (wt : Fin m → ℕ) (ν β : ℕ)
    (f : Polynomial ℤ) (P : List (RInstr (CQG (GMaxKSat_shape n m F)))) (d : ℕ) :
    rrun (wOracleG wt ν β f) (RingCSP.SpaceLogW.rMapQ (GMaxKSat_q F) P) d =
      rrun (costOracleG (GMaxKSat_shape n m F) (GMaxKSat_cost F wt) ν β f) P d := by
  rw [RingCSP.SpaceLogW.rrun_rMapQ]
  exact congrArg (fun G => rrun G P d) (GMaxKSat_oracle F wt ν β f)

theorem GMaxKSat_any_congr {α : Type} (L : List α) (p q : α → Bool)
    (h : ∀ x ∈ L, p x = q x) : L.any p = L.any q := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    simp only [List.any_cons]
    rw [h a (by simp), ih (fun x hx => h x (by simp [hx]))]

theorem GMaxKSat_lit_full {n m : ℕ} (F : Fin m → List (Fin n × Bool)) (j : Fin m)
    (φ : (GMaxKSat_shape n m F).FullAssign) (l : Fin n × Bool) (hl : l ∈ F j) :
    GMaxKSat_lit F j (fun x => φ x) l = decide (((φ l.1 : Fin 2) : ℕ) = if l.2 then 1 else 0) := by
  unfold GMaxKSat_lit
  rw [dif_pos (GMaxKSat_mem F j l hl)]

theorem GMaxKSat_pt (v : ℕ) (hv : v < 2) (c : Bool) :
    decide (v = if c then 1 else 0) = (decide (v = 1) == c) := by
  cases c <;> interval_cases v <;> decide

theorem GMaxKSat_sum {n m : ℕ} (F : Fin m → List (Fin n × Bool)) (wt : Fin m → ℕ)
    (φ : (GMaxKSat_shape n m F).FullAssign) :
    ∑ j, (GMaxKSat_cost F wt j (fun x => φ x)).getD 0 =
      satW F wt (fun x => decide (((φ x : Fin 2) : ℕ) = 1)) := by
  unfold satW
  apply Finset.sum_congr rfl
  intro j _
  have hany : (F j).any (fun l => GMaxKSat_lit F j (fun x => φ x) l) =
      (F j).any (fun l => (decide (((φ l.1 : Fin 2) : ℕ) = 1)) == l.2) := by
    apply GMaxKSat_any_congr
    intro l hl
    rw [GMaxKSat_lit_full F j φ l hl]
    exact GMaxKSat_pt _ (φ l.1).isLt l.2
  unfold GMaxKSat_cost GMaxKSat_sat
  simp only [Option.getD_some]
  rw [hany]

theorem GMaxKSat_card {n m : ℕ} (F : Fin m → List (Fin n × Bool)) (wt : Fin m → ℕ) (a : ℕ) :
    costCount (GMaxKSat_shape n m F) (GMaxKSat_cost F wt) a = satCount F wt a := by
  classical
  have hnone : ∀ (φ : (GMaxKSat_shape n m F).FullAssign) (j : Fin m),
      GMaxKSat_cost F wt j (fun x => φ x) ≠ none := by
    intro φ j
    unfold GMaxKSat_cost
    simp
  unfold costCount satCount
  refine Finset.card_nbij' (fun φ => fun x => decide (((φ x : Fin 2) : ℕ) = 1))
    (fun b x => (if b x then 1 else 0 : Fin 2)) ?_ ?_ ?_ ?_
  · intro φ hφ
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hφ ⊢
    rw [← GMaxKSat_sum F wt φ]
    exact hφ.2
  · intro b hb
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    refine ⟨fun j => hnone (fun x => if b x then 1 else 0) j, ?_⟩
    have hb' : (fun x => decide ((((if b x then 1 else 0 : Fin 2)) : ℕ) = 1)) = b := by
      funext x
      by_cases h : b x <;> simp [h]
    have h2 := GMaxKSat_sum F wt (fun x => if b x then 1 else 0)
    beta_reduce at h2
    rw [hb'] at h2
    exact h2.trans hb
  · intro φ _
    funext x
    apply Fin.ext
    have hlt : ((φ x : Fin 2) : ℕ) < 2 := (φ x).isLt
    by_cases h : ((φ x : Fin 2) : ℕ) = 1
    · simp [h]
    · simp [h]
      omega
  · intro b _
    funext x
    by_cases h : b x <;> simp [h]

theorem GMaxKSat_space_mono {c₀ c₁ X Y : ℝ} (h0 : 0 ≤ c₀) (h : c₀ ≤ c₁) (hX : 1 ≤ X)
    (hY : 1 ≤ Y) : c₀ * X ^ c₀ * Y ^ c₀ ≤ c₁ * X ^ c₁ * Y ^ c₁ := by
  have h1 : X ^ c₀ ≤ X ^ c₁ := Real.rpow_le_rpow_of_exponent_le hX h
  have h2 : Y ^ c₀ ≤ Y ^ c₁ := Real.rpow_le_rpow_of_exponent_le hY h
  have hX0 : 0 ≤ X ^ c₀ := Real.rpow_nonneg (by linarith) _
  have hY0 : 0 ≤ Y ^ c₀ := Real.rpow_nonneg (by linarith) _
  have hc1 : 0 ≤ c₁ := le_trans h0 h
  have hXc : 0 ≤ c₁ * X ^ c₁ := mul_nonneg hc1 (Real.rpow_nonneg (by linarith) _)
  exact mul_le_mul (mul_le_mul h h1 hX0 hc1) h2 hY0 hXc

theorem GMaxKSat_nu (n m : ℕ) (F : Fin m → List (Fin n × Bool)) :
    costNu (GMaxKSat_shape n m F) = n + 1 := by
  unfold costNu
  rw [RingCSP.card_fullAssign]
  simp [GMaxKSat_shape, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.size_pow]

/-- Row (G): Max-`k`-SAT with clause weights. -/
theorem tabGMaxKSatLogW : TabGMaxKSatLogW := by
  intro k hk
  obtain ⟨c₀, hc₀, A₀, hA⟩ := RingCSP.SpaceLogW.corGenfunCostsLogW
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨C, _hC1, hCt⟩ := gRow_time k k hk1 hk1
  obtain ⟨c', hc'1, hcs⟩ := gRow_space k hk1 (max c₀ 1) (le_max_right _ _)
  refine ⟨max (C * c₀) c', lt_of_lt_of_le (mul_pos (by linarith) hc₀) (le_max_left _ _),
    fun n m F W a => RingCSP.SpaceLogW.rMapQ (GMaxKSat_q F) (A₀ (GMaxKSat_shape n m F) W a), ?_⟩
  intro n m F W hm hW hne hlen hcov
  have hred := GMaxKSat_reduced F hm hne hcov
  have hcostNu := GMaxKSat_nu n m F
  obtain ⟨hcorr, htime, hspace⟩ := hA _ hred W hW
  obtain ⟨hL1, hL2⟩ := GMaxKSat_totalWidth F k hne hlen
  obtain ⟨hB1, hB2⟩ := GMaxKSat_maxWidth F k hm hne hlen
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hW0 : (0 : ℝ) ≤ W := Nat.cast_nonneg W
  have hWle : (W : ℝ) ≤ (k : ℝ) * ((m : ℝ) + 1) * W := by
    have h1 : (1 : ℝ) ≤ (k : ℝ) * ((m : ℝ) + 1) := by nlinarith
    nlinarith
  refine ⟨?_, ?_, ?_⟩
  · intro wt hwt f hf a ha
    have key : ∀ ν : ℕ, costNu (GMaxKSat_shape n m F) = ν → ∃ u : ZMod (2 ^ ν),
        algebraMap (ZMod (2 ^ ν)) (GalRing 2 ν f) u =
          rrun (costOracleG (GMaxKSat_shape n m F) (GMaxKSat_cost F wt) ν
            (costBeta (GMaxKSat_shape n m F) W) f) (A₀ (GMaxKSat_shape n m F) W a) 0 ∧
        u.val = costCount (GMaxKSat_shape n m F) (GMaxKSat_cost F wt) a := by
      intro ν hν
      subst hν
      exact hcorr (GMaxKSat_cost F wt) (GMaxKSat_cost_le F wt W hwt) f hf a ha
    obtain ⟨u, hu1, hu2⟩ := key (n + 1) hcostNu
    refine ⟨u, ?_, ?_⟩
    · rw [GMaxKSat_run]
      exact hu1
    · rw [hu2, GMaxKSat_card]
  · have hsum : ∀ a, gCost (n + 1) (betaFor 1 (m * W))
        (RingCSP.SpaceLogW.rMapQ (GMaxKSat_q F) (A₀ (GMaxKSat_shape n m F) W a)) =
        gCost (costNu (GMaxKSat_shape n m F)) (costBeta (GMaxKSat_shape n m F) W)
          (A₀ (GMaxKSat_shape n m F) W a) := by
      intro a
      rw [GMaxKSat_gCost_map, hcostNu]
      rfl
    have hsumEq : (∑ a ∈ Finset.range (m * W + 1),
        ((gCost (n + 1) (betaFor 1 (m * W))
          (RingCSP.SpaceLogW.rMapQ (GMaxKSat_q F) (A₀ (GMaxKSat_shape n m F) W a)) : ℕ) : ℝ)) =
        ∑ a ∈ Finset.range (m * W + 1),
          ((gCost (costNu (GMaxKSat_shape n m F)) (costBeta (GMaxKSat_shape n m F) W)
            (A₀ (GMaxKSat_shape n m F) W a) : ℕ) : ℝ) :=
      Finset.sum_congr rfl (fun a _ => by rw [hsum a])
    have hT := hCt c₀ hc₀.le _ _ m W W hm hW hL1 hL2 hB1 hB2 hWle
    rw [hsumEq]
    refine le_trans htime ?_
    exact le_trans hT (gBound_mono_c (le_max_left _ _) m W)
  · intro a ha
    have e : gSpace (n + 1) (betaFor 1 (m * W))
        (RingCSP.SpaceLogW.rMapQ (GMaxKSat_q F) (A₀ (GMaxKSat_shape n m F) W a)) =
        gSpace (costNu (GMaxKSat_shape n m F)) (costBeta (GMaxKSat_shape n m F) W)
          (A₀ (GMaxKSat_shape n m F) W a) := by
      rw [GMaxKSat_gSpace_map, hcostNu]
      rfl
    rw [e]
    have h1 := hspace a ha
    have hX : (1 : ℝ) ≤ (GMaxKSat_shape n m F).totalWidth + 1 := by linarith
    have hY : (1 : ℝ) ≤ Real.logb 2 ((W : ℝ) + 2) :=
      GArith_logb_ge_one (by linarith)
    have hL := hcs (GMaxKSat_shape n m F).totalWidth m W W hW
      (by linarith) hL2 hWle
    exact le_trans (le_trans h1 (GMaxKSat_space_mono hc₀.le (le_max_left _ _) hX hY))
      (le_trans hL (gSpaceB_mono_c (le_trans (le_max_right c₀ 1) hc'1) (le_max_right _ _) m W))

end RingCSP.SpaceLogW2
