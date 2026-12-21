module

public import RingCSP.SpaceLogW2.KScale
public import RingCSP.SpaceLogW.LinRateLogW

@[expose] public section

namespace RingCSP.SpaceLogW2

open RingCSPSpec RingCSPSpecSpace RingCSPSpecSpace2 RingCSPSpecWRate RingCSPSpecSpaceLogW RingCSPSpecSpaceLogW2

/-- The variable `x_{v,i}`, as an index in `Fin (n * q)`. -/
def KColour_x {n q : ℕ} (v : Fin n) (i : Fin q) : Fin (n * q) := finProdFinEquiv (v, i)

theorem KColour_decode {n q : ℕ} (v : Fin n) (i : Fin q) :
    (finProdFinEquiv.symm (KColour_x v i)).1 = v ∧ (finProdFinEquiv.symm (KColour_x v i)).2 = i := by
  simp [KColour_x]

open Classical in
/-- The formula: at least one colour per vertex, at most one colour per vertex, and the
endpoints of an edge do not share a colour. Clauses of length `≤ max q 2`. -/
noncomputable def KColour_form {n q : ℕ} (G : SimpleGraph (Fin n)) : Clauses (n * q) :=
  (List.finRange n).map (fun v => (List.finRange q).map fun i => (KColour_x v i, true)) ++
  (List.finRange n).flatMap (fun v => (List.finRange q).flatMap fun i =>
      ((List.finRange q).filter (fun j => decide (i ≠ j))).map
        fun j => [(KColour_x v i, false), (KColour_x v j, false)]) ++
  (List.finRange n).flatMap (fun u => ((List.finRange n).filter (fun v => decide (G.Adj u v))).flatMap
      fun v => (List.finRange q).map fun i => [(KColour_x u i, false), (KColour_x v i, false)])

theorem KColour_mem {n q : ℕ} (G : SimpleGraph (Fin n)) (cl : List (Fin (n * q) × Bool)) :
    cl ∈ KColour_form (q := q) G ↔
      (∃ v : Fin n, cl = (List.finRange q).map fun i => (KColour_x v i, true)) ∨
      (∃ (v : Fin n) (i j : Fin q), i ≠ j ∧ cl = [(KColour_x v i, false), (KColour_x v j, false)]) ∨
      (∃ (u v : Fin n) (i : Fin q), G.Adj u v ∧ cl = [(KColour_x u i, false), (KColour_x v i, false)]) := by
  classical
  constructor
  · intro h
    unfold KColour_form at h
    rcases List.mem_append.1 h with h | h
    · rcases List.mem_append.1 h with h | h
      · obtain ⟨v, _, rfl⟩ := List.mem_map.1 h
        exact Or.inl ⟨v, rfl⟩
      · obtain ⟨v, _, h⟩ := List.mem_flatMap.1 h
        obtain ⟨i, _, h⟩ := List.mem_flatMap.1 h
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 h
        exact Or.inr (Or.inl ⟨v, i, j, of_decide_eq_true (List.mem_filter.1 hj).2, rfl⟩)
    · obtain ⟨u, _, h⟩ := List.mem_flatMap.1 h
      obtain ⟨v, hv, h⟩ := List.mem_flatMap.1 h
      obtain ⟨i, _, rfl⟩ := List.mem_map.1 h
      exact Or.inr (Or.inr ⟨u, v, i, of_decide_eq_true (List.mem_filter.1 hv).2, rfl⟩)
  · rintro (⟨v, rfl⟩ | ⟨v, i, j, hij, rfl⟩ | ⟨u, v, i, huv, rfl⟩)
    · refine List.mem_append_left _ (List.mem_append_left _ ?_)
      exact List.mem_map.2 ⟨v, List.mem_finRange v, rfl⟩
    · refine List.mem_append_left _ (List.mem_append_right _ ?_)
      refine List.mem_flatMap.2 ⟨v, List.mem_finRange v, ?_⟩
      refine List.mem_flatMap.2 ⟨i, List.mem_finRange i, ?_⟩
      exact List.mem_map.2 ⟨j, List.mem_filter.2 ⟨List.mem_finRange j, by simpa using hij⟩, rfl⟩
    · refine List.mem_append_right _ ?_
      refine List.mem_flatMap.2 ⟨u, List.mem_finRange u, ?_⟩
      refine List.mem_flatMap.2 ⟨v, List.mem_filter.2 ⟨List.mem_finRange v, by simpa using huv⟩, ?_⟩
      exact List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩

theorem KColour_len {n q : ℕ} (G : SimpleGraph (Fin n)) :
    ∀ cl ∈ KColour_form (q := q) G, cl.length ≤ max q 2 := by
  intro cl hcl
  rcases (KColour_mem G cl).1 hcl with ⟨v, rfl⟩ | ⟨v, i, j, _, rfl⟩ | ⟨u, v, i, _, rfl⟩
  · simp only [List.length_map, List.length_finRange]
    exact le_max_left _ _
  · exact le_max_right _ _
  · exact le_max_right _ _

/-- The good assignments: exactly one colour per vertex, proper. -/
def KColour_good {n q : ℕ} (G : SimpleGraph (Fin n)) (φ : Fin (n * q) → Bool) : Prop :=
  (∀ v : Fin n, ∃ i : Fin q, φ (KColour_x v i) = true) ∧
  (∀ (v : Fin n) (i j : Fin q), i ≠ j → (φ (KColour_x v i) = false ∨ φ (KColour_x v j) = false)) ∧
  (∀ u v : Fin n, G.Adj u v → ∀ i : Fin q, (φ (KColour_x u i) = false ∨ φ (KColour_x v i) = false))

theorem KColour_sat_iff {n q : ℕ} (G : SimpleGraph (Fin n)) (φ : Fin (n * q) → Bool) :
    (∀ cl ∈ KColour_form (q := q) G, ∃ l ∈ cl, φ l.1 = l.2) ↔ KColour_good G φ := by
  constructor
  · intro H
    refine ⟨fun v => ?_, fun v i j hij => ?_, fun u v huv i => ?_⟩
    · obtain ⟨l, hl, hφ⟩ := H _ ((KColour_mem G _).2 (Or.inl ⟨v, rfl⟩))
      obtain ⟨i, _, rfl⟩ := List.mem_map.1 hl
      exact ⟨i, hφ⟩
    · obtain ⟨l, hl, hφ⟩ := H _ ((KColour_mem G _).2 (Or.inr (Or.inl ⟨v, i, j, hij, rfl⟩)))
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · exact Or.inl hφ
      · exact Or.inr hφ
    · obtain ⟨l, hl, hφ⟩ := H _ ((KColour_mem G _).2 (Or.inr (Or.inr ⟨u, v, i, huv, rfl⟩)))
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · exact Or.inl hφ
      · exact Or.inr hφ
  · rintro ⟨hA, hB, hC⟩ cl hcl
    rcases (KColour_mem G cl).1 hcl with ⟨v, rfl⟩ | ⟨v, i, j, hij, rfl⟩ | ⟨u, v, i, huv, rfl⟩
    · obtain ⟨i, hi⟩ := hA v
      exact ⟨(KColour_x v i, true), List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩, hi⟩
    · rcases hB v i j hij with h | h
      · exact ⟨(KColour_x v i, false), by simp, h⟩
      · exact ⟨(KColour_x v j, false), by simp, h⟩
    · rcases hC u v huv i with h | h
      · exact ⟨(KColour_x u i, false), by simp, h⟩
      · exact ⟨(KColour_x v i, false), by simp, h⟩

open Classical in
/-- The colouring read off a good assignment (any colour if the vertex has none). -/
noncomputable def KColour_col {n q : ℕ} (hq : 0 < q) (φ : Fin (n * q) → Bool) : Fin n → Fin q :=
  fun v => if h : ∃ i : Fin q, φ (KColour_x v i) = true then h.choose else ⟨0, hq⟩

/-- The assignment of a colouring: `x_{v,i}` is true iff `col v = i`. -/
def KColour_asgn {n q : ℕ} (col : Fin n → Fin q) : Fin (n * q) → Bool :=
  fun x => decide (col (finProdFinEquiv.symm x).1 = (finProdFinEquiv.symm x).2)

theorem KColour_asgn_x {n q : ℕ} (col : Fin n → Fin q) (v : Fin n) (i : Fin q) :
    KColour_asgn col (KColour_x v i) = decide (col v = i) := by
  unfold KColour_asgn
  rw [(KColour_decode v i).1, (KColour_decode v i).2]

theorem KColour_pt {n q : ℕ} (G : SimpleGraph (Fin n)) (hq : 0 < q) (φ : Fin (n * q) → Bool)
    (hg : KColour_good G φ) (v : Fin n) (i : Fin q) :
    φ (KColour_x v i) = decide (KColour_col hq φ v = i) := by
  classical
  obtain ⟨hA, hB, _⟩ := hg
  have hv := hA v
  have hc : φ (KColour_x v (KColour_col hq φ v)) = true := by
    unfold KColour_col
    rw [dif_pos hv]
    exact hv.choose_spec
  by_cases hφi : φ (KColour_x v i) = true
  · have hci : KColour_col hq φ v = i := by
      by_contra hne
      rcases hB v i (KColour_col hq φ v) (Ne.symm hne) with h | h
      · rw [hφi] at h
        exact Bool.noConfusion h
      · rw [hc] at h
        exact Bool.noConfusion h
    simp [hφi, hci]
  · have hφf : φ (KColour_x v i) = false := by simpa using hφi
    rw [hφf]
    symm
    rw [decide_eq_false_iff_not]
    intro hci
    rw [← hci, hc] at hφf
    exact Bool.noConfusion hφf

theorem KColour_sum {n q W : ℕ} (cost : Fin n → Fin q → Fin (W + 1)) (φ : Fin (n * q) → Bool)
    (col : Fin n → Fin q) (hpt : ∀ (v : Fin n) (i : Fin q), φ (KColour_x v i) = decide (col v = i)) :
    ∑ x : Fin (n * q), (if φ x = true then ((colW cost x : Fin (W + 1)) : ℕ) else 0) =
      ∑ v : Fin n, (cost v (col v) : ℕ) := by
  have h1 : ∑ x : Fin (n * q), (if φ x = true then ((colW cost x : Fin (W + 1)) : ℕ) else 0) =
      ∑ p : Fin n × Fin q, (if φ (finProdFinEquiv p) = true then
        ((colW cost (finProdFinEquiv p) : Fin (W + 1)) : ℕ) else 0) :=
    (Fintype.sum_equiv finProdFinEquiv _ _ (fun _ => rfl)).symm
  rw [h1, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hcol : ∀ i : Fin q, colW cost (finProdFinEquiv (v, i)) = cost v i := fun i => by
    simp [colW]
  have hx : ∀ i : Fin q, (if φ (finProdFinEquiv (v, i)) = true then
      ((colW cost (finProdFinEquiv (v, i)) : Fin (W + 1)) : ℕ) else 0) =
      if col v = i then ((cost v i : Fin (W + 1)) : ℕ) else 0 := by
    intro i
    have hp : φ (finProdFinEquiv (v, i)) = decide (col v = i) := hpt v i
    rw [hp, hcol]
    simp
  simp only [hx]
  rw [Finset.sum_ite_eq]
  simp

/-- Good assignments of a colouring are its assignments. -/
theorem KColour_good_pt {n q : ℕ} (G : SimpleGraph (Fin n)) (hq : 0 < q) (φ : Fin (n * q) → Bool)
    (hg : KColour_good G φ) : ∀ (v : Fin n) (i : Fin q), φ (KColour_x v i) = decide (KColour_col hq φ v = i) :=
  KColour_pt G hq φ hg

/-- The single-row target: the value `min a (n q W)`. -/
def KColour_tgt (n q W a : ℕ) : Fin 1 → Fin (n * q * W + 1) :=
  fun _ => ⟨min a (n * q * W), Nat.lt_succ_of_le (min_le_right a (n * q * W))⟩

theorem KColour_count {n q W : ℕ} (G : SimpleGraph (Fin n)) (hq : 0 < q)
    (cost : Fin n → Fin q → Fin (W + 1)) (a : ℕ) (ha : a ≤ n * W) :
    numV (KColour_form (q := q) G) (fun _ : Fin 1 => colW cost) (KColour_tgt n q W a) =
      colCount G cost a := by
  classical
  unfold numV colCount
  have hmin : min a (n * q * W) = a := by
    rw [min_eq_left]
    have : n * W ≤ n * q * W := by
      have hq1 : 1 ≤ q := hq
      have : n * W * 1 ≤ n * W * q := Nat.mul_le_mul_left _ hq1
      calc n * W ≤ n * W * q := by simpa using this
        _ = n * q * W := by ring
    omega
  refine Finset.card_nbij' (fun φ => KColour_col hq φ) (fun col => KColour_asgn col) ?_ ?_ ?_ ?_
  · -- the good assignments map to proper colourings of the right cost
    intro φ hφ
    simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_univ, true_and, Finset.mem_coe,
      Finset.mem_filter] at hφ ⊢
    obtain ⟨hF, hs⟩ := hφ
    have hg := (KColour_sat_iff G φ).1 hF
    have hpt := KColour_good_pt G hq φ hg
    have hs0 := (Fin.forall_fin_one.1 hs)
    rw [KColour_sum cost φ _ hpt] at hs0
    simp only [KColour_tgt, Fin.val_mk, hmin] at hs0
    refine ⟨fun u v huv h => ?_, hs0⟩
    obtain ⟨hA, _, hC⟩ := hg
    have hu := hpt u (KColour_col hq φ u)
    have hv := hpt v (KColour_col hq φ u)
    rw [← h] at hv
    simp only [decide_true] at hu hv
    rcases hC u v huv (KColour_col hq φ u) with h1 | h1
    · rw [hu] at h1; exact Bool.noConfusion h1
    · rw [hv] at h1; exact Bool.noConfusion h1
  · -- proper colourings give good assignments
    intro col hcol
    simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_univ, true_and, Finset.mem_coe,
      Finset.mem_filter] at hcol ⊢
    obtain ⟨hproper, hsum⟩ := hcol
    have hg : KColour_good G (KColour_asgn col) := by
      refine ⟨fun v => ⟨col v, ?_⟩, fun v i j hij => ?_, fun u v huv i => ?_⟩
      · rw [KColour_asgn_x]; simp
      · rw [KColour_asgn_x, KColour_asgn_x]
        by_cases h : col v = i
        · right
          exact decide_eq_false (fun e => hij (h.symm.trans e))
        · left
          exact decide_eq_false h
      · rw [KColour_asgn_x, KColour_asgn_x]
        by_cases h : col u = i
        · right
          exact decide_eq_false (fun e => hproper u v huv (h.trans e.symm))
        · left
          exact decide_eq_false h
    refine ⟨(KColour_sat_iff G _).2 hg, Fin.forall_fin_one.2 ?_⟩
    rw [KColour_sum cost _ col (fun v i => KColour_asgn_x col v i)]
    simp only [KColour_tgt, Fin.val_mk, hmin]
    exact hsum
  · -- the assignment of the colouring of a good assignment is that assignment
    intro φ hφ
    simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_univ, true_and, Finset.mem_coe,
      Finset.mem_filter] at hφ
    have hg := (KColour_sat_iff G φ).1 hφ.1
    dsimp only
    funext x
    obtain ⟨⟨v, i⟩, rfl⟩ := finProdFinEquiv.surjective x
    show KColour_asgn (KColour_col hq φ) (KColour_x v i) = φ (KColour_x v i)
    rw [KColour_asgn_x, KColour_pt G hq φ hg v i]
  · -- the colouring of the assignment of a colouring is that colouring
    intro col _
    dsimp only
    funext v
    have hv : ∃ i : Fin q, KColour_asgn col (KColour_x v i) = true :=
      ⟨col v, by rw [KColour_asgn_x]; simp⟩
    unfold KColour_col
    rw [dif_pos hv]
    have h := hv.choose_spec
    rw [KColour_asgn_x] at h
    exact (of_decide_eq_true h).symm

/-- Helper (K3): `logSpace` is monotone in the constant, for nonnegative upper constant. -/
theorem KColour_logSpace_mono {c c' : ℝ} (hcc : c ≤ c') (h0 : 0 ≤ c') (n s W : ℕ) :
    logSpace c n s W ≤ logSpace c' n s W := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hW : (0 : ℝ) ≤ W := Nat.cast_nonneg W
  have hnW : (0 : ℝ) ≤ (n : ℝ) * W := by positivity
  have hlog : 0 ≤ Real.logb 2 ((n : ℝ) * W + 2) :=
    Real.logb_nonneg (by norm_num) (by linarith)
  have hB1 : 1 ≤ (n : ℝ) + s * Real.logb 2 ((n : ℝ) * W + 2) + 2 := by
    have := mul_nonneg hs hlog
    linarith
  have hB0 : 0 ≤ (n : ℝ) + s * Real.logb 2 ((n : ℝ) * W + 2) + 2 := by linarith
  unfold logSpace
  calc c * ((n : ℝ) + s * Real.logb 2 ((n : ℝ) * W + 2) + 2) ^ c
      ≤ c' * ((n : ℝ) + s * Real.logb 2 ((n : ℝ) * W + 2) + 2) ^ c :=
        mul_le_mul_of_nonneg_right hcc (Real.rpow_nonneg hB0 _)
    _ ≤ c' * ((n : ℝ) + s * Real.logb 2 ((n : ℝ) * W + 2) + 2) ^ c' :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hB1 hcc) h0

/-- **K3.** Row (K): Minimum-Cost `q`-Colouring with vertex–colour costs. -/
theorem tabKColourLogW : TabKColourLogW := by
  intro q hq
  obtain ⟨c₁, hc₁, A₀, hA⟩ := RingCSP.SpaceLogW.corLinearRateLogW (max q 2) (le_max_right q 2)
  obtain ⟨C, _, hCs⟩ := linBound_scale q hq
  have hc₁c₀ : c₁ ≤ max c₁ 1 := le_max_left _ _
  have hc₀1 : (1 : ℝ) ≤ max c₁ 1 := le_max_right _ _
  have hc₀nn : (0 : ℝ) ≤ max c₁ 1 := by linarith
  obtain ⟨c', hcc', hcs'⟩ := logSpace_scale q hq (max c₁ 1) hc₀1
  have hc'0 : (0 : ℝ) ≤ c' := by linarith
  refine ⟨max (C * max c₁ 1) c', lt_of_lt_of_le (by nlinarith) (le_max_right _ _),
    fun n W G a => A₀ (n * q) 1 W (KColour_form (q := q) G) (KColour_tgt n q W a), ?_⟩
  intro n W G hW
  obtain ⟨hcorr, hsum, hspace⟩ :=
    hA (n * q) 1 W (KColour_form (q := q) G) le_rfl hW (KColour_len G)
  have hnq : n * W ≤ n * q * W := Nat.mul_le_mul_right _ (by nlinarith)
  have hinj : Set.InjOn (KColour_tgt n q W) (Finset.range (n * W + 1) : Set ℕ) := by
    intro a ha a' ha' h
    rw [Finset.mem_coe, Finset.mem_range] at ha ha'
    have h0 : min a (n * q * W) = min a' (n * q * W) :=
      congrArg (fun v : Fin 1 → Fin (n * q * W + 1) => (v 0 : ℕ)) h
    rw [min_eq_left (by omega : a ≤ n * q * W), min_eq_left (by omega : a' ≤ n * q * W)] at h0
    exact h0
  refine ⟨fun cost f hf a ha => ?_, ?_, fun a ha => ?_⟩
  · obtain ⟨u, hu1, hu2⟩ := hcorr (fun _ => colW cost) f hf (KColour_tgt n q W a)
    refine ⟨u, hu1, ?_⟩
    rw [hu2, KColour_count G hq cost a ha]
  · calc ∑ a ∈ Finset.range (n * W + 1),
          ((gCost (n * q + 1) (betaFor 1 (n * q * W))
            (A₀ (n * q) 1 W (KColour_form (q := q) G) (KColour_tgt n q W a)) : ℕ) : ℝ)
        = ∑ v ∈ (Finset.range (n * W + 1)).image (KColour_tgt n q W),
          ((gCost (n * q + 1) (betaFor 1 (n * q * W))
            (A₀ (n * q) 1 W (KColour_form (q := q) G) v) : ℕ) : ℝ) := by
          rw [Finset.sum_image hinj]
      _ ≤ ∑ v, ((gCost (n * q + 1) (betaFor 1 (n * q * W))
            (A₀ (n * q) 1 W (KColour_form (q := q) G) v) : ℕ) : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.cast_nonneg _)
      _ ≤ linBound c₁ (n * q) 1 W := hsum
      _ ≤ linBound (max c₁ 1) (n * q) 1 W := linBound_mono_c hc₁c₀ _ _ _
      _ ≤ linBound (C * max c₁ 1) n 1 W := hCs (max c₁ 1) hc₀nn n W
      _ ≤ linBound (max (C * max c₁ 1) c') n 1 W := linBound_mono_c (le_max_left _ _) n 1 W
  · calc ((gSpace (n * q + 1) (betaFor 1 (n * q * W))
            (A₀ (n * q) 1 W (KColour_form (q := q) G) (KColour_tgt n q W a)) : ℕ) : ℝ)
        ≤ logSpace c₁ (n * q) 1 W := hspace _
      _ ≤ logSpace (max c₁ 1) (n * q) 1 W := KColour_logSpace_mono hc₁c₀ hc₀nn _ _ _
      _ ≤ logSpace c' n 1 W := hcs' n W
      _ ≤ logSpace (max (C * max c₁ 1) c') n 1 W :=
          KColour_logSpace_mono (le_max_right _ _) (le_trans hc'0 (le_max_right _ _)) n 1 W

end RingCSP.SpaceLogW2
