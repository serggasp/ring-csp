module

public import RingCSP.Unif.UZAmpLine
public import RingCSP.Unif.UZGroup
public import RingCSP.Rcsp.GroupChernoff
public import RingCSP.Unif.UZComb

@[expose] public section

namespace RingCSP.Unif

open RingCSPSpec RingCSP.Rcsp RingCSP.Alg

/-! ### Private helpers -/

private theorem UZAmpClass_foldl_max_le (l : List ℕ) (init c : ℕ) (hi : init ≤ c)
    (h : ∀ x ∈ l, x ≤ c) : l.foldl max init ≤ c := by
  induction l generalizing init with
  | nil => simpa using hi
  | cons y l ih =>
    simp only [List.foldl_cons]
    exact ih _ (max_le hi (h y (by simp))) (fun x hx => h x (by simp [hx]))

private theorem UZAmpClass_prod_flatMap {α : Type} (l : List α) (f : α → List ℕ) :
    (l.flatMap f).prod = (l.map fun a => (f a).prod).prod := by
  induction l with
  | nil => simp
  | cons x l ih => simp [List.flatMap_cons, List.prod_append, ih]

private theorem UZAmpClass_prod_map_range (N : ℕ) (f : ℕ → ℕ) :
    ((List.range N).map f).prod = ∏ i ∈ Finset.range N, f i := by
  induction N with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.prod_append, ih, Finset.prod_range_succ]; simp

private theorem UZAmpClass_prod_filterMap {α : Type} (l : List α) (c : α → Prop) [DecidablePred c]
    (v : α → ℕ) :
    (l.filterMap fun b => if c b then some (v b) else none).prod =
      (l.map fun b => if c b then v b else 1).prod := by
  induction l with
  | nil => simp
  | cons x l ih => by_cases hx : c x <;> simp [hx, ih]

private theorem UZAmpClass_cpp_eq (N : ℕ) (D : ℕ → ℕ → ℕ) (π : ℕ → ℕ) (A B : ℕ) :
    classPairProd N D π A B = ∏ a ∈ Finset.range N, ∏ b ∈ Finset.range N,
      if a ≠ b ∧ π a = A ∧ π b = B then D (min a b) (max a b) else 1 := by
  unfold classPairProd
  rw [UZAmpClass_prod_flatMap, UZAmpClass_prod_map_range]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [UZAmpClass_prod_filterMap, UZAmpClass_prod_map_range]

/-- The Chernoff grouping as a grouping on `ℕ` whose score is at most `2^{lamC}`. -/
private theorem UZAmpClass_good (g K : ℕ) (hg : 2 ≤ g) (hK : 1 ≤ K) (D : ℕ → ℕ → ℕ)
    (hD : ∀ a b, a < b → b < g → 1 ≤ D a b) (W P : ℝ) (hP0 : 0 < P)
    (hW : ∑ a ∈ Finset.range g, ∑ b ∈ (Finset.range g).erase a,
      Real.logb 2 (D (min a b) (max a b)) ≤ W)
    (hP : ∀ a < g, ∑ b ∈ (Finset.range g).erase a, Real.logb 2 (D (min a b) (max a b)) ≤ P)
    (hR : ∀ a b, a < g → b < g → a ≠ b → Real.logb 2 (D (min a b) (max a b)) ≤ P / g)
    (ζ : ℝ) (hζ0 : 0 < ζ) (hζ1 : ζ ≤ 1)
    (hG2 : 2 * (g : ℝ) * K * Real.exp (-(ζ ^ 2 * g / (4 * K))) < 1) :
    ∃ π : ℕ → ℕ, (∀ a < g, π a < K) ∧ groupScore g D K π ≤ 2 ^ lamC W P g K ζ := by
  classical
  set wN : ℕ → ℕ → ℝ := fun a b => if a = b then 0 else Real.logb 2 (D (min a b) (max a b)) with hwN
  have hwN_diag : ∀ a, wN a a = 0 := fun a => by simp [hwN]
  have hsumFin : ∀ f : ℕ → ℕ → ℝ, ∑ a : Fin g, ∑ b : Fin g, f a b =
      ∑ a ∈ Finset.range g, ∑ b ∈ Finset.range g, f a b := by
    intro f
    rw [← Fin.sum_univ_eq_sum_range (fun a => ∑ b ∈ Finset.range g, f a b)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fin.sum_univ_eq_sum_range (f a)]
  have hrow : ∀ a, ∑ b ∈ Finset.range g, wN a b =
      ∑ b ∈ (Finset.range g).erase a, Real.logb 2 (D (min a b) (max a b)) := by
    intro a
    rw [← Finset.sum_erase _ (hwN_diag a)]
    refine Finset.sum_congr rfl fun b hb => ?_
    simp [hwN, (Finset.ne_of_mem_erase hb).symm]
  set w : Fin g → Fin g → ℝ := fun a b => wN a b with hw
  have hsymm : ∀ a b, w a b = w b a := by
    intro a b
    simp only [hw, hwN]
    by_cases h : (a : ℕ) = b
    · simp [h]
    · simp [h, Ne.symm h, min_comm, max_comm]
  have hnn : ∀ a b, 0 ≤ w a b := by
    intro a b
    simp only [hw, hwN]
    split_ifs with h
    · exact le_rfl
    · apply Real.logb_nonneg one_lt_two
      have hlt : min (a : ℕ) b < max (a : ℕ) b := by omega
      have hmx : max (a : ℕ) b < g := max_lt a.2 b.2
      exact_mod_cast hD _ _ hlt hmx
  have hdiag : ∀ a, w a a = 0 := fun a => hwN_diag a
  have hProw : ∀ a : Fin g, ∑ b, w a b ≤ P := by
    intro a
    have : ∑ b, w a b = ∑ b ∈ Finset.range g, wN a b := Fin.sum_univ_eq_sum_range (wN a) g
    rw [this, hrow]; exact hP a a.2
  have hRw : ∀ a b, w a b ≤ P / Fintype.card (Fin g) := by
    intro a b
    rw [Fintype.card_fin]
    simp only [hw, hwN]
    split_ifs with h
    · positivity
    · exact hR a b a.2 b.2 h
  have hcard : 2 ≤ Fintype.card (Fin g) := by simpa using hg
  obtain ⟨π, -, hπ⟩ := grouping_chernoff (ι := Fin g) K hK hcard w hsymm hnn hdiag P hP0 hProw
    hRw ζ hζ0 hζ1 (by simpa using hG2)
  have hW' : ∑ a, ∑ b, w a b ≤ W := by
    rw [hsumFin (fun a b => wN a b)]
    simp only [hrow]; exact hW
  set πN : ℕ → ℕ := fun a => if h : a < g then (π ⟨a, h⟩ : ℕ) else 0 with hπN
  have hπNv : ∀ a : Fin g, πN a = (π a : ℕ) := by
    intro a
    simp [hπN, a.2]
  refine ⟨πN, fun a ha => ?_, ?_⟩
  · simp only [hπN, ha, dite_true]; exact (π _).2
  unfold groupScore
  apply UZAmpClass_foldl_max_le _ _ _ (Nat.zero_le _)
  intro x hx
  simp only [List.mem_flatMap, List.mem_range, List.mem_map] at hx
  obtain ⟨A, hA, A', hA', rfl⟩ := hx
  rw [UZAmpClass_cpp_eq]
  set s : Finset (ℕ × ℕ) := (Finset.range g ×ˢ Finset.range g).filter
    (fun p => p.1 ≠ p.2 ∧ πN p.1 = A ∧ πN p.2 = A') with hs
  have hprod : (∏ a ∈ Finset.range g, ∏ b ∈ Finset.range g,
      if a ≠ b ∧ πN a = A ∧ πN b = A' then D (min a b) (max a b) else 1) =
      ∏ p ∈ s, D (min p.1 p.2) (max p.1 p.2) := by
    rw [hs, Finset.prod_filter, Finset.prod_product]
  have hsum : ∑ p ∈ s, Real.logb 2 (D (min p.1 p.2) (max p.1 p.2)) =
      ∑ a : Fin g, ∑ b : Fin g,
        (if π a = (⟨A, hA⟩ : Fin K) ∧ π b = (⟨A', hA'⟩ : Fin K) then w a b else 0) := by
    rw [hs, Finset.sum_filter, Finset.sum_product]
    have : ∀ a : Fin g, ∑ b : Fin g,
        (if π a = (⟨A, hA⟩ : Fin K) ∧ π b = (⟨A', hA'⟩ : Fin K) then w a b else 0) =
        ∑ b : Fin g, (fun (x y : ℕ) => if x ≠ y ∧ πN x = A ∧ πN y = A' then
          Real.logb 2 (D (min x y) (max x y)) else 0) a b := by
      intro a
      refine Finset.sum_congr rfl fun b _ => ?_
      have e1 : (π a = (⟨A, hA⟩ : Fin K)) ↔ πN a = A := by rw [hπNv, Fin.ext_iff]
      have e2 : (π b = (⟨A', hA'⟩ : Fin K)) ↔ πN b = A' := by rw [hπNv, Fin.ext_iff]
      simp only [e1, e2, hw, hwN]
      by_cases hab : (a : ℕ) = b
      · simp [hab]
      · simp only [hab, ite_false, ne_eq, not_false_eq_true, true_and]
    rw [Finset.sum_congr rfl fun a _ => this a]
    exact (hsumFin _).symm
  have hL : ∑ p ∈ s, Real.logb 2 (D (min p.1 p.2) (max p.1 p.2)) ≤ (lamC W P g K ζ : ℝ) := by
    rw [hsum]
    refine (hπ _ _).le.trans ?_
    have h1 : ((∑ a, ∑ b, w a b) + 3 * ζ * Fintype.card (Fin g) * P) / (K : ℝ) ^ 2 ≤
        (W + 3 * ζ * g * P) / (K : ℝ) ^ 2 := by
      rw [Fintype.card_fin]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    refine h1.trans ?_
    unfold lamC
    push_cast
    exact le_max_of_le_right (Nat.le_ceil _)
  rw [hprod]
  refine gs_prod_le_pow s _ (fun p hp => ?_) _ hL
  simp only [hs, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
  have hlt : min p.1 p.2 < max p.1 p.2 := by omega
  exact hD _ _ hlt (max_lt hp.1.1 hp.1.2)

variable (c1 : ℕ) (fr : UFrame) (g K' : ℕ) (ks : List (ℕ × ℕ)) (tab : PTab) (s : ℕ) {c₀ DP : ℕ}
  (hg : 2 ≤ g) (hK : fr.K = g * g) (hlam : 1 ≤ tab.lam)
  (hpos : ∀ a b, a < b → b < fr.K → 1 ≤ fr.d a b)
  (hle : ∀ a b, a < b → b < fr.K → fr.d a b ≤ 2 ^ tab.lam)
  (hp : PiecesProps c₀ DP tab.lam tab.N tab.Af tab.crf tab.ccf tab.frf tab.hrf tab.fcf tab.hcf)

include hg hK hlam hpos hle hp

theorem ampU_class (hK' : 2 ≤ K') (hKg : K' ≤ g) (ζ : ℝ) (hζ0 : 0 < ζ) (hζ1 : ζ ≤ 1)
    (hG2 : 2 * (g : ℝ) * K' * Real.exp (-(ζ ^ 2 * g / (4 * K'))) < 1)
    (ctx : UCtx) (t : ℕ) (ht : ∀ A z, A < g * g → uwz c1 (UNode.oracleNode (fr :: ctx) A z) ≤ t) :
    ∃ k₀ < K' ^ g, ∀ k < K' ^ g,
      (ampFrame ((K', g) :: ks) tab s fr k).score ≤ (ampFrame ((K', g) :: ks) tab s fr k₀).score →
      (∀ A B, A < B → B < K' → 1 ≤ (ampFrame ((K', g) :: ks) tab s fr k).d A B ∧
        (ampFrame ((K', g) :: ks) tab s fr k).d A B ≤
          2 ^ lamC (Wamp g tab.lam DP) (Pamp g tab.lam) g K' ζ) ∧
      ∀ A z, A < K' →
        uwz c1 (UNode.oracleNode (ampFrame ((K', g) :: ks) tab s fr k :: fr :: ctx) A z) ≤
          tC (Wamp g tab.lam DP) (Pamp g tab.lam) g K' ζ ((t + 2) * lineT g tab.lam c₀) := by
  classical
  set F : ℕ → UFrame := fun k => ampFrame ((K', g) :: ks) tab s fr k with hF
  have hK1 : 1 ≤ K' := by omega
  have hFK : ∀ k, (F k).K = K' := fun k => rfl
  have hFg : ∀ k, (F k).g = g := fun k => by simp [hF, ampFrame, UFrame.g, UFrame.pi, listOf]
  set W : ℝ := Wamp g tab.lam DP with hWdef
  set P : ℝ := Pamp g tab.lam with hPdef
  set X : ℝ := (W + 3 * ζ * g * P) / (K' : ℝ) ^ 2 with hXdef
  set L : ℕ := lamC W P g K' ζ with hLdef
  have hgR : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have hlamR : (1 : ℝ) ≤ tab.lam := by exact_mod_cast hlam
  have hP0 : 0 < P := by rw [hPdef, Pamp]; positivity
  -- the grouping
  obtain ⟨π, hπ, hπs⟩ := UZAmpClass_good g K' hg hK1 (F 0).lineD
    (fun a b hab hb => ampU_lineD_pos fr g K' ks tab s hg hK hlam hpos hle hp 0 a b hab hb)
    W P hP0 (ampU_W fr g K' ks tab s hg hK hlam hpos hle hp 0)
    (fun a ha => ampU_P fr g K' ks tab s hg hK hlam hpos hle hp 0 a ha)
    (fun a b ha hb hab => ampU_R fr g K' ks tab s hg hK hlam hpos hle hp 0 a b ha hb hab)
    ζ hζ0 hζ1 hG2
  obtain ⟨k₀, hk₀, hk₀s⟩ := exists_amp_candidate K' g ks tab s fr hK1 π hπ
  refine ⟨k₀, hk₀, fun k hk hsk => ?_⟩
  have hscore : (F k).score ≤ 2 ^ L := hsk.trans (hk₀s ▸ hπs)
  -- `1 ≤ X`, hence `L/2 ≤ X`
  have hX1 : 1 ≤ X := by
    have hK'R : (K' : ℝ) ≤ g := by exact_mod_cast hKg
    have hK'0 : (0 : ℝ) < K' := by exact_mod_cast (show 0 < K' by omega)
    have hphi : 0 ≤ phi (tab.lam : ℝ) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.logb_nonneg one_lt_two (by linarith))
    have hs2 : Real.sqrt 2 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hs0 : 0 < Real.sqrt 2 := by positivity
    have hW1 : (g : ℝ) ^ 4 / 2 ≤ W := by
      rw [hWdef, Wamp]
      have h1 : (g : ℝ) ^ 4 / 2 ≤ (g : ℝ) ^ 4 / Real.sqrt 2 :=
        div_le_div_of_nonneg_left (by positivity) hs0 hs2
      have h2 : (0 : ℝ) ≤ (g : ℝ) ^ 4 / 4 * DP * phi tab.lam := by positivity
      have h3 : ((g : ℝ) ^ 4 / Real.sqrt 2 + (g : ℝ) ^ 3) * 1 ≤
          ((g : ℝ) ^ 4 / Real.sqrt 2 + (g : ℝ) ^ 3) * tab.lam :=
        mul_le_mul_of_nonneg_left hlamR (by positivity)
      have h4 : (0 : ℝ) ≤ (g : ℝ) ^ 3 := by positivity
      nlinarith
    have hgg : (K' : ℝ) ^ 2 ≤ (g : ℝ) ^ 4 / 2 := by
      have h1 : (K' : ℝ) ^ 2 ≤ (g : ℝ) ^ 2 := by gcongr
      have h4 : (4 : ℝ) ≤ (g : ℝ) ^ 2 := by nlinarith
      have h5 : (g : ℝ) ^ 4 = (g : ℝ) ^ 2 * (g : ℝ) ^ 2 := by ring
      rw [h5]
      nlinarith
    have h3 : 0 ≤ 3 * ζ * g * P := by positivity
    rw [hXdef, le_div_iff₀ (by positivity)]
    linarith
  have hLX : (L : ℝ) / 2 ≤ X := by
    have : (L : ℝ) ≤ 2 * X := by
      rw [hLdef, lamC]
      push_cast
      refine max_le (by linarith) ?_
      have := Nat.ceil_lt_add_one (show 0 ≤ X by linarith)
      rw [← hXdef] at *
      linarith
    linarith
  have hceil : ⌈(2 : ℝ) ^ ((L : ℝ) / 2)⌉₊ ≤ ⌈(2 : ℝ) ^ X⌉₊ :=
    Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le (by norm_num) hLX)
  have hlineD : ∀ a b, a < b → b < g → 1 ≤ (F k).lineD a b := fun a b hab hb =>
    ampU_lineD_pos fr g K' ks tab s hg hK hlam hpos hle hp k a b hab hb
  have hdpos : ∀ A B, 1 ≤ (F k).d A B := by
    intro A B
    show 0 < ((edgesOver (F k).g (F k).piF A B).map fun e => (F k).lineD e.1 e.2).prod
    apply List.prod_pos
    intro x hx
    simp only [List.mem_map, edgesOver, List.mem_filter, pairs, List.mem_flatMap,
      List.mem_range, decide_eq_true_eq] at hx
    obtain ⟨e, ⟨⟨a, ha, b, ⟨hb, hab⟩, rfl⟩, _⟩, rfl⟩ := hx
    rw [hFg] at hb
    exact hlineD a b hab hb
  refine ⟨fun A B hAB hB => ⟨hdpos A B, ?_⟩, fun A z hA => ?_⟩
  · exact (d_le_of_score (F k) L hscore A B (by rw [hFK]; omega) (by rw [hFK]; omega)).1
      (by omega)
  · have hdiag : (F k).d A A ≤ ⌈(2 : ℝ) ^ X⌉₊ :=
      ((d_le_of_score (F k) L hscore A A (by rw [hFK]; omega) (by rw [hFK]; omega)).2
        rfl).trans hceil
    show uwz c1 (.classSum (F k) (fr :: ctx) A z) ≤ _
    have hl : ∀ a w, a ∈ members (F k).g (F k).piF A →
        uwz c1 (.lineSum (F k) (fr :: ctx) a w) ≤ (t + 2) * lineT g tab.lam c₀ := by
      intro a w ha
      have ha' : a < g := by
        have := (List.mem_filter.mp ha).1
        rw [List.mem_range, hFg] at this
        exact this
      exact ampU_lineSum_le c1 fr g K' ks tab s hg hK hlam hpos hle hp k ctx t ht a ha' w
    have hc := uwz_classSum_le c1 (F k) (fr :: ctx) A z _ hl
    have hmem : (members (F k).g (F k).piF A).length ≤ g := by
      rw [members, hFg]; exact (List.length_filter_le _ _).trans (by simp)
    refine hc.trans ?_
    unfold tC
    rw [← hXdef]
    generalize ⌈(2 : ℝ) ^ X⌉₊ = c at hdiag ⊢
    generalize (F k).d A A = dA at hdiag ⊢
    generalize (members (F k).g (F k).piF A).length = m at hmem ⊢
    generalize (t + 2) * lineT g tab.lam c₀ = T
    have h1 : dA * (1 + m * T) ≤ c * (1 + g * T) :=
      Nat.mul_le_mul hdiag (Nat.add_le_add_left (Nat.mul_le_mul_right _ hmem) 1)
    have h2 : 1 + g * T ≤ g * (T + 1) + 2 := by rw [Nat.mul_add]; omega
    have h3 := Nat.mul_le_mul_left c h2
    omega

end RingCSP.Unif
