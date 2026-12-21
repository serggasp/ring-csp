module

public import RingCSP.Alg.SizeComb
public import RingCSP.Alg.MixedRadix
public import RingCSP.Rcsp.Grouping
public import RingCSP.Rcsp.GroupSolve

@[expose] public section

namespace RingCSP.Alg

open RingCSP.Rcsp RingCSP.Front

/-! ### Private helpers -/

private theorem SizeGroup_le_foldl_max_init (l : List ℕ) (init : ℕ) : init ≤ l.foldl max init := by
  induction l generalizing init with
  | nil => simp
  | cons x l ih => simp only [List.foldl_cons]; exact le_trans (le_max_left _ _) (ih _)

private theorem SizeGroup_le_foldl_max (l : List ℕ) (init x : ℕ) (hx : x ∈ l) :
    x ≤ l.foldl max init := by
  induction l generalizing init with
  | nil => simp at hx
  | cons y l ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · exact le_trans (le_max_right _ _) (SizeGroup_le_foldl_max_init _ _)
    · exact ih _ hx

private theorem SizeGroup_foldl_max_le (l : List ℕ) (init c : ℕ) (hi : init ≤ c)
    (h : ∀ x ∈ l, x ≤ c) : l.foldl max init ≤ c := by
  induction l generalizing init with
  | nil => simpa using hi
  | cons y l ih =>
    simp only [List.foldl_cons]
    exact ih _ (max_le hi (h y (by simp))) (fun x hx => h x (by simp [hx]))

private theorem SizeGroup_prod_flatMap {α : Type} (l : List α) (f : α → List ℕ) :
    (l.flatMap f).prod = (l.map fun a => (f a).prod).prod := by
  induction l with
  | nil => simp
  | cons x l ih => simp [List.flatMap_cons, List.prod_append, ih]

private theorem SizeGroup_prod_map_range (N : ℕ) (f : ℕ → ℕ) :
    ((List.range N).map f).prod = ∏ i ∈ Finset.range N, f i := by
  induction N with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.prod_append, ih, Finset.prod_range_succ]; simp

private theorem SizeGroup_prod_filterMap {α : Type} (l : List α) (c : α → Prop) [DecidablePred c]
    (v : α → ℕ) :
    (l.filterMap fun b => if c b then some (v b) else none).prod =
      (l.map fun b => if c b then v b else 1).prod := by
  induction l with
  | nil => simp
  | cons x l ih => by_cases hx : c x <;> simp [hx, ih]

private theorem SizeGroup_prod_map_filter {α : Type} (l : List α) (p : α → Bool) (f : α → ℕ) :
    ((l.filter p).map f).prod = (l.map fun x => if p x then f x else 1).prod := by
  induction l with
  | nil => simp
  | cons x l ih => by_cases hx : p x <;> simp [hx, ih]

private theorem SizeGroup_cpp_eq (N : ℕ) (D : ℕ → ℕ → ℕ) (π : ℕ → ℕ) (A B : ℕ) :
    classPairProd N D π A B = ∏ a ∈ Finset.range N, ∏ b ∈ Finset.range N,
      if a ≠ b ∧ π a = A ∧ π b = B then D (min a b) (max a b) else 1 := by
  unfold classPairProd
  rw [SizeGroup_prod_flatMap, SizeGroup_prod_map_range]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [SizeGroup_prod_filterMap, SizeGroup_prod_map_range]

/-- The half product over `a < b`. -/
private def SizeGroup_X (N : ℕ) (D : ℕ → ℕ → ℕ) (π : ℕ → ℕ) (A B : ℕ) : ℕ :=
  ∏ a ∈ Finset.range N, ∏ b ∈ Finset.range N, if a < b ∧ π a = A ∧ π b = B then D a b else 1

private theorem SizeGroup_cpp_split (N : ℕ) (D : ℕ → ℕ → ℕ) (π : ℕ → ℕ) (A B : ℕ) :
    classPairProd N D π A B = SizeGroup_X N D π A B * SizeGroup_X N D π B A := by
  rw [SizeGroup_cpp_eq]
  have h2 : SizeGroup_X N D π B A = ∏ a ∈ Finset.range N, ∏ b ∈ Finset.range N,
      if b < a ∧ π b = B ∧ π a = A then D b a else 1 := by
    unfold SizeGroup_X; exact Finset.prod_comm
  rw [h2, SizeGroup_X, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun b _ => ?_
  rcases lt_trichotomy a b with h | h | h
  · have : ¬ b < a := by omega
    simp [h, this, h.ne, min_eq_left h.le, max_eq_right h.le]
  · subst h; simp
  · have : ¬ a < b := by omega
    simp [h, this, h.ne', min_eq_right h.le, max_eq_left h.le, and_comm]

private theorem SizeGroup_cd_eq (N : ℕ) (D : ℕ → ℕ → ℕ) (μ : ℕ → ℕ) (A B : ℕ) :
    (shapeCG N D).cdProd μ A B = ∏ a ∈ Finset.range N, ∏ b ∈ Finset.range N,
      if a < b ∧ ((μ a = A ∧ μ b = B) ∨ (μ a = B ∧ μ b = A)) then D a b else 1 := by
  unfold CG.cdProd edgesOver pairs
  rw [List.filter_flatMap, List.map_flatMap, SizeGroup_prod_flatMap, SizeGroup_prod_map_range]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [List.filter_map, List.map_map, SizeGroup_prod_map_filter, SizeGroup_prod_map_filter]
  erw [SizeGroup_prod_map_range]
  refine Finset.prod_congr rfl fun b _ => ?_
  by_cases h : a < b <;> simp [h, shapeCG]

/-! ### (b) Candidates -/

theorem groupMap_mrEncode (g K : ℕ) (π : List ℕ) (hlen : π.length = g)
    (hlt : ∀ x ∈ π, x < K) :
    mrEncode (List.replicate g K) π < K ^ g ∧
      ∀ a < g, groupMap g K (mrEncode (List.replicate g K) π) a = π.getD a 0 := by
  have hlen' : π.length = (List.replicate g K).length := by simp [hlen]
  have hlt' : ∀ i < π.length, π.getD i 0 < (List.replicate g K).getD i 1 := by
    intro i hi
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (by simp; omega)]
    simpa using hlt _ (List.getElem_mem hi)
  refine ⟨?_, fun a ha => ?_⟩
  · simpa [List.prod_replicate] using mrEncode_lt _ _ hlen' hlt'
  · exact mrDigit_mrEncode _ _ hlen' hlt' a (by simpa using ha)

theorem groupScore_congr (N : ℕ) (d : ℕ → ℕ → ℕ) (K : ℕ) (π π' : ℕ → ℕ)
    (h : ∀ a < N, π a = π' a) : groupScore N d K π = groupScore N d K π' := by
  have hc : ∀ A A', classPairProd N d π A A' = classPairProd N d π' A A' := by
    intro A A'
    simp only [SizeGroup_cpp_eq]
    refine Finset.prod_congr rfl fun a ha => Finset.prod_congr rfl fun b hb => ?_
    rw [Finset.mem_range] at ha hb
    rw [h a ha, h b hb]
  simp only [groupScore, hc]

/-! ### (c) The class table from the score -/

theorem frame_d_eq_classPairProd (fr : Frame) (A B : ℕ) (hAB : A ≠ B) :
    fr.d A B = classPairProd fr.g fr.lineD fr.piF A B := by
  rw [SizeGroup_cpp_split]
  show (shapeCG fr.g fr.lineD).cdProd fr.piF A B = _
  rw [SizeGroup_cd_eq, SizeGroup_X, SizeGroup_X, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun b _ => ?_
  by_cases h1 : fr.piF a = A ∧ fr.piF b = B
  · have : ¬ (fr.piF a = B ∧ fr.piF b = A) := fun h2 => hAB (h1.1.symm.trans h2.1)
    by_cases h : a < b <;> simp [h, h1, hAB]
  · by_cases h : a < b <;> simp [h, h1]

theorem frame_d_sq_eq_classPairProd (fr : Frame) (A : ℕ) :
    fr.d A A ^ 2 = classPairProd fr.g fr.lineD fr.piF A A := by
  have hX : fr.d A A = SizeGroup_X fr.g fr.lineD fr.piF A A := by
    show (shapeCG fr.g fr.lineD).cdProd fr.piF A A = SizeGroup_X fr.g fr.lineD fr.piF A A
    rw [SizeGroup_cd_eq, SizeGroup_X]
    simp only [or_self]
  rw [SizeGroup_cpp_split, hX, sq]

theorem classPairProd_le_score (fr : Frame) (A B : ℕ) (hA : A < fr.K) (hB : B < fr.K) :
    classPairProd fr.g fr.lineD fr.piF A B ≤ fr.score := by
  unfold Frame.score groupScore
  apply SizeGroup_le_foldl_max
  simp only [List.mem_flatMap, List.mem_range, List.mem_map]
  exact ⟨A, hA, B, hB, rfl⟩

/-- A score `≤ 2^λ'` bounds the whole class table by `2^λ'` and its diagonal by
`⌈2^{λ'/2}⌉`. -/
theorem frame_bounds_of_score (fr : Frame) (lam' : ℕ) (h : fr.score ≤ 2 ^ lam') :
    (∀ A B, A < fr.K → B < fr.K → fr.d A B ≤ 2 ^ lam') ∧
      ∀ A, A < fr.K → fr.d A A ≤ ⌈(2 : ℝ) ^ ((lam' : ℝ) / 2)⌉₊ := by
  have hsq : ∀ A, A < fr.K → fr.d A A ^ 2 ≤ 2 ^ lam' := fun A hA => by
    rw [frame_d_sq_eq_classPairProd]; exact (classPairProd_le_score fr A A hA hA).trans h
  refine ⟨fun A B hA hB => ?_, fun A hA => ?_⟩
  · by_cases hAB : A = B
    · subst hAB; exact (Nat.le_self_pow two_ne_zero _).trans (hsq A hA)
    · rw [frame_d_eq_classPairProd fr A B hAB]
      exact (classPairProd_le_score fr A B hA hB).trans h
  · have h1 : ((fr.d A A : ℝ)) ^ 2 ≤ ((2 : ℝ) ^ ((lam' : ℝ) / 2)) ^ 2 := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ ((lam' : ℝ) / 2)), ← Real.rpow_mul (by norm_num)]
      have : (lam' : ℝ) / 2 * ((2 : ℕ) : ℝ) = (lam' : ℕ) := by push_cast; ring
      rw [this, Real.rpow_natCast]
      exact_mod_cast hsq A hA
    have h2 := (le_of_pow_le_pow_left₀ two_ne_zero (by positivity) h1).trans (Nat.le_ceil _)
    exact_mod_cast h2

/-- Off-diagonal class sizes are positive when the line sizes are. -/
theorem frame_d_pos (fr : Frame) (hpos : ∀ a b, a < b → b < fr.g → 1 ≤ fr.lineD a b)
    (A B : ℕ) : 1 ≤ fr.d A B := by
  show 1 ≤ (shapeCG fr.g fr.lineD).cdProd fr.piF A B
  rw [SizeGroup_cd_eq]
  refine Finset.one_le_prod fun a ha => Finset.one_le_prod fun b hb => ?_
  rw [Finset.mem_range] at ha hb
  split_ifs with h1
  · exact hpos a b h1.1 hb
  · exact le_rfl

/-! ### (d) A good candidate exists (Part A's grouping lemma) -/

theorem exists_good_grouping (g K : ℕ) (hK : 1 ≤ K) (D : ℕ → ℕ → ℕ)
    (hD : ∀ a b, a < b → b < g → 1 ≤ D a b) (W P : ℝ)
    (hW : ∑ a ∈ Finset.range g, ∑ b ∈ (Finset.range g).erase a,
      Real.logb 2 (D (min a b) (max a b)) ≤ W)
    (hP : ∀ a < g, ∑ b ∈ (Finset.range g).erase a, Real.logb 2 (D (min a b) (max a b)) ≤ P) :
    ∃ k < K ^ g, groupScore g D K (groupMap g K k) ≤ 2 ^ gLam K W P g := by
  classical
  -- the weights on `ℕ` and on `Fin g`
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
  have hrowFin : ∀ a : Fin g, ∑ b ∈ Finset.univ.erase a, w a b = ∑ b ∈ Finset.range g, wN a b := by
    intro a
    rw [Finset.sum_erase _ (by simp [hw, hwN_diag])]
    exact Fin.sum_univ_eq_sum_range (wN a) g
  have hP' : ∀ a : Fin g, ∑ b ∈ Finset.univ.erase a, w a b ≤ P := by
    intro a; rw [hrowFin, hrow]; exact hP a a.2
  obtain ⟨π, hπ⟩ := grouping (ι := Fin g) K hK w hsymm hnn P hP'
  have hW' : ∑ a : Fin g, ∑ b ∈ Finset.univ.erase a, w a b ≤ W := by
    simp only [hrowFin]
    rw [Fin.sum_univ_eq_sum_range (fun a => ∑ b ∈ Finset.range g, wN a b) g]
    simp only [hrow]; exact hW
  -- the candidate
  set πL : List ℕ := List.ofFn fun i : Fin g => (π i : ℕ) with hπL
  have hlen : πL.length = g := by simp [hπL]
  have hltK : ∀ x ∈ πL, x < K := by
    intro x hx
    simp only [hπL, List.mem_ofFn] at hx
    obtain ⟨i, rfl⟩ := hx
    exact (π i).2
  obtain ⟨hk, hdig⟩ := groupMap_mrEncode g K πL hlen hltK
  refine ⟨_, hk, ?_⟩
  set πN : ℕ → ℕ := fun a => πL.getD a 0 with hπN
  have hπNv : ∀ a : Fin g, πN a = (π a : ℕ) := by
    intro a
    simp [hπN, hπL, List.getD_eq_getElem?_getD]
  rw [groupScore_congr g D K _ πN hdig]
  unfold groupScore
  apply SizeGroup_foldl_max_le _ _ _ (Nat.zero_le _)
  intro x hx
  simp only [List.mem_flatMap, List.mem_range, List.mem_map] at hx
  obtain ⟨A, hA, A', hA', rfl⟩ := hx
  rw [SizeGroup_cpp_eq]
  set s : Finset (ℕ × ℕ) := (Finset.range g ×ˢ Finset.range g).filter
    (fun p => p.1 ≠ p.2 ∧ πN p.1 = A ∧ πN p.2 = A') with hs
  have hprod : (∏ a ∈ Finset.range g, ∏ b ∈ Finset.range g,
      if a ≠ b ∧ πN a = A ∧ πN b = A' then D (min a b) (max a b) else 1) =
      ∏ p ∈ s, D (min p.1 p.2) (max p.1 p.2) := by
    rw [hs, Finset.prod_filter, Finset.prod_product]
  have hsum : ∑ p ∈ s, Real.logb 2 (D (min p.1 p.2) (max p.1 p.2)) =
      ∑ a : Fin g, ∑ b ∈ Finset.univ.erase a,
        (if π a = (⟨A, hA⟩ : Fin K) ∧ π b = (⟨A', hA'⟩ : Fin K) then w a b else 0) := by
    rw [hs, Finset.sum_filter, Finset.sum_product]
    have : ∀ a : Fin g, ∑ b ∈ Finset.univ.erase a,
        (if π a = (⟨A, hA⟩ : Fin K) ∧ π b = (⟨A', hA'⟩ : Fin K) then w a b else 0) =
        ∑ b : Fin g, (fun (x y : ℕ) => if x ≠ y ∧ πN x = A ∧ πN y = A' then
          Real.logb 2 (D (min x y) (max x y)) else 0) a b := by
      intro a
      rw [Finset.sum_erase _ (by simp [hw, hwN_diag])]
      refine Finset.sum_congr rfl fun b _ => ?_
      have e1 : (π a = (⟨A, hA⟩ : Fin K)) ↔ πN a = A := by rw [hπNv, Fin.ext_iff]
      have e2 : (π b = (⟨A', hA'⟩ : Fin K)) ↔ πN b = A' := by rw [hπNv, Fin.ext_iff]
      simp only [e1, e2, hw, hwN]
      by_cases hab : (a : ℕ) = b
      · simp [hab]
      · simp only [hab, ite_false, ne_eq, not_false_eq_true, true_and]
    rw [Finset.sum_congr rfl fun a _ => this a]
    exact (hsumFin _).symm
  have hL : ∑ p ∈ s, Real.logb 2 (D (min p.1 p.2) (max p.1 p.2)) ≤ (gLam K W P g : ℝ) := by
    rw [hsum]
    refine (hπ _ _).trans ?_
    refine le_trans ?_ ((Nat.le_ceil _).trans (by exact_mod_cast gLam_ge K W P g))
    have := div_le_div_of_nonneg_right hW' (by positivity : (0:ℝ) ≤ (K : ℝ) ^ 2)
    simp only [Fintype.card_fin]
    push_cast
    linarith
  rw [hprod]
  refine gs_prod_le_pow s _ (fun p hp => ?_) _ hL
  simp only [hs, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
  have hlt : min p.1 p.2 < max p.1 p.2 := by omega
  exact hD _ _ hlt (max_lt hp.1.1 hp.1.2)

/-! ### The candidate frames -/

theorem genFrame_g (G : RCNF) (K k : ℕ) : (genFrame G K k).g = K ^ 6 := by
  simp [genFrame, Frame.g, Frame.pi, listOf]

theorem genFrame_K (G : RCNF) (K k : ℕ) : (genFrame G K k).K = K := by
  rfl

theorem genFrame_lineD (G : RCNF) (K k k' : ℕ) :
    (genFrame G K k).lineD = (genFrame G K k').lineD := by
  simp [genFrame, Frame.lineD, Frame.baseShape, Frame.bN, Frame.bD, Frame.mu, listOf]

theorem genFrame_score (G : RCNF) (K k : ℕ) :
    (genFrame G K k).score = groupScore (K ^ 6) (genFrame G K 0).lineD K (groupMap (K ^ 6) K k) := by
  rw [Frame.score, genFrame_g, genFrame_K, genFrame_lineD G K k 0]
  apply groupScore_congr
  intro a ha
  simp [genFrame, Frame.piF, Frame.pi, getL, listOf, List.getD_eq_getElem?_getD, ha]

theorem sigFrame_g (ks : List ℕ) (s : ℕ) (fr : Frame) (k : ℕ) :
    (sigFrame ks s fr k).g = ks.headD 0 ^ 6 := by
  simp [sigFrame, Frame.g, Frame.pi, listOf]

theorem sigFrame_K (ks : List ℕ) (s : ℕ) (fr : Frame) (k : ℕ) :
    (sigFrame ks s fr k).K = ks.headD 0 := by
  rfl

theorem sigFrame_lineD (ks : List ℕ) (s : ℕ) (fr : Frame) (k k' : ℕ) :
    (sigFrame ks s fr k).lineD = (sigFrame ks s fr k').lineD := by
  simp [sigFrame, Frame.lineD, Frame.baseShape, Frame.bN, Frame.bD, Frame.mu, listOf]

theorem sigFrame_score (ks : List ℕ) (s : ℕ) (fr : Frame) (k : ℕ) :
    (sigFrame ks s fr k).score =
      groupScore (ks.headD 0 ^ 6) (sigFrame ks s fr 0).lineD (ks.headD 0)
        (groupMap (ks.headD 0 ^ 6) (ks.headD 0) k) := by
  rw [Frame.score, sigFrame_g, sigFrame_K, sigFrame_lineD ks s fr k 0]
  apply groupScore_congr
  intro a ha
  simp_all [sigFrame, Frame.piF, Frame.pi, getL, listOf, List.getD_eq_getElem?_getD]

end RingCSP.Alg
