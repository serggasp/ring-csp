module

public import RingCSP.UnifSeg.SZDefs
public import RingCSP.Unif.UZGroup

@[expose] public section

namespace RingCSP.UnifSeg

open RingCSPSpec RingCSP.Rcsp RingCSP.Alg RingCSP.Unif

/-! ### Private helpers (copied from `Unif/UZGroup.lean`, names prefixed `SZGroup_`) -/

private theorem SZGroup_le_foldl_max_init (l : List ℕ) (init : ℕ) : init ≤ l.foldl max init := by
  induction l generalizing init with
  | nil => simp
  | cons x l ih => simp only [List.foldl_cons]; exact le_trans (le_max_left _ _) (ih _)

private theorem SZGroup_le_foldl_max (l : List ℕ) (init x : ℕ) (hx : x ∈ l) :
    x ≤ l.foldl max init := by
  induction l generalizing init with
  | nil => simp at hx
  | cons y l ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · exact le_trans (le_max_right _ _) (SZGroup_le_foldl_max_init _ _)
    · exact ih _ hx

private theorem SZGroup_prod_flatMap {α : Type} (l : List α) (f : α → List ℕ) :
    (l.flatMap f).prod = (l.map fun a => (f a).prod).prod := by
  induction l with
  | nil => simp
  | cons x l ih => simp [List.flatMap_cons, List.prod_append, ih]

private theorem SZGroup_prod_map_range (N : ℕ) (f : ℕ → ℕ) :
    ((List.range N).map f).prod = ∏ i ∈ Finset.range N, f i := by
  induction N with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.prod_append, ih, Finset.prod_range_succ]; simp

private theorem SZGroup_prod_filterMap {α : Type} (l : List α) (c : α → Prop) [DecidablePred c]
    (v : α → ℕ) :
    (l.filterMap fun b => if c b then some (v b) else none).prod =
      (l.map fun b => if c b then v b else 1).prod := by
  induction l with
  | nil => simp
  | cons x l ih => by_cases hx : c x <;> simp [hx, ih]

private theorem SZGroup_prod_map_filter {α : Type} (l : List α) (p : α → Bool) (f : α → ℕ) :
    ((l.filter p).map f).prod = (l.map fun x => if p x then f x else 1).prod := by
  induction l with
  | nil => simp
  | cons x l ih => by_cases hx : p x <;> simp [hx, ih]

private theorem SZGroup_cpp_eq (N : ℕ) (D : ℕ → ℕ → ℕ) (π : ℕ → ℕ) (A B : ℕ) :
    classPairProd N D π A B = ∏ a ∈ Finset.range N, ∏ b ∈ Finset.range N,
      if a ≠ b ∧ π a = A ∧ π b = B then D (min a b) (max a b) else 1 := by
  unfold classPairProd
  rw [SZGroup_prod_flatMap, SZGroup_prod_map_range]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [SZGroup_prod_filterMap, SZGroup_prod_map_range]

private def SZGroup_X (N : ℕ) (D : ℕ → ℕ → ℕ) (π : ℕ → ℕ) (A B : ℕ) : ℕ :=
  ∏ a ∈ Finset.range N, ∏ b ∈ Finset.range N, if a < b ∧ π a = A ∧ π b = B then D a b else 1

private theorem SZGroup_cpp_split (N : ℕ) (D : ℕ → ℕ → ℕ) (π : ℕ → ℕ) (A B : ℕ) :
    classPairProd N D π A B = SZGroup_X N D π A B * SZGroup_X N D π B A := by
  rw [SZGroup_cpp_eq]
  have h2 : SZGroup_X N D π B A = ∏ a ∈ Finset.range N, ∏ b ∈ Finset.range N,
      if b < a ∧ π b = B ∧ π a = A then D b a else 1 := by
    unfold SZGroup_X; exact Finset.prod_comm
  rw [h2, SZGroup_X, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun b _ => ?_
  rcases lt_trichotomy a b with h | h | h
  · have : ¬ b < a := by omega
    simp [h, this, h.ne, min_eq_left h.le, max_eq_right h.le]
  · subst h; simp
  · have : ¬ a < b := by omega
    simp [h, this, h.ne', min_eq_right h.le, max_eq_left h.le, and_comm]

private theorem SZGroup_cd_eq (N : ℕ) (D : ℕ → ℕ → ℕ) (μ : ℕ → ℕ) (A B : ℕ) :
    (shapeCG N D).cdProd μ A B = ∏ a ∈ Finset.range N, ∏ b ∈ Finset.range N,
      if a < b ∧ ((μ a = A ∧ μ b = B) ∨ (μ a = B ∧ μ b = A)) then D a b else 1 := by
  unfold CG.cdProd edgesOver pairs
  rw [List.filter_flatMap, List.map_flatMap, SZGroup_prod_flatMap, SZGroup_prod_map_range]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [List.filter_map, List.map_map, SZGroup_prod_map_filter, SZGroup_prod_map_filter]
  erw [SZGroup_prod_map_range]
  refine Finset.prod_congr rfl fun b _ => ?_
  by_cases h : a < b <;> simp [h, shapeCG]

private theorem SZGroup_d_eq (fr : SFrame) (A B : ℕ) (hAB : A ≠ B) :
    fr.d A B = classPairProd fr.g fr.lineD fr.piF A B := by
  rw [SZGroup_cpp_split]
  show (shapeCG fr.g fr.lineD).cdProd fr.piF A B = _
  rw [SZGroup_cd_eq, SZGroup_X, SZGroup_X, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun b _ => ?_
  by_cases h1 : fr.piF a = A ∧ fr.piF b = B
  · have : ¬ (fr.piF a = B ∧ fr.piF b = A) := fun h2 => hAB (h1.1.symm.trans h2.1)
    by_cases h : a < b <;> simp [h, h1, hAB]
  · by_cases h : a < b <;> simp [h, h1]

private theorem SZGroup_d_sq_eq (fr : SFrame) (A : ℕ) :
    fr.d A A ^ 2 = classPairProd fr.g fr.lineD fr.piF A A := by
  have hX : fr.d A A = SZGroup_X fr.g fr.lineD fr.piF A A := by
    show (shapeCG fr.g fr.lineD).cdProd fr.piF A A = SZGroup_X fr.g fr.lineD fr.piF A A
    rw [SZGroup_cd_eq, SZGroup_X]
    simp only [or_self]
  rw [SZGroup_cpp_split, hX, sq]

private theorem SZGroup_cpp_le_score (fr : SFrame) (A B : ℕ) (hA : A < fr.K) (hB : B < fr.K) :
    classPairProd fr.g fr.lineD fr.piF A B ≤ fr.score := by
  unfold SFrame.score groupScore
  apply SZGroup_le_foldl_max
  simp only [List.mem_flatMap, List.mem_range, List.mem_map]
  exact ⟨A, hA, B, hB, rfl⟩

/-- A grouping `π` with values `< K` on `[0, g)` as a candidate index. -/
private theorem SZGroup_cand (g K : ℕ) (π : ℕ → ℕ) (hπ : ∀ a < g, π a < K) :
    ∃ k < K ^ g, ∀ a < g, groupMap g K k a = π a := by
  set πL : List ℕ := List.ofFn fun i : Fin g => π i with hπL
  have hlen : πL.length = g := by simp [hπL]
  have hltK : ∀ x ∈ πL, x < K := by
    intro x hx
    simp only [hπL, List.mem_ofFn] at hx
    obtain ⟨i, rfl⟩ := hx
    exact hπ _ i.2
  obtain ⟨hk, hdig⟩ := groupMap_mrEncode g K πL hlen hltK
  refine ⟨_, hk, fun a ha => ?_⟩
  rw [hdig a ha]
  simp [hπL, List.getD_eq_getElem?_getD, ha]

/-- **Z02.** -/
theorem d_le_of_scoreS (fr : SFrame) (lam' : ℕ) (h : fr.score ≤ 2 ^ lam') (A B : ℕ)
    (hA : A < fr.K) (hB : B < fr.K) :
    (A ≠ B → fr.d A B ≤ 2 ^ lam') ∧ (A = B → fr.d A A ≤ ⌈(2 : ℝ) ^ ((lam' : ℝ) / 2)⌉₊) := by
  have hsq : fr.d A A ^ 2 ≤ 2 ^ lam' := by
    rw [SZGroup_d_sq_eq]; exact (SZGroup_cpp_le_score fr A A hA hA).trans h
  refine ⟨fun hAB => ?_, fun _ => ?_⟩
  · rw [SZGroup_d_eq fr A B hAB]
    exact (SZGroup_cpp_le_score fr A B hA hB).trans h
  · have h1 : ((fr.d A A : ℝ)) ^ 2 ≤ ((2 : ℝ) ^ ((lam' : ℝ) / 2)) ^ 2 := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ ((lam' : ℝ) / 2)), ← Real.rpow_mul (by norm_num)]
      have : (lam' : ℝ) / 2 * ((2 : ℕ) : ℝ) = (lam' : ℕ) := by push_cast; ring
      rw [this, Real.rpow_natCast]
      exact_mod_cast hsq
    have h2 := (le_of_pow_le_pow_left₀ two_ne_zero (by positivity) h1).trans (Nat.le_ceil _)
    exact_mod_cast h2

theorem exists_gen_candidateS (sd : SData) (K : ℕ) (hK : 1 ≤ K) (π : ℕ → ℕ)
    (hπ : ∀ a < K ^ 6, π a < K) :
    ∃ k < K ^ (K ^ 6), (genFrameS sd K k).score =
      groupScore (K ^ 6) (genFrameS sd K 0).lineD K π := by
  obtain ⟨k, hk, hkπ⟩ := SZGroup_cand (K ^ 6) K π hπ
  refine ⟨k, hk, ?_⟩
  have hg : ∀ k', (genFrameS sd K k').g = K ^ 6 := fun k' => by
    simp [genFrameS, SFrame.g, SFrame.pi, listOf]
  have hL : (genFrameS sd K k).lineD = (genFrameS sd K 0).lineD := by
    simp [genFrameS, SFrame.lineD, SFrame.baseShape, SFrame.bN, SFrame.bD, SFrame.mu, listOf]
  rw [SFrame.score, hg, hL]
  show groupScore _ _ K _ = _
  apply groupScore_congr
  intro a ha
  rw [← hkπ a ha]
  simp [genFrameS, SFrame.piF, SFrame.pi, getL, listOf, List.getD_eq_getElem?_getD, ha]

theorem exists_amp_candidateS (K' g' l0 : ℕ) (ks : List SLevel) (st : STab) (s : ℕ) (fr : SFrame)
    (hK : 1 ≤ K') (π : ℕ → ℕ) (hπ : ∀ a < g', π a < K') :
    ∃ k < K' ^ g', (ampFrameS ((K', g', l0) :: ks) st s fr k).score =
      groupScore g' (ampFrameS ((K', g', l0) :: ks) st s fr 0).lineD K' π := by
  obtain ⟨k, hk, hkπ⟩ := SZGroup_cand g' K' π hπ
  refine ⟨k, hk, ?_⟩
  have hg : ∀ k', (ampFrameS ((K', g', l0) :: ks) st s fr k').g = g' := fun k' => by
    simp [ampFrameS, RingCSP.UnifSeg.hK, hG, SFrame.g, SFrame.pi, listOf]
  have hL : (ampFrameS ((K', g', l0) :: ks) st s fr k).lineD =
      (ampFrameS ((K', g', l0) :: ks) st s fr 0).lineD := by
    simp [ampFrameS, RingCSP.UnifSeg.hK, hG, SFrame.lineD, SFrame.baseShape, SFrame.bN, SFrame.bD, SFrame.mu,
      listOf]
  rw [SFrame.score, hg, hL]
  show groupScore _ _ K' _ = _
  apply groupScore_congr
  intro a ha
  rw [← hkπ a ha]
  simp [ampFrameS, RingCSP.UnifSeg.hK, hG, SFrame.piF, SFrame.pi, getL, listOf, List.getD_eq_getElem?_getD, ha]

end RingCSP.UnifSeg
