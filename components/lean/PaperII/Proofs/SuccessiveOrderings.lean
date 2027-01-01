/-
Towards `cor:successive-orderings`, reduction form (`PaperII.Batch4.CorSuccessiveOrderingsR`).
Does not depend on `TandonHyp`. **Status: part (i) complete, part (ii) started; the main theorem is
not yet stated here.**

Part (i): `part1` (the count is the coefficient of `z^{k+1}` of `surjSum (n+1)` of `Succ.data1`)
and `side1` (scopes `≤ 3`, degree bound, `encLen ≤ (2n+1)^27`, sizes). Route: a nonzero term of the
surjection sum has `⊥ = 0` and labels `a_v` a bijection onto `{1, …, n}` (`term_eq`); summing over
`c_v` gives `z` for a vertex before all its neighbours and `1` otherwise (`sum_hval`, `surjSum1`);
these are the bad vertices and the first vertex (`card_good`, `card_valid`).
Part (ii): constraint values (`prod_C2`) only; comparisons and the rest are in SuccessiveOrderings2.lean,
summation, the reindexing through `Succ.oth`, side conditions (`n0 = 3n-2`, `m0 ≤ 2n² + 4n`).
-/
import PaperII.Proofs.OrderEnc

namespace PaperII.Batch4.SuccProof

open PaperII.Batch1 PaperII.Batch2 PaperII.Batch4.OrderEnc Polynomial

variable (X : SGraph)

lemma eqOn_val {N : ℕ} (s : Finset (Fin N)) (A : Fin N → ℤ) {u w : Fin N} (hu : u ∈ s) (hw : w ∈ s) :
    eqOn (fun u v => if u ∈ s ∧ v ∈ s then decide (A u < A v) else false) u w = decide (A u = A w) := by
  simp only [eqOn, hu, hw, and_self, ite_true]
  by_cases h : A u = A w
  · simp [h]
  · rcases lt_or_gt_of_ne h with h' | h' <;> simp [h, h', not_lt.2 h'.le]

lemma lt_val {N : ℕ} (s : Finset (Fin N)) (A : Fin N → ℤ) {u w : Fin N} (hu : u ∈ s) (hw : w ∈ s) :
    (fun u v => if u ∈ s ∧ v ∈ s then decide (A u < A v) else false) u w = decide (A u < A w) := by
  simp [hu, hw]

lemma ite_congr' {α : Type*} {b c : Prop} {_ : Decidable b} {_ : Decidable c} {x y u v : α}
    (h : b ↔ c) (h1 : x = u) (h2 : y = v) : ite b x y = ite c u v := by
  subst h1 h2
  by_cases hb : b
  · rw [if_pos hb, if_pos (h.1 hb)]
  · rw [if_neg hb, if_neg (mt h.2 hb)]

/-- Small values: `0, 1, -1, z - 1`. -/
def Small (p : ℚ[X]) : Prop := p = 0 ∨ p = 1 ∨ p = -1 ∨ p = Polynomial.X - 1

lemma Small.bits {p : ℚ[X]} (h : Small p) : polyBits p ≤ 6 := by
  rcases h with rfl | rfl | rfl | rfl
  · rw [polyBits_zero]; omega
  · rw [polyBits_one]; omega
  · rw [polyBits_neg_one]; omega
  · rw [polyBits_X_sub_one]

lemma Small.deg {p : ℚ[X]} (h : Small p) : p.natDegree ≤ 1 := by
  rcases h with rfl | rfl | rfl | rfl
  · simp
  · simp
  · simp
  · rw [← C_1]; exact natDegree_X_sub_C_le 1

lemma length_nbrs {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) :
    (nbrs G v).length ≤ n := (List.length_filter_le _ _).trans (by simp)

lemma length_flatMap_nbrs {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {β : Type}
    (g : Fin n → Fin n → List β) (hg : ∀ v u, (g v u).length ≤ 2) :
    ((List.finRange n).flatMap fun v => (nbrs G v).flatMap (g v)).length ≤ 2 * n * n := by
  rw [List.length_flatMap]
  calc ((List.finRange n).map fun v => ((nbrs G v).flatMap (g v)).length).sum
      ≤ ((List.finRange n).map fun _ => 2 * n).sum := by
        apply List.sum_le_sum
        intro v _
        rw [List.length_flatMap]
        calc ((nbrs G v).map fun u => (g v u).length).sum ≤ ((nbrs G v).map fun _ => 2).sum :=
              List.sum_le_sum fun u _ => hg v u
          _ = 2 * (nbrs G v).length := by simp [mul_comm]
          _ ≤ 2 * n := Nat.mul_le_mul_left _ (length_nbrs G v)
    _ = 2 * n * n := by simp [mul_comm]

/-! ## Part (i) -/

section one

variable {X}

/-- The value of `g_v` in terms of the values of `c_v`, `a_v` and `⊥`. -/
noncomputable def gval {J : ℕ} (c a b : Fin J) : ℚ[X] :=
  if c = b then 1 else if c = a ∧ a ≠ b then Polynomial.X - 1 else 0

lemma prod_C1 (f : Option (Fin X.n)) {J : ℕ} (a : Fin (Succ.data1 X f).n → Fin J) :
    ((Succ.data1 X f).C.map fun c => c.f fun x => ((a ↑x : ℕ) : ℤ)).prod =
      ∏ v, gval (a (Succ.ic X v)) (a (Succ.ia X v)) (a (Succ.ibot X)) := by
  rw [Fin.prod_univ_def]
  simp only [Succ.data1, List.map_map]
  congr 1
  refine List.map_congr_left fun v _ => ?_
  simp only [Function.comp_apply]
  refine (ocOfLt_f (N := 2 * X.n + 1) _ _ (fun y => ((a y : ℕ) : ℤ))).trans ?_
  have h1 : Succ.ic X v ∈ ({Succ.ic X v, Succ.ia X v, Succ.ibot X} : Finset _) := by simp
  have h2 : Succ.ia X v ∈ ({Succ.ic X v, Succ.ia X v, Succ.ibot X} : Finset _) := by simp
  have h3 : Succ.ibot X ∈ ({Succ.ic X v, Succ.ia X v, Succ.ibot X} : Finset _) := by simp
  rw [eqOn_val _ _ h1 h3, eqOn_val _ _ h1 h2, eqOn_val _ _ h2 h3]
  simp only [gval, Nat.cast_inj, Fin.val_inj, decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not]

lemma mem_nbrs {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v u : Fin n) :
    u ∈ nbrs G v ↔ G.Adj v u := by
  simp [nbrs]

lemma cmp1 (f : Option (Fin X.n)) {J : ℕ} (a : Fin (2 * X.n + 1) → Fin J) :
    (∀ h ∈ (Succ.data1 X f).H, h.holds (fun x => ((a x : ℕ) : ℤ))) ↔
      (∀ v, a (Succ.ibot X) < a (Succ.ia X v)) ∧
      (∀ v u, X.G.Adj v u → a (Succ.ic X v) < a (Succ.ia X u)) ∧
      (∀ f₀ ∈ f, ∀ w, w ≠ f₀ → a (Succ.ia X f₀) < a (Succ.ia X w)) := by
  let A : Fin (2 * X.n + 1) → ℤ := fun x => ((a x : ℕ) : ℤ)
  change (∀ h ∈ ((List.finRange X.n).map (fun v => ltC (Succ.ibot X) (Succ.ia X v)) ++
      (List.finRange X.n).flatMap (fun v => (nbrs X.G v).map fun u => ltC (Succ.ic X v) (Succ.ia X u)) ++
      (match f with
        | none => []
        | some f₀ => ((List.finRange X.n).filter (· ≠ f₀)).map fun w =>
            ltC (Succ.ia X f₀) (Succ.ia X w))), h.holds A) ↔ _
  have key : ∀ u w : Fin (2 * X.n + 1), (ltC u w).holds A ↔ a u < a w := fun u w => by
    rw [ltC_holds]; simp only [A, Nat.cast_lt, Fin.val_fin_lt]
  simp only [List.forall_mem_append, List.forall_mem_map, List.forall_mem_flatMap, key,
    List.mem_finRange, mem_nbrs, forall_const]
  cases f with
  | none => simp
  | some f₀ =>
    simp only [Option.mem_def, Option.some.injEq, forall_eq', List.forall_mem_map,
      List.forall_mem_filter, List.mem_finRange, key, decide_eq_true_eq, forall_const]
    tauto

lemma idx_cases (i : Fin (2 * X.n + 1)) :
    (∃ v, i = Succ.ia X v) ∨ (∃ v, i = Succ.ic X v) ∨ i = Succ.ibot X := by
  by_cases h1 : (i : ℕ) < X.n
  · exact Or.inl ⟨⟨i, h1⟩, Fin.ext rfl⟩
  · by_cases h2 : (i : ℕ) < 2 * X.n
    · exact Or.inr (Or.inl ⟨⟨i - X.n, by omega⟩, Fin.ext (by simp [Succ.ic]; omega)⟩)
    · exact Or.inr (Or.inr (Fin.ext (by simp [Succ.ibot]; omega)))

/-- The labels `a_v` form a bijection onto `{1, …, n}` (with `f` first). -/
def Valid (f : Option (Fin X.n)) (α : Fin X.n → Fin (X.n + 1)) : Prop :=
  (∀ v, (α v : ℕ) ≠ 0) ∧ Function.Injective α ∧ (∀ f₀ ∈ f, ∀ w, w ≠ f₀ → α f₀ < α w)

/-- The factor of `v` once `⊥ = 0`. -/
noncomputable def hval (α : Fin X.n → Fin (X.n + 1)) (c : Fin (X.n + 1)) (v : Fin X.n) : ℚ[X] :=
  if (c : ℕ) = 0 then 1 else if c = α v ∧ ∀ u, X.G.Adj v u → α v < α u then Polynomial.X - 1 else 0

lemma image_eq (α : Fin X.n → Fin (X.n + 1)) (h0 : ∀ v, (α v : ℕ) ≠ 0) (hi : Function.Injective α) :
    Finset.univ.image α = Finset.univ.erase 0 := by
  apply Finset.eq_of_subset_of_card_le
  · intro y hy
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hy
    exact Finset.mem_erase.2 ⟨fun h => h0 v (by rw [h]; rfl), Finset.mem_univ _⟩
  · rw [Finset.card_image_of_injective _ hi, Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp

open Classical in
lemma term_eq (f : Option (Fin X.n)) (a : Fin (2 * X.n + 1) → Fin (X.n + 1)) :
    (if Function.Surjective a ∧ ((∀ v, a (Succ.ibot X) < a (Succ.ia X v)) ∧
      (∀ v u, X.G.Adj v u → a (Succ.ic X v) < a (Succ.ia X u)) ∧
      (∀ f₀ ∈ f, ∀ w, w ≠ f₀ → a (Succ.ia X f₀) < a (Succ.ia X w)))
      then ∏ v, gval (a (Succ.ic X v)) (a (Succ.ia X v)) (a (Succ.ibot X)) else 0) =
    if (a (Succ.ibot X) : ℕ) = 0 ∧ Valid f (fun v => a (Succ.ia X v)) then
      ∏ v, hval (fun v => a (Succ.ia X v)) (a (Succ.ic X v)) v else 0 := by
  by_cases hA : (a (Succ.ibot X) : ℕ) = 0 ∧ Valid f (fun v => a (Succ.ia X v))
  · rw [if_pos hA]
    obtain ⟨hb, h0, hinj, hf⟩ := hA
    have hsurj : Function.Surjective a := by
      intro y
      by_cases hy : (y : ℕ) = 0
      · exact ⟨Succ.ibot X, Fin.ext (hb.trans hy.symm)⟩
      · have : y ∈ Finset.univ.image (fun v => a (Succ.ia X v)) := by
          rw [image_eq _ h0 hinj]
          exact Finset.mem_erase.2 ⟨fun h => hy (by rw [h]; rfl), Finset.mem_univ _⟩
        obtain ⟨v, -, hv⟩ := Finset.mem_image.1 this
        exact ⟨_, hv⟩
    have hbot : ∀ v, a (Succ.ibot X) < a (Succ.ia X v) := fun v => by
      rw [Fin.lt_def, hb]; exact Nat.pos_of_ne_zero (h0 v)
    have hf' : ∀ f₀ ∈ f, ∀ w, w ≠ f₀ → a (Succ.ia X f₀) < a (Succ.ia X w) := hf
    have h0' : ∀ u, a (Succ.ia X u) ≠ 0 := fun u h => h0 u (by simp [h])
    have e : (if Function.Surjective a ∧ ((∀ v, a (Succ.ibot X) < a (Succ.ia X v)) ∧
        (∀ v u, X.G.Adj v u → a (Succ.ic X v) < a (Succ.ia X u)) ∧
        (∀ f₀ ∈ f, ∀ w, w ≠ f₀ → a (Succ.ia X f₀) < a (Succ.ia X w)))
        then ∏ v, gval (a (Succ.ic X v)) (a (Succ.ia X v)) (a (Succ.ibot X)) else 0) =
        ∏ v, if ∀ u, X.G.Adj v u → a (Succ.ic X v) < a (Succ.ia X u) then
          gval (a (Succ.ic X v)) (a (Succ.ia X v)) (a (Succ.ibot X)) else 0 := by
      by_cases hP : ∀ v u, X.G.Adj v u → a (Succ.ic X v) < a (Succ.ia X u)
      · rw [if_pos ⟨hsurj, hbot, hP, hf'⟩]
        exact Finset.prod_congr rfl fun v _ => (if_pos (hP v)).symm
      · rw [if_neg (fun h => hP h.2.2.1)]
        push Not at hP
        obtain ⟨v, u, huv, hlt⟩ := hP
        exact (Finset.prod_eq_zero (Finset.mem_univ v) (if_neg fun h => absurd (h u huv) (not_lt.2 hlt))).symm
    rw [e]
    refine Finset.prod_congr rfl fun v _ => ?_
    have hb' : a (Succ.ibot X) = 0 := Fin.ext hb
    unfold gval hval
    rw [hb']
    by_cases hc : a (Succ.ic X v) = 0
    · have : ∀ u, X.G.Adj v u → a (Succ.ic X v) < a (Succ.ia X u) := fun u _ => by
        rw [hc, Fin.lt_def]; exact Nat.pos_of_ne_zero (h0 u)
      simp [hc, this, h0']
    · have hc' : ¬ ((a (Succ.ic X v) : ℕ) = 0) := fun h => hc (Fin.ext h)
      simp only [hc, hc', if_false]
      by_cases he : a (Succ.ic X v) = a (Succ.ia X v)
      · have hne : a (Succ.ia X v) ≠ 0 := h0' v
        simp only [he, hne, ne_eq, not_false_eq_true, and_true, true_and, if_true]
      · simp [he]
  · rw [if_neg hA, ite_eq_right_iff]
    rintro ⟨hsurj, hbot, hcmp, hf⟩
    by_contra hne
    apply hA
    set α : Fin X.n → Fin (X.n + 1) := fun v => a (Succ.ia X v) with hα
    have hg : ∀ v, a (Succ.ic X v) = a (Succ.ibot X) ∨ a (Succ.ic X v) = α v := by
      intro v
      by_contra h
      push Not at h
      exact hne (Finset.prod_eq_zero (Finset.mem_univ v)
        (by rw [gval, if_neg h.1, if_neg (fun h' => h.2 h'.1)]))
    have hrange : ∀ i, a i ∈ insert (a (Succ.ibot X)) (Finset.univ.image α) := by
      intro i
      rcases idx_cases i with ⟨v, rfl⟩ | ⟨v, rfl⟩ | rfl
      · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem α (Finset.mem_univ v))
      · rcases hg v with h | h
        · rw [h]; exact Finset.mem_insert_self _ _
        · rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ v))
      · exact Finset.mem_insert_self _ _
    have hcard : X.n + 1 ≤ (insert (a (Succ.ibot X)) (Finset.univ.image α)).card := by
      have : Finset.univ ⊆ insert (a (Succ.ibot X)) (Finset.univ.image α) := fun y _ => by
        obtain ⟨i, rfl⟩ := hsurj y; exact hrange i
      simpa using Finset.card_le_card this
    have himg : (Finset.univ.image α).card = X.n := by
      have h1 := Finset.card_insert_le (a (Succ.ibot X)) (Finset.univ.image α)
      have h2 : (Finset.univ.image α).card ≤ X.n := Finset.card_image_le.trans (by simp)
      omega
    have hinj : Function.Injective α := by
      have := Finset.card_image_iff.1 (himg.trans (by simp))
      exact fun x y h => this (Finset.mem_coe.2 (Finset.mem_univ x)) (Finset.mem_coe.2 (Finset.mem_univ y)) h
    have hb : (a (Succ.ibot X) : ℕ) = 0 := by
      have h0 : (0 : Fin (X.n + 1)) ∈ insert (a (Succ.ibot X)) (Finset.univ.image α) := by
        obtain ⟨i, hi⟩ := hsurj 0; rw [← hi]; exact hrange i
      rcases Finset.mem_insert.1 h0 with h | h
      · rw [← h]; rfl
      · obtain ⟨v, -, hv⟩ := Finset.mem_image.1 h
        have := hbot v
        change a (Succ.ibot X) < α v at this
        rw [hv] at this
        exact absurd this (Fin.not_lt_zero _)
    refine ⟨hb, fun v => ?_, hinj, hf⟩
    have := hbot v
    rw [Fin.lt_def, hb] at this
    exact Nat.pos_iff_ne_zero.1 this

/-- The variables `a_v`, `c_v`, `⊥` of (i) as a product. -/
def splitEquiv (J : ℕ) : (Fin (2 * X.n + 1) → Fin J) ≃ (Fin X.n → Fin J) × (Fin X.n → Fin J) × Fin J where
  toFun a := (fun v => a (Succ.ia X v), fun v => a (Succ.ic X v), a (Succ.ibot X))
  invFun p i := if h : (i : ℕ) < X.n then p.1 ⟨i, h⟩
    else if h2 : (i : ℕ) < 2 * X.n then p.2.1 ⟨i - X.n, by omega⟩ else p.2.2
  left_inv a := by
    funext i
    rcases idx_cases i with ⟨v, rfl⟩ | ⟨v, rfl⟩ | rfl
    · simp [Succ.ia]
    · have : ¬ ((Succ.ic X v : ℕ) < X.n) := by simp [Succ.ic]
      have h2 : (Succ.ic X v : ℕ) < 2 * X.n := by simp [Succ.ic]; omega
      simp only [this, h2, dif_neg, dif_pos, not_false_eq_true]
      congr 1; ext; simp [Succ.ic]
    · have : ¬ ((Succ.ibot X : ℕ) < X.n) := by simp [Succ.ibot]; omega
      have h2 : ¬ ((Succ.ibot X : ℕ) < 2 * X.n) := by simp [Succ.ibot]
      simp only [this, h2, dif_neg, not_false_eq_true]
  right_inv p := by
    obtain ⟨α, γ, b⟩ := p
    simp only [Prod.mk.injEq]
    refine ⟨funext fun v => ?_, funext fun v => ?_, ?_⟩
    · simp [Succ.ia]
    · have : ¬ ((Succ.ic X v : ℕ) < X.n) := by simp [Succ.ic]
      have h2 : (Succ.ic X v : ℕ) < 2 * X.n := by simp [Succ.ic]; omega
      simp only [this, h2, dif_neg, dif_pos, not_false_eq_true]
      congr 1; ext; simp [Succ.ic]
    · have : ¬ ((Succ.ibot X : ℕ) < X.n) := by simp [Succ.ibot]; omega
      have h2 : ¬ ((Succ.ibot X : ℕ) < 2 * X.n) := by simp [Succ.ibot]
      simp only [this, h2, dif_neg, not_false_eq_true]

/-- `v` comes before all its neighbours. -/
def Good (α : Fin X.n → Fin (X.n + 1)) (v : Fin X.n) : Prop := ∀ u, X.G.Adj v u → α v < α u

open Classical in
lemma sum_hval (α : Fin X.n → Fin (X.n + 1)) (v : Fin X.n) (h0 : (α v : ℕ) ≠ 0) :
    ∑ c, hval α c v = if Good α v then Polynomial.X else 1 := by
  have e : ∀ c, hval α c v = (if c = 0 then 1 else 0) +
      (if c = α v then (if Good α v then Polynomial.X - 1 else 0) else 0) := by
    intro c
    unfold hval Good
    by_cases hc : c = 0
    · have : c ≠ α v := fun h => h0 (by rw [← h, hc]; rfl)
      simp [hc, this]
      intro h; exact absurd h (by rw [← hc]; exact this)
    · have hc' : (c : ℕ) ≠ 0 := fun h => hc (Fin.ext h)
      have h0f : α v ≠ 0 := fun h => h0 (by rw [h]; rfl)
      by_cases he : c = α v <;> simp [hc, hc', he, h0f]
  simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  split_ifs <;> ring

open Classical in
lemma surjSum1 (hn : 1 ≤ X.n) (f : Option (Fin X.n)) :
    (Succ.data1 X f).surjSum (X.n + 1) =
      ∑ α, if Valid f α then Polynomial.X ^ (Finset.univ.filter (Good α)).card else 0 := by
  unfold OrderCspData.surjSum
  rw [Finset.sum_filter]
  have step1 : ∀ a : Fin (Succ.data1 X f).n → Fin (X.n + 1),
      (if Function.Surjective a ∧ ∀ h ∈ (Succ.data1 X f).H, h.holds (fun x => ((a x : ℕ) : ℤ)) then
        ((Succ.data1 X f).C.map fun c => c.f fun x => ((a ↑x : ℕ) : ℤ)).prod else 0) =
      if (a (Succ.ibot X) : ℕ) = 0 ∧ Valid f (fun v => a (Succ.ia X v)) then
        ∏ v, hval (fun v => a (Succ.ia X v)) (a (Succ.ic X v)) v else 0 := by
    intro a
    exact (ite_congr' (and_congr Iff.rfl (cmp1 f a)) (prod_C1 f a) rfl).trans (term_eq f a)
  rw [Finset.sum_congr rfl fun a _ => step1 a]
  refine (Fintype.sum_equiv (splitEquiv (X.n + 1)) _
    (fun p => if (p.2.2 : ℕ) = 0 ∧ Valid f p.1 then ∏ v, hval p.1 (p.2.1 v) v else 0)
    (fun _ => rfl)).trans ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Fintype.sum_prod_type]
  by_cases hV : Valid f α
  · have e2 : ∀ γ : Fin X.n → Fin (X.n + 1), (∑ b : Fin (X.n + 1),
        if (b : ℕ) = 0 ∧ Valid f α then ∏ v, hval α (γ v) v else 0) = ∏ v, hval α (γ v) v := by
      intro γ
      rw [Finset.sum_eq_single (0 : Fin (X.n + 1))]
      · simp [hV]
      · intro b _ hb; rw [if_neg]; exact fun h => hb (Fin.ext h.1)
      · simp
    simp only [e2, if_pos hV]
    rw [← Fintype.prod_sum (fun v c => hval α c v)]
    rw [Finset.prod_congr rfl fun v _ => sum_hval α v (hV.1 v)]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  · simp [hV]

open Classical in
lemma coeff1 (hn : 1 ≤ X.n) (f : Option (Fin X.n)) (k : ℕ) :
    ((Succ.data1 X f).surjSum (X.n + 1)).coeff (k + 1) =
      ((Finset.univ.filter fun α => Valid f α ∧ (Finset.univ.filter (Good α)).card = k + 1).card : ℚ) := by
  rw [surjSum1 hn f, Polynomial.finsetSum_coeff, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  by_cases hV : Valid f α
  · simp only [hV, if_true, true_and, Polynomial.coeff_X_pow]
    split_ifs with h1 h2 h2 <;> simp_all [eq_comm]
  · simp [hV]

open Classical in
lemma card_good (π : Fin X.n → Fin X.n) (hπ : Function.Bijective π) (hn : 1 ≤ X.n) :
    (Finset.univ.filter fun v => ∀ u, X.G.Adj v u → π v < π u).card =
      (Finset.univ.filter fun v => X.Bad π v).card + 1 := by
  obtain ⟨v0, hv0⟩ := hπ.2 ⟨0, hn⟩
  have e : (Finset.univ.filter fun v => ∀ u, X.G.Adj v u → π v < π u) =
      insert v0 (Finset.univ.filter fun v => X.Bad π v) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    unfold SGraph.Bad
    constructor
    · intro h
      by_cases hv : v = v0
      · exact Or.inl hv
      · refine Or.inr ⟨fun h0 => hv (hπ.1 ?_), h⟩
        rw [hv0]; exact Fin.ext h0
    · rintro (rfl | ⟨-, h⟩)
      · intro u hu
        have hne : u ≠ v := fun h => X.G.loopless.irrefl _ (h ▸ hu)
        have : π u ≠ π v := fun h => hne (hπ.1 h)
        rw [Fin.lt_def, hv0]
        exact Nat.pos_of_ne_zero fun h => this (by rw [hv0]; exact Fin.ext h)
      · exact h
  have h00 : (π v0 : ℕ) = 0 := by rw [hv0]
  rw [e, Finset.card_insert_of_notMem]
  intro hmem
  exact (Finset.mem_filter.1 hmem).2.1 h00

open Classical in
lemma card_valid (hn : 1 ≤ X.n) (f : Option (Fin X.n)) (k : ℕ) :
    (Finset.univ.filter fun α => Valid f α ∧ (Finset.univ.filter (Good α)).card = k + 1).card =
      X.badCount k f := by
  unfold SGraph.badCount
  symm
  refine Finset.card_nbij' (fun π v => (π v).succ) (fun α v => ⟨(α v : ℕ) - 1, by omega⟩)
    ?_ ?_ ?_ ?_
  · intro π hπ
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hπ ⊢
    obtain ⟨hb, hf, hk⟩ := hπ
    have hg : ∀ v, Good (fun v => (π v).succ) v ↔ ∀ u, X.G.Adj v u → π v < π u := fun v => by
      simp [Good, Fin.succ_lt_succ_iff]
    refine ⟨⟨fun v => by simp, fun x y h => hb.1 (Fin.succ_injective _ h), fun f₀ hf₀ w hw => ?_⟩, ?_⟩
    · rw [Fin.succ_lt_succ_iff]
      have h0 := hf f₀ hf₀
      have : π w ≠ π f₀ := fun h => hw (hb.1 h)
      rw [Fin.lt_def, h0]
      exact Nat.pos_of_ne_zero fun h => this (Fin.ext (h.trans h0.symm))
    · rw [← hk, ← card_good π hb hn]
      congr 1; ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hg v
  · intro α hα
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hα ⊢
    obtain ⟨⟨h0, hinj, hf⟩, hk⟩ := hα
    set π : Fin X.n → Fin X.n := fun v => ⟨(α v : ℕ) - 1, by omega⟩ with hπdef
    have hα' : α = fun v => (π v).succ := by
      funext v; ext; simp only [hπdef, Fin.val_succ]; have := h0 v; omega
    have hπi : Function.Injective π := fun x y h => by
      apply hinj; rw [hα']; simp only [h]
    have hπb : Function.Bijective π := Finite.injective_iff_bijective.1 hπi
    refine ⟨hπb, fun f₀ hf₀ => ?_, ?_⟩
    · obtain ⟨w, hw⟩ := hπb.2 ⟨0, hn⟩
      by_cases hwf : w = f₀
      · show (π f₀ : ℕ) = 0
        rw [← hwf, hw]
      · have := hf f₀ hf₀ w hwf
        rw [hα', Fin.succ_lt_succ_iff, hw] at this
        exact absurd (Fin.lt_def.1 this) (Nat.not_lt_zero _)
    · have := card_good π hπb hn
      rw [hα'] at hk
      have hg : ∀ v, Good (fun v => (π v).succ) v ↔ ∀ u, X.G.Adj v u → π v < π u := fun v => by
        simp [Good, Fin.succ_lt_succ_iff]
      have e : (Finset.univ.filter (Good fun v => (π v).succ)) =
          Finset.univ.filter fun v => ∀ u, X.G.Adj v u → π v < π u := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hg v
      rw [e] at hk
      omega
  · intro π _
    funext v; ext; simp
  · intro α hα
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hα
    funext v; ext; simp only [Fin.val_succ]; have := hα.1.1 v; omega

theorem part1 (hn : 1 ≤ X.n) (f : Option (Fin X.n)) (k : ℕ) :
    (X.badCount k f : ℚ) = ((Succ.data1 X f).surjSum (X.n + 1)).coeff (k + 1) := by
  rw [coeff1 hn f k, card_valid hn f k]

lemma small1 (f : Option (Fin X.n)) : ∀ c ∈ (Succ.data1 X f).C, ∀ a, Small (c.f a) := by
  intro c hc a
  obtain ⟨v, -, rfl⟩ := List.mem_map.1 hc
  show Small (_ : ℚ[X])
  unfold Small
  dsimp only [ocOfLt]
  split_ifs <;> simp

lemma length_flatMap_map {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {β : Type}
    (g : Fin n → Fin n → β) :
    ((List.finRange n).flatMap fun v => (nbrs G v).map (g v)).length ≤ n * n := by
  rw [List.length_flatMap]
  calc ((List.finRange n).map fun v => ((nbrs G v).map (g v)).length).sum
      ≤ ((List.finRange n).map fun _ => n).sum :=
        List.sum_le_sum fun v _ => by rw [List.length_map]; exact length_nbrs G v
    _ = n * n := by simp

lemma lengthH1 (f : Option (Fin X.n)) : (Succ.data1 X f).H.length ≤ X.n + X.n * X.n + X.n := by
  have h2 := length_flatMap_map X.G (fun v u => ltC (Succ.ic X v) (Succ.ia X u))
  cases f with
  | none =>
    simp only [Succ.data1, List.length_append, List.length_map, List.length_finRange,
      List.length_nil, add_zero]
    omega
  | some f₀ =>
    simp only [Succ.data1, List.length_append, List.length_map, List.length_finRange]
    have := List.length_filter_le (fun x => decide (x ≠ f₀)) (List.finRange X.n)
    rw [List.length_finRange] at this
    omega

lemma side1 (hn : 1 ≤ X.n) (f : Option (Fin X.n)) :
    (∀ g ∈ (Succ.data1 X f).C, g.scope.card ≤ 3) ∧
      OrderInst.DegBound ((Succ.data1 X f).n ^ 1) ((Succ.data1 X f).boxInst (Succ.data1 X f).n) ∧
      (Succ.data1 X f).encLen ≤ (Succ.data1 X f).n ^ 27 ∧
      (Succ.data1 X f).n = 2 * X.n + 1 ∧ (Succ.data1 X f).C.length = X.n := by
  have hsc : ∀ g ∈ (Succ.data1 X f).C, g.scope.card ≤ 3 := by
    intro g hg
    obtain ⟨v, -, rfl⟩ := List.mem_map.1 hg
    exact Finset.card_le_three
  have hN : (Succ.data1 X f).n = 2 * X.n + 1 := rfl
  have hCl : (Succ.data1 X f).C.length = X.n := by simp [Succ.data1]
  refine ⟨hsc, ?_, ?_, hN, hCl⟩
  · intro c hc a _
    exact (small1 f c hc a).deg.trans (by show 1 ≤ (2 * X.n + 1) ^ 1; rw [pow_one]; omega)
  · have hN3 : 3 ≤ 2 * X.n + 1 := by omega
    have hsq : 2 * X.n + 1 ≤ (2 * X.n + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
    have h9 : 3 ^ 2 ≤ (2 * X.n + 1) ^ 2 := Nat.pow_le_pow_left hN3 2
    have hH : (Succ.data1 X f).H.length ≤ (2 * X.n + 1) ^ 2 := by
      have := lengthH1 f
      have e : (2 * X.n + 1) ^ 2 = 4 * X.n * X.n + 4 * X.n + 1 := by ring
      rw [e]; nlinarith
    have hb := encLenBy_le_gen polyBits ((Succ.data1 X f).boxInst (Succ.data1 X f).n) 3
      ((2 * X.n + 1) ^ 2) hsq (fun x => by show (if 2 * X.n + 1 = 0 then 1 else 0) ≤ _; simp)
      (fun x => (Nat.sub_le _ 1).trans hsq) hH
      (by show (Succ.data1 X f).C.length ≤ _; omega)
      (fun c hc => ⟨hsc c hc, fun a _ => (small1 f c hc a).bits.trans (by omega)⟩)
    exact hb.trans (pow_bound _ 3 2 (by omega))

end one

/-! ## Part (ii) -/

section two

variable {X} (s t : Fin X.n)

lemma prod_flatMap_pair {α M : Type*} [CommMonoid M] (L : List α) (g h : α → M) :
    (L.flatMap fun k => [g k, h k]).prod = (L.map fun k => g k * h k).prod := by
  induction L with
  | nil => simp
  | cons a L ih => simp [List.flatMap_cons, ih, mul_assoc]

/-- The vertex of the `k`-th entry of `others`. -/
noncomputable def vk (k : Fin (Succ.others X s t).card) : Fin X.n := (Succ.oth X s t k).1

/-- The value of the constraints of (ii). -/
noncomputable def gv2 {J : ℕ} (c a b : Fin J) : ℚ[X] :=
  if c = b then 1 else if c = a ∧ a ≠ b then -1 else 0

lemma prod_C2 {J : ℕ} (a : Fin (Succ.nW X s t) → Fin J) :
    ((Succ.data2 X s t).C.map fun c => c.f fun x => ((a (x : Fin (Succ.data2 X s t).n) : ℕ) : ℤ)).prod =
      ∏ k, gv2 (a (Succ.jc X s t k)) (a (Succ.ja X s t (vk s t k))) (a (Succ.jbot X s t)) *
        gv2 (a (Succ.jd X s t k)) (a (Succ.ja X s t (vk s t k))) (a (Succ.jtop X s t)) := by
  rw [Fin.prod_univ_def]
  simp only [vk]
  simp only [Succ.data2, List.map_flatMap, List.map_cons, List.map_nil]
  rw [prod_flatMap_pair]
  refine congrArg List.prod (List.map_congr_left fun k _ => ?_)
  refine congrArg₂ (· * ·) ?_ ?_
  · refine (ocOfLt_f (N := Succ.nW X s t) _ _ (fun y => ((a y : ℕ) : ℤ))).trans ?_
    have h1 : Succ.jc X s t k ∈ ({Succ.jc X s t k, Succ.ja X s t (Succ.oth X s t k).1, Succ.jbot X s t} :
      Finset _) := by simp
    have h2 : Succ.ja X s t (Succ.oth X s t k).1 ∈ ({Succ.jc X s t k, Succ.ja X s t (Succ.oth X s t k).1,
      Succ.jbot X s t} : Finset _) := by simp
    have h3 : Succ.jbot X s t ∈ ({Succ.jc X s t k, Succ.ja X s t (Succ.oth X s t k).1, Succ.jbot X s t} :
      Finset _) := by simp
    rw [eqOn_val _ _ h1 h3, eqOn_val _ _ h1 h2, eqOn_val _ _ h2 h3]
    simp only [gv2, Nat.cast_inj, Fin.val_inj, decide_eq_true_eq, Bool.and_eq_true,
      Bool.not_eq_true', decide_eq_false_iff_not]
  · refine (ocOfLt_f (N := Succ.nW X s t) _ _ (fun y => ((a y : ℕ) : ℤ))).trans ?_
    have h1 : Succ.jd X s t k ∈ ({Succ.jd X s t k, Succ.ja X s t (Succ.oth X s t k).1, Succ.jtop X s t} :
      Finset _) := by simp
    have h2 : Succ.ja X s t (Succ.oth X s t k).1 ∈ ({Succ.jd X s t k, Succ.ja X s t (Succ.oth X s t k).1,
      Succ.jtop X s t} : Finset _) := by simp
    have h3 : Succ.jtop X s t ∈ ({Succ.jd X s t k, Succ.ja X s t (Succ.oth X s t k).1, Succ.jtop X s t} :
      Finset _) := by simp
    rw [eqOn_val _ _ h1 h3, eqOn_val _ _ h1 h2, eqOn_val _ _ h2 h3]
    simp only [gv2, Nat.cast_inj, Fin.val_inj, decide_eq_true_eq, Bool.and_eq_true,
      Bool.not_eq_true', decide_eq_false_iff_not]

end two

end PaperII.Batch4.SuccProof
