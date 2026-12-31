/-
Proof of `cor:successive-orderings`, reduction form (`PaperII.Batch4.CorSuccessiveOrderingsR`).
Does not depend on `TandonHyp`. Part (i) is `SuccProof.part1`, `SuccProof.side1`; this file proves
part (ii) and assembles the theorem.

Part (ii): a nonzero term of the surjection sum of `Succ.data2` has `⊥ = 0`, `⊤ = n + 1` and labels
`a_v` a bijection onto `{1, …, n}` with `s` first and `t` last (`term2`); summing over `c_v` gives
`1 - 1[v before all its neighbours]`, and over `d_v` gives `1 - 1[v after all its neighbours]`
(`sum_hc`, `sum_hd`), so the sum counts the st-numberings (`card_valid2`).
-/
import PaperII.Proofs.SuccessiveOrderings

namespace PaperII.Batch4.SuccProof

open PaperII.Batch1 PaperII.Batch2 PaperII.Batch4.OrderEnc Polynomial

section two'

variable {X : SGraph} (s t : Fin X.n)

lemma cmp2 {J : ℕ} (a : Fin (Succ.nW X s t) → Fin J) :
    (∀ h ∈ (Succ.data2 X s t).H, h.holds (fun x => ((a x : ℕ) : ℤ))) ↔
      (∀ w, a (Succ.jbot X s t) < a (Succ.ja X s t w) ∧ a (Succ.ja X s t w) < a (Succ.jtop X s t)) ∧
      (∀ w, w ≠ s → a (Succ.ja X s t s) < a (Succ.ja X s t w)) ∧
      (∀ w, w ≠ t → a (Succ.ja X s t w) < a (Succ.ja X s t t)) ∧
      (∀ k u, X.G.Adj (vk s t k) u →
        a (Succ.jc X s t k) < a (Succ.ja X s t u) ∧ a (Succ.ja X s t u) < a (Succ.jd X s t k)) := by
  let A : Fin (Succ.nW X s t) → ℤ := fun x => ((a x : ℕ) : ℤ)
  have key : ∀ u w : Fin (Succ.nW X s t), (ltC u w).holds A ↔ a u < a w := fun u w => by
    rw [ltC_holds]; simp only [A, Nat.cast_lt, Fin.val_fin_lt]
  change (∀ h ∈ ((List.finRange X.n).flatMap (fun w =>
        [ltC (Succ.jbot X s t) (Succ.ja X s t w), ltC (Succ.ja X s t w) (Succ.jtop X s t)]) ++
      ((List.finRange X.n).filter (· ≠ s)).map (fun w => ltC (Succ.ja X s t s) (Succ.ja X s t w)) ++
      ((List.finRange X.n).filter (· ≠ t)).map (fun w => ltC (Succ.ja X s t w) (Succ.ja X s t t)) ++
      (List.finRange (Succ.others X s t).card).flatMap (fun k =>
        (nbrs X.G (Succ.oth X s t k).1).flatMap fun u =>
          [ltC (Succ.jc X s t k) (Succ.ja X s t u), ltC (Succ.ja X s t u) (Succ.jd X s t k)])),
      h.holds A) ↔ _
  simp only [List.forall_mem_append, List.forall_mem_map, List.forall_mem_flatMap,
    List.forall_mem_cons, List.forall_mem_filter, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true, key, List.mem_finRange, mem_nbrs, forall_const, vk,
    decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    exact ⟨h1, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩

lemma idx_cases2 (i : Fin (Succ.nW X s t)) :
    (∃ v, i = Succ.ja X s t v) ∨ (∃ k, i = Succ.jc X s t k) ∨ (∃ k, i = Succ.jd X s t k) ∨
      i = Succ.jbot X s t ∨ i = Succ.jtop X s t := by
  have hi := i.isLt
  unfold Succ.nW at hi
  by_cases h1 : (i : ℕ) < X.n
  · exact Or.inl ⟨⟨i, h1⟩, Fin.ext rfl⟩
  by_cases h2 : (i : ℕ) < X.n + (Succ.others X s t).card
  · exact Or.inr (Or.inl ⟨⟨i - X.n, by omega⟩, Fin.ext (by simp [Succ.jc]; omega)⟩)
  by_cases h3 : (i : ℕ) < X.n + 2 * (Succ.others X s t).card
  · exact Or.inr (Or.inr (Or.inl ⟨⟨i - X.n - (Succ.others X s t).card, by omega⟩,
      Fin.ext (by simp only [Succ.jd, Fin.val_mk]; omega)⟩))
  by_cases h4 : (i : ℕ) = X.n + 2 * (Succ.others X s t).card
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext (by simp [Succ.jbot]; omega)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext (by simp only [Succ.jtop, Fin.val_mk]; omega)))))

/-- The labels `a_v` form a bijection onto `{1, …, n}` with `s` first and `t` last. -/
def Valid2 (α : Fin X.n → Fin (X.n + 2)) : Prop :=
  (∀ v, (α v : ℕ) ≠ 0) ∧ (∀ v, (α v : ℕ) ≠ X.n + 1) ∧ Function.Injective α ∧
    (∀ w, w ≠ s → α s < α w) ∧ (∀ w, w ≠ t → α w < α t)

/-- The factor of `c_v` once `⊥ = 0`. -/
noncomputable def hc (α : Fin X.n → Fin (X.n + 2)) (c : Fin (X.n + 2)) (v : Fin X.n) : ℚ[X] :=
  if (c : ℕ) = 0 then 1 else if c = α v ∧ ∀ u, X.G.Adj v u → α v < α u then -1 else 0

/-- The factor of `d_v` once `⊤ = n + 1`. -/
noncomputable def hd (α : Fin X.n → Fin (X.n + 2)) (d : Fin (X.n + 2)) (v : Fin X.n) : ℚ[X] :=
  if (d : ℕ) = X.n + 1 then 1 else if d = α v ∧ ∀ u, X.G.Adj v u → α u < α v then -1 else 0

lemma image_eq2 (α : Fin X.n → Fin (X.n + 2)) (h0 : ∀ v, (α v : ℕ) ≠ 0)
    (h1 : ∀ v, (α v : ℕ) ≠ X.n + 1) (hi : Function.Injective α) (y : Fin (X.n + 2))
    (hy0 : (y : ℕ) ≠ 0) (hy1 : (y : ℕ) ≠ X.n + 1) : ∃ v, α v = y := by
  set S : Finset (Fin (X.n + 2)) := Finset.univ.filter fun y => (y : ℕ) ≠ 0 ∧ (y : ℕ) ≠ X.n + 1
  have hsub : Finset.univ.image α ⊆ S := by
    intro z hz
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨h0 v, h1 v⟩
  have hS : S.card ≤ X.n := by
    have : S ⊆ (Finset.univ.erase (0 : Fin (X.n + 2))).erase (Fin.last _) := by
      intro z hz
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hz
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun h => hz.2 (by rw [h]; simp), fun h => hz.1 (by rw [h]; rfl)⟩
    refine (Finset.card_le_card this).trans ?_
    rw [Finset.card_erase_of_mem (by simp [Fin.last, Fin.ext_iff]), Finset.card_erase_of_mem
      (Finset.mem_univ _)]
    simp
  have heq : Finset.univ.image α = S := Finset.eq_of_subset_of_card_le hsub (by
    rw [Finset.card_image_of_injective _ hi]; simpa using hS)
  have : y ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hy0, hy1⟩
  rw [← heq] at this
  obtain ⟨v, -, hv⟩ := Finset.mem_image.1 this
  exact ⟨v, hv⟩

open Classical in
lemma term2 (a : Fin (Succ.nW X s t) → Fin (X.n + 2)) :
    (if Function.Surjective a ∧
      ((∀ w, a (Succ.jbot X s t) < a (Succ.ja X s t w) ∧ a (Succ.ja X s t w) < a (Succ.jtop X s t)) ∧
      (∀ w, w ≠ s → a (Succ.ja X s t s) < a (Succ.ja X s t w)) ∧
      (∀ w, w ≠ t → a (Succ.ja X s t w) < a (Succ.ja X s t t)) ∧
      (∀ k u, X.G.Adj (vk s t k) u →
        a (Succ.jc X s t k) < a (Succ.ja X s t u) ∧ a (Succ.ja X s t u) < a (Succ.jd X s t k)))
      then ∏ k, gv2 (a (Succ.jc X s t k)) (a (Succ.ja X s t (vk s t k))) (a (Succ.jbot X s t)) *
        gv2 (a (Succ.jd X s t k)) (a (Succ.ja X s t (vk s t k))) (a (Succ.jtop X s t)) else 0) =
    if (a (Succ.jbot X s t) : ℕ) = 0 ∧ (a (Succ.jtop X s t) : ℕ) = X.n + 1 ∧
        Valid2 s t (fun v => a (Succ.ja X s t v)) then
      ∏ k, hc (fun v => a (Succ.ja X s t v)) (a (Succ.jc X s t k)) (vk s t k) *
        hd (fun v => a (Succ.ja X s t v)) (a (Succ.jd X s t k)) (vk s t k) else 0 := by
  set α : Fin X.n → Fin (X.n + 2) := fun v => a (Succ.ja X s t v) with hα
  by_cases hA : (a (Succ.jbot X s t) : ℕ) = 0 ∧ (a (Succ.jtop X s t) : ℕ) = X.n + 1 ∧ Valid2 s t α
  · rw [if_pos hA]
    obtain ⟨hb, htop, h0, h1, hinj, hs, ht⟩ := hA
    have hsurj : Function.Surjective a := by
      intro y
      by_cases hy : (y : ℕ) = 0
      · exact ⟨Succ.jbot X s t, Fin.ext (hb.trans hy.symm)⟩
      by_cases hy' : (y : ℕ) = X.n + 1
      · exact ⟨Succ.jtop X s t, Fin.ext (htop.trans hy'.symm)⟩
      obtain ⟨v, hv⟩ := image_eq2 α h0 h1 hinj y hy hy'
      exact ⟨_, hv⟩
    have hbt : ∀ w, a (Succ.jbot X s t) < α w ∧ α w < a (Succ.jtop X s t) := fun w => by
      have := (α w).isLt
      refine ⟨?_, ?_⟩
      · rw [Fin.lt_def, hb]; exact Nat.pos_of_ne_zero (h0 w)
      · rw [Fin.lt_def, htop]; have := h1 w; omega
    have e : (if Function.Surjective a ∧
        ((∀ w, a (Succ.jbot X s t) < α w ∧ α w < a (Succ.jtop X s t)) ∧
        (∀ w, w ≠ s → α s < α w) ∧ (∀ w, w ≠ t → α w < α t) ∧
        (∀ k u, X.G.Adj (vk s t k) u →
          a (Succ.jc X s t k) < α u ∧ α u < a (Succ.jd X s t k)))
        then ∏ k, gv2 (a (Succ.jc X s t k)) (α (vk s t k)) (a (Succ.jbot X s t)) *
          gv2 (a (Succ.jd X s t k)) (α (vk s t k)) (a (Succ.jtop X s t)) else 0) =
        ∏ k, (if ∀ u, X.G.Adj (vk s t k) u → a (Succ.jc X s t k) < α u then
            gv2 (a (Succ.jc X s t k)) (α (vk s t k)) (a (Succ.jbot X s t)) else 0) *
          (if ∀ u, X.G.Adj (vk s t k) u → α u < a (Succ.jd X s t k) then
            gv2 (a (Succ.jd X s t k)) (α (vk s t k)) (a (Succ.jtop X s t)) else 0) := by
      by_cases hP : ∀ k u, X.G.Adj (vk s t k) u →
          a (Succ.jc X s t k) < α u ∧ α u < a (Succ.jd X s t k)
      · rw [if_pos ⟨hsurj, hbt, hs, ht, hP⟩]
        exact Finset.prod_congr rfl fun k _ => by
          rw [if_pos fun u hu => (hP k u hu).1, if_pos fun u hu => (hP k u hu).2]
      · rw [if_neg (fun h => hP h.2.2.2.2)]
        push Not at hP
        obtain ⟨k, u, huv, hlt⟩ := hP
        refine (Finset.prod_eq_zero (Finset.mem_univ k) ?_).symm
        by_cases h1 : a (Succ.jc X s t k) < α u
        · exact mul_eq_zero_of_right _ (if_neg fun h => not_lt.2 (hlt h1) (h u huv))
        · exact mul_eq_zero_of_left (if_neg fun h => h1 (h u huv)) _
    rw [e]
    refine Finset.prod_congr rfl fun k _ => ?_
    have hb' : a (Succ.jbot X s t) = 0 := Fin.ext hb
    have ht' : a (Succ.jtop X s t) = Fin.last _ := Fin.ext htop
    have h0' : ∀ u, α u ≠ 0 := fun u h => h0 u (by simp [h])
    have h1' : ∀ u, α u ≠ Fin.last _ := fun u h => h1 u (by simp [h])
    congr 1
    · unfold gv2 hc
      rw [hb']
      by_cases hc0 : a (Succ.jc X s t k) = 0
      · have : ∀ u, X.G.Adj (vk s t k) u → a (Succ.jc X s t k) < α u := fun u _ => by
          rw [hc0, Fin.lt_def]; exact Nat.pos_of_ne_zero (h0 u)
        simp [hc0, this, h0']
      · have hc' : ¬ ((a (Succ.jc X s t k) : ℕ) = 0) := fun h => hc0 (Fin.ext h)
        simp only [hc0, hc', if_false]
        by_cases he : a (Succ.jc X s t k) = α (vk s t k)
        · simp [he, h0']
        · simp [he]
    · unfold gv2 hd
      rw [ht']
      by_cases hd0 : a (Succ.jd X s t k) = Fin.last _
      · have : ∀ u, X.G.Adj (vk s t k) u → α u < a (Succ.jd X s t k) := fun u _ => by
          rw [hd0]; exact Fin.lt_last_iff_ne_last.2 (h1' u)
        simp [hd0, this, h1']
      · have hd' : ¬ ((a (Succ.jd X s t k) : ℕ) = X.n + 1) := fun h => hd0 (Fin.ext h)
        simp only [hd0, hd', if_false]
        by_cases he : a (Succ.jd X s t k) = α (vk s t k)
        · simp [he, h1']
        · simp [he]
  · rw [if_neg hA, ite_eq_right_iff]
    rintro ⟨hsurj, hbt, hs, ht, hcmp⟩
    by_contra hne
    apply hA
    have hg : ∀ k, (a (Succ.jc X s t k) = a (Succ.jbot X s t) ∨ a (Succ.jc X s t k) = α (vk s t k)) ∧
        (a (Succ.jd X s t k) = a (Succ.jtop X s t) ∨ a (Succ.jd X s t k) = α (vk s t k)) := by
      intro k
      by_contra h
      rw [not_and_or] at h
      apply hne
      refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
      rcases h with h | h <;> push Not at h
      · exact mul_eq_zero_of_left (by unfold gv2; rw [if_neg h.1, if_neg (fun h' => h.2 h'.1)]) _
      · exact mul_eq_zero_of_right _ (by unfold gv2; rw [if_neg h.1, if_neg (fun h' => h.2 h'.1)])
    set R := insert (a (Succ.jbot X s t)) (insert (a (Succ.jtop X s t)) (Finset.univ.image α))
    have hrange : ∀ i, a i ∈ R := by
      intro i
      have hA' : ∀ v, α v ∈ R := fun v => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem α (Finset.mem_univ v)))
      have hB : a (Succ.jbot X s t) ∈ R := Finset.mem_insert_self _ _
      have hT : a (Succ.jtop X s t) ∈ R := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      rcases idx_cases2 s t i with ⟨v, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ | rfl | rfl
      · exact hA' v
      · rcases (hg k).1 with h | h <;> rw [h]
        · exact hB
        · exact hA' _
      · rcases (hg k).2 with h | h <;> rw [h]
        · exact hT
        · exact hA' _
      · exact hB
      · exact hT
    have hcard : X.n + 2 ≤ R.card := by
      have : Finset.univ ⊆ R := fun y _ => by obtain ⟨i, rfl⟩ := hsurj y; exact hrange i
      simpa using Finset.card_le_card this
    have himg : (Finset.univ.image α).card = X.n := by
      have h1 : R.card ≤ _ := Finset.card_insert_le (a (Succ.jbot X s t))
        (insert (a (Succ.jtop X s t)) (Finset.univ.image α))
      have h2 := Finset.card_insert_le (a (Succ.jtop X s t)) (Finset.univ.image α)
      have h3 : (Finset.univ.image α).card ≤ X.n := Finset.card_image_le.trans (by simp)
      omega
    have hinj : Function.Injective α := by
      have := Finset.card_image_iff.1 (himg.trans (by simp))
      exact fun x y h => this (Finset.mem_coe.2 (Finset.mem_univ x))
        (Finset.mem_coe.2 (Finset.mem_univ y)) h
    have hb : (a (Succ.jbot X s t) : ℕ) = 0 := by
      have h0 : (0 : Fin (X.n + 2)) ∈ R := by obtain ⟨i, hi⟩ := hsurj 0; rw [← hi]; exact hrange i
      rcases Finset.mem_insert.1 h0 with h | h
      · rw [← h]; rfl
      rcases Finset.mem_insert.1 h with h | h
      · have := (hbt s).1.trans (hbt s).2
        rw [← h] at this; exact absurd this (Fin.not_lt_zero _)
      · obtain ⟨v, -, hv⟩ := Finset.mem_image.1 h
        have := (hbt v).1
        change a (Succ.jbot X s t) < α v at this
        rw [hv] at this
        exact absurd this (Fin.not_lt_zero _)
    have htop : (a (Succ.jtop X s t) : ℕ) = X.n + 1 := by
      have h0 : Fin.last (X.n + 1) ∈ R := by
        obtain ⟨i, hi⟩ := hsurj (Fin.last _); rw [← hi]; exact hrange i
      rcases Finset.mem_insert.1 h0 with h | h
      · have := (hbt s).1.trans (hbt s).2
        rw [← h] at this; exact absurd this (not_lt.2 (Fin.le_last _))
      rcases Finset.mem_insert.1 h with h | h
      · rw [← h]; rfl
      · obtain ⟨v, -, hv⟩ := Finset.mem_image.1 h
        have := (hbt v).2
        change α v < a (Succ.jtop X s t) at this
        rw [hv] at this
        exact absurd this (not_lt.2 (Fin.le_last _))
    refine ⟨hb, htop, fun v => ?_, fun v => ?_, hinj, hs, ht⟩
    · have := (hbt v).1
      rw [Fin.lt_def, hb] at this
      exact Nat.pos_iff_ne_zero.1 this
    · have := (hbt v).2
      change α v < a (Succ.jtop X s t) at this
      rw [Fin.lt_def, htop] at this
      omega

/-- The variables `a_v`, `c_v`, `d_v`, `⊥`, `⊤` of (ii) as a product. -/
def splitEquiv2 (J : ℕ) : (Fin (Succ.nW X s t) → Fin J) ≃
    (Fin X.n → Fin J) × (Fin (Succ.others X s t).card → Fin J) ×
      (Fin (Succ.others X s t).card → Fin J) × Fin J × Fin J where
  toFun a := (fun v => a (Succ.ja X s t v), fun k => a (Succ.jc X s t k),
    fun k => a (Succ.jd X s t k), a (Succ.jbot X s t), a (Succ.jtop X s t))
  invFun p i := if h : (i : ℕ) < X.n then p.1 ⟨i, h⟩
    else if h2 : (i : ℕ) < X.n + (Succ.others X s t).card then p.2.1 ⟨i - X.n, by omega⟩
    else if h3 : (i : ℕ) < X.n + 2 * (Succ.others X s t).card then
      p.2.2.1 ⟨i - X.n - (Succ.others X s t).card, by omega⟩
    else if (i : ℕ) = X.n + 2 * (Succ.others X s t).card then p.2.2.2.1 else p.2.2.2.2
  left_inv a := by
    funext i
    rcases idx_cases2 s t i with ⟨v, rfl⟩ | ⟨k, rfl⟩ | ⟨k, rfl⟩ | rfl | rfl
    · simp [Succ.ja]
    · have := k.isLt
      simp only [Succ.jc, add_lt_iff_neg_left, not_lt_zero', dif_neg, not_false_eq_true,
        add_lt_add_iff_left, k.isLt, dif_pos]
      ext; simp
    · have := k.isLt
      have h1 : ¬ ((Succ.jd X s t k : ℕ) < X.n) := by simp only [Succ.jd, Fin.val_mk]; omega
      have h2 : ¬ ((Succ.jd X s t k : ℕ) < X.n + (Succ.others X s t).card) := by simp only [Succ.jd, Fin.val_mk]; omega
      have h3 : (Succ.jd X s t k : ℕ) < X.n + 2 * (Succ.others X s t).card := by
        simp [Succ.jd]; omega
      simp only [h1, h2, h3, dif_neg, dif_pos, not_false_eq_true]
      congr 1; ext; simp only [Succ.jd, Fin.val_mk]; omega
    · have h1 : ¬ (X.n + 2 * (Succ.others X s t).card < X.n + (Succ.others X s t).card) := by
        omega
      simp [Succ.jbot, h1]
    · have h1 : ¬ (X.n + 2 * (Succ.others X s t).card + 1 < X.n + (Succ.others X s t).card) := by
        omega
      have h2 : ¬ (X.n + 2 * (Succ.others X s t).card + 1 < X.n + 2 * (Succ.others X s t).card) := by
        omega
      have h0 : ¬ ((Succ.jtop X s t : ℕ) < X.n) := by simp only [Succ.jtop, Fin.val_mk]; omega
      have h1' : ¬ ((Succ.jtop X s t : ℕ) < X.n + (Succ.others X s t).card) := by
        simp [Succ.jtop]; omega
      have h2' : ¬ ((Succ.jtop X s t : ℕ) < X.n + 2 * (Succ.others X s t).card) := by
        simp only [Succ.jtop, Fin.val_mk]; omega
      have h3' : ¬ ((Succ.jtop X s t : ℕ) = X.n + 2 * (Succ.others X s t).card) := by
        simp only [Succ.jtop, Fin.val_mk]; omega
      simp only [h0, h1', h2', h3', dif_neg, if_false, not_false_eq_true]
  right_inv p := by
    obtain ⟨α, γ, δ, b, T⟩ := p
    simp only [Prod.mk.injEq]
    refine ⟨funext fun v => ?_, funext fun k => ?_, funext fun k => ?_, ?_, ?_⟩
    · simp [Succ.ja]
    · have := k.isLt
      simp only [Succ.jc, add_lt_iff_neg_left, not_lt_zero', dif_neg, not_false_eq_true,
        add_lt_add_iff_left, k.isLt, dif_pos]
      ext; simp
    · have := k.isLt
      have h1 : ¬ ((Succ.jd X s t k : ℕ) < X.n) := by simp only [Succ.jd, Fin.val_mk]; omega
      have h2 : ¬ ((Succ.jd X s t k : ℕ) < X.n + (Succ.others X s t).card) := by simp only [Succ.jd, Fin.val_mk]; omega
      have h3 : (Succ.jd X s t k : ℕ) < X.n + 2 * (Succ.others X s t).card := by
        simp [Succ.jd]; omega
      simp only [h1, h2, h3, dif_neg, dif_pos, not_false_eq_true]
      congr 1; ext; simp only [Succ.jd, Fin.val_mk]; omega
    · have h1 : ¬ (X.n + 2 * (Succ.others X s t).card < X.n + (Succ.others X s t).card) := by
        omega
      simp [Succ.jbot, h1]
    · have h1 : ¬ (X.n + 2 * (Succ.others X s t).card + 1 < X.n + (Succ.others X s t).card) := by
        omega
      have h2 : ¬ (X.n + 2 * (Succ.others X s t).card + 1 < X.n + 2 * (Succ.others X s t).card) := by
        omega
      have h0 : ¬ ((Succ.jtop X s t : ℕ) < X.n) := by simp only [Succ.jtop, Fin.val_mk]; omega
      have h1' : ¬ ((Succ.jtop X s t : ℕ) < X.n + (Succ.others X s t).card) := by
        simp [Succ.jtop]; omega
      have h2' : ¬ ((Succ.jtop X s t : ℕ) < X.n + 2 * (Succ.others X s t).card) := by
        simp only [Succ.jtop, Fin.val_mk]; omega
      have h3' : ¬ ((Succ.jtop X s t : ℕ) = X.n + 2 * (Succ.others X s t).card) := by
        simp only [Succ.jtop, Fin.val_mk]; omega
      simp only [h0, h1', h2', h3', dif_neg, if_false, not_false_eq_true]

/-- `v` comes before all its neighbours. -/
def Bef (α : Fin X.n → Fin (X.n + 2)) (v : Fin X.n) : Prop := ∀ u, X.G.Adj v u → α v < α u

/-- `v` comes after all its neighbours. -/
def Aft (α : Fin X.n → Fin (X.n + 2)) (v : Fin X.n) : Prop := ∀ u, X.G.Adj v u → α u < α v

open Classical in
lemma sum_hc (α : Fin X.n → Fin (X.n + 2)) (v : Fin X.n) (h0 : (α v : ℕ) ≠ 0) :
    ∑ c, hc α c v = if Bef α v then 0 else 1 := by
  have e : ∀ c, hc α c v = (if c = 0 then 1 else 0) +
      (if c = α v then (if Bef α v then -1 else 0) else 0) := by
    intro c
    unfold hc Bef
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
lemma sum_hd (α : Fin X.n → Fin (X.n + 2)) (v : Fin X.n) (h1 : (α v : ℕ) ≠ X.n + 1) :
    ∑ d, hd α d v = if Aft α v then 0 else 1 := by
  have e : ∀ d, hd α d v = (if d = Fin.last _ then 1 else 0) +
      (if d = α v then (if Aft α v then -1 else 0) else 0) := by
    intro d
    unfold hd Aft
    by_cases hd : d = Fin.last _
    · have : d ≠ α v := fun h => h1 (by rw [← h, hd]; simp)
      have hd' : (d : ℕ) = X.n + 1 := by rw [hd]; simp
      simp [hd, hd', this]
      intro h; exact absurd h (by rw [← hd]; exact this)
    · have hd' : (d : ℕ) ≠ X.n + 1 := fun h => hd (Fin.ext (by simpa using h))
      have h1f : α v ≠ Fin.last _ := fun h => h1 (by rw [h]; simp)
      by_cases he : d = α v <;> simp [hd, hd', he, h1f, h1]
  simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  split_ifs <;> ring

open Classical in
lemma surjSum2 :
    (Succ.data2 X s t).surjSum (X.n + 2) =
      ∑ α, if Valid2 s t α then
        ∏ k, (if ¬ Bef α (vk s t k) ∧ ¬ Aft α (vk s t k) then (1 : ℚ[X]) else 0) else 0 := by
  unfold OrderCspData.surjSum
  rw [Finset.sum_filter]
  have step1 : ∀ a : Fin (Succ.data2 X s t).n → Fin (X.n + 2),
      (if Function.Surjective a ∧ ∀ h ∈ (Succ.data2 X s t).H, h.holds (fun x => ((a x : ℕ) : ℤ)) then
        ((Succ.data2 X s t).C.map fun c => c.f fun x => ((a ↑x : ℕ) : ℤ)).prod else 0) =
      if (a (Succ.jbot X s t) : ℕ) = 0 ∧ (a (Succ.jtop X s t) : ℕ) = X.n + 1 ∧
          Valid2 s t (fun v => a (Succ.ja X s t v)) then
        ∏ k, hc (fun v => a (Succ.ja X s t v)) (a (Succ.jc X s t k)) (vk s t k) *
          hd (fun v => a (Succ.ja X s t v)) (a (Succ.jd X s t k)) (vk s t k) else 0 := by
    intro a
    exact (ite_congr' (and_congr Iff.rfl (cmp2 s t a)) (prod_C2 s t a) rfl).trans (term2 s t a)
  rw [Finset.sum_congr rfl fun a _ => step1 a]
  refine (Fintype.sum_equiv (splitEquiv2 s t (X.n + 2)) _
    (fun p => if (p.2.2.2.1 : ℕ) = 0 ∧ (p.2.2.2.2 : ℕ) = X.n + 1 ∧ Valid2 s t p.1 then
      ∏ k, hc p.1 (p.2.1 k) (vk s t k) * hd p.1 (p.2.2.1 k) (vk s t k) else 0)
    (fun _ => rfl)).trans ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun α _ => ?_
  by_cases hV : Valid2 s t α
  · have e2 : ∀ γ δ : Fin (Succ.others X s t).card → Fin (X.n + 2),
        (∑ p : Fin (X.n + 2) × Fin (X.n + 2),
          if (p.1 : ℕ) = 0 ∧ (p.2 : ℕ) = X.n + 1 ∧ Valid2 s t α then
            ∏ k, hc α (γ k) (vk s t k) * hd α (δ k) (vk s t k) else 0) =
        (∏ k, hc α (γ k) (vk s t k)) * ∏ k, hd α (δ k) (vk s t k) := by
      intro γ δ
      rw [Finset.sum_eq_single ((0 : Fin (X.n + 2)), Fin.last (X.n + 1))]
      · simp [hV, Finset.prod_mul_distrib]
      · rintro ⟨b, T⟩ _ hb
        rw [if_neg]
        rintro ⟨h1, h2, -⟩
        exact hb (Prod.ext (Fin.ext h1) (Fin.ext (by simpa using h2)))
      · simp
    simp only [Fintype.sum_prod_type] at e2 ⊢
    simp only [e2, if_pos hV]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    rw [← Fintype.prod_sum (fun k c => hc α c (vk s t k)),
      ← Fintype.prod_sum (fun k d => hd α d (vk s t k)), ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [sum_hc α _ (hV.1 _), sum_hd α _ (hV.2.1 _)]
    split_ifs <;> simp_all
  · simp [hV]

open Classical in
lemma coeff2 :
    ((Succ.data2 X s t).surjSum (X.n + 2)).coeff 0 =
      ((Finset.univ.filter fun α => Valid2 s t α ∧
        ∀ k, ¬ Bef α (vk s t k) ∧ ¬ Aft α (vk s t k)).card : ℚ) := by
  rw [surjSum2, Polynomial.finsetSum_coeff, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.prod_boole]
  by_cases hV : Valid2 s t α
  · by_cases hk : ∀ k, ¬ Bef α (vk s t k) ∧ ¬ Aft α (vk s t k)
    · simp [hV, hk]
    · simp only [hV, true_and, if_true]
      rw [if_neg (by simpa using hk), if_neg hk]; simp
  · simp [hV]

lemma vk_mem (k : Fin (Succ.others X s t).card) : vk s t k ≠ s ∧ vk s t k ≠ t := by
  exact (Finset.mem_filter.1 (Succ.oth X s t k).2).2

lemma exists_vk (v : Fin X.n) (hs : v ≠ s) (ht : v ≠ t) : ∃ k, vk s t k = v :=
  ⟨(Succ.oth X s t).symm ⟨v, by simp [Succ.others, hs, ht]⟩, by simp [vk]⟩

open Classical in
lemma card_valid2 (hst : s ≠ t) :
    X.stCount s t = (Finset.univ.filter fun α => Valid2 s t α ∧
        ∀ k, ¬ Bef α (vk s t k) ∧ ¬ Aft α (vk s t k)).card := by
  have hn : 2 ≤ X.n := by
    have h1 := s.isLt; have h2 := t.isLt
    have : (s : ℕ) ≠ t := fun h => hst (Fin.ext h)
    omega
  unfold SGraph.stCount
  refine Finset.card_nbij (fun π v => ⟨π v + 1, by omega⟩) ?_ ?_ ?_
  · intro π hπ
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hπ ⊢
    obtain ⟨hb, h0, h1, hv⟩ := hπ
    refine ⟨⟨fun v => by simp, fun v => by simp; omega, fun x y h => hb.1 (Fin.ext (by
      simpa using congrArg Fin.val h)), fun w hw => ?_, fun w hw => ?_⟩, fun k => ?_⟩
    · have : π w ≠ π s := fun h => hw (hb.1 h)
      rw [Fin.lt_def]; simp only
      have : (π w : ℕ) ≠ 0 := fun h' => this (Fin.ext (h'.trans h0.symm))
      omega
    · have : π w ≠ π t := fun h => hw (hb.1 h)
      rw [Fin.lt_def]; simp only
      have : (π w : ℕ) ≠ X.n - 1 := fun h' => this (Fin.ext (h'.trans h1.symm))
      have := (π w).isLt
      omega
    · obtain ⟨⟨u, hu, hlt⟩, ⟨u', hu', hlt'⟩⟩ := hv _ (vk_mem s t k).1 (vk_mem s t k).2
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have := h u hu
        rw [Fin.lt_def] at this hlt; simp only at this; omega
      · have := h u' hu'
        rw [Fin.lt_def] at this hlt'; simp only at this; omega
  · intro π _ π' _ h
    funext v
    have := congrFun h v
    exact Fin.ext (by simpa using congrArg Fin.val this)
  · intro α hα
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hα
    obtain ⟨⟨h0, h1, hinj, hs, ht⟩, hk⟩ := hα
    have hlt : ∀ v, (α v : ℕ) - 1 < X.n := fun v => by have := h1 v; have := (α v).isLt; omega
    set π : Fin X.n → Fin X.n := fun v => ⟨(α v : ℕ) - 1, hlt v⟩ with hπdef
    have hα' : (fun v => (⟨(π v : ℕ) + 1, by omega⟩ : Fin (X.n + 2))) = α := by
      funext v; ext; simp only [hπdef]; have := h0 v; omega
    have hπi : Function.Injective π := fun x y h => by
      apply hinj; rw [← hα']; simp only [h]
    have hπb : Function.Bijective π := Finite.injective_iff_bijective.1 hπi
    have key : ∀ x y, π x < π y ↔ α x < α y := fun x y => by
      rw [← hα']; simp only [Fin.lt_def]; omega
    refine ⟨π, ?_, hα'⟩
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
    refine ⟨hπb, ?_, ?_, fun v hvs hvt => ?_⟩
    · obtain ⟨w, hw⟩ := hπb.2 ⟨0, by omega⟩
      by_cases hws : w = s
      · rw [← hws, hw]
      · have := (key s w).2 (hs w hws)
        rw [hw, Fin.lt_def] at this; exact absurd this (Nat.not_lt_zero _)
    · obtain ⟨w, hw⟩ := hπb.2 ⟨X.n - 1, by omega⟩
      by_cases hwt : w = t
      · rw [← hwt, hw]
      · have := (key w t).2 (ht w hwt)
        rw [hw, Fin.lt_def] at this; have := (π t).isLt; simp only at *; omega
    · obtain ⟨k, rfl⟩ := exists_vk s t v hvs hvt
      obtain ⟨hB, hA⟩ := hk k
      unfold Bef at hB; unfold Aft at hA
      push Not at hB hA
      obtain ⟨u, hu, hle⟩ := hB
      obtain ⟨u', hu', hle'⟩ := hA
      have hne : ∀ u, X.G.Adj (vk s t k) u → α u ≠ α (vk s t k) := fun u hu h =>
        X.G.loopless.irrefl _ ((hinj h) ▸ hu)
      exact ⟨⟨u, hu, (key _ _).2 (lt_of_le_of_ne hle (hne u hu))⟩,
        ⟨u', hu', (key _ _).2 (lt_of_le_of_ne hle' (hne u' hu').symm)⟩⟩

theorem part2 (hst : s ≠ t) :
    (X.stCount s t : ℚ) = ((Succ.data2 X s t).surjSum (X.n + 2)).coeff 0 := by
  rw [coeff2, card_valid2 s t hst]

lemma card_others (hst : s ≠ t) : (Succ.others X s t).card = X.n - 2 := by
  have e : Succ.others X s t = (Finset.univ.erase s).erase t := by
    ext v; simp [Succ.others, and_comm]
  rw [e, Finset.card_erase_of_mem (by simp [Ne.symm hst]), Finset.card_erase_of_mem
    (Finset.mem_univ _)]
  simp; omega

lemma small2 : ∀ c ∈ (Succ.data2 X s t).C, ∀ a, Small (c.f a) := by
  intro c hc a
  obtain ⟨k, -, hk⟩ := List.mem_flatMap.1 hc
  rcases List.mem_cons.1 hk with h | hk
  rotate_left
  rcases List.mem_cons.1 hk with h | hk
  rotate_left
  · cases hk
  all_goals
    subst h
    show Small (_ : ℚ[X])
    unfold Small
    dsimp only [ocOfLt]
    split_ifs <;> simp

lemma lengthH2 : (Succ.data2 X s t).H.length ≤ 2 * X.n + X.n + X.n + 2 * X.n * X.n := by
  simp only [Succ.data2, List.length_append, List.length_map, List.length_flatMap,
    List.length_cons, List.length_nil]
  have h1 := List.length_filter_le (fun x => decide (x ≠ s)) (List.finRange X.n)
  have h2 := List.length_filter_le (fun x => decide (x ≠ t)) (List.finRange X.n)
  rw [List.length_finRange] at h1 h2
  have h3 : ((List.finRange X.n).map fun _ => 0 + 1 + 1).sum = 2 * X.n := by simp [mul_comm]
  have h4 : ((List.finRange (Succ.others X s t).card).map fun k =>
      ((nbrs X.G (Succ.oth X s t k).1).map fun _ => 0 + 1 + 1).sum).sum ≤ 2 * X.n * X.n := by
    have hK : (Succ.others X s t).card ≤ X.n := (Finset.card_le_univ _).trans (by simp)
    calc _ ≤ ((List.finRange (Succ.others X s t).card).map fun _ => 2 * X.n).sum :=
          List.sum_le_sum fun k _ => by
            have := length_nbrs X.G (Succ.oth X s t k).1
            simp only [List.map_const', List.sum_replicate, smul_eq_mul]
            omega
      _ = (Succ.others X s t).card * (2 * X.n) := by simp
      _ ≤ X.n * (2 * X.n) := Nat.mul_le_mul_right _ hK
      _ = 2 * X.n * X.n := by ring
  omega

lemma side2 (hst : s ≠ t) :
    (∀ g ∈ (Succ.data2 X s t).C, g.scope.card ≤ 3) ∧
      OrderInst.DegBound ((Succ.data2 X s t).n ^ 1)
        ((Succ.data2 X s t).boxInst (Succ.data2 X s t).n) ∧
      (Succ.data2 X s t).encLen ≤ (Succ.data2 X s t).n ^ 27 ∧
      (Succ.data2 X s t).n = 3 * X.n - 2 ∧ (Succ.data2 X s t).C.length = 2 * X.n - 4 ∧
      X.n + 2 ≤ 3 * X.n - 2 := by
  have hn : 2 ≤ X.n := by
    have h1 := s.isLt; have h2 := t.isLt
    have : (s : ℕ) ≠ t := fun h => hst (Fin.ext h)
    omega
  have hK := card_others s t hst
  have hsc : ∀ g ∈ (Succ.data2 X s t).C, g.scope.card ≤ 3 := by
    intro g hg
    obtain ⟨k, -, hk⟩ := List.mem_flatMap.1 hg
    rcases List.mem_cons.1 hk with h | hk
    · rw [h]; exact Finset.card_le_three
    rcases List.mem_cons.1 hk with h | hk
    · rw [h]; exact Finset.card_le_three
    · cases hk
  have hN : (Succ.data2 X s t).n = 3 * X.n - 2 := by
    show Succ.nW X s t = _; unfold Succ.nW; omega
  have hCl : (Succ.data2 X s t).C.length = 2 * X.n - 4 := by
    simp only [Succ.data2, List.length_flatMap, List.length_cons, List.length_nil]
    simp [hK]; omega
  refine ⟨hsc, ?_, ?_, hN, hCl, by omega⟩
  · intro c hc a _
    exact (small2 s t c hc a).deg.trans (by rw [pow_one, hN]; omega)
  · have hN' : Succ.nW X s t = 3 * X.n - 2 := hN
    have hN3 : 4 ≤ 3 * X.n - 2 := by omega
    have hsq : 3 * X.n - 2 ≤ (3 * X.n - 2) ^ 2 := Nat.le_self_pow (by norm_num) _
    have h16 : 4 ^ 2 ≤ (3 * X.n - 2) ^ 2 := Nat.pow_le_pow_left hN3 2
    have hH : (Succ.data2 X s t).H.length ≤ (3 * X.n - 2) ^ 2 := by
      have := lengthH2 s t
      obtain ⟨m, hm⟩ : ∃ m, X.n = m + 2 := ⟨X.n - 2, by omega⟩
      rw [hm] at this ⊢
      have e : 3 * (m + 2) - 2 = 3 * m + 4 := by omega
      rw [e]; nlinarith
    have hb := encLenBy_le_gen polyBits ((Succ.data2 X s t).boxInst (Succ.data2 X s t).n) 3
      ((3 * X.n - 2) ^ 2) (by show Succ.nW X s t ≤ _; rw [hN']; exact hsq)
      (fun x => by show (if Succ.nW X s t = 0 then 1 else 0) ≤ _; split_ifs <;> omega)
      (fun x => by show Succ.nW X s t - 1 ≤ _; omega)
      hH (by show (Succ.data2 X s t).C.length ≤ _; omega)
      (fun c hc => ⟨hsc c hc, fun a _ => (small2 s t c hc a).bits.trans (by omega)⟩)
    rw [hN]
    exact hb.trans (pow_bound _ 3 2 (by omega))

end two'

theorem corSuccessiveOrderingsR : CorSuccessiveOrderingsR := by
  refine ⟨27, fun X => ⟨fun hn f => ?_, fun s t hst => ?_⟩⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := side1 hn f
    exact ⟨fun k => part1 hn f k, h1, h2, h3, h4, h5⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := side2 s t hst
    exact ⟨part2 s t hst, h1, h2, h3, h4, h5, h6⟩

end PaperII.Batch4.SuccProof

#print axioms PaperII.Batch4.SuccProof.corSuccessiveOrderingsR
