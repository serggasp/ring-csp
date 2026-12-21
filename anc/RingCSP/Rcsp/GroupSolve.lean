module

public import RingCSP.Rcsp.Grouping
public import RingCSP.Rcsp.GIMerge
public import RingCSP.Rcsp.GIMergeCost
public import RingCSP.Rcsp.NFUse
public import RingCSP.Rcsp.AmpDefs

@[expose] public section

namespace RingCSP.Rcsp

open Finset

/-! ### Helpers for `cost_Z_grouped` -/

private noncomputable def ordIdx {ι : Type} [Fintype ι] (a : ι) : ℕ :=
  (Fintype.equivFin ι a : ℕ)

private theorem ordIdx_inj {ι : Type} [Fintype ι] {a b : ι} (h : ordIdx a = ordIdx b) :
    a = b :=
  (Fintype.equivFin ι).injective (Fin.ext h)

theorem gLam_ge (K : ℕ) (W P : ℝ) (g : ℕ) :
    ⌈W / (K : ℝ) ^ 2 + 2 * P * Real.sqrt g⌉₊ ≤ gLam K W P g :=
  le_max_right _ _

theorem gLam_one (K : ℕ) (W P : ℝ) (g : ℕ) : 1 ≤ gLam K W P g :=
  le_max_left _ _

/-- The weight used for grouping: `log₂` of the domain size of `{a, b}`, and `0` on the diagonal. -/
private noncomputable def grpW {O : Type} (M : GI O) (a b : M.ι) : ℝ :=
  if a = b then 0 else Real.logb 2 (Fintype.card (M.D s(a, b)))

private theorem grpW_of_ne {O : Type} (M : GI O) {a b : M.ι} (h : a ≠ b) :
    grpW M a b = Real.logb 2 (Fintype.card (M.D s(a, b))) :=
  if_neg h

private theorem grpW_self {O : Type} (M : GI O) (a : M.ι) : grpW M a a = 0 :=
  if_pos rfl

private theorem grpW_symm {O : Type} (M : GI O) (a b : M.ι) : grpW M a b = grpW M b a := by
  by_cases h : a = b
  · subst h; rfl
  · rw [grpW_of_ne M h, grpW_of_ne M (Ne.symm h), Sym2.eq_swap]

private theorem grpW_nonneg {O : Type} (M : GI O)
    (hcard : ∀ a b : M.ι, a ≠ b → 1 ≤ Fintype.card (M.D s(a, b))) (a b : M.ι) :
    0 ≤ grpW M a b := by
  by_cases h : a = b
  · subst h; exact (grpW_self M a).symm.le
  · rw [grpW_of_ne M h]
    exact Real.logb_nonneg (by norm_num) (by exact_mod_cast hcard a b h)

private theorem edge_card_pos {O : Type} (M : GI O)
    (hcard : ∀ a b : M.ι, a ≠ b → 1 ≤ Fintype.card (M.D s(a, b))) (e : M.Edge) :
    1 ≤ Fintype.card (M.D e.1) := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | h x y => exact hcard x y (fun h => he (Sym2.mk_isDiag_iff.2 h))

private theorem prod_le_rpow {α : Type} (s : Finset α) (f : α → ℕ) (hf : ∀ x ∈ s, 1 ≤ f x)
    (x : ℝ) (hx : ∑ i ∈ s, Real.logb 2 (f i) ≤ x) :
    ((∏ i ∈ s, f i : ℕ) : ℝ) ≤ (2 : ℝ) ^ x := by
  have h1 : ∀ i ∈ s, ((f i : ℕ) : ℝ) = (2 : ℝ) ^ (Real.logb 2 (f i)) := by
    intro i hi
    have hpos : (0 : ℝ) < (f i : ℝ) := by
      have := hf i hi
      exact_mod_cast (show 0 < f i by omega)
    exact (Real.rpow_logb (by norm_num) (by norm_num) hpos).symm
  have hsum : (2 : ℝ) ^ (∑ i ∈ s, Real.logb 2 (f i)) = ∏ i ∈ s, (2 : ℝ) ^ (Real.logb 2 (f i)) :=
    Real.rpow_sum_of_pos (by norm_num) _ _
  rw [Nat.cast_prod, Finset.prod_congr rfl h1, ← hsum]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hx

private theorem prod_le_pow {α : Type} (s : Finset α) (f : α → ℕ) (hf : ∀ x ∈ s, 1 ≤ f x)
    (L : ℕ) (hL : ∑ i ∈ s, Real.logb 2 (f i) ≤ (L : ℝ)) :
    ∏ i ∈ s, f i ≤ 2 ^ L := by
  have h := prod_le_rpow s f hf (L : ℝ) hL
  rw [Real.rpow_natCast] at h
  exact_mod_cast h

private theorem prod_le_ceil {α : Type} (s : Finset α) (f : α → ℕ) (hf : ∀ x ∈ s, 1 ≤ f x)
    (x : ℝ) (hx : ∑ i ∈ s, Real.logb 2 (f i) ≤ x) :
    ∏ i ∈ s, f i ≤ ⌈(2 : ℝ) ^ x⌉₊ :=
  Nat.cast_le.1 ((prod_le_rpow s f hf x hx).trans (Nat.le_ceil _))

private theorem map_pair {O : Type} (M : GI O) {κ : Type} (π : M.ι → κ) (a b : M.ι) :
    (s(a, b) : Sym2 M.ι).map π = s(π a, π b) := by
  simp [Sym2.map_mk]

/-- Summing `grpW` over ordered pairs selected by `R` is the sum of `log₂` domain sizes over the
edges over `E`, provided `R` picks exactly one orientation of each such edge. -/
private theorem sum_grpW_filter_eq_edges {O : Type} (M : GI O) {κ : Type} [DecidableEq κ]
    (π : M.ι → κ) (E : Sym2 κ) (R : M.ι × M.ι → Prop) [DecidablePred R]
    (h1 : ∀ p, R p → p.1 ≠ p.2)
    (h2 : ∀ p q, R p → R q → s(p.1, p.2) = s(q.1, q.2) → p = q)
    (h3 : ∀ p, R p → s(π p.1, π p.2) = E)
    (h4 : ∀ x y, x ≠ y → s(π x, π y) = E → R (x, y) ∨ R (y, x)) :
    ∑ p ∈ univ.filter R, grpW M p.1 p.2 =
      ∑ e : M.edgesOver π E, Real.logb 2 (Fintype.card (M.D e.1.1)) := by
  refine Finset.sum_bij
    (fun p hp => (⟨⟨s(p.1, p.2), M.mk_not_isDiag (h1 p (Finset.mem_filter.1 hp).2).symm⟩,
      (map_pair M π p.1 p.2).trans (h3 p (Finset.mem_filter.1 hp).2)⟩ : M.edgesOver π E))
    (fun p hp => Finset.mem_univ _) ?_ ?_ ?_
  · intro p hp q hq hpq
    have hs : s(p.1, p.2) = s(q.1, q.2) := congrArg (fun e : M.edgesOver π E => e.1.1) hpq
    exact h2 p q (Finset.mem_filter.1 hp).2 (Finset.mem_filter.1 hq).2 hs
  · rintro ⟨⟨e, he⟩, hE⟩ _
    induction e using Sym2.ind with
    | h x y =>
      have hxy : x ≠ y := fun h => he (Sym2.mk_isDiag_iff.2 h)
      have hE' : s(π x, π y) = E := (map_pair M π x y).symm.trans hE
      rcases h4 x y hxy hE' with hR | hR
      · exact ⟨(x, y), Finset.mem_filter.2 ⟨Finset.mem_univ _, hR⟩, rfl⟩
      · exact ⟨(y, x), Finset.mem_filter.2 ⟨Finset.mem_univ _, hR⟩,
          Subtype.ext (Subtype.ext Sym2.eq_swap)⟩
  · intro p hp
    exact grpW_of_ne M (h1 p (Finset.mem_filter.1 hp).2)

private theorem sum_erase_univ {O : Type} (M : GI O) {κ : Type} [DecidableEq κ]
    (π : M.ι → κ) (A B : κ) (a : M.ι)
    (hz : (if π a = A ∧ π a = B then grpW M a a else 0) = 0) :
    ∑ b ∈ univ.erase a, (if π a = A ∧ π b = B then grpW M a b else 0) =
      ∑ b, (if π a = A ∧ π b = B then grpW M a b else 0) :=
  Finset.sum_erase (f := fun b => if π a = A ∧ π b = B then grpW M a b else 0) univ hz

private theorem sum_ite_eq_filter {O : Type} (M : GI O) {κ : Type} [DecidableEq κ]
    (π : M.ι → κ) (A B : κ) (hAB : A ≠ B) :
    ∑ a, ∑ b ∈ univ.erase a, (if π a = A ∧ π b = B then grpW M a b else 0) =
      ∑ p ∈ univ.filter (fun p : M.ι × M.ι => π p.1 = A ∧ π p.2 = B), grpW M p.1 p.2 := by
  have hz : ∀ a : M.ι, (if π a = A ∧ π a = B then grpW M a a else 0) = 0 := by
    intro a
    rw [if_neg (fun h => hAB (h.1.symm.trans h.2))]
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sum_erase_univ M π A B a (hz a)]

private theorem edges_sum_le {O : Type} (M : GI O) {κ : Type} [DecidableEq κ]
    (π : M.ι → κ) (A B : κ) (hAB : A ≠ B) (x : ℝ)
    (hx : ∑ a, ∑ b ∈ univ.erase a, (if π a = A ∧ π b = B then grpW M a b else 0) ≤ x) :
    ∑ e : M.edgesOver π s(A, B), Real.logb 2 (Fintype.card (M.D e.1.1)) ≤ x := by
  have h1 : ∀ p : M.ι × M.ι, (π p.1 = A ∧ π p.2 = B) → p.1 ≠ p.2 := by
    intro p hp h
    apply hAB
    rw [← hp.1, ← hp.2, h]
  have h2 : ∀ p q : M.ι × M.ι, (π p.1 = A ∧ π p.2 = B) → (π q.1 = A ∧ π q.2 = B) →
      s(p.1, p.2) = s(q.1, q.2) → p = q := by
    intro p q hp hq hs
    rcases Sym2.eq_iff.1 hs with ⟨h, h'⟩ | ⟨h, h'⟩
    · exact Prod.ext h h'
    · exfalso
      apply hAB
      rw [← hp.1, ← hq.2, h]
  have h3 : ∀ p : M.ι × M.ι, (π p.1 = A ∧ π p.2 = B) → s(π p.1, π p.2) = s(A, B) := by
    intro p hp
    rw [hp.1, hp.2]
  have h4 : ∀ x y : M.ι, x ≠ y → s(π x, π y) = s(A, B) →
      (π x = A ∧ π y = B) ∨ (π y = A ∧ π x = B) := by
    intro x y _ hs
    rcases Sym2.eq_iff.1 hs with ⟨h, h'⟩ | ⟨h, h'⟩
    · exact Or.inl ⟨h, h'⟩
    · exact Or.inr ⟨h', h⟩
  have hrw := sum_grpW_filter_eq_edges M π s(A, B)
    (fun p : M.ι × M.ι => π p.1 = A ∧ π p.2 = B) h1 h2 h3 h4
  rw [← hrw, ← sum_ite_eq_filter M π A B hAB]
  exact hx

private theorem orient_split {O : Type} (M : GI O) {κ : Type} [DecidableEq κ] (π : M.ι → κ)
    (A : κ) (a b : M.ι) :
    (if π a = A ∧ π b = A then grpW M a b else 0) =
      (if π a = A ∧ π b = A ∧ ordIdx a < ordIdx b then grpW M a b else 0) +
      (if π a = A ∧ π b = A ∧ ordIdx b < ordIdx a then grpW M a b else 0) := by
  by_cases hq : π a = A ∧ π b = A
  · rcases lt_trichotomy (ordIdx a) (ordIdx b) with hlt | heq | hgt
    · have n1 : ¬ (π a = A ∧ π b = A ∧ ordIdx b < ordIdx a) := fun h => lt_asymm hlt h.2.2
      have p1 : π a = A ∧ π b = A ∧ ordIdx a < ordIdx b := ⟨hq.1, hq.2, hlt⟩
      rw [if_pos hq, if_pos p1, if_neg n1, add_zero]
    · have hab : a = b := ordIdx_inj heq
      subst hab
      simp [grpW_self]
    · have n2 : ¬ (π a = A ∧ π b = A ∧ ordIdx a < ordIdx b) := fun h => lt_asymm hgt h.2.2
      have p2 : π a = A ∧ π b = A ∧ ordIdx b < ordIdx a := ⟨hq.1, hq.2, hgt⟩
      rw [if_pos hq, if_neg n2, if_pos p2, zero_add]
  · have n1 : ¬ (π a = A ∧ π b = A ∧ ordIdx a < ordIdx b) := fun h => hq ⟨h.1, h.2.1⟩
    have n2 : ¬ (π a = A ∧ π b = A ∧ ordIdx b < ordIdx a) := fun h => hq ⟨h.1, h.2.1⟩
    rw [if_neg hq, if_neg n1, if_neg n2, add_zero]

/-- The diagonal-class sum: twice the sum over the edges inside `A`, bounded by the grouping
sum. -/
private theorem inner_sum_le {O : Type} (M : GI O) {κ : Type} [Fintype κ] [DecidableEq κ]
    (π : M.ι → κ) (A : κ) (x : ℝ)
    (hx : ∑ a, ∑ b ∈ univ.erase a, (if π a = A ∧ π b = A then grpW M a b else 0) ≤ x) :
    ∑ e : M.edgesOver π s(A, A), Real.logb 2 (Fintype.card (M.D e.1.1)) ≤ x / 2 := by
  have hord : ∀ x y : M.ι, x ≠ y → ordIdx x < ordIdx y ∨ ordIdx y < ordIdx x := by
    intro x y hxy
    exact lt_or_gt_of_ne (fun h => hxy (ordIdx_inj h))
  have hE1 := sum_grpW_filter_eq_edges M π s(A, A)
    (fun p : M.ι × M.ι => π p.1 = A ∧ π p.2 = A ∧ ordIdx p.1 < ordIdx p.2)
    (fun p hp h => by have := hp.2.2; rw [h] at this; exact lt_irrefl _ this)
    (fun p q hp hq hs => by
      rcases Sym2.eq_iff.1 hs with ⟨h, h'⟩ | ⟨h, h'⟩
      · exact Prod.ext h h'
      · exfalso
        have e1 : ordIdx p.1 = ordIdx q.2 := congrArg ordIdx h
        have e2 : ordIdx p.2 = ordIdx q.1 := congrArg ordIdx h'
        have := hp.2.2
        have := hq.2.2
        omega)
    (fun p hp => by rw [hp.1, hp.2.1])
    (fun x y hxy hs => by
      obtain ⟨hx', hy'⟩ : π x = A ∧ π y = A := by
        rcases Sym2.eq_iff.1 hs with h | h <;> exact ⟨h.1, h.2⟩
      rcases hord x y hxy with h | h
      · exact Or.inl ⟨hx', hy', h⟩
      · exact Or.inr ⟨hy', hx', h⟩)
  have hE2 := sum_grpW_filter_eq_edges M π s(A, A)
    (fun p : M.ι × M.ι => π p.1 = A ∧ π p.2 = A ∧ ordIdx p.2 < ordIdx p.1)
    (fun p hp h => by have := hp.2.2; rw [h] at this; exact lt_irrefl _ this)
    (fun p q hp hq hs => by
      rcases Sym2.eq_iff.1 hs with ⟨h, h'⟩ | ⟨h, h'⟩
      · exact Prod.ext h h'
      · exfalso
        have e1 : ordIdx p.1 = ordIdx q.2 := congrArg ordIdx h
        have e2 : ordIdx p.2 = ordIdx q.1 := congrArg ordIdx h'
        have := hp.2.2
        have := hq.2.2
        omega)
    (fun p hp => by rw [hp.1, hp.2.1])
    (fun x y hxy hs => by
      obtain ⟨hx', hy'⟩ : π x = A ∧ π y = A := by
        rcases Sym2.eq_iff.1 hs with h | h <;> exact ⟨h.1, h.2⟩
      rcases hord x y hxy with h | h
      · exact Or.inr ⟨hy', hx', h⟩
      · exact Or.inl ⟨hx', hy', h⟩)
  have hsplit : ∑ a, ∑ b ∈ univ.erase a, (if π a = A ∧ π b = A then grpW M a b else 0) =
      ∑ p ∈ univ.filter (fun p : M.ι × M.ι => π p.1 = A ∧ π p.2 = A ∧ ordIdx p.1 < ordIdx p.2),
        grpW M p.1 p.2 +
      ∑ p ∈ univ.filter (fun p : M.ι × M.ι => π p.1 = A ∧ π p.2 = A ∧ ordIdx p.2 < ordIdx p.1),
        grpW M p.1 p.2 := by
    have hz : ∀ a : M.ι, (if π a = A ∧ π a = A then grpW M a a else 0) = 0 :=
      fun a => by simp [grpW_self]
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [sum_erase_univ M π A A a (hz a)]
    refine Finset.sum_congr rfl fun b _ => ?_
    exact orient_split M π A a b
  rw [hsplit, hE1, hE2] at hx
  linarith

/-! ### Public exports -/

/-- Public form of `prod_le_rpow`. -/
theorem gs_prod_le_rpow {α : Type} (s : Finset α) (f : α → ℕ) (hf : ∀ x ∈ s, 1 ≤ f x)
    (x : ℝ) (hx : ∑ i ∈ s, Real.logb 2 (f i) ≤ x) :
    ((∏ i ∈ s, f i : ℕ) : ℝ) ≤ (2 : ℝ) ^ x :=
  prod_le_rpow s f hf x hx

/-- Public form of `prod_le_pow`. -/
theorem gs_prod_le_pow {α : Type} (s : Finset α) (f : α → ℕ) (hf : ∀ x ∈ s, 1 ≤ f x)
    (L : ℕ) (hL : ∑ i ∈ s, Real.logb 2 (f i) ≤ (L : ℝ)) :
    ∏ i ∈ s, f i ≤ 2 ^ L :=
  prod_le_pow s f hf L hL

/-- Public form of `prod_le_ceil`. -/
theorem gs_prod_le_ceil {α : Type} (s : Finset α) (f : α → ℕ) (hf : ∀ x ∈ s, 1 ≤ f x)
    (x : ℝ) (hx : ∑ i ∈ s, Real.logb 2 (f i) ≤ x) :
    ∏ i ∈ s, f i ≤ ⌈(2 : ℝ) ^ x⌉₊ :=
  prod_le_ceil s f hf x hx

/-- The bounds half of `cost_Z_grouped`, for an arbitrary grouping `π` whose
ordered-pair class sums (diagonal classes included) of `log₂` domain sizes are at most `lam'`:
the merged domains between distinct classes have size at most `2^{lam'}`, and the inner
assignments of each class number at most `⌈2^{lam'/2}⌉`. -/
theorem grouped_bounds {O : Type} (M : GI O) {κ : Type} [Fintype κ] [DecidableEq κ]
    (π : M.ι → κ) (hcard : ∀ a b : M.ι, a ≠ b → 1 ≤ Fintype.card (M.D s(a, b))) (lam' : ℕ)
    (hbound : ∀ A A' : κ,
      ∑ a, ∑ b ∈ univ.erase a,
        (if π a = A ∧ π b = A' then Real.logb 2 (Fintype.card (M.D s(a, b))) else 0) ≤
        (lam' : ℝ)) :
    (∀ A B : κ, A ≠ B → Fintype.card ((M.merge π).D s(A, B)) ≤ 2 ^ lam') ∧
    (∀ A : κ, Fintype.card (M.InnerAsg π A) ≤ ⌈(2 : ℝ) ^ ((lam' : ℝ) / 2)⌉₊) := by
  have hb' : ∀ A A' : κ,
      ∑ a, ∑ b ∈ univ.erase a, (if π a = A ∧ π b = A' then grpW M a b else 0) ≤ (lam' : ℝ) := by
    intro A A'
    refine le_trans (le_of_eq ?_) (hbound A A')
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b hb => ?_
    rw [grpW_of_ne M (Finset.ne_of_mem_erase hb).symm]
  refine ⟨fun A B hAB => ?_, fun A => ?_⟩
  · refine (le_of_eq (GI.card_merge_D M π s(A, B))).trans ?_
    have hpos : ∀ e ∈ (univ : Finset (M.edgesOver π s(A, B))),
        1 ≤ Fintype.card (M.D e.1.1) :=
      fun e _ => edge_card_pos M hcard e.1
    exact prod_le_pow _ _ hpos _ (edges_sum_le M π A B hAB _ (hb' A B))
  · rw [GI.card_innerAsg M π A]
    have hpos : ∀ e ∈ (univ : Finset (M.inner π A)), 1 ≤ Fintype.card (M.D e.1.1) :=
      fun e _ => edge_card_pos M hcard e.1
    exact prod_le_ceil _ _ hpos _ (inner_sum_le M π A _ (hb' A A))

theorem cost_Z_grouped {O : Type} (M : GI O) (K : ℕ) (hK : 1 ≤ K) {e κ : ℝ}
    (hA : Achievable K e κ) (tM : ℕ) (hM : M.FCost tM)
    (hcard : ∀ a b : M.ι, a ≠ b → 1 ≤ Fintype.card (M.D s(a, b))) (W P : ℝ)
    (hW : ∑ a, ∑ b ∈ univ.erase a, Real.logb 2 (Fintype.card (M.D s(a, b))) ≤ W)
    (hP : ∀ a, ∑ b ∈ univ.erase a, Real.logb 2 (Fintype.card (M.D s(a, b))) ≤ P) :
    OCost M.Z
      (⌊κ * (2 : ℝ) ^ (e * (K : ℝ) ^ 2 * gLam K W P (Fintype.card M.ι))⌋₊ *
        (gT (gLam K W P (Fintype.card M.ι)) (Fintype.card M.ι) tM + 2) + 2) := by
  obtain ⟨π, hπ⟩ := grouping K hK (grpW M) (grpW_symm M) (grpW_nonneg M hcard) P
    (fun a => le_trans (le_of_eq (Finset.sum_congr rfl fun b hb =>
      grpW_of_ne M (Finset.ne_of_mem_erase hb).symm)) (hP a))
  have hW' : ∑ a, ∑ b ∈ univ.erase a, grpW M a b ≤ W :=
    le_trans (le_of_eq (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b hb =>
      grpW_of_ne M (Finset.ne_of_mem_erase hb).symm)) hW
  have hbound : ∀ A A' : Fin K,
      ∑ a, ∑ b ∈ univ.erase a, (if π a = A ∧ π b = A' then grpW M a b else 0) ≤
        (gLam K W P (Fintype.card M.ι) : ℝ) := by
    intro A A'
    have h1 := hπ A A'
    have h3 : (∑ a, ∑ b ∈ univ.erase a, grpW M a b) / (K : ℝ) ^ 2 ≤ W / (K : ℝ) ^ 2 := by
      gcongr
    have h4 := Nat.le_ceil (W / (K : ℝ) ^ 2 + 2 * P * Real.sqrt (Fintype.card M.ι))
    have h5 : ((⌈W / (K : ℝ) ^ 2 + 2 * P * Real.sqrt (Fintype.card M.ι)⌉₊ : ℕ) : ℝ) ≤
        (gLam K W P (Fintype.card M.ι) : ℝ) := by
      exact_mod_cast gLam_ge K W P (Fintype.card M.ι)
    linarith
  have hNcard : ∀ a b : Fin K, a ≠ b →
      Fintype.card ((M.merge π).D s(a, b)) ≤ 2 ^ (gLam K W P (Fintype.card M.ι)) := by
    intro a b hab
    refine (le_of_eq (GI.card_merge_D M π s(a, b))).trans ?_
    have hpos : ∀ e ∈ (univ : Finset (M.edgesOver π s(a, b))),
        1 ≤ Fintype.card (M.D e.1.1) :=
      fun e _ => edge_card_pos M hcard e.1
    exact prod_le_pow _ _ hpos _ (edges_sum_le M π a b hab _ (hbound a b))
  have hInner : ∀ A : Fin K, Fintype.card (M.InnerAsg π A) ≤
      ⌈(2 : ℝ) ^ ((gLam K W P (Fintype.card M.ι) : ℝ) / 2)⌉₊ := by
    intro A
    rw [GI.card_innerAsg M π A]
    have hpos : ∀ e ∈ (univ : Finset (M.inner π A)), 1 ≤ Fintype.card (M.D e.1.1) :=
      fun e _ => edge_card_pos M hcard e.1
    exact prod_le_ceil _ _ hpos _ (inner_sum_le M π A _ (hbound A A))
  have hF : (M.merge π).FCost (gT (gLam K W P (Fintype.card M.ι)) (Fintype.card M.ι) tM) := by
    intro (A : Fin K) z
    refine (GI.cost_merge_F M π hM A z).mono ?_
    unfold gT
    have h2 : Fintype.card {a : M.ι // π a = A} ≤ Fintype.card M.ι := Fintype.card_subtype_le _
    have h1 := hInner A
    gcongr
  have hN := cost_Z_of_achievable hA (M.merge π) (Equiv.refl (Fin K))
    (gLam K W P (Fintype.card M.ι)) (gLam_one K W P _) hNcard
    (gT (gLam K W P (Fintype.card M.ι)) (Fintype.card M.ι) tM) hF
  exact OCost.congr hN (GI.Z_merge M π)

end RingCSP.Rcsp
