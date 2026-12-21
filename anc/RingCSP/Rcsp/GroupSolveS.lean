module

public import RingCSP.Rcsp.GroupChernoff
public import RingCSP.Rcsp.NFUseS
public import RingCSP.Rcsp.GIMergeCost
public import RingCSP.Rcsp.GIMerge

@[expose] public section

namespace RingCSP.Rcsp

open Finset

/-! ### Helpers for `cost_Z_chernoff` -/

private noncomputable def gC_ordIdx {ι : Type} [Fintype ι] (a : ι) : ℕ :=
  (Fintype.equivFin ι a : ℕ)

private theorem gC_ordIdx_inj {ι : Type} [Fintype ι] {a b : ι} (h : gC_ordIdx a = gC_ordIdx b) :
    a = b :=
  (Fintype.equivFin ι).injective (Fin.ext h)

/-- The weight used for grouping: `log₂` of the domain size of `{a, b}`, and `0` on the diagonal. -/
private noncomputable def gC_grpW {O : Type} (M : GI O) (a b : M.ι) : ℝ :=
  if a = b then 0 else Real.logb 2 (Fintype.card (M.D s(a, b)))

private theorem gC_grpW_of_ne {O : Type} (M : GI O) {a b : M.ι} (h : a ≠ b) :
    gC_grpW M a b = Real.logb 2 (Fintype.card (M.D s(a, b))) :=
  if_neg h

private theorem gC_grpW_self {O : Type} (M : GI O) (a : M.ι) : gC_grpW M a a = 0 :=
  if_pos rfl

private theorem gC_grpW_symm {O : Type} (M : GI O) (a b : M.ι) : gC_grpW M a b = gC_grpW M b a := by
  by_cases h : a = b
  · subst h; rfl
  · rw [gC_grpW_of_ne M h, gC_grpW_of_ne M (Ne.symm h), Sym2.eq_swap]

private theorem gC_grpW_nonneg {O : Type} (M : GI O)
    (hcard : ∀ a b : M.ι, a ≠ b → 1 ≤ Fintype.card (M.D s(a, b))) (a b : M.ι) :
    0 ≤ gC_grpW M a b := by
  by_cases h : a = b
  · subst h; exact (gC_grpW_self M a).symm.le
  · rw [gC_grpW_of_ne M h]
    exact Real.logb_nonneg (by norm_num) (by exact_mod_cast hcard a b h)

private theorem gC_edge_card_pos {O : Type} (M : GI O)
    (hcard : ∀ a b : M.ι, a ≠ b → 1 ≤ Fintype.card (M.D s(a, b))) (e : M.Edge) :
    1 ≤ Fintype.card (M.D e.1) := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | h x y => exact hcard x y (fun h => he (Sym2.mk_isDiag_iff.2 h))

private theorem gC_prod_le_rpow {α : Type} (s : Finset α) (f : α → ℕ) (hf : ∀ x ∈ s, 1 ≤ f x)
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

private theorem gC_prod_le_pow {α : Type} (s : Finset α) (f : α → ℕ) (hf : ∀ x ∈ s, 1 ≤ f x)
    (L : ℕ) (hL : ∑ i ∈ s, Real.logb 2 (f i) ≤ (L : ℝ)) :
    ∏ i ∈ s, f i ≤ 2 ^ L := by
  have h := gC_prod_le_rpow s f hf (L : ℝ) hL
  rw [Real.rpow_natCast] at h
  exact_mod_cast h

private theorem gC_prod_le_ceil {α : Type} (s : Finset α) (f : α → ℕ) (hf : ∀ x ∈ s, 1 ≤ f x)
    (x : ℝ) (hx : ∑ i ∈ s, Real.logb 2 (f i) ≤ x) :
    ∏ i ∈ s, f i ≤ ⌈(2 : ℝ) ^ x⌉₊ :=
  Nat.cast_le.1 ((gC_prod_le_rpow s f hf x hx).trans (Nat.le_ceil _))

private theorem gC_map_pair {O : Type} (M : GI O) {κ : Type} (π : M.ι → κ) (a b : M.ι) :
    (s(a, b) : Sym2 M.ι).map π = s(π a, π b) := by
  simp [Sym2.map_mk]

/-- Summing `gC_grpW` over ordered pairs selected by `R` is the sum of `log₂` domain sizes over the
edges over `E`, provided `R` picks exactly one orientation of each such edge. -/
private theorem gC_sum_grpW_filter_eq_edges {O : Type} (M : GI O) {κ : Type} [DecidableEq κ]
    (π : M.ι → κ) (E : Sym2 κ) (R : M.ι × M.ι → Prop) [DecidablePred R]
    (h1 : ∀ p, R p → p.1 ≠ p.2)
    (h2 : ∀ p q, R p → R q → s(p.1, p.2) = s(q.1, q.2) → p = q)
    (h3 : ∀ p, R p → s(π p.1, π p.2) = E)
    (h4 : ∀ x y, x ≠ y → s(π x, π y) = E → R (x, y) ∨ R (y, x)) :
    ∑ p ∈ univ.filter R, gC_grpW M p.1 p.2 =
      ∑ e : M.edgesOver π E, Real.logb 2 (Fintype.card (M.D e.1.1)) := by
  refine Finset.sum_bij
    (fun p hp => (⟨⟨s(p.1, p.2), M.mk_not_isDiag (h1 p (Finset.mem_filter.1 hp).2).symm⟩,
      (gC_map_pair M π p.1 p.2).trans (h3 p (Finset.mem_filter.1 hp).2)⟩ : M.edgesOver π E))
    (fun p hp => Finset.mem_univ _) ?_ ?_ ?_
  · intro p hp q hq hpq
    have hs : s(p.1, p.2) = s(q.1, q.2) := congrArg (fun e : M.edgesOver π E => e.1.1) hpq
    exact h2 p q (Finset.mem_filter.1 hp).2 (Finset.mem_filter.1 hq).2 hs
  · rintro ⟨⟨e, he⟩, hE⟩ _
    induction e using Sym2.ind with
    | h x y =>
      have hxy : x ≠ y := fun h => he (Sym2.mk_isDiag_iff.2 h)
      have hE' : s(π x, π y) = E := (gC_map_pair M π x y).symm.trans hE
      rcases h4 x y hxy hE' with hR | hR
      · exact ⟨(x, y), Finset.mem_filter.2 ⟨Finset.mem_univ _, hR⟩, rfl⟩
      · exact ⟨(y, x), Finset.mem_filter.2 ⟨Finset.mem_univ _, hR⟩,
          Subtype.ext (Subtype.ext Sym2.eq_swap)⟩
  · intro p hp
    exact gC_grpW_of_ne M (h1 p (Finset.mem_filter.1 hp).2)

private theorem gC_sum_erase_univ {O : Type} (M : GI O) {κ : Type} [DecidableEq κ]
    (π : M.ι → κ) (A B : κ) (a : M.ι)
    (hz : (if π a = A ∧ π a = B then gC_grpW M a a else 0) = 0) :
    ∑ b ∈ univ.erase a, (if π a = A ∧ π b = B then gC_grpW M a b else 0) =
      ∑ b, (if π a = A ∧ π b = B then gC_grpW M a b else 0) :=
  Finset.sum_erase (f := fun b => if π a = A ∧ π b = B then gC_grpW M a b else 0) univ hz

private theorem gC_sum_ite_eq_filter {O : Type} (M : GI O) {κ : Type} [DecidableEq κ]
    (π : M.ι → κ) (A B : κ) (hAB : A ≠ B) :
    ∑ a, ∑ b ∈ univ.erase a, (if π a = A ∧ π b = B then gC_grpW M a b else 0) =
      ∑ p ∈ univ.filter (fun p : M.ι × M.ι => π p.1 = A ∧ π p.2 = B), gC_grpW M p.1 p.2 := by
  have hz : ∀ a : M.ι, (if π a = A ∧ π a = B then gC_grpW M a a else 0) = 0 := by
    intro a
    rw [if_neg (fun h => hAB (h.1.symm.trans h.2))]
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [gC_sum_erase_univ M π A B a (hz a)]

private theorem gC_edges_sum_le {O : Type} (M : GI O) {κ : Type} [DecidableEq κ]
    (π : M.ι → κ) (A B : κ) (hAB : A ≠ B) (x : ℝ)
    (hx : ∑ a, ∑ b ∈ univ.erase a, (if π a = A ∧ π b = B then gC_grpW M a b else 0) ≤ x) :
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
  have hrw := gC_sum_grpW_filter_eq_edges M π s(A, B)
    (fun p : M.ι × M.ι => π p.1 = A ∧ π p.2 = B) h1 h2 h3 h4
  rw [← hrw, ← gC_sum_ite_eq_filter M π A B hAB]
  exact hx

private theorem gC_orient_split {O : Type} (M : GI O) {κ : Type} [DecidableEq κ] (π : M.ι → κ)
    (A : κ) (a b : M.ι) :
    (if π a = A ∧ π b = A then gC_grpW M a b else 0) =
      (if π a = A ∧ π b = A ∧ gC_ordIdx a < gC_ordIdx b then gC_grpW M a b else 0) +
      (if π a = A ∧ π b = A ∧ gC_ordIdx b < gC_ordIdx a then gC_grpW M a b else 0) := by
  by_cases hq : π a = A ∧ π b = A
  · rcases lt_trichotomy (gC_ordIdx a) (gC_ordIdx b) with hlt | heq | hgt
    · have n1 : ¬ (π a = A ∧ π b = A ∧ gC_ordIdx b < gC_ordIdx a) := fun h => lt_asymm hlt h.2.2
      have p1 : π a = A ∧ π b = A ∧ gC_ordIdx a < gC_ordIdx b := ⟨hq.1, hq.2, hlt⟩
      rw [if_pos hq, if_pos p1, if_neg n1, add_zero]
    · have hab : a = b := gC_ordIdx_inj heq
      subst hab
      simp [gC_grpW_self]
    · have n2 : ¬ (π a = A ∧ π b = A ∧ gC_ordIdx a < gC_ordIdx b) := fun h => lt_asymm hgt h.2.2
      have p2 : π a = A ∧ π b = A ∧ gC_ordIdx b < gC_ordIdx a := ⟨hq.1, hq.2, hgt⟩
      rw [if_pos hq, if_neg n2, if_pos p2, zero_add]
  · have n1 : ¬ (π a = A ∧ π b = A ∧ gC_ordIdx a < gC_ordIdx b) := fun h => hq ⟨h.1, h.2.1⟩
    have n2 : ¬ (π a = A ∧ π b = A ∧ gC_ordIdx b < gC_ordIdx a) := fun h => hq ⟨h.1, h.2.1⟩
    rw [if_neg hq, if_neg n1, if_neg n2, add_zero]

/-- The diagonal-class sum: twice the sum over the edges inside `A`, bounded by the grouping
sum. -/
private theorem gC_inner_sum_le {O : Type} (M : GI O) {κ : Type} [Fintype κ] [DecidableEq κ]
    (π : M.ι → κ) (A : κ) (x : ℝ)
    (hx : ∑ a, ∑ b ∈ univ.erase a, (if π a = A ∧ π b = A then gC_grpW M a b else 0) ≤ x) :
    ∑ e : M.edgesOver π s(A, A), Real.logb 2 (Fintype.card (M.D e.1.1)) ≤ x / 2 := by
  have hord : ∀ x y : M.ι, x ≠ y → gC_ordIdx x < gC_ordIdx y ∨ gC_ordIdx y < gC_ordIdx x := by
    intro x y hxy
    exact lt_or_gt_of_ne (fun h => hxy (gC_ordIdx_inj h))
  have hE1 := gC_sum_grpW_filter_eq_edges M π s(A, A)
    (fun p : M.ι × M.ι => π p.1 = A ∧ π p.2 = A ∧ gC_ordIdx p.1 < gC_ordIdx p.2)
    (fun p hp h => by have := hp.2.2; rw [h] at this; exact lt_irrefl _ this)
    (fun p q hp hq hs => by
      rcases Sym2.eq_iff.1 hs with ⟨h, h'⟩ | ⟨h, h'⟩
      · exact Prod.ext h h'
      · exfalso
        have e1 : gC_ordIdx p.1 = gC_ordIdx q.2 := congrArg gC_ordIdx h
        have e2 : gC_ordIdx p.2 = gC_ordIdx q.1 := congrArg gC_ordIdx h'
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
  have hE2 := gC_sum_grpW_filter_eq_edges M π s(A, A)
    (fun p : M.ι × M.ι => π p.1 = A ∧ π p.2 = A ∧ gC_ordIdx p.2 < gC_ordIdx p.1)
    (fun p hp h => by have := hp.2.2; rw [h] at this; exact lt_irrefl _ this)
    (fun p q hp hq hs => by
      rcases Sym2.eq_iff.1 hs with ⟨h, h'⟩ | ⟨h, h'⟩
      · exact Prod.ext h h'
      · exfalso
        have e1 : gC_ordIdx p.1 = gC_ordIdx q.2 := congrArg gC_ordIdx h
        have e2 : gC_ordIdx p.2 = gC_ordIdx q.1 := congrArg gC_ordIdx h'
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
  have hsplit : ∑ a, ∑ b ∈ univ.erase a, (if π a = A ∧ π b = A then gC_grpW M a b else 0) =
      ∑ p ∈ univ.filter (fun p : M.ι × M.ι => π p.1 = A ∧ π p.2 = A ∧ gC_ordIdx p.1 < gC_ordIdx p.2),
        gC_grpW M p.1 p.2 +
      ∑ p ∈ univ.filter (fun p : M.ι × M.ι => π p.1 = A ∧ π p.2 = A ∧ gC_ordIdx p.2 < gC_ordIdx p.1),
        gC_grpW M p.1 p.2 := by
    have hz : ∀ a : M.ι, (if π a = A ∧ π a = A then gC_grpW M a a else 0) = 0 :=
      fun a => by simp [gC_grpW_self]
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [gC_sum_erase_univ M π A A a (hz a)]
    refine Finset.sum_congr rfl fun b _ => ?_
    exact gC_orient_split M π A a b
  rw [hsplit, hE1, hE2] at hx
  linarith

private theorem gC_erase_eq {O : Type} (M : GI O) {κ : Type} [DecidableEq κ] (π : M.ι → κ)
    (A A' : κ) :
    ∑ a, ∑ b ∈ univ.erase a, (if π a = A ∧ π b = A' then gC_grpW M a b else 0) =
      ∑ a, ∑ b, (if π a = A ∧ π b = A' then gC_grpW M a b else 0) := by
  refine Finset.sum_congr rfl fun a _ => ?_
  exact gC_sum_erase_univ M π A A' a (by simp [gC_grpW_self])

private theorem gC_lamC_one (W P : ℝ) (g K : ℕ) (ζ : ℝ) : 1 ≤ lamC W P g K ζ :=
  le_max_left _ _

theorem cost_Z_chernoff {O : Type} (M : GI O) (K : ℕ) (hK : 2 ≤ K) {e D : ℝ}
    (hA : AchievableS K e D) (t : ℕ) (hM : M.FCost t)
    (hcard : ∀ a b : M.ι, a ≠ b → 1 ≤ Fintype.card (M.D s(a, b)))
    (hg : 2 ≤ Fintype.card M.ι) (W P ζ : ℝ) (hP0 : 0 < P)
    (hR : ∀ a b : M.ι, a ≠ b →
      Real.logb 2 (Fintype.card (M.D s(a, b))) ≤ P / Fintype.card M.ι)
    (hP : ∀ a, ∑ b ∈ univ.erase a, Real.logb 2 (Fintype.card (M.D s(a, b))) ≤ P)
    (hW : ∑ a, ∑ b ∈ univ.erase a, Real.logb 2 (Fintype.card (M.D s(a, b))) ≤ W)
    (hζ0 : 0 < ζ) (hζ1 : ζ ≤ 1)
    (hG2 : 2 * (Fintype.card M.ι : ℝ) * K *
      Real.exp (-(ζ ^ 2 * Fintype.card M.ι / (4 * K))) < 1) :
    OCost M.Z (costS K e D (lamC W P (Fintype.card M.ι) K ζ)
      (tC W P (Fintype.card M.ι) K ζ t)) := by
  have hK1 : 1 ≤ K := le_trans (by norm_num) hK
  have hK2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hKpos : (0 : ℝ) < (K : ℝ) ^ 2 := by positivity
  have hgpos : (0 : ℝ) ≤ (Fintype.card M.ι : ℝ) := Nat.cast_nonneg _
  -- the row sums, in the `univ` form and in the `erase` form
  have heq : ∀ a, ∑ b, gC_grpW M a b = ∑ b ∈ univ.erase a,
      Real.logb 2 (Fintype.card (M.D s(a, b))) := fun a => by
    rw [← Finset.sum_erase (f := fun b => gC_grpW M a b) univ (gC_grpW_self M a)]
    exact Finset.sum_congr rfl fun b hb => gC_grpW_of_ne M (Finset.ne_of_mem_erase hb).symm
  have hWu : (∑ a, ∑ b, gC_grpW M a b) ≤ W := by
    rw [Finset.sum_congr rfl fun a _ => heq a]
    exact hW
  obtain ⟨π, hπ1, hπ2⟩ := grouping_chernoff K hK1 hg (gC_grpW M) (gC_grpW_symm M)
    (gC_grpW_nonneg M hcard) (gC_grpW_self M) P hP0
    (fun a => by rw [heq a]; exact hP a)
    (fun a b => by
      by_cases h : a = b
      · subst h
        rw [gC_grpW_self]
        exact div_nonneg hP0.le hgpos
      · rw [gC_grpW_of_ne M h]
        exact hR a b h)
    ζ hζ0 hζ1 hG2
  have hWnn : 0 ≤ W :=
    le_trans (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
      gC_grpW_nonneg M hcard a b) hWu
  have hxnn : 0 ≤ (W + 3 * ζ * (Fintype.card M.ι : ℝ) * P) / (K : ℝ) ^ 2 := by
    apply div_nonneg _ hKpos.le
    have : 0 ≤ 3 * ζ * (Fintype.card M.ι : ℝ) * P :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hζ0.le) hgpos) hP0.le
    linarith
  -- every class-pair sum, in the `erase` form used by the edge lemmas
  have hxle : ∀ A A' : Fin K,
      ∑ a, ∑ b ∈ univ.erase a, (if π a = A ∧ π b = A' then gC_grpW M a b else 0) ≤
        (W + 3 * ζ * (Fintype.card M.ι : ℝ) * P) / (K : ℝ) ^ 2 := by
    intro A A'
    have h1 := hπ2 A A'
    have h2 : ((∑ a, ∑ b, gC_grpW M a b) + 3 * ζ * (Fintype.card M.ι : ℝ) * P) / (K : ℝ) ^ 2 ≤
        (W + 3 * ζ * (Fintype.card M.ι : ℝ) * P) / (K : ℝ) ^ 2 := by
      gcongr
    rw [gC_erase_eq M π A A']
    linarith
  -- class sizes
  have hcls : ∀ A : Fin K, Fintype.card {a : M.ι // π a = A} ≤ Fintype.card M.ι := by
    intro A
    rw [Fintype.card_subtype]
    have h1 := hπ1 A
    have h2 : (1 + ζ) * (Fintype.card M.ι : ℝ) / K ≤ (Fintype.card M.ι : ℝ) := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [mul_nonneg hgpos (sub_nonneg.2 hK2), mul_nonneg hgpos (sub_nonneg.2 hζ1)]
    have h3 : ((Finset.univ.filter fun a => π a = A).card : ℝ) ≤
        (Fintype.card M.ι : ℝ) := h1.le.trans h2
    exact_mod_cast h3
  -- the merged width bound
  have hlamC : (W + 3 * ζ * (Fintype.card M.ι : ℝ) * P) / (K : ℝ) ^ 2 ≤
      (lamC W P (Fintype.card M.ι) K ζ : ℝ) := by
    unfold lamC
    exact (Nat.le_ceil ((W + 3 * ζ * (Fintype.card M.ι : ℝ) * P) / (K : ℝ) ^ 2)).trans
      (Nat.cast_le.2 (le_max_right _ _))
  have hNcard : ∀ a b : Fin K, a ≠ b →
      Fintype.card ((M.merge π).D s(a, b)) ≤ 2 ^ (lamC W P (Fintype.card M.ι) K ζ) := by
    intro a b hab
    refine (le_of_eq (GI.card_merge_D M π s(a, b))).trans ?_
    have hpos : ∀ e ∈ (univ : Finset (M.edgesOver π s(a, b))),
        1 ≤ Fintype.card (M.D e.1.1) :=
      fun e _ => gC_edge_card_pos M hcard e.1
    refine gC_prod_le_pow _ _ hpos _ ?_
    exact (gC_edges_sum_le M π a b hab _ (hxle a b)).trans hlamC
  have hInner : ∀ A : Fin K, Fintype.card (M.InnerAsg π A) ≤
      ⌈(2 : ℝ) ^ ((W + 3 * ζ * (Fintype.card M.ι : ℝ) * P) / (K : ℝ) ^ 2)⌉₊ := by
    intro A
    rw [GI.card_innerAsg M π A]
    have hpos : ∀ e ∈ (univ : Finset (M.inner π A)), 1 ≤ Fintype.card (M.D e.1.1) :=
      fun e _ => gC_edge_card_pos M hcard e.1
    refine (gC_prod_le_ceil _ _ hpos _ (gC_inner_sum_le M π A _ (hxle A A))).trans
      (Nat.ceil_mono ?_)
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    linarith
  have hF : (M.merge π).FCost (tC W P (Fintype.card M.ι) K ζ t) := by
    intro (A : Fin K) z
    refine (GI.cost_merge_F M π hM A z).mono ?_
    unfold tC
    have h1 := hInner A
    have h2 := hcls A
    gcongr
  have hN := cost_Z_of_achievableS hA (M.merge π) (Equiv.refl (Fin K))
    (lamC W P (Fintype.card M.ι) K ζ) (gC_lamC_one W P _ K ζ) hNcard
    (tC W P (Fintype.card M.ι) K ζ t) hF
  exact OCost.congr hN (GI.Z_merge M π)

end RingCSP.Rcsp
