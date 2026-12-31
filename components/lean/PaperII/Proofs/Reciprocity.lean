/-
Paper II, `lem:reciprocity` (reciprocity at `-1`): proof of `PaperII.Batch1.LemReciprocity`.

Stanley's reciprocity theorem is not in Mathlib; we prove the special case at `-1` directly.
For a set `U` of vertices write `F(U) = Σ_j (-1)^j N_j(U)`, where `N_j(U)` counts surjections
`U → {0, …, j-1}` increasing (strictly, or weakly) along the arcs of `D[U]`. Removing the block
of value `0` gives the recursion `N_{j+1}(U) = Σ_B N_j(U \ B)` over nonempty first blocks `B`,
hence `F(U) = [U = ∅] - Σ_B F(U \ B)`.
* Strict, no directed cycle: the first blocks are the nonempty sets of sources, and induction gives
  `F(U) = (-1)^{|U|}`. With a directed cycle every count vanishes.
* Weak: for a strong component `X` with no arcs entering it, `F(U) = -F(U \ X)` if no arc leaves
  `X`, and `F(U) = 0` otherwise. If an arc lies on no directed cycle, a minimal strong component
  below its tail has an arc leaving it; otherwise every strong component is closed, and induction
  on the number of strong components gives `(-1)^{c(D)}`. Under the same hypothesis strong and
  weak connectivity coincide, so `c(D) = k(D)`.
This replaces the paper's appeal to Stanley's theorem and the condensation `D*` by a direct
argument; the statement proved is the statement `LemReciprocity`.
-/
import PaperII.Spec.Batch1

namespace PaperII.Proofs.Reciprocity

open PaperII PaperII.Batch1 PaperII.Batch1.Reciprocity Finset
open scoped Classical

noncomputable section

set_option linter.unusedSectionVars false

variable {V : Type} [Fintype V] (D : Digraph V)

/-! ### Counts of surjections on a vertex set `U` -/

/-- Strict (`true`) or weak (`false`) comparison. -/
def rel {j : ℕ} : Bool → Fin j → Fin j → Prop
  | true, x, y => x < y
  | false, x, y => x ≤ y

/-- `a : U → Fin j` is surjective and increases along every arc of `D[U]`. -/
def Valid (s : Bool) (U : Finset V) {j : ℕ} (a : U → Fin j) : Prop :=
  Function.Surjective a ∧ ∀ u v : U, D.Adj u v → rel s (a u) (a v)

/-- The number `N_j(U)` of valid surjections `U → Fin j`. -/
def cnt (s : Bool) (U : Finset V) (j : ℕ) : ℕ :=
  (univ.filter (fun a : U → Fin j => Valid D s U a)).card

/-- `B` can be the block of value `0` of a valid map on `U`. -/
def Good (s : Bool) (U B : Finset V) : Prop :=
  ∀ u ∈ U, ∀ v ∈ B, D.Adj u v → (s = false ∧ u ∈ B)

/-- The possible first blocks. -/
def blocks (s : Bool) (U : Finset V) : Finset (Finset V) :=
  U.powerset.filter (fun B => B.Nonempty ∧ Good D s U B)

/-- The block of value `0`. -/
def zs (U : Finset V) {j : ℕ} (a : U → Fin (j + 1)) : Finset V :=
  U.filter (fun v => ∃ h : v ∈ U, a ⟨v, h⟩ = 0)

/-- Put the block `B` in front of a map on `U \ B`. -/
def ins (U B : Finset V) {j : ℕ} (b : (U \ B : Finset V) → Fin j) : U → Fin (j + 1) :=
  fun v => if h : (v : V) ∈ B then 0 else (b ⟨v, mem_sdiff.2 ⟨v.2, h⟩⟩).succ

lemma zs_mem (s : Bool) (U : Finset V) {j : ℕ} (a : U → Fin (j + 1)) (ha : Valid D s U a) :
    zs U a ∈ blocks D s U := by
  obtain ⟨hsurj, harc⟩ := ha
  simp only [blocks, mem_filter, mem_powerset]
  refine ⟨filter_subset _ _, ?_, ?_⟩
  · obtain ⟨⟨v, hv⟩, h0⟩ := hsurj 0
    exact ⟨v, by simp only [zs, mem_filter]; exact ⟨hv, hv, h0⟩⟩
  · intro u hu v hv hadj
    simp only [zs, mem_filter] at hv
    obtain ⟨_, hv', h0⟩ := hv
    have := harc ⟨u, hu⟩ ⟨v, hv'⟩ hadj
    cases s with
    | true => simp only [rel, h0] at this; exact absurd this (Fin.not_lt_zero _)
    | false =>
      simp only [rel, h0, Fin.le_zero_iff] at this
      exact ⟨rfl, by simp only [zs, mem_filter]; exact ⟨hu, hu, this⟩⟩

lemma fiber_card (s : Bool) (U B : Finset V) (hB : B ∈ blocks D s U) (j : ℕ) :
    ((univ.filter (fun a : U → Fin (j + 1) => Valid D s U a)).filter
      (fun a => zs U a = B)).card = cnt D s (U \ B) j := by
  unfold cnt
  symm
  simp only [blocks, mem_filter, mem_powerset] at hB
  obtain ⟨hBU, ⟨x, hx⟩, hgood⟩ := hB
  apply Finset.card_bij (fun b _ => ins U B b)
  · intro b hb
    simp only [mem_filter, mem_univ, true_and] at hb ⊢
    obtain ⟨hsurj, harc⟩ := hb
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro k
      refine Fin.cases ?_ (fun k => ?_) k
      · exact ⟨⟨x, hBU hx⟩, by simp [ins, hx]⟩
      · obtain ⟨⟨v, hv⟩, rfl⟩ := hsurj k
        have hv' := mem_sdiff.1 hv
        exact ⟨⟨v, hv'.1⟩, by simp [ins, hv'.2]⟩
    · rintro ⟨u, hu⟩ ⟨v, hv⟩ hadj
      by_cases hvB : v ∈ B
      · obtain ⟨hs, huB⟩ := hgood u hu v hvB hadj
        subst hs
        simp [rel, ins, hvB, huB]
      · by_cases huB : u ∈ B
        · cases s <;> simp [rel, ins, hvB, huB, Fin.succ_pos]
        · have := harc ⟨u, mem_sdiff.2 ⟨hu, huB⟩⟩ ⟨v, mem_sdiff.2 ⟨hv, hvB⟩⟩ hadj
          cases s <;> simpa [rel, ins, hvB, huB] using this
    · ext v
      simp only [zs, mem_filter]
      constructor
      · rintro ⟨_, h, h0⟩
        by_contra hvB
        simp [ins, hvB] at h0
      · intro hvB
        exact ⟨hBU hvB, hBU hvB, by simp [ins, hvB]⟩
  · intro b₁ _ b₂ _ h
    funext ⟨v, hv⟩
    have hv' := mem_sdiff.1 hv
    have := congrFun h ⟨v, hv'.1⟩
    simpa [ins, hv'.2] using this
  · intro a ha
    simp only [mem_filter, mem_univ, true_and] at ha
    obtain ⟨⟨hsurj, harc⟩, hz⟩ := ha
    have hzero : ∀ (v : V) (hv : v ∈ U), a ⟨v, hv⟩ = 0 ↔ v ∈ B := by
      intro v hv
      rw [← hz]
      simp only [zs, mem_filter]
      exact ⟨fun h => ⟨hv, hv, h⟩, fun ⟨_, _, h⟩ => h⟩
    have hne : ∀ (v : V) (hv : v ∈ U \ B), a ⟨v, (mem_sdiff.1 hv).1⟩ ≠ 0 := by
      intro v hv h0
      exact (mem_sdiff.1 hv).2 ((hzero v _).1 h0)
    refine ⟨fun v => (a ⟨v.1, (mem_sdiff.1 v.2).1⟩).pred (hne v.1 v.2), ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and]
      refine ⟨?_, ?_⟩
      · intro k
        obtain ⟨⟨v, hv⟩, hk⟩ := hsurj k.succ
        have hvB : v ∉ B := by
          intro hvB
          rw [(hzero v hv).2 hvB] at hk
          exact Fin.succ_ne_zero k hk.symm
        exact ⟨⟨v, mem_sdiff.2 ⟨hv, hvB⟩⟩, by simp [hk]⟩
      · rintro ⟨u, hu⟩ ⟨v, hv⟩ hadj
        have := harc ⟨u, (mem_sdiff.1 hu).1⟩ ⟨v, (mem_sdiff.1 hv).1⟩ hadj
        cases s <;> simpa [rel, Fin.pred_lt_pred_iff, Fin.pred_le_pred_iff] using this
    · funext ⟨v, hv⟩
      by_cases hvB : v ∈ B
      · simp only [ins, hvB, dite_true]
        exact ((hzero v hv).2 hvB).symm
      · simp [ins, hvB]

lemma cnt_succ (s : Bool) (U : Finset V) (j : ℕ) :
    cnt D s U (j + 1) = ∑ B ∈ blocks D s U, cnt D s (U \ B) j := by
  conv_lhs => unfold cnt
  rw [card_eq_sum_card_fiberwise (f := fun a => zs U a) (t := blocks D s U)]
  · exact Finset.sum_congr rfl fun B hB => fiber_card D s U B hB j
  · intro a ha
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at ha
    exact zs_mem D s U a ha

lemma cnt_zero (s : Bool) (U : Finset V) : cnt D s U 0 = if U = ∅ then 1 else 0 := by
  unfold cnt
  split_ifs with hU
  · subst hU
    rw [Finset.card_eq_one]
    refine ⟨fun v => absurd v.2 (Finset.notMem_empty _), ?_⟩
    ext a
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro _; funext v; exact absurd v.2 (Finset.notMem_empty _)
    · intro _
      exact ⟨fun k => k.elim0, fun u => absurd u.2 (Finset.notMem_empty _)⟩
  · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.2 hU
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro a _
    exact (a ⟨x, hx⟩).elim0

lemma cnt_eq_zero (s : Bool) (U : Finset V) {j : ℕ} (hj : U.card < j) : cnt D s U j = 0 := by
  unfold cnt
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro a _ ha
  have := Fintype.card_le_of_surjective a ha.1
  simp at this
  omega

/-- `F(U) = Σ_j (-1)^j N_j(U)`. -/
def F (s : Bool) (U : Finset V) : ℤ :=
  ∑ j ∈ range (U.card + 1), (-1) ^ j * (cnt D s U j : ℤ)

lemma F_range (s : Bool) (U : Finset V) {M : ℕ} (hM : U.card < M) :
    F D s U = ∑ j ∈ range M, (-1) ^ j * (cnt D s U j : ℤ) := by
  unfold F
  apply Finset.sum_subset
  · intro j; simp only [mem_range]; omega
  · intro j _ hj
    simp only [mem_range, not_lt] at hj
    rw [cnt_eq_zero D s U (by omega)]; simp

lemma card_sdiff_lt {s : Bool} {U B : Finset V} (hB : B ∈ blocks D s U) : (U \ B).card < U.card := by
  simp only [blocks, mem_filter, mem_powerset] at hB
  exact Finset.card_lt_card (Finset.sdiff_ssubset hB.1 hB.2.1)

/-- The first-block recursion `F(U) = [U = ∅] - Σ_B F(U \ B)`. -/
lemma F_rec (s : Bool) (U : Finset V) :
    F D s U = (if U = ∅ then 1 else 0) - ∑ B ∈ blocks D s U, F D s (U \ B) := by
  conv_lhs => unfold F
  rw [Finset.sum_range_succ', cnt_zero]
  simp_rw [cnt_succ, Nat.cast_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  have : ∀ B ∈ blocks D s U, ∑ j ∈ range U.card, (-1 : ℤ) ^ (j + 1) * (cnt D s (U \ B) j : ℤ)
      = -F D s (U \ B) := by
    intro B hB
    rw [F_range D s (U \ B) (card_sdiff_lt D hB), ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [Finset.sum_congr rfl this, Finset.sum_neg_distrib]
  split_ifs <;> simp
  ring

lemma F_empty (s : Bool) : F D s (∅ : Finset V) = 1 := by
  unfold F
  simp [cnt_zero]

/-! ### Paths -/

lemma adjIn_coe {U : Finset V} {u v : V} : adjIn D (↑U : Set V) u v ↔ u ∈ U ∧ v ∈ U ∧ D.Adj u v := by
  simp [adjIn]

lemma reach_mono {U W : Set V} (hUW : U ⊆ W) {a b : V} (h : ReachIn D U a b) :
    ReachIn D W a b := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hcd ih => exact ih.tail ⟨hUW hcd.1, hUW hcd.2.1, hcd.2.2⟩

lemma transGen_mono {U W : Set V} (hUW : U ⊆ W) {a b : V}
    (h : Relation.TransGen (adjIn D U) a b) : Relation.TransGen (adjIn D W) a b := by
  induction h with
  | single hcd => exact Relation.TransGen.single ⟨hUW hcd.1, hUW hcd.2.1, hcd.2.2⟩
  | tail _ hcd ih => exact ih.tail ⟨hUW hcd.1, hUW hcd.2.1, hcd.2.2⟩

lemma reach_single {U : Set V} {a b : V} (h : adjIn D U a b) : ReachIn D U a b :=
  Relation.ReflTransGen.single h

lemma mem_of_reach {U : Set V} {a b : V} (h : ReachIn D U a b) (ha : a ∈ U) : b ∈ U := by
  induction h with
  | refl => exact ha
  | tail _ hcb _ => exact hcb.2.1

/-- A path from inside `X` to outside `X` has an arc leaving `X`. -/
lemma exists_exit {U X : Set V} {a b : V} (h : ReachIn D U a b) (ha : a ∈ X) (hb : b ∉ X) :
    ∃ x y, x ∈ X ∧ y ∉ X ∧ adjIn D U x y := by
  induction h with
  | refl => exact absurd ha hb
  | @tail c d _ hcd ih =>
    by_cases hc : c ∈ X
    · exact ⟨c, d, hc, hb, hcd⟩
    · exact ih hc

/-- If no arc of `D[U]` enters `X` from outside, a path starting outside `X` avoids `X`. -/
lemma stay_out {U X : Finset V} (hin : ∀ u ∈ U, ∀ v ∈ X, D.Adj u v → u ∈ X) {a b : V}
    (h : ReachIn D ↑U a b) (ha : a ∉ X) : ReachIn D ↑(U \ X) a b := by
  revert ha
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => intro _; exact Relation.ReflTransGen.refl
  | @head c d hcd _ ih =>
    intro hc
    rw [adjIn_coe] at hcd
    have hd : d ∉ X := fun hd => hc (hin c hcd.1 d hd hcd.2.2)
    refine Relation.ReflTransGen.head ?_ (ih hd)
    rw [adjIn_coe]
    exact ⟨mem_sdiff.2 ⟨hcd.1, hc⟩, mem_sdiff.2 ⟨hcd.2.1, hd⟩, hcd.2.2⟩

/-- A path whose intermediate vertices all lie in `X` is a path of `D[X]`. -/
lemma convex {U X : Set V} {x y : V} (h : ReachIn D U x y) (hx : x ∈ X)
    (hconv : ∀ z, ReachIn D U x z → ReachIn D U z y → z ∈ X) : ReachIn D X x y := by
  revert hx hconv
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => intro _ _; exact Relation.ReflTransGen.refl
  | @head c d hcd hdy ih =>
    intro hc hconv
    have hd : d ∈ X := hconv d (reach_single D hcd) hdy
    refine Relation.ReflTransGen.head ⟨hc, hd, hcd.2.2⟩ (ih hd ?_)
    intro z hdz hzy
    exact hconv z (Relation.ReflTransGen.head hcd hdz) hzy

/-! ### Strict maps -/

/-- The sources of `D[U]`. -/
def src (U : Finset V) : Finset V := U.filter (fun v => ∀ u ∈ U, ¬ D.Adj u v)

lemma blocks_true (U : Finset V) : blocks D true U = (src D U).powerset.erase ∅ := by
  ext B
  simp only [blocks, Good, src, mem_filter, mem_powerset, mem_erase, Bool.true_eq_false,
    false_and, imp_false]
  constructor
  · rintro ⟨hBU, hne, hg⟩
    exact ⟨hne.ne_empty, fun v hv => mem_filter.2 ⟨hBU hv, fun u hu => hg u hu v hv⟩⟩
  · rintro ⟨hne, hB⟩
    exact ⟨fun v hv => (mem_filter.1 (hB hv)).1, nonempty_iff_ne_empty.2 hne,
      fun u hu v hv => (mem_filter.1 (hB hv)).2 u hu⟩

lemma acyclic_mono {U W : Finset V} (hWU : W ⊆ U) (h : AcyclicOn D (↑U : Set V)) :
    AcyclicOn D (↑W : Set V) := by
  intro u hu
  exact h u (transGen_mono D (by simpa using hWU) hu)

lemma src_nonempty {U : Finset V} (h : AcyclicOn D (↑U : Set V)) (hne : U.Nonempty) :
    (src D U).Nonempty := by
  let r := Relation.TransGen (adjIn D (↑U : Set V))
  have : IsTrans V r := ⟨fun _ _ _ => Relation.TransGen.trans⟩
  have : Std.Irrefl r := ⟨h⟩
  have wf := Finite.wellFounded_of_trans_of_irrefl r
  obtain ⟨s, hs, hmin⟩ := wf.has_min (↑U : Set V) (by simpa using hne)
  refine ⟨s, mem_filter.2 ⟨hs, fun u hu hadj => hmin u hu ?_⟩⟩
  exact Relation.TransGen.single ((adjIn_coe D).2 ⟨hu, hs, hadj⟩)

lemma neg_one_pow_sub' {N l : ℕ} (h : l ≤ N) :
    ((-1 : ℤ) ^ (N - l)) = (-1) ^ N * (-1) ^ l := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left, pow_add, mul_comm ((-1 : ℤ) ^ l), mul_assoc, ← pow_add,
    ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]

/-- Strict maps, no directed cycle: `F(U) = (-1)^{|U|}`. -/
theorem F_strict (U : Finset V) (h : AcyclicOn D (↑U : Set V)) :
    F D true U = (-1) ^ U.card := by
  induction U using Finset.strongInduction with
  | H U ih =>
    by_cases hU0 : U = ∅
    · subst hU0; simp [F_empty]
    have hne := nonempty_iff_ne_empty.2 hU0
    rw [F_rec, if_neg hU0, blocks_true]
    have hsrc : src D U ⊆ U := filter_subset _ _
    have hterm : ∀ B ∈ (src D U).powerset.erase ∅, F D true (U \ B)
        = (-1) ^ U.card * (-1) ^ B.card := by
      intro B hB
      have hBs : B ⊆ src D U := mem_powerset.1 (mem_of_mem_erase hB)
      have hBne : B.Nonempty := nonempty_iff_ne_empty.2 (ne_of_mem_erase hB)
      have hBU : B ⊆ U := hBs.trans hsrc
      rw [ih (U \ B) (sdiff_ssubset hBU hBne) (acyclic_mono D sdiff_subset h),
        card_sdiff_of_subset hBU, neg_one_pow_sub' (card_le_card hBU)]
    rw [sum_congr rfl hterm, ← mul_sum]
    have h0 := Finset.sum_powerset_neg_one_pow_card_of_nonempty (src_nonempty D h hne)
    rw [← Finset.add_sum_erase _ _ (empty_mem_powerset _)] at h0
    simp only [card_empty, pow_zero] at h0
    have : ∑ x ∈ (src D U).powerset.erase ∅, (-1 : ℤ) ^ x.card = -1 := by linarith
    rw [this]; ring

/-! ### Weak maps -/

/-- Predecessor-closed subsets (the possible first blocks, and `∅`). -/
def preds (U : Finset V) : Finset (Finset V) := U.powerset.filter (Good D false U)

lemma preds_eq (U : Finset V) : preds D U = insert ∅ (blocks D false U) := by
  ext B
  simp only [preds, blocks, mem_filter, mem_powerset, mem_insert]
  constructor
  · rintro ⟨hBU, hg⟩
    by_cases hB : B = ∅
    · exact Or.inl hB
    · exact Or.inr ⟨hBU, nonempty_iff_ne_empty.2 hB, hg⟩
  · rintro (rfl | ⟨hBU, _, hg⟩)
    · exact ⟨empty_subset _, fun _ _ v hv => absurd hv (notMem_empty v)⟩
    · exact ⟨hBU, hg⟩

lemma sum_preds (U : Finset V) :
    ∑ B ∈ preds D U, F D false (U \ B) = if U = ∅ then 1 else 0 := by
  have h := F_rec D false U
  rw [preds_eq, sum_insert, sdiff_empty]
  · linarith
  · simp [blocks]

lemma good_false {U B : Finset V} :
    Good D false U B ↔ ∀ u ∈ U, ∀ v ∈ B, D.Adj u v → u ∈ B := by
  simp [Good]

/-- The key step: `X` a nonempty strongly connected set with no arc of `D[U]` entering it. -/
theorem weak_step (X : Finset V) (hXne : X.Nonempty)
    (hX : ∀ x ∈ X, ∀ y ∈ X, ReachIn D ↑X x y) (U : Finset V) (hXU : X ⊆ U)
    (hin : ∀ u ∈ U, ∀ v ∈ X, D.Adj u v → u ∈ X) :
    F D false U = if (∀ u ∈ X, ∀ v ∈ U, D.Adj u v → v ∈ X) then -F D false (U \ X) else 0 := by
  induction U using Finset.strongInduction with
  | H U ih =>
    have hU0 : U ≠ ∅ := (hXne.mono hXU).ne_empty
    have hsum := sum_preds D U
    rw [if_neg hU0, ← Finset.sum_filter_add_sum_filter_not (preds D U) (fun B => X ⊆ B)] at hsum
    -- a predecessor-closed set meeting `X` contains `X`
    have factA : ∀ B ∈ preds D U, ∀ x ∈ X, x ∈ B → X ⊆ B := by
      intro B hB x hx hxB y hy
      simp only [preds, mem_filter, mem_powerset, good_false] at hB
      have hr := hX y hy x hx
      revert hy
      induction hr using Relation.ReflTransGen.head_induction_on with
      | refl => intro _; exact hxB
      | @head c d hcd _ ihr =>
        intro hc
        rw [adjIn_coe] at hcd
        exact hB.2 c (hXU hc) d (ihr hcd.2.1) hcd.2.2
    have disj : ∀ B ∈ preds D U, ¬ X ⊆ B → ∀ x ∈ X, x ∉ B :=
      fun B hB hn x hx hxB => hn (factA B hB x hx hxB)
    have emp_mem : (∅ : Finset V) ∈ (preds D U).filter (fun B => ¬ X ⊆ B) := by
      simp only [mem_filter, preds, mem_powerset, empty_subset, true_and, good_false,
        notMem_empty, false_imp_iff, imp_true_iff, subset_empty]
      exact hXne.ne_empty
    split_ifs with hcl
    · -- no arc leaves `X`: pair `B` with `B ∪ X`
      have hbij : ∑ B ∈ (preds D U).filter (fun B => X ⊆ B), F D false (U \ B)
          = ∑ B ∈ (preds D U).filter (fun B => ¬ X ⊆ B), F D false (U \ (B ∪ X)) := by
        refine Finset.sum_nbij' (fun B => B \ X) (fun B => B ∪ X) ?_ ?_ ?_ ?_ ?_
        · intro B hB
          simp only [preds, mem_filter, mem_powerset,
            good_false] at hB ⊢
          obtain ⟨⟨hBU, hg⟩, hXB⟩ := hB
          refine ⟨⟨sdiff_subset.trans hBU, fun u hu v hv hadj => ?_⟩, ?_⟩
          · rw [mem_sdiff] at hv ⊢
            exact ⟨hg u hu v hv.1 hadj, fun hux => hv.2 (hcl u hux v (hBU hv.1) hadj)⟩
          · obtain ⟨x, hx⟩ := hXne
            exact fun h => (mem_sdiff.1 (h hx)).2 hx
        · intro B hB
          simp only [preds, mem_filter, mem_powerset,
            good_false] at hB ⊢
          obtain ⟨⟨hBU, hg⟩, _⟩ := hB
          refine ⟨⟨union_subset hBU hXU, fun u hu v hv hadj => ?_⟩, subset_union_right⟩
          rw [mem_union] at hv ⊢
          rcases hv with hv | hv
          · exact Or.inl (hg u hu v hv hadj)
          · exact Or.inr (hin u hu v hv hadj)
        · intro B hB
          simp only [mem_filter] at hB
          exact sdiff_union_of_subset hB.2
        · intro B hB
          simp only [mem_filter] at hB
          apply union_sdiff_cancel_right
          rw [Finset.disjoint_left]
          intro x hxB hxX
          exact disj B hB.1 hB.2 x hxX hxB
        · intro B hB
          simp only [mem_filter] at hB
          rw [sdiff_union_of_subset hB.2]
      rw [hbij, ← Finset.sum_add_distrib, Finset.sum_eq_single_of_mem ∅ emp_mem] at hsum
      · simp only [empty_union, sdiff_empty] at hsum
        linarith
      · intro B hB hBne
        simp only [mem_filter] at hB
        have hBU : B ⊆ U := mem_powerset.1 (mem_filter.1 hB.1).1
        have hXUB : X ⊆ U \ B := fun x hx => mem_sdiff.2 ⟨hXU hx, disj B hB.1 hB.2 x hx⟩
        have := ih (U \ B) (sdiff_ssubset hBU (nonempty_iff_ne_empty.2 hBne)) hXUB
          (fun u hu v hv hadj => hin u (mem_sdiff.1 hu).1 v hv hadj)
        rw [if_pos (fun u hu v hv hadj => hcl u hu v (mem_sdiff.1 hv).1 hadj), sdiff_sdiff_left]
          at this
        rw [this]
        ring
    · -- an arc leaves `X`
      push Not at hcl
      obtain ⟨x, hx, w, hwU, hadj, hwX⟩ := hcl
      have hbij : ∑ B ∈ (preds D U).filter (fun B => X ⊆ B), F D false (U \ B)
          = ∑ B ∈ preds D (U \ X), F D false ((U \ X) \ B) := by
        refine Finset.sum_nbij' (fun B => B \ X) (fun B => B ∪ X) ?_ ?_ ?_ ?_ ?_
        · intro B hB
          simp only [preds, mem_filter, mem_powerset,
            good_false] at hB ⊢
          obtain ⟨⟨hBU, hg⟩, _⟩ := hB
          refine ⟨sdiff_subset_sdiff hBU (le_refl _), fun u hu v hv hadj => ?_⟩
          rw [mem_sdiff] at hu hv ⊢
          exact ⟨hg u hu.1 v hv.1 hadj, hu.2⟩
        · intro B hB
          simp only [preds, mem_filter, mem_powerset,
            good_false] at hB ⊢
          obtain ⟨hBU, hg⟩ := hB
          refine ⟨⟨union_subset (hBU.trans sdiff_subset) hXU, fun u hu v hv hadj => ?_⟩,
            subset_union_right⟩
          rw [mem_union] at hv ⊢
          rcases hv with hv | hv
          · by_cases hux : u ∈ X
            · exact Or.inr hux
            · exact Or.inl (hg u (mem_sdiff.2 ⟨hu, hux⟩) v hv hadj)
          · exact Or.inr (hin u hu v hv hadj)
        · intro B hB
          simp only [mem_filter] at hB
          exact sdiff_union_of_subset hB.2
        · intro B hB
          simp only [preds, mem_filter, mem_powerset] at hB
          apply union_sdiff_cancel_right
          rw [Finset.disjoint_left]
          intro y hyB hyX
          exact (mem_sdiff.1 (hB.1 hyB)).2 hyX
        · intro B hB
          simp only [mem_filter] at hB
          congr 1
          ext y
          simp only [mem_sdiff]
          constructor
          · rintro ⟨hy, hyB⟩; exact ⟨⟨hy, fun h => hyB (hB.2 h)⟩, fun h => hyB h.1⟩
          · rintro ⟨⟨hy, hyX⟩, h⟩; exact ⟨hy, fun hyB => h ⟨hyB, hyX⟩⟩
      have hW : U \ X ≠ ∅ := Finset.nonempty_iff_ne_empty.1 ⟨w, mem_sdiff.2 ⟨hwU, hwX⟩⟩
      rw [hbij, sum_preds, if_neg hW, zero_add,
        Finset.sum_eq_single_of_mem ∅ emp_mem] at hsum
      · simpa using hsum
      · intro B hB hBne
        simp only [mem_filter] at hB
        have hBU : B ⊆ U := mem_powerset.1 (mem_filter.1 hB.1).1
        have hXUB : X ⊆ U \ B := fun y hy => mem_sdiff.2 ⟨hXU hy, disj B hB.1 hB.2 y hy⟩
        have := ih (U \ B) (sdiff_ssubset hBU (nonempty_iff_ne_empty.2 hBne)) hXUB
          (fun u hu v hv hadj => hin u (mem_sdiff.1 hu).1 v hv hadj)
        rw [if_neg] at this
        · exact this
        · intro hcl'
          have hwB : w ∉ B := by
            intro hwB
            have hg := (mem_filter.1 hB.1).2
            rw [good_false] at hg
            exact disj B hB.1 hB.2 x hx (hg x (hXU hx) w hwB hadj)
          exact hwX (hcl' x hx w (mem_sdiff.2 ⟨hwU, hwB⟩) hadj)

/-! ### Strong components -/

/-- The strong component of `s` in `D[U]`. -/
def cls (U : Finset V) (s : V) : Finset V :=
  U.filter (fun w => ReachIn D ↑U w s ∧ ReachIn D ↑U s w)

/-- The strong components of `D[U]`. -/
def comps (U : Finset V) : Finset (Finset V) := U.image (cls D U)

lemma self_mem_cls {U : Finset V} {s : V} (hs : s ∈ U) : s ∈ cls D U s :=
  mem_filter.2 ⟨hs, Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩

lemma cls_eq {U : Finset V} {s t : V} (ht : t ∈ cls D U s) : cls D U t = cls D U s := by
  simp only [cls, mem_filter] at ht
  ext w
  simp only [cls, mem_filter]
  constructor
  · rintro ⟨hw, h1, h2⟩; exact ⟨hw, h1.trans ht.2.1, ht.2.2.trans h2⟩
  · rintro ⟨hw, h1, h2⟩; exact ⟨hw, h1.trans ht.2.2, ht.2.1.trans h2⟩

lemma cls_strong {U : Finset V} (s : V) :
    ∀ x ∈ cls D U s, ∀ y ∈ cls D U s, ReachIn D ↑(cls D U s) x y := by
  intro x hx y hy
  have hx' := mem_filter.1 hx
  have hy' := mem_filter.1 hy
  apply convex D (hx'.2.1.trans hy'.2.2) (by simpa using hx)
  intro z hxz hzy
  simp only [mem_coe, cls, mem_filter]
  exact ⟨mem_of_reach D hxz (by simpa using hx'.1), hzy.trans hy'.2.1, hx'.2.2.trans hxz⟩

/-- An arc on no directed cycle forces `F = 0` (weak maps). -/
theorem F_weak_not_cyclic (U : Finset V) (h : ¬ CyclicOn D (↑U : Set V)) : F D false U = 0 := by
  simp only [CyclicOn, not_forall] at h
  obtain ⟨u, v, huv, hvu⟩ := h
  have huv' := (adjIn_coe D).1 huv
  let r : V → V → Prop := fun a b => ReachIn D ↑U a b ∧ ¬ ReachIn D ↑U b a
  have : IsTrans V r := ⟨fun a b c hab hbc => ⟨hab.1.trans hbc.1, fun hca => hab.2 (hbc.1.trans hca)⟩⟩
  have : Std.Irrefl r := ⟨fun a ha => ha.2 ha.1⟩
  have wf := Finite.wellFounded_of_trans_of_irrefl r
  obtain ⟨s, ⟨hsU, hsu⟩, hmin⟩ := wf.has_min {w | w ∈ U ∧ ReachIn D ↑U w u}
    ⟨u, huv'.1, Relation.ReflTransGen.refl⟩
  set X := cls D U s with hXdef
  have hin : ∀ t ∈ U, ∀ w ∈ X, D.Adj t w → t ∈ X := by
    intro t ht w hw hadj
    have hw' := mem_filter.1 hw
    have hts : ReachIn D ↑U t s := Relation.ReflTransGen.head ((adjIn_coe D).2 ⟨ht, hw'.1, hadj⟩) hw'.2.1
    have hst : ReachIn D ↑U s t := by
      by_contra hn
      exact hmin t ⟨ht, hts.trans hsu⟩ ⟨hts, hn⟩
    exact mem_filter.2 ⟨ht, hts, hst⟩
  have hvX : v ∉ X := by
    intro hv
    exact hvu ((mem_filter.1 hv).2.1.trans hsu)
  obtain ⟨a, b, ha, hb, hab⟩ := exists_exit D (U := ↑U) (X := ↑X)
    (hsu.tail huv) (by simpa using self_mem_cls D hsU) (by simpa using hvX)
  have hab' := (adjIn_coe D).1 hab
  rw [weak_step D X ⟨s, self_mem_cls D hsU⟩ (cls_strong D s) U (filter_subset _ _) hin, if_neg]
  intro hcl
  exact hb (by simpa using hcl a (by simpa using ha) b hab'.2.1 hab'.2.2)

lemma comps_sdiff {U : Finset V} {s : V} (hin : ∀ u ∈ U, ∀ v ∈ cls D U s, D.Adj u v → u ∈ cls D U s) :
    comps D (U \ cls D U s) = (comps D U).erase (cls D U s) := by
  set X := cls D U s
  have hcl : ∀ w ∈ U, w ∉ X → cls D (U \ X) w = cls D U w := by
    intro w hw hwX
    ext z
    simp only [cls, mem_filter, mem_sdiff]
    constructor
    · rintro ⟨⟨hz, _⟩, h1, h2⟩
      exact ⟨hz, reach_mono D (by simp) h1, reach_mono D (by simp) h2⟩
    · rintro ⟨hz, h1, h2⟩
      have hzX : z ∉ X := by
        intro hzX
        have h' := mem_filter.1 hzX
        exact hwX (mem_filter.2 ⟨hw, h2.trans h'.2.1, h'.2.2.trans h1⟩)
      exact ⟨⟨hz, hzX⟩, stay_out D hin h1 hzX, stay_out D hin h2 hwX⟩
  ext C
  simp only [comps, mem_image, mem_erase, mem_sdiff]
  constructor
  · rintro ⟨w, ⟨hw, hwX⟩, rfl⟩
    rw [hcl w hw hwX]
    refine ⟨fun h => hwX (h ▸ self_mem_cls D hw), w, hw, rfl⟩
  · rintro ⟨hne, w, hw, rfl⟩
    have hwX : w ∉ X := fun hwX => hne (cls_eq D hwX)
    exact ⟨w, ⟨hw, hwX⟩, hcl w hw hwX⟩

/-- Every arc on a directed cycle: `F(U) = (-1)^{c(D[U])}` (weak maps). -/
theorem F_weak_cyclic (U : Finset V) (h : CyclicOn D (↑U : Set V)) :
    F D false U = (-1) ^ (comps D U).card := by
  induction U using Finset.strongInduction with
  | H U ih =>
    by_cases hU0 : U = ∅
    · subst hU0; simp [F_empty, comps]
    obtain ⟨s, hs⟩ := nonempty_iff_ne_empty.2 hU0
    set X := cls D U s with hXdef
    have hin : ∀ t ∈ U, ∀ w ∈ X, D.Adj t w → t ∈ X := by
      intro t ht w hw hadj
      have hw' := mem_filter.1 hw
      have htw : adjIn D ↑U t w := (adjIn_coe D).2 ⟨ht, hw'.1, hadj⟩
      exact mem_filter.2 ⟨ht, (reach_single D htw).trans hw'.2.1, hw'.2.2.trans (h t w htw)⟩
    have hout : ∀ w ∈ X, ∀ t ∈ U, D.Adj w t → t ∈ X := by
      intro w hw t ht hadj
      have hw' := mem_filter.1 hw
      have hwt : adjIn D ↑U w t := (adjIn_coe D).2 ⟨hw'.1, ht, hadj⟩
      exact mem_filter.2 ⟨ht, (h w t hwt).trans hw'.2.1, hw'.2.2.trans (reach_single D hwt)⟩
    have hXne : X.Nonempty := ⟨s, self_mem_cls D hs⟩
    rw [weak_step D X hXne (cls_strong D s) U (filter_subset _ _) hin, if_pos hout]
    have hcyc : CyclicOn D (↑(U \ X) : Set V) := by
      intro a b hab
      have hab' := (adjIn_coe D).1 hab
      have hb := mem_sdiff.1 hab'.2.1
      exact stay_out D hin (h a b ((adjIn_coe D).2 ⟨(mem_sdiff.1 hab'.1).1, hb.1, hab'.2.2⟩)) hb.2
    rw [ih (U \ X) (sdiff_ssubset (filter_subset _ _) hXne) hcyc, comps_sdiff D hin,
      card_erase_of_mem (show cls D U s ∈ comps D U from mem_image_of_mem _ hs)]
    have hpos : 0 < (comps D U).card := card_pos.2 ⟨X, mem_image_of_mem _ hs⟩
    obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_lt hpos
    rw [hc]
    simp [pow_succ]

/-! ### Back to the statement -/

section Spec

variable {n : ℕ} (E : Digraph (Fin n))

lemma choose_neg_one (m : ℕ) : Ring.choose (-1 : ℤ) m = (-1) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := Ring.choose_succ_succ (-1 : ℤ) m
    rw [show (-1 : ℤ) + 1 = 0 by norm_num, Ring.choose_zero_succ, ih] at h
    rw [pow_succ]; linarith

/-- The counts of the statement are the counts `N_j(univ)`. -/
lemma natCard_eq_cnt (s : Bool) (j : ℕ) :
    Nat.card {a : Fin n → Fin j // Function.Surjective a ∧ ∀ u v, E.Adj u v → rel s (a u) (a v)}
      = cnt E s univ j := by
  have hc : cnt E s univ j = Nat.card {a : ↥(univ : Finset (Fin n)) → Fin j // Valid E s univ a} := by
    unfold cnt
    rw [Nat.card_eq_fintype_card]
    convert (Fintype.card_subtype (fun a : ↥(univ : Finset (Fin n)) → Fin j => Valid E s univ a)).symm
  rw [hc]
  apply Nat.card_congr
  refine Equiv.subtypeEquiv
    { toFun := fun a v => a v
      invFun := fun b x => b ⟨x, mem_univ x⟩
      left_inv := fun a => rfl
      right_inv := fun b => rfl } ?_
  intro a
  simp only [Valid, Equiv.coe_fn_mk]
  constructor
  · rintro ⟨hs, harc⟩
    exact ⟨fun k => let ⟨x, hx⟩ := hs k; ⟨⟨x, mem_univ x⟩, hx⟩, fun u v huv => harc u v huv⟩
  · rintro ⟨hs, harc⟩
    exact ⟨fun k => let ⟨x, hx⟩ := hs k; ⟨x.1, hx⟩,
      fun u v huv => harc ⟨u, mem_univ u⟩ ⟨v, mem_univ v⟩ huv⟩

lemma omegaBar_eq : omegaBar E (-1) = F E true univ := by
  unfold omegaBar F
  rw [card_univ, Fintype.card_fin]
  refine sum_congr rfl fun j _ => ?_
  rw [choose_neg_one, eStrict, ← natCard_eq_cnt E true j]
  rfl

lemma omega_eq : omega E (-1) = F E false univ := by
  unfold omega F
  rw [card_univ, Fintype.card_fin]
  refine sum_congr rfl fun j _ => ?_
  rw [choose_neg_one, fWeak, ← natCard_eq_cnt E false j]
  rfl

lemma strongCount_eq : strongCount E = (comps E (univ : Finset (Fin n))).card := by
  unfold strongCount
  have hrel : ∀ a b : Fin n, (strongSetoid E) a b ↔ b ∈ cls E univ a := by
    intro a b
    simp only [cls, mem_filter, mem_univ, true_and, coe_univ]
    exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
  let g : Quotient (strongSetoid E) → Finset (Fin n) :=
    Quotient.lift (cls E univ) (fun a b hab => (cls_eq E ((hrel a b).1 hab)).symm)
  have hinj : Function.Injective g := by
    intro x y hxy
    induction x using Quotient.inductionOn
    induction y using Quotient.inductionOn
    rename_i a b
    apply Quotient.sound
    show (strongSetoid E) a b
    rw [hrel]
    have : cls E univ a = cls E univ b := hxy
    rw [this]
    exact self_mem_cls E (mem_univ b)
  have himg : comps E univ = (univ : Finset (Quotient (strongSetoid E))).image g := by
    ext C
    simp only [comps, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨a, rfl⟩; exact ⟨Quotient.mk _ a, rfl⟩
    · rintro ⟨x, rfl⟩
      induction x using Quotient.inductionOn
      rename_i a
      exact ⟨a, rfl⟩
  rw [himg, card_image_of_injective _ hinj, card_univ, Nat.card_eq_fintype_card]

lemma strongCount_eq_weakCount (h : CyclicOn E Set.univ) : strongCount E = weakCount E := by
  unfold strongCount weakCount kGraph
  apply Nat.card_congr
  refine Quot.congrRight fun a b => ?_
  rw [SimpleGraph.reachable_iff_reflTransGen]
  constructor
  · rintro ⟨hab, -⟩
    induction hab with
    | refl => exact Relation.ReflTransGen.refl
    | @tail c d _ hcd ih =>
      by_cases hcd' : c = d
      · subst hcd'; exact ih
      · exact ih.tail ((SimpleGraph.fromRel_adj _ _ _).2 ⟨hcd', Or.inl hcd.2.2⟩)
  · intro hab
    induction hab with
    | refl => exact ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
    | @tail c d _ hcd ih =>
      obtain ⟨_, hcd'⟩ := (SimpleGraph.fromRel_adj _ _ _).1 hcd
      have hst : ReachIn E Set.univ c d ∧ ReachIn E Set.univ d c := by
        rcases hcd' with h1 | h1
        · have hadj : adjIn E Set.univ c d := ⟨trivial, trivial, h1⟩
          exact ⟨reach_single E hadj, h c d hadj⟩
        · have hadj : adjIn E Set.univ d c := ⟨trivial, trivial, h1⟩
          exact ⟨h d c hadj, reach_single E hadj⟩
      exact ⟨ih.1.trans hst.1, hst.2.trans ih.2⟩

end Spec

/-- **lem:reciprocity**. -/
theorem _root_.PaperII.Batch1.lemReciprocity : PaperII.Batch1.LemReciprocity := by
  intro n D
  have hU : ((univ : Finset (Fin n)) : Set (Fin n)) = Set.univ := coe_univ
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [omegaBar_eq, F_strict D univ (by rw [hU]; exact h), card_univ, Fintype.card_fin]
  · -- a directed cycle: no strict surjection
    simp only [AcyclicOn, not_forall, not_not] at h
    obtain ⟨u, hu⟩ := h
    unfold omegaBar
    apply sum_eq_zero
    intro j _
    have : eStrict D j = 0 := by
      unfold eStrict
      rw [Nat.card_eq_zero]
      left
      constructor
      rintro ⟨a, _, harc⟩
      have key : ∀ x y, Relation.TransGen (adjIn D Set.univ) x y → a x < a y := by
        intro x y hxy
        induction hxy with
        | single hxy => exact harc _ _ hxy.2.2
        | tail _ hcd ih => exact ih.trans (harc _ _ hcd.2.2)
      exact lt_irrefl _ (key u u hu)
    rw [this]; simp
  · refine ⟨strongCount_eq_weakCount D h, ?_⟩
    rw [omega_eq, F_weak_cyclic D univ (by rw [hU]; exact h), strongCount_eq]
  · rw [omega_eq, F_weak_not_cyclic D univ (by rw [hU]; exact h)]

#print axioms PaperII.Batch1.lemReciprocity

end

end PaperII.Proofs.Reciprocity
