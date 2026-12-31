/-
Proof of `enc:keys` (Paper II, Appendix A): `EncKeysM`. Does not depend on `TandonHyp`.
-/
import PaperII.Spec.Batch6

namespace PaperII.Batch6.KeysProof

open PaperII PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6

open Classical

variable (x : RedInput)

/-! ### Comparisons and strongly connected components -/

lemma holds_le {n : ℕ} (c : Comparison n) (a : Fin n → ℤ) (h : c.holds a) : a c.x ≤ a c.x' := by
  unfold Comparison.holds at h
  split_ifs at h <;> omega

lemma arc_le (a : Fin x.I0.n0 → ℤ) (h : ∀ c ∈ x.I0.cmp, c.holds a) {u v : Fin x.I0.n0}
    (huv : Relation.ReflTransGen (NF.cmpArc x) u v) : a u ≤ a v := by
  induction huv with
  | refl => exact le_rfl
  | tail _ hbc ih =>
    obtain ⟨c, hc, rfl, rfl⟩ := hbc
    exact ih.trans (holds_le c a (h c hc))

lemma sameSCC_refl (u : Fin x.I0.n0) : NF.SameSCC x u u :=
  ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩

lemma sameSCC_symm {u v : Fin x.I0.n0} (h : NF.SameSCC x u v) : NF.SameSCC x v u := ⟨h.2, h.1⟩

lemma sameSCC_trans {u v w : Fin x.I0.n0} (h : NF.SameSCC x u v) (h' : NF.SameSCC x v w) :
    NF.SameSCC x u w := ⟨h.1.trans h'.1, h'.2.trans h.2⟩

lemma list_prod_ind {α : Type} (L : List α) (P : α → Prop) [DecidablePred P] :
    (L.map fun c => if P c then (1 : ℚ) else 0).prod = if ∀ c ∈ L, P c then 1 else 0 := by
  induction L with
  | nil => simp
  | cons c L ih =>
    rw [List.map_cons, List.prod_cons, ih]
    by_cases hc : P c
    · simp [hc]
    · simp [hc]

/-- The first claim of `enc:keys`. -/
theorem undefined_zero (hD : ¬ NF.Defined x) (A : (Fin x.U.card → Bool) → ℕ) : x.ZA A = 0 := by
  unfold NF.Defined at hD
  push Not at hD
  obtain ⟨c, hc, hs, hscc⟩ := hD
  unfold RedInput.ZA
  apply Finset.sum_eq_zero
  intro a _
  have : ¬ ∀ c ∈ x.I0.cmp, c.holds a := by
    intro h
    have h1 := h c hc
    unfold Comparison.holds at h1
    rw [if_pos hs] at h1
    have := arc_le x a h hscc.2
    omega
  unfold OrderInst.weight
  rw [list_prod_ind x.I0.cmp (fun c => c.holds a), if_neg this]
  simp

/-! ### A tie rank -/

/-- The number of ancestors of `u` in `G_cmp` (itself included). -/
noncomputable def anc (u : Fin x.I0.n0) : ℕ :=
  (Finset.univ.filter fun w => Relation.ReflTransGen (NF.cmpArc x) w u).card

/-- A linear order refining `G_cmp` between components: fewer ancestors, then smaller index. -/
def kless (w u : Fin x.I0.n0) : Prop := anc x w < anc x u ∨ (anc x w = anc x u ∧ w < u)

/-- The rank of `u` in that order. -/
noncomputable def rank (u : Fin x.I0.n0) : ℕ := (Finset.univ.filter fun w => kless x w u).card

lemma kless_trans {u v w : Fin x.I0.n0} (h1 : kless x u v) (h2 : kless x v w) : kless x u w := by
  unfold kless at *
  rcases h1 with h1 | ⟨h1, h1'⟩ <;> rcases h2 with h2 | ⟨h2, h2'⟩
  · left; omega
  · left; omega
  · left; omega
  · right; exact ⟨h1.trans h2, h1'.trans h2'⟩

lemma kless_irrefl (u : Fin x.I0.n0) : ¬ kless x u u := by
  unfold kless; omega

lemma rank_lt {u v : Fin x.I0.n0} (h : kless x u v) : rank x u < rank x v := by
  unfold rank
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨u, by simp [h], by simp [kless_irrefl]⟩
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact kless_trans x hw h

lemma kless_total {u v : Fin x.I0.n0} (h : u ≠ v) : kless x u v ∨ kless x v u := by
  unfold kless
  rcases lt_trichotomy (anc x u) (anc x v) with h1 | h1 | h1
  · left; left; exact h1
  · rcases lt_or_gt_of_ne h with h2 | h2
    · left; right; exact ⟨h1, h2⟩
    · right; right; exact ⟨h1.symm, h2⟩
  · right; left; exact h1

lemma rank_inj {u v : Fin x.I0.n0} (h : rank x u = rank x v) : u = v := by
  by_contra hne
  rcases kless_total x hne with h1 | h1
  · have := rank_lt x h1; omega
  · have := rank_lt x h1; omega

lemma rank_bound (u : Fin x.I0.n0) : rank x u + 1 ≤ x.I0.n0 := by
  unfold rank
  have : (Finset.univ.filter fun w => kless x w u) ⊆ Finset.univ.erase u := by
    intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    exact Finset.mem_erase.mpr ⟨fun h => kless_irrefl x u (h ▸ hw), Finset.mem_univ _⟩
  have := Finset.card_le_card this
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at this
  have : 0 < x.I0.n0 := Fin.pos u
  omega

lemma arc_kless {u v : Fin x.I0.n0} (h : NF.cmpArc x u v) (hs : ¬ NF.SameSCC x u v) :
    kless x u v := by
  left
  unfold anc
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro hvu
    exact hs ⟨Relation.ReflTransGen.single h, hvu⟩
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact hw.tail h

/-- The tie rank: old tasks by rank, then `⊥`, then the twins in reverse rank order. -/
noncomputable def tie (i : Fin (NF.nT x)) : ℕ :=
  if h : (i : ℕ) < x.I0.n0 then rank x ⟨i, h⟩
  else if h' : (i : ℕ) = x.I0.n0 then x.I0.n0
  else 2 * x.I0.n0 - rank x ⟨i - x.I0.n0 - 1, by have := i.2; unfold NF.nT at this; omega⟩

lemma tie_old (v : Fin x.I0.n0) : tie x (NF.old x v) = rank x v := by
  unfold tie NF.old
  simp [v.2]

lemma tie_twin (v : Fin x.I0.n0) : tie x (NF.twin x v) = 2 * x.I0.n0 - rank x v := by
  unfold tie NF.twin
  simp only
  rw [dif_neg (by omega), dif_neg (by omega)]
  congr 2
  ext; simp only; omega

lemma tie_bot : tie x (NF.bot x) = x.I0.n0 := by
  unfold tie NF.bot
  simp

lemma task_cases (i : Fin (NF.nT x)) :
    (∃ v, i = NF.old x v) ∨ i = NF.bot x ∨ ∃ v, i = NF.twin x v := by
  have hi := i.2
  unfold NF.nT at hi
  rcases lt_trichotomy (i : ℕ) x.I0.n0 with h | h | h
  · left; exact ⟨⟨i, h⟩, Fin.ext rfl⟩
  · right; left; exact Fin.ext h
  · right; right
    exact ⟨⟨i - x.I0.n0 - 1, by omega⟩, Fin.ext (by simp [NF.twin]; omega)⟩

lemma old_ne_bot (v : Fin x.I0.n0) : NF.old x v ≠ NF.bot x := by
  intro h; have := congrArg Fin.val h; simp [NF.old, NF.bot] at this; omega

lemma old_ne_twin (v w : Fin x.I0.n0) : NF.old x v ≠ NF.twin x w := by
  intro h; have := congrArg Fin.val h; simp [NF.old, NF.twin] at this; omega

lemma bot_ne_twin (w : Fin x.I0.n0) : NF.bot x ≠ NF.twin x w := by
  intro h; have := congrArg Fin.val h; simp [NF.bot, NF.twin] at this; omega

lemma old_inj {v w : Fin x.I0.n0} (h : NF.old x v = NF.old x w) : v = w := by
  have := congrArg Fin.val h; simp [NF.old] at this; exact Fin.ext this

lemma twin_inj {v w : Fin x.I0.n0} (h : NF.twin x v = NF.twin x w) : v = w := by
  have := congrArg Fin.val h; simp [NF.twin] at this; exact Fin.ext this

lemma mem_cmp1 (c : Comparison (NF.nT x)) :
    c ∈ NF.cmp1 x ↔ ∃ c0 ∈ x.I0.cmp, ¬ NF.SameSCC x c0.x c0.x' ∧
      c = if c0.strict then ⟨NF.twin x c0.x, NF.twin x c0.x', true⟩
        else ⟨NF.old x c0.x, NF.old x c0.x', false⟩ := by
  unfold NF.cmp1
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨c0, ⟨h1, h2⟩, rfl⟩; exact ⟨c0, h1, h2, rfl⟩
  · rintro ⟨c0, h1, h2, rfl⟩; exact ⟨c0, ⟨h1, h2⟩, rfl⟩

theorem tie_isTieRank (hD : NF.Defined x) : NF.IsTieRank x (tie x) := by
  have hb : ∀ i, tie x i ≤ 2 * x.I0.n0 := by
    intro i
    rcases task_cases x i with ⟨v, rfl⟩ | rfl | ⟨v, rfl⟩
    · rw [tie_old]; have := rank_bound x v; omega
    · rw [tie_bot]; omega
    · rw [tie_twin]; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j hij
    rcases task_cases x i with ⟨v, rfl⟩ | rfl | ⟨v, rfl⟩ <;>
      rcases task_cases x j with ⟨w, rfl⟩ | rfl | ⟨w, rfl⟩ <;>
      simp only [tie_old, tie_bot, tie_twin] at hij
    · rw [rank_inj x hij]
    · have := rank_bound x v; omega
    · have := rank_bound x v; have := rank_bound x w; omega
    · have := rank_bound x w; omega
    · rfl
    · have := rank_bound x w; omega
    · have := rank_bound x v; have := rank_bound x w; omega
    · have := rank_bound x v; omega
    · have := rank_bound x v; have := rank_bound x w
      rw [rank_inj x (by omega : rank x v = rank x w)]
  · intro v
    have h1 := hb v
    have h2 : 2 * x.I0.n0 + 2 ≤ 2 ^ NF.Diota x := Nat.le_pow_clog (by norm_num) _
    omega
  · intro c hc hs
    obtain ⟨c0, hc0, hscc, rfl⟩ := (mem_cmp1 x c).mp hc
    by_cases hst : c0.strict = true
    · simp [hst] at hs
    · simp only [Bool.not_eq_true] at hst
      simp only [hst, Bool.false_eq_true, ite_false]
      rw [tie_old, tie_old]
      exact rank_lt x (arc_kless x ⟨c0, hc0, rfl, rfl⟩ hscc)
  · intro c hc hs
    obtain ⟨c0, hc0, hscc, rfl⟩ := (mem_cmp1 x c).mp hc
    by_cases hst : c0.strict = true
    · simp only [hst, ite_true]
      rw [tie_twin, tie_twin]
      have := rank_lt x (arc_kless x ⟨c0, hc0, rfl, rfl⟩ hscc)
      have := rank_bound x c0.x'
      omega
    · simp only [Bool.not_eq_true] at hst
      simp [hst] at hs

/-! ### Keys and comparisons -/

lemma nat_key_lt (m m' p q N : ℕ) (hp : p < N) (hq : q < N) :
    m * N + p < m' * N + q ↔ m < m' ∨ (m = m' ∧ p < q) := by
  constructor
  · intro h
    rcases lt_trichotomy m m' with h1 | h1 | h1
    · exact Or.inl h1
    · subst h1; right; exact ⟨rfl, by omega⟩
    · exfalso
      have : (m' + 1) * N ≤ m * N := Nat.mul_le_mul_right _ h1
      nlinarith
  · rintro (h | ⟨rfl, h⟩)
    · have : (m + 1) * N ≤ m' * N := Nat.mul_le_mul_right _ h
      nlinarith
    · omega

lemma assign_nonneg (a : Fin (NF.I1 x).n0 → ℤ) (ha : a ∈ (NF.I1 x).assignments) (i) : 0 ≤ a i := by
  have := Fintype.mem_piFinset.mp ha i
  rw [Finset.mem_Icc] at this
  exact le_trans (by positivity) this.1

lemma key_lt_iff (ι : Fin (NF.nT x) → ℕ) (hι : NF.IsTieRank x ι) (a : Fin (NF.nT x) → ℤ)
    (u v : Fin (NF.nT x)) (h1 : 0 ≤ a u) (h2 : 0 ≤ a v) :
    NF.key x ι a u < NF.key x ι a v ↔ a u < a v ∨ (a u = a v ∧ ι u < ι v) := by
  unfold NF.key
  rw [nat_key_lt _ _ _ _ _ (hι.2.1 u) (hι.2.1 v)]
  constructor
  · rintro (h | ⟨h, h'⟩)
    · left; omega
    · right; exact ⟨by omega, h'⟩
  · rintro (h | ⟨h, h'⟩)
    · left; omega
    · right; exact ⟨by omega, h'⟩

theorem cmp_iff_keys (ι : Fin (NF.nT x) → ℕ) (hι : NF.IsTieRank x ι)
    (a : Fin (NF.I1 x).n0 → ℤ) (ha : a ∈ (NF.I1 x).assignments) :
    (∀ c ∈ (NF.I1 x).cmp, c.holds a) ↔ ∀ c ∈ (NF.I1 x).cmp, NF.key x ι a c.x < NF.key x ι a c.x' := by
  apply forall₂_congr
  intro c hc
  have hk := key_lt_iff x ι hι a c.x c.x' (assign_nonneg x a ha _) (assign_nonneg x a ha _)
  refine Iff.trans ?_ hk.symm
  unfold Comparison.holds
  cases hs : c.strict
  · have := hι.2.2.1 c hc hs
    simp only [Bool.false_eq_true, ite_false]
    constructor
    · intro h
      rcases lt_or_eq_of_le h with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h, this⟩
    · rintro (h | ⟨h, _⟩) <;> omega
  · have := hι.2.2.2 c hc hs
    simp only [ite_true]
    constructor
    · exact Or.inl
    · rintro (h | ⟨_, h⟩)
      · exact h
      · omega

/-! ### Sizes -/

lemma length_eqList : (NF.eqList x).length ≤ x.I0.n0 := by
  unfold NF.eqList
  exact (List.length_filterMap_le _ _).trans (by simp)

lemma mem_eqList (c : OrderConstraint (NF.nT x) ℚ) :
    c ∈ NF.eqList x ↔ ∃ v w, NF.nextSCC x v = some w ∧ c = NF.eqCon x (NF.old x v) (NF.old x w) := by
  unfold NF.eqList
  simp only [List.mem_filterMap, List.mem_finRange, true_and, Option.map_eq_some_iff]
  constructor
  · rintro ⟨v, w, h1, rfl⟩; exact ⟨v, w, h1, rfl⟩
  · rintro ⟨v, w, h1, rfl⟩; exact ⟨v, w, h1, rfl⟩

lemma mem_twinList (c : OrderConstraint (NF.nT x) ℚ) :
    c ∈ NF.twinList x ↔ ∃ v, c = NF.eqCon x (NF.old x v) (NF.twin x v) := by
  unfold NF.twinList
  simp only [List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro ⟨v, rfl⟩; exact ⟨v, rfl⟩
  · rintro ⟨v, rfl⟩; exact ⟨v, rfl⟩

lemma further1_cases (c : OrderConstraint (NF.nT x) ℚ) (hc : c ∈ (NF.I1 x).further) :
    (∃ c0 ∈ x.I0.further, c = NF.liftC x c0) ∨ ∃ u v, c = NF.eqCon x u v := by
  have : c ∈ x.I0.further.map (NF.liftC x) ++ NF.eqList x ++ NF.twinList x := hc
  rw [List.mem_append, List.mem_append, List.mem_map] at this
  rcases this with (⟨c0, h1, rfl⟩ | h) | h
  · exact Or.inl ⟨c0, h1, rfl⟩
  · obtain ⟨v, w, _, rfl⟩ := (mem_eqList x c).mp h; exact Or.inr ⟨_, _, rfl⟩
  · obtain ⟨v, rfl⟩ := (mem_twinList x c).mp h; exact Or.inr ⟨_, _, rfl⟩

lemma lo1_old (v : Fin x.I0.n0) : NF.lo1 x (NF.old x v) = x.I0.lo v := by
  unfold NF.lo1 NF.old; simp [v.2]

lemma hi1_old (v : Fin x.I0.n0) : NF.hi1 x (NF.old x v) = x.I0.hi v := by
  unfold NF.hi1 NF.old; simp [v.2]

lemma card_ordered_pairs (ι : Fin (NF.nT x) → ℕ) (hι : Function.Injective ι)
    (s : Finset (Fin (NF.nT x))) :
    ((s ×ˢ s).filter fun p => p.1 ≠ p.2 ∧ ι p.1 < ι p.2).card ≤ s.card.choose 2 := by
  rw [← Finset.card_powersetCard]
  apply Finset.card_le_card_of_injOn (fun p => ({p.1, p.2} : Finset _))
  · intro p hp
    simp only [Finset.coe_filter, Finset.mem_product, Set.mem_setOf_eq] at hp
    rw [Finset.mem_coe, Finset.mem_powersetCard]
    exact ⟨Finset.insert_subset hp.1.1 (Finset.singleton_subset_iff.mpr hp.1.2),
      Finset.card_pair hp.2.1⟩
  · intro p hp q hq h
    simp only [Finset.coe_filter, Finset.mem_product, Set.mem_setOf_eq] at hp hq
    simp only at h
    have h1 : p.1 ∈ ({q.1, q.2} : Finset _) := by rw [← h]; simp
    have h2 : p.2 ∈ ({q.1, q.2} : Finset _) := by rw [← h]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact absurd (h1.trans h2.symm) hp.2.1
    · exact Prod.ext h1 h2
    · have := hp.2.2; have := hq.2.2; rw [h1, h2] at *; omega
    · exact absurd (h1.trans h2.symm) hp.2.1

/-! ### Constant on components -/

lemma scc_const (b : Fin x.I0.n0 → ℤ) (h : ∀ v w, NF.nextSCC x v = some w → b v = b w) :
    ∀ u w, NF.SameSCC x u w → b u = b w := by
  suffices H : ∀ (k : ℕ) (w : Fin x.I0.n0), (w : ℕ) = k → ∀ u, NF.SameSCC x u w → u ≤ w → b u = b w by
    intro u w huw
    rcases le_total u w with h1 | h1
    · exact H _ w rfl u huw h1
    · exact (H _ u rfl w (sameSCC_symm x huw) h1).symm
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro w hwk u huw hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq]
    · let s := Finset.univ.filter fun p => p < w ∧ NF.SameSCC x p w
      have hus : u ∈ s := by simp [s, hlt, huw]
      have hne : s.Nonempty := ⟨u, hus⟩
      set p := s.max' hne with hp
      have hps : p ∈ s := Finset.max'_mem s hne
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and] at hps
      have hup : u ≤ p := Finset.le_max' s u hus
      have h1 : b u = b p := ih p (by rw [← hwk]; exact hps.1) p rfl u
        (sameSCC_trans x huw (sameSCC_symm x hps.2)) hup
      have hn : NF.nextSCC x p = some w := by
        unfold NF.nextSCC
        simp only
        have hwt : w ∈ Finset.univ.filter fun w' => p < w' ∧ NF.SameSCC x p w' := by
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hps.1, hps.2⟩
        rw [dif_pos ⟨w, hwt⟩]
        congr 1
        apply le_antisymm
        · exact Finset.min'_le _ _ hwt
        · apply Finset.le_min'
          intro w' hw'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw'
          by_contra hlt'
          push Not at hlt'
          have : w' ∈ s := by
            simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hlt', sameSCC_trans x (sameSCC_symm x hw'.2) hps.2⟩
          have := Finset.le_max' s w' this
          rw [← hp] at this
          exact absurd hw'.1 (not_lt.mpr this)
      rw [h1, h p w hn]

/-! ### The extension of an assignment of `𝓘_0` -/

/-- Twins copy their variable, `⊥` gets `0`. -/
def ext (b : Fin x.I0.n0 → ℤ) (i : Fin (NF.nT x)) : ℤ :=
  if h : (i : ℕ) < x.I0.n0 then b ⟨i, h⟩
  else if h' : (i : ℕ) = x.I0.n0 then 0
  else b ⟨i - x.I0.n0 - 1, by have := i.2; unfold NF.nT at this; omega⟩

lemma ext_old (b : Fin x.I0.n0 → ℤ) (v : Fin x.I0.n0) : ext x b (NF.old x v) = b v := by
  unfold ext NF.old; simp [v.2]

lemma ext_bot (b : Fin x.I0.n0 → ℤ) : ext x b (NF.bot x) = 0 := by
  unfold ext NF.bot; simp

lemma ext_twin (b : Fin x.I0.n0 → ℤ) (v : Fin x.I0.n0) : ext x b (NF.twin x v) = b v := by
  unfold ext NF.twin
  simp only
  rw [dif_neg (by omega), dif_neg (by omega)]
  congr 1; ext; simp only; omega

lemma lo1_twin (v : Fin x.I0.n0) : NF.lo1 x (NF.twin x v) = x.I0.lo v := by
  unfold NF.lo1 NF.twin
  simp only
  rw [dif_neg (by omega), dif_neg (by omega)]
  congr 1; ext; simp only; omega

lemma hi1_twin (v : Fin x.I0.n0) : NF.hi1 x (NF.twin x v) = x.I0.hi v := by
  unfold NF.hi1 NF.twin
  simp only
  rw [dif_neg (by omega), dif_neg (by omega)]
  congr 1; ext; simp only; omega

lemma lo1_bot : NF.lo1 x (NF.bot x) = 0 := by unfold NF.lo1 NF.bot; simp
lemma hi1_bot : NF.hi1 x (NF.bot x) = 0 := by unfold NF.hi1 NF.bot; simp

lemma mem_asg1 (a : Fin (NF.nT x) → ℤ) :
    a ∈ (NF.I1 x).assignments ↔ ∀ i, (NF.lo1 x i : ℤ) ≤ a i ∧ a i ≤ NF.hi1 x i := by
  show a ∈ Fintype.piFinset (fun i : Fin (NF.nT x) => Finset.Icc (NF.lo1 x i : ℤ) (NF.hi1 x i)) ↔ _
  rw [Fintype.mem_piFinset]
  simp only [Finset.mem_Icc]

lemma mem_asg0 (b : Fin x.I0.n0 → ℤ) :
    b ∈ x.I0.assignments ↔ ∀ v, (x.I0.lo v : ℤ) ≤ b v ∧ b v ≤ x.I0.hi v := by
  unfold OrderInst.assignments
  rw [Fintype.mem_piFinset]
  simp only [Finset.mem_Icc]

lemma ext_mem (b : Fin x.I0.n0 → ℤ) (hb : b ∈ x.I0.assignments) :
    ext x b ∈ (NF.I1 x).assignments := by
  rw [mem_asg1]
  rw [mem_asg0] at hb
  intro i
  rcases task_cases x i with ⟨v, rfl⟩ | rfl | ⟨v, rfl⟩
  · rw [ext_old, lo1_old, hi1_old]; exact hb v
  · rw [ext_bot, lo1_bot, hi1_bot]; simp
  · rw [ext_twin, lo1_twin, hi1_twin]; exact hb v

lemma ext_inj {b b' : Fin x.I0.n0 → ℤ} (h : ext x b = ext x b') : b = b' := by
  funext v
  have := congrFun h (NF.old x v)
  rwa [ext_old, ext_old] at this

lemma ext_restr (a : Fin (NF.nT x) → ℤ) (ha : a ∈ (NF.I1 x).assignments)
    (ht : ∀ v, a (NF.old x v) = a (NF.twin x v)) :
    ext x (fun v => a (NF.old x v)) = a ∧ (fun v => a (NF.old x v)) ∈ x.I0.assignments := by
  rw [mem_asg1] at ha
  constructor
  · funext i
    rcases task_cases x i with ⟨v, rfl⟩ | rfl | ⟨v, rfl⟩
    · rw [ext_old]
    · rw [ext_bot]; have := ha (NF.bot x); rw [lo1_bot, hi1_bot] at this; omega
    · rw [ext_twin, ht]
  · rw [mem_asg0]
    intro v
    have := ha (NF.old x v)
    rwa [lo1_old, hi1_old] at this

lemma eqCon_f (u v : Fin (NF.nT x)) (a : Fin (NF.nT x) → ℤ) :
    (NF.eqCon x u v).f (fun z => a z) = if a u = a v then 1 else 0 := rfl

lemma prod_zero_one (L : List ℚ) (h : ∀ q ∈ L, q = 0 ∨ q = 1) :
    L.prod = if ∀ q ∈ L, q = 1 then 1 else 0 := by
  induction L with
  | nil => simp
  | cons q L ih =>
    rw [List.prod_cons, ih (fun q' hq' => h q' (List.mem_cons_of_mem _ hq'))]
    rcases h q List.mem_cons_self with hq | hq
    · subst hq; simp
    · subst hq; simp

lemma cmp1_holds_iff (c0 : Comparison x.I0.n0) (b : Fin x.I0.n0 → ℤ) :
    (if c0.strict then (⟨NF.twin x c0.x, NF.twin x c0.x', true⟩ : Comparison (NF.nT x))
      else ⟨NF.old x c0.x, NF.old x c0.x', false⟩).holds (ext x b) ↔ c0.holds b := by
  unfold Comparison.holds
  cases hs : c0.strict
  · simp [ext_old]
  · simp [ext_twin]

lemma cmp_equiv (hD : NF.Defined x) (b : Fin x.I0.n0 → ℤ) :
    ((∀ c ∈ NF.cmp1 x, c.holds (ext x b)) ∧ (∀ v w, NF.nextSCC x v = some w → b v = b w)) ↔
      ∀ c ∈ x.I0.cmp, c.holds b := by
  constructor
  · rintro ⟨h1, h2⟩ c hc
    by_cases hs : NF.SameSCC x c.x c.x'
    · have hns : c.strict = false := by
        by_contra hst
        exact hD c hc (by simpa using hst) hs
      unfold Comparison.holds
      rw [hns]
      simp only [Bool.false_eq_true, ite_false]
      exact le_of_eq (scc_const x b h2 _ _ hs)
    · exact (cmp1_holds_iff x c b).mp (h1 _ ((mem_cmp1 x _).mpr ⟨c, hc, hs, rfl⟩))
  · intro h
    constructor
    · intro c hc
      obtain ⟨c0, hc0, _, rfl⟩ := (mem_cmp1 x c).mp hc
      exact (cmp1_holds_iff x c0 b).mpr (h c0 hc0)
    · intro v w hvw
      unfold NF.nextSCC at hvw
      simp only at hvw
      split_ifs at hvw with hne
      simp only [Option.some.injEq] at hvw
      have hm := Finset.min'_mem _ hne
      rw [hvw] at hm
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
      exact le_antisymm (arc_le x b h hm.2.1) (arc_le x b h hm.2.2)

lemma further_prod (a : Fin (NF.nT x) → ℤ) :
    ((NF.I1 x).further.map fun c => c.f fun z => a z.1).prod =
      (x.I0.further.map fun c => c.f fun z => a (NF.old x z)).prod *
      (if ∀ v w, NF.nextSCC x v = some w → a (NF.old x v) = a (NF.old x w) then 1 else 0) *
      (if ∀ v, a (NF.old x v) = a (NF.twin x v) then 1 else 0) := by
  change ((x.I0.further.map (NF.liftC x) ++ NF.eqList x ++ NF.twinList x).map
    (fun c : OrderConstraint (NF.nT x) ℚ => c.f fun z => a z)).prod = _
  rw [List.map_append, List.map_append, List.prod_append, List.prod_append, List.map_map]
  congr 1
  · congr 1
    rw [prod_zero_one]
    · apply if_congr _ rfl rfl
      rw [List.forall_mem_map]
      constructor
      · intro h v w hvw
        have := h _ ((mem_eqList x _).mpr ⟨v, w, hvw, rfl⟩)
        rw [eqCon_f] at this
        split_ifs at this with hh
        · exact hh
        · norm_num at this
      · intro h c hc
        obtain ⟨v, w, hvw, rfl⟩ := (mem_eqList x c).mp hc
        rw [eqCon_f, if_pos (h v w hvw)]
    · intro q hq
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hq
      obtain ⟨v, w, _, rfl⟩ := (mem_eqList x c).mp hc
      rw [eqCon_f]; split_ifs <;> simp
  · rw [prod_zero_one]
    · apply if_congr _ rfl rfl
      rw [List.forall_mem_map]
      constructor
      · intro h v
        have := h _ ((mem_twinList x _).mpr ⟨v, rfl⟩)
        rw [eqCon_f] at this
        split_ifs at this with hh
        · exact hh
        · norm_num at this
      · intro h c hc
        obtain ⟨v, rfl⟩ := (mem_twinList x c).mp hc
        rw [eqCon_f, if_pos (h v)]
    · intro q hq
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hq
      obtain ⟨v, rfl⟩ := (mem_twinList x c).mp hc
      rw [eqCon_f]; split_ifs <;> simp

lemma weight_ext (hD : NF.Defined x) (b : Fin x.I0.n0 → ℤ) :
    (NF.I1 x).weight (ext x b) = x.I0.weight b := by
  unfold OrderInst.weight
  rw [further_prod]
  change ((NF.cmp1 x).map fun c => if c.holds (ext x b) then (1:ℚ) else 0).prod * _ = _
  rw [list_prod_ind (NF.cmp1 x) (fun c => c.holds (ext x b))]
  rw [list_prod_ind x.I0.cmp (fun c => c.holds b)]
  have ht : ∀ v, ext x b (NF.old x v) = ext x b (NF.twin x v) := by
    intro v; rw [ext_old, ext_twin]
  simp only [ext_old] at *
  rw [if_pos ht, mul_one]
  have he := cmp_equiv x hD b
  by_cases h3 : ∀ c ∈ x.I0.cmp, c.holds b
  · have := he.mpr h3
    rw [if_pos this.1, if_pos this.2, if_pos h3]; ring
  · rw [if_neg h3]
    by_cases h1 : ∀ c ∈ NF.cmp1 x, c.holds (ext x b)
    · have h2 : ¬ ∀ v w, NF.nextSCC x v = some w → b v = b w := fun h2 => h3 (he.mp ⟨h1, h2⟩)
      rw [if_neg h2]; ring
    · rw [if_neg h1]; ring

theorem za1_eq (hD : NF.Defined x) (A : (Fin x.U.card → Bool) → ℕ) : NF.ZA1 x A = x.ZA A := by
  unfold NF.ZA1 RedInput.ZA
  have himg : (x.I0.assignments.image (ext x) : Finset (Fin (NF.I1 x).n0 → ℤ)) ⊆
      (NF.I1 x).assignments := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
    exact ext_mem x b hb
  have hz : ∀ a ∈ (NF.I1 x).assignments, a ∉ (x.I0.assignments.image (ext x) :
      Finset (Fin (NF.I1 x).n0 → ℤ)) →
      (A (fun i => decide (a (NF.old x (x.uIso i).1) = 1)) : ℚ) * (NF.I1 x).weight a = 0 := by
    intro a ha hna
    change Fin (NF.nT x) → ℤ at a
    have : ¬ ∀ v, a (NF.old x v) = a (NF.twin x v) := fun ht =>
      hna (Finset.mem_image.mpr ⟨_, (ext_restr x a ha ht).2, (ext_restr x a ha ht).1⟩)
    unfold OrderInst.weight
    rw [further_prod, if_neg this]; ring
  rw [← Finset.sum_subset himg hz]
  refine (Finset.sum_image (fun b _ b' _ h => ext_inj x h)).trans ?_
  apply Finset.sum_congr rfl
  intro b _
  congr 1
  · congr 2
    funext i
    simp only [RedInput.restrictU, ext_old]
  · exact weight_ext x hD b

lemma length_further1 : (NF.I1 x).r ≤ x.I0.r + 2 * x.I0.n0 := by
  have h1 := length_eqList x
  change (x.I0.further.map (NF.liftC x) ++ NF.eqList x ++ NF.twinList x).length ≤ _
  simp only [List.length_append, List.length_map, NF.twinList, List.length_finRange]
  unfold OrderInst.r
  omega

lemma m0_le : (NF.I1 x).m0 ≤ x.I0.m0 := by
  change (NF.cmp1 x).length ≤ x.I0.cmp.length
  unfold NF.cmp1
  rw [List.length_map]
  exact List.length_filter_le _ _

lemma values01 {B C : ℕ} (hH : x.Hyp B C) (c : OrderConstraint (NF.nT x) ℚ)
    (hc : c ∈ (NF.I1 x).further) (a : c.scope → ℤ)
    (ha : a ∈ scopeBox c.scope (NF.I1 x).lo (NF.I1 x).hi) : c.f a = 0 ∨ c.f a = 1 := by
  rcases further1_cases x c hc with ⟨c0, hc0, rfl⟩ | ⟨u, v, rfl⟩
  · apply hH.2.2.1 c0 hc0
    unfold scopeBox at ha ⊢
    rw [Fintype.mem_piFinset] at ha ⊢
    intro y
    have := ha ⟨NF.old x y, Finset.mem_map_of_mem _ y.2⟩
    change _ ∈ Finset.Icc (NF.lo1 x (NF.old x y) : ℤ) (NF.hi1 x (NF.old x y)) at this
    rwa [lo1_old, hi1_old] at this
  · change (if _ then (1 : ℚ) else 0) = 0 ∨ (if _ then (1 : ℚ) else 0) = 1
    split_ifs <;> simp

lemma scope_card {B C : ℕ} (hH : x.Hyp B C) (c : OrderConstraint (NF.nT x) ℚ)
    (hc : c ∈ (NF.I1 x).further) : c.scope.card ≤ max B 2 := by
  rcases further1_cases x c hc with ⟨c0, hc0, rfl⟩ | ⟨u, v, rfl⟩
  · change (c0.scope.map _).card ≤ _
    rw [Finset.card_map]
    exact (hH.1.2 c0 hc0).trans (le_max_left _ _)
  · exact (Finset.card_le_two).trans (le_max_right _ _)

lemma testPairs_len {B C : ℕ} (hH : x.Hyp B C) (ι : Fin (NF.nT x) → ℕ) (hι : NF.IsTieRank x ι) :
    (NF.testPairs x ι).length ≤ (max B 2).choose 2 * (x.I0.r + 2 * x.I0.n0) + x.I0.n0 := by
  unfold NF.testPairs
  rw [List.length_append, List.length_ofFn, List.length_flatMap]
  have hU : x.U.card ≤ x.I0.n0 := by
    have := Finset.card_le_univ x.U
    rwa [Fintype.card_fin] at this
  have hL := length_further1 x
  change (x.I0.further.map (NF.liftC x) ++ NF.eqList x ++ NF.twinList x).length ≤ _ at hL
  have hs : ((x.I0.further.map (NF.liftC x) ++ NF.eqList x ++ NF.twinList x).map fun c =>
      (((c.scope ×ˢ c.scope).filter fun p => p.1 ≠ p.2 ∧ ι p.1 < ι p.2).toList).length).sum ≤
      (x.I0.further.map (NF.liftC x) ++ NF.eqList x ++ NF.twinList x).length *
        (max B 2).choose 2 := by
    rw [← List.length_map (f := fun c : OrderConstraint (NF.nT x) ℚ =>
      (((c.scope ×ˢ c.scope).filter fun p => p.1 ≠ p.2 ∧ ι p.1 < ι p.2).toList).length)]
    apply List.sum_le_card_nsmul
    intro n hn
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hn
    rw [Finset.length_toList]
    exact (card_ordered_pairs x ι hι.1 c.scope).trans
      (Nat.choose_le_choose 2 (scope_card x hH c hc))
  have := Nat.mul_le_mul_right ((max B 2).choose 2) hL
  show _ ≤ _
  have e : ((x.I0.further.map (NF.liftC x) ++ NF.eqList x ++ NF.twinList x).map fun c => (((c.scope ×ˢ c.scope).filter fun p => p.1 ≠ p.2 ∧ ι p.1 < ι p.2).toList).length).sum = ((x.I0.further.map (NF.liftC x) ++ NF.eqList x ++ NF.twinList x).map (List.length ∘ fun c => ((c.scope ×ˢ c.scope).filter fun p => p.1 ≠ p.2 ∧ ι p.1 < ι p.2).toList)).sum := rfl
  nlinarith

theorem encKeysM' : EncKeysM := by
  intro x B C hH
  refine ⟨fun hD A => undefined_zero x hD A, fun hD => ?_⟩
  refine ⟨⟨tie x, tie_isTieRank x hD⟩, fun ι hι a ha => cmp_iff_keys x ι hι a ha,
    fun A => za1_eq x hD A, rfl, m0_le x, length_further1 x,
    fun c hc a ha => values01 x hH c hc a ha, fun c hc => scope_card x hH c hc,
    fun ι hι => testPairs_len x hH ι hι⟩

end PaperII.Batch6.KeysProof

namespace PaperII.Batch6

theorem encKeysM : EncKeysM := KeysProof.encKeysM'

end PaperII.Batch6

#print axioms PaperII.Batch6.encKeysM
