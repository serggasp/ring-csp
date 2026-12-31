module

public import RingCSP.Steps.S26Binom
public import RingCSP.Steps.S27Counts

@[expose] public section

namespace RingCSP.Steps

open Finset RingCSPSpecSteps

private theorem S29_kind01 {n ℓ : ℕ} (o : Obj n ℓ) : kind o = 0 ∨ kind o = 1 := by
  rcases o with E | ⟨E, j⟩ <;> simp [kind]

private theorem S29_ord_or {g : ℕ} (a b : Fin g) : (ord a b).1 = a ∨ (ord a b).2 = a := by
  unfold ord; split_ifs <;> simp

private theorem S29_ord_ne {g : ℕ} (a b : Fin g) (h : b ≠ a) : (ord a b).1 < (ord a b).2 := by
  unfold ord
  split_ifs with h1
  · exact h1
  · exact lt_of_le_of_ne (not_lt.1 h1) h

private theorem S29_ord_inj {g : ℕ} (a b b' : Fin g) (hb : b ≠ a)
    (h : ord a b = ord a b') : b = b' := by
  unfold ord at h
  split_ifs at h <;> simp only [Prod.mk.injEq] at h <;>
    first
    | exact h.2
    | exact h.1
    | exact absurd h.2 hb
    | exact absurd h.1 hb

/-- Pairs of a list avoiding `a` do not contain `a`. -/
private theorem S29_F_zero {g : ℕ} (a : Fin g) (L : List (Fin g)) (hL : ∀ z ∈ L, z ≠ a) :
    ((L.zip L.tail).filter (fun p => decide (p.1 = a ∨ p.2 = a))).length = 0 := by
  have h0 : (L.zip L.tail).filter (fun p => decide (p.1 = a ∨ p.2 = a)) = [] := by
    rw [List.filter_eq_nil_iff]
    rintro ⟨x, y⟩ hp
    obtain ⟨h1, h2⟩ := List.of_mem_zip hp
    have h3 := hL _ h1
    have h4 := hL _ (List.mem_of_mem_tail h2)
    simp only [decide_eq_true_eq, not_or]
    exact ⟨h3, h4⟩
  rw [h0]; rfl

/-- Head case: `y = a` and `y :: ys` strictly sorted gives at most one pair containing `a`. -/
private theorem S29_F_head {g : ℕ} (a y : Fin g) (ys : List (Fin g)) (hy : y = a)
    (hs : (y :: ys).Pairwise (· < ·)) :
    (((y :: ys).zip ys).filter (fun p => decide (p.1 = a ∨ p.2 = a))).length ≤ 1 := by
  cases ys with
  | nil => simp
  | cons z zs =>
    have hz : ∀ w ∈ z :: zs, w ≠ a := by
      intro w hw hwa
      have h := (List.pairwise_cons.1 hs).1 w hw
      rw [hy, hwa] at h
      exact lt_irrefl _ h
    have hrest : (((z :: zs).zip zs).filter (fun p => decide (p.1 = a ∨ p.2 = a))).length = 0 :=
      S29_F_zero a (z :: zs) hz
    show ((((y, z) :: (z :: zs).zip zs).filter (fun p => decide (p.1 = a ∨ p.2 = a))).length ≤ 1)
    rw [List.filter_cons_of_pos (p := fun p => decide (p.1 = a ∨ p.2 = a)) (a := (y, z))
      (by simp [hy]), List.length_cons, hrest]

/-- A strictly sorted list has at most two pairs of consecutive entries containing `a`. -/
private theorem S29_F_two {g : ℕ} (a : Fin g) : ∀ (L : List (Fin g)), L.Pairwise (· < ·) →
    ((L.zip L.tail).filter (fun p => decide (p.1 = a ∨ p.2 = a))).length ≤ 2 := by
  intro L
  induction L with
  | nil => intro _; simp
  | cons x L' ih =>
    intro hL
    cases L' with
    | nil => simp
    | cons y ys =>
      have hs : (y :: ys).Pairwise (· < ·) := (List.pairwise_cons.1 hL).2
      have hxy : x < y := (List.pairwise_cons.1 hL).1 y (by simp)
      have hrest := ih hs
      show ((((x, y) :: (y :: ys).zip ys).filter (fun p => decide (p.1 = a ∨ p.2 = a))).length ≤ 2)
      by_cases hx : x = a
      · have hz : ∀ w ∈ y :: ys, w ≠ a := by
          intro w hw hwa
          have h := (List.pairwise_cons.1 hL).1 w hw
          rw [hwa, ← hx] at h
          exact lt_irrefl _ h
        have h0 : (((y :: ys).zip ys).filter (fun p => decide (p.1 = a ∨ p.2 = a))).length = 0 :=
          S29_F_zero a (y :: ys) hz
        rw [List.filter_cons_of_pos (p := fun p => decide (p.1 = a ∨ p.2 = a)) (a := (x, y))
          (by simp [hx]), List.length_cons, h0]
        omega
      · by_cases hy : y = a
        · have h1 := S29_F_head a y ys hy hs
          rw [List.filter_cons_of_pos (p := fun p => decide (p.1 = a ∨ p.2 = a)) (a := (x, y))
            (by simp [hy]), List.length_cons]
          omega
        · rw [List.filter_cons_of_neg (p := fun p => decide (p.1 = a ∨ p.2 = a)) (a := (x, y))
            (by simp [hx, hy])]
          exact hrest

/-- The list version of the tests of a sorted list. -/
private theorem S29_tests_list {g : ℕ} (L : List (Fin g)) (hL : L.Pairwise (· < ·)) (a : Fin g) :
    (((L.zip L.tail).toFinset).filter (fun p => p.1 = a ∨ p.2 = a)).card ≤ 2 := by
  have hsub : ((L.zip L.tail).toFinset.filter (fun p => p.1 = a ∨ p.2 = a)) ⊆
      ((L.zip L.tail).filter (fun p => decide (p.1 = a ∨ p.2 = a))).toFinset := by
    intro p hp
    simp only [Finset.mem_filter, List.mem_toFinset] at hp
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨hp.1, hp.2⟩
  exact (Finset.card_le_card hsub).trans ((List.toFinset_card_le _).trans (S29_F_two a L hL))

private theorem S29_tests_two {n ℓ g : ℕ} (hg : 0 < g) (grp : Fin n → Fin g) (o : Obj n ℓ)
    (a : Fin g) : ((tests hg grp o).filter (fun p => p.1 = a ∨ p.2 = a)).card ≤ 2 := by
  dsimp only [tests]
  exact S29_tests_list _ (Finset.sortedLT_sort _).pairwise a

private theorem S29_tests_mem {n ℓ g : ℕ} (hg : 0 < g) (grp : Fin n → Fin g) (o : Obj n ℓ)
    (p : Fin g × Fin g) (hp : p ∈ tests hg grp o) :
    p.1 ∈ touch hg grp o ∧ p.2 ∈ touch hg grp o := by
  obtain ⟨x, y⟩ := p
  dsimp only [tests] at hp
  rw [List.mem_toFinset] at hp
  obtain ⟨h1, h2⟩ := List.of_mem_zip hp
  have h3 := List.mem_of_mem_tail h2
  rw [Finset.mem_sort] at h1 h3
  exact ⟨h1, h3⟩

private theorem S29_cnt_le {n ℓ g : ℕ} (hg : 0 < g) (grp : Fin n → Fin g) (o : Obj n ℓ)
    (a : Fin g) :
    ((univ.filter fun b : Fin g => b ≠ a).filter fun b => ord a b ∈ tests hg grp o).card ≤ 2 := by
  refine le_trans (Finset.card_le_card_of_injOn (fun b => ord a b) ?_ ?_)
    (S29_tests_two hg grp o a)
  · intro b hb
    have hb2 : ord a b ∈ tests hg grp o := (Finset.mem_filter.1 (Finset.mem_coe.1 hb)).2
    exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hb2, S29_ord_or a b⟩)
  · intro b hb b' hb' h
    have hb1 := (Finset.mem_filter.1 (Finset.mem_coe.1 hb)).1
    exact S29_ord_inj a b b' (Finset.mem_filter.1 hb1).2 h

private theorem S29_cnt_zero {n ℓ g : ℕ} (hg : 0 < g) (grp : Fin n → Fin g) (o : Obj n ℓ)
    (a : Fin g) (ha : a ∉ touch hg grp o) :
    ((univ.filter fun b : Fin g => b ≠ a).filter fun b => ord a b ∈ tests hg grp o).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro b _ hb
  obtain ⟨h1, h2⟩ := S29_tests_mem hg grp o _ hb
  rcases S29_ord_or a b with h | h
  · rw [h] at h1; exact ha h1
  · rw [h] at h2; exact ha h2

/-- `logb 2 N ≤ t₀ + t₁` for `N ≤ 2^(t₀+t₁)`. -/
private theorem S29_logb_bound (N t0 t1 : ℕ) (h : N ≤ 2 ^ (t0 + t1)) :
    Real.logb 2 (N : ℝ) ≤ (t0 : ℝ) + (t1 : ℝ) := by
  rcases Nat.eq_zero_or_pos N with h0 | hpos
  · subst h0
    simp only [Nat.cast_zero, Real.logb_zero]
    positivity
  · have h1 : Real.logb 2 (N : ℝ) ≤ Real.logb 2 ((2:ℝ) ^ (t0 + t1)) :=
      Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hpos) (by exact_mod_cast h)
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at h1
    have h2 : ((t0 + t1 : ℕ) : ℝ) = (t0 : ℝ) + (t1 : ℝ) := by push_cast; ring
    linarith

private theorem S29_zw {n ℓ g M : ℕ} (hg : 0 < g) (grp : Fin n → Fin g) (Φ : Finset (Clause n))
    (D : Fin ℓ → Finset (Clause n)) (μ : Prof g M) (a b : Fin g) (hab : b ≠ a) :
    Real.logb 2 ((zdom hg grp Φ D μ (ord a b)).card) ≤
      ((testObjs hg grp Φ D (ord a b) 0).card : ℝ) + ((testObjs hg grp Φ D (ord a b) 1).card : ℝ) := by
  have hlt := S29_ord_ne a b hab
  have hcard : (zdom hg grp Φ D μ (ord a b)).card =
      (testObjs hg grp Φ D (ord a b) 0).card.choose (μ.2 (ord a b).1 (ord a b).2 0) *
        (testObjs hg grp Φ D (ord a b) 1).card.choose (μ.2 (ord a b).1 (ord a b).2 1) := by
    unfold zdom
    rw [if_pos hlt, Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard]
  have hle : (zdom hg grp Φ D μ (ord a b)).card ≤
      2 ^ ((testObjs hg grp Φ D (ord a b) 0).card + (testObjs hg grp Φ D (ord a b) 1).card) := by
    rw [hcard, pow_add]
    exact Nat.mul_le_mul (Nat.choose_le_two_pow _ _) (Nat.choose_le_two_pow _ _)
  exact S29_logb_bound _ _ _ hle

private theorem S29_sum_double {n ℓ g : ℕ} (hg : 0 < g) (grp : Fin n → Fin g) (Φ : Finset (Clause n))
    (D : Fin ℓ → Finset (Clause n)) (a : Fin g) :
    ∑ b ∈ univ.filter (fun b : Fin g => b ≠ a),
      ((testObjs hg grp Φ D (ord a b) 0).card + (testObjs hg grp Φ D (ord a b) 1).card) =
    ∑ o ∈ objs Φ D,
      ((univ.filter fun b : Fin g => b ≠ a).filter fun b => ord a b ∈ tests hg grp o).card := by
  calc _ = ∑ b ∈ univ.filter (fun b : Fin g => b ≠ a), ∑ o ∈ objs Φ D,
          ((if kind o = 0 ∧ ord a b ∈ tests hg grp o then 1 else 0) +
            (if kind o = 1 ∧ ord a b ∈ tests hg grp o then 1 else 0)) := by
        refine Finset.sum_congr rfl fun b _ => ?_
        simp only [testObjs, Finset.card_filter, Finset.sum_add_distrib]
    _ = ∑ b ∈ univ.filter (fun b : Fin g => b ≠ a), ∑ o ∈ objs Φ D,
          (if ord a b ∈ tests hg grp o then 1 else 0) :=
        Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun o _ => by
          rcases S29_kind01 o with h | h <;> simp [h]
    _ = ∑ o ∈ objs Φ D, ∑ b ∈ univ.filter (fun b : Fin g => b ≠ a),
          (if ord a b ∈ tests hg grp o then 1 else 0) := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun o _ => (Finset.card_filter _ _).symm

private theorem S29_cwidth {n ℓ g M : ℕ} (hg : 0 < g) (grp : Fin n → Fin g) (Φ : Finset (Clause n))
    (D : Fin ℓ → Finset (Clause n)) (μ : Prof g M) (a : Fin g) :
    cwidthP hg grp Φ D μ a ≤ 2 * ((objsAt hg grp Φ D a).card : ℝ) := by
  have h1 : cwidthP hg grp Φ D μ a ≤ ∑ b ∈ univ.filter (fun b : Fin g => b ≠ a),
      (((testObjs hg grp Φ D (ord a b) 0).card + (testObjs hg grp Φ D (ord a b) 1).card : ℕ) : ℝ) := by
    unfold cwidthP zwidth
    refine Finset.sum_le_sum fun b hb => ?_
    have hab : b ≠ a := (Finset.mem_filter.1 hb).2
    have := S29_zw hg grp Φ D μ a b hab
    push_cast
    exact this
  have h4 : ∑ o ∈ objs Φ D,
      ((univ.filter fun b : Fin g => b ≠ a).filter fun b => ord a b ∈ tests hg grp o).card ≤
      2 * (objsAt hg grp Φ D a).card := by
    calc _ ≤ ∑ o ∈ objs Φ D, (if a ∈ touch hg grp o then 2 else 0) :=
          Finset.sum_le_sum fun o _ => by
            split_ifs with ha
            · exact S29_cnt_le hg grp o a
            · simp [S29_cnt_zero hg grp o a ha]
      _ = 2 * (objsAt hg grp Φ D a).card := by
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
          unfold objsAt
          ring
  calc cwidthP hg grp Φ D μ a
      ≤ ∑ b ∈ univ.filter (fun b : Fin g => b ≠ a),
          (((testObjs hg grp Φ D (ord a b) 0).card + (testObjs hg grp Φ D (ord a b) 1).card : ℕ) : ℝ) := h1
    _ = ((∑ b ∈ univ.filter (fun b : Fin g => b ≠ a),
          ((testObjs hg grp Φ D (ord a b) 0).card + (testObjs hg grp Φ D (ord a b) 1).card) : ℕ) : ℝ) := by
        rw [Nat.cast_sum]
    _ = ((∑ o ∈ objs Φ D,
          ((univ.filter fun b : Fin g => b ≠ a).filter fun b => ord a b ∈ tests hg grp o).card : ℕ) : ℝ) := by
        rw [S29_sum_double hg grp Φ D a]
    _ ≤ ((2 * (objsAt hg grp Φ D a).card : ℕ) : ℝ) := by exact_mod_cast h4
    _ = 2 * ((objsAt hg grp Φ D a).card : ℝ) := by push_cast; ring

private theorem S29_home_card {n ℓ g : ℕ} (hg : 0 < g) (a : Fin g) (hℓ : ℓ ≤ 10 * n) :
    (univ.filter fun j : Fin ℓ => home hg j = a).card ≤ ⌈10 * (n : ℝ) / g⌉₊ := by
  have hg' : (0:ℝ) < g := by exact_mod_cast hg
  have h1 : (10 * (n : ℝ)) ≤ (⌈10 * (n : ℝ) / g⌉₊ : ℝ) * g := by
    have := Nat.le_ceil (10 * (n : ℝ) / g)
    rwa [div_le_iff₀ hg'] at this
  have h2 : 10 * n ≤ ⌈10 * (n : ℝ) / g⌉₊ * g := by exact_mod_cast h1
  have hcard : (univ.filter fun j : Fin ℓ => home hg j = a).card ≤
      (range ⌈10 * (n : ℝ) / g⌉₊).card := by
    refine Finset.card_le_card_of_injOn (fun j : Fin ℓ => (j : ℕ) / g) ?_ ?_
    · intro j hj
      rw [Finset.mem_coe, Finset.mem_range, Nat.div_lt_iff_lt_mul hg]
      have := j.isLt
      omega
    · intro j hj j' hj' h
      have hj1 : home hg j = a := (Finset.mem_filter.1 (Finset.mem_coe.1 hj)).2
      have hj2 : home hg j' = a := (Finset.mem_filter.1 (Finset.mem_coe.1 hj')).2
      have hm : (j : ℕ) % g = (j' : ℕ) % g := by
        have h' := hj1.trans hj2.symm
        exact congrArg Fin.val h'
      have hq : (j : ℕ) / g = (j' : ℕ) / g := h
      have e1 := Nat.div_add_mod (j : ℕ) g
      have e2 := Nat.div_add_mod (j' : ℕ) g
      rw [hq] at e1
      apply Fin.ext
      linarith
  exact hcard.trans (le_of_eq (Finset.card_range _))

private theorem S29_mem_inl {n ℓ : ℕ} {Φ : Finset (Clause n)} {D : Fin ℓ → Finset (Clause n)}
    {E : Clause n} (h : (Sum.inl E : Obj n ℓ) ∈ objs Φ D) : E ∈ Φ := by
  unfold objs at h
  rw [Finset.mem_union, Finset.mem_biUnion] at h
  rcases h with h | ⟨i, _, h⟩
  · rw [Finset.mem_image] at h
    obtain ⟨E', hE', h'⟩ := h
    rw [Sum.inl.injEq] at h'
    rw [← h']
    exact hE'
  · rw [Finset.mem_image] at h
    obtain ⟨E', _, h'⟩ := h
    cases h'

private theorem S29_mem_inr {n ℓ : ℕ} {Φ : Finset (Clause n)} {D : Fin ℓ → Finset (Clause n)}
    {E : Clause n} {j : Fin ℓ} (h : (Sum.inr (E, j) : Obj n ℓ) ∈ objs Φ D) : E ∈ D j := by
  unfold objs at h
  rw [Finset.mem_union, Finset.mem_biUnion] at h
  rcases h with h | ⟨i, _, h⟩
  · rw [Finset.mem_image] at h
    obtain ⟨E', _, h'⟩ := h
    cases h'
  · rw [Finset.mem_image] at h
    obtain ⟨E', hE', h'⟩ := h
    simp only [Sum.inr.injEq, Prod.mk.injEq] at h'
    obtain ⟨rfl, rfl⟩ := h'
    exact hE'

private theorem S29_touch_inl {n ℓ g : ℕ} (hg : 0 < g) (grp : Fin n → Fin g) (E : Clause n)
    (a : Fin g) : a ∈ touch hg grp (Sum.inl E : Obj n ℓ) ↔ ∃ v ∈ cvars E, grp v = a := by
  unfold touch
  simp [oCl, Finset.mem_image]

private theorem S29_touch_inr {n ℓ g : ℕ} (hg : 0 < g) (grp : Fin n → Fin g) (E : Clause n)
    (j : Fin ℓ) (a : Fin g) :
    a ∈ touch hg grp (Sum.inr (E, j) : Obj n ℓ) ↔ (∃ v ∈ cvars E, grp v = a) ∨ a = home hg j := by
  unfold touch
  simp [oCl, Finset.mem_image]
  exact or_comm

/-- Counting the objects touching `a`: the clauses with a variable in `V_a`, the pairs of such
clauses, and the pairs `(E, j)` with `home j = a`. -/
private theorem S29_count {n ℓ g : ℕ} (hg : 0 < g) (grp : Fin n → Fin g) (Φ : Finset (Clause n))
    (D : Fin ℓ → Finset (Clause n)) (Δ : ℕ) (hm1 : 1 ≤ Φ.card) (hΔ2 : 2 ≤ Δ)
    (hdeg : ∀ v : Fin n, (Φ.filter fun E => v ∈ cvars E).card ≤ Δ)
    (hℓ : ℓ ≤ 10 * n) (hDΦ : ∀ j, D j ⊆ Φ)
    (hEc : ∀ E ∈ Φ, ((univ.filter fun j => E ∈ D j).card : ℝ) ≤
      Real.logb 2 Φ.card + 33 * Real.logb 2 (2 * Δ) + 3)
    (hDsz : ∀ j, ((D j).card : ℝ) < 32 * Δ * Real.logb 2 (2 * Δ)) (a : Fin g) :
    ((objsAt hg grp Φ D a).card : ℝ) ≤
      ((univ.filter fun v => grp v = a).card : ℝ) *
        (Δ * (1 + (Real.logb 2 Φ.card + 33 * Real.logb 2 (2 * Δ) + 3))) +
      (⌈10 * (n : ℝ) / g⌉₊ : ℝ) * (32 * Δ * Real.logb 2 (2 * Δ)) := by
  have hΔR : (0:ℝ) ≤ Δ := by positivity
  have hΔ2R : (2:ℝ) ≤ Δ := by exact_mod_cast hΔ2
  have hlg : 0 ≤ Real.logb 2 (2 * (Δ:ℝ)) :=
    Real.logb_nonneg (by norm_num) (by linarith)
  have hlm : 0 ≤ Real.logb 2 (Φ.card : ℝ) := Real.logb_nonneg (by norm_num) (by exact_mod_cast hm1)
  have hL0 : 0 ≤ Real.logb 2 (Φ.card : ℝ) + 33 * Real.logb 2 (2 * (Δ:ℝ)) + 3 := by linarith
  have hdegR : ∀ v : Fin n, ((Φ.filter fun E => v ∈ cvars E).card : ℝ) ≤ Δ :=
    fun v => by exact_mod_cast hdeg v
  -- the three parts of the cover of `objsAt`
  have hsub : objsAt hg grp Φ D a ⊆
      (((univ.filter fun v : Fin n => grp v = a).biUnion fun v =>
          (Φ.filter fun E => v ∈ cvars E).image fun E => (Sum.inl E : Obj n ℓ)) ∪
        ((univ.filter fun v : Fin n => grp v = a).biUnion fun v =>
          (Φ.filter fun E => v ∈ cvars E).biUnion fun E =>
            (univ.filter fun j => E ∈ D j).image fun j => (Sum.inr (E, j) : Obj n ℓ))) ∪
      ((univ.filter fun j : Fin ℓ => home hg j = a).biUnion fun j =>
          (D j).image fun E => (Sum.inr (E, j) : Obj n ℓ)) := by
    intro o ho
    obtain ⟨hobj, hta⟩ := Finset.mem_filter.1 ho
    rcases o with E | ⟨E, j⟩
    · have hE : E ∈ Φ := S29_mem_inl hobj
      obtain ⟨v, hv, hva⟩ := (S29_touch_inl hg grp E a).1 hta
      refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
      refine Finset.mem_biUnion.2 ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ _, hva⟩, ?_⟩
      exact Finset.mem_image.2 ⟨E, Finset.mem_filter.2 ⟨hE, hv⟩, rfl⟩
    · have hEj : E ∈ D j := S29_mem_inr hobj
      have hEΦ : E ∈ Φ := hDΦ j hEj
      rcases (S29_touch_inr hg grp E j a).1 hta with ⟨v, hv, hva⟩ | hhome
      · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
        refine Finset.mem_biUnion.2 ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ _, hva⟩, ?_⟩
        refine Finset.mem_biUnion.2 ⟨E, Finset.mem_filter.2 ⟨hEΦ, hv⟩, ?_⟩
        exact Finset.mem_image.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hEj⟩, rfl⟩
      · refine Finset.mem_union_right _ ?_
        refine Finset.mem_biUnion.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hhome.symm⟩, ?_⟩
        exact Finset.mem_image.2 ⟨E, hEj, rfl⟩
  have hcardN := (Finset.card_le_card hsub).trans
    ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  have hcardR : ((objsAt hg grp Φ D a).card : ℝ) ≤
      (((univ.filter fun v : Fin n => grp v = a).biUnion fun v =>
          (Φ.filter fun E => v ∈ cvars E).image fun E => (Sum.inl E : Obj n ℓ)).card : ℝ) +
      (((univ.filter fun v : Fin n => grp v = a).biUnion fun v =>
          (Φ.filter fun E => v ∈ cvars E).biUnion fun E =>
            (univ.filter fun j => E ∈ D j).image fun j => (Sum.inr (E, j) : Obj n ℓ)).card : ℝ) +
      (((univ.filter fun j : Fin ℓ => home hg j = a).biUnion fun j =>
          (D j).image fun E => (Sum.inr (E, j) : Obj n ℓ)).card : ℝ) := by
    exact_mod_cast hcardN
  -- first part
  have hU1N : ((univ.filter fun v : Fin n => grp v = a).biUnion fun v =>
          (Φ.filter fun E => v ∈ cvars E).image fun E => (Sum.inl E : Obj n ℓ)).card ≤
      (univ.filter fun v : Fin n => grp v = a).card * Δ := by
    calc _ ≤ ∑ v ∈ univ.filter (fun v : Fin n => grp v = a),
          ((Φ.filter fun E => v ∈ cvars E).image fun E => (Sum.inl E : Obj n ℓ)).card :=
            Finset.card_biUnion_le
      _ ≤ ∑ v ∈ univ.filter (fun v : Fin n => grp v = a), Δ :=
            Finset.sum_le_sum fun v _ => card_image_le.trans (hdeg v)
      _ = _ := by rw [Finset.sum_const, smul_eq_mul]
  -- second part
  have hU2N : ((univ.filter fun v : Fin n => grp v = a).biUnion fun v =>
          (Φ.filter fun E => v ∈ cvars E).biUnion fun E =>
            (univ.filter fun j => E ∈ D j).image fun j => (Sum.inr (E, j) : Obj n ℓ)).card ≤
      ∑ v ∈ univ.filter (fun v : Fin n => grp v = a), ∑ E ∈ Φ.filter (fun E => v ∈ cvars E),
          (univ.filter fun j => E ∈ D j).card := by
    refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun v _ => ?_)
    refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun E _ => ?_)
    exact card_image_le
  have hU2R : ((((univ.filter fun v : Fin n => grp v = a).biUnion fun v =>
          (Φ.filter fun E => v ∈ cvars E).biUnion fun E =>
            (univ.filter fun j => E ∈ D j).image fun j => (Sum.inr (E, j) : Obj n ℓ)).card : ℕ) : ℝ) ≤
      ((univ.filter fun v : Fin n => grp v = a).card : ℝ) *
        (Δ * (Real.logb 2 Φ.card + 33 * Real.logb 2 (2 * Δ) + 3)) := by
    have h0 := (Nat.cast_le (α := ℝ)).2 hU2N
    push_cast at h0
    refine h0.trans ?_
    calc _ ≤ ∑ v ∈ univ.filter (fun v : Fin n => grp v = a), ∑ E ∈ Φ.filter (fun E => v ∈ cvars E),
          (Real.logb 2 Φ.card + 33 * Real.logb 2 (2 * Δ) + 3) := by
          refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun E hE => ?_
          exact hEc E (Finset.mem_filter.1 hE).1
      _ = ∑ v ∈ univ.filter (fun v : Fin n => grp v = a),
          ((Φ.filter fun E => v ∈ cvars E).card : ℝ) *
            (Real.logb 2 Φ.card + 33 * Real.logb 2 (2 * Δ) + 3) := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ v ∈ univ.filter (fun v : Fin n => grp v = a), (Δ : ℝ) *
            (Real.logb 2 Φ.card + 33 * Real.logb 2 (2 * Δ) + 3) :=
          Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (hdegR v) hL0
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  -- third part
  have hU3N : ((univ.filter fun j : Fin ℓ => home hg j = a).biUnion fun j =>
          (D j).image fun E => (Sum.inr (E, j) : Obj n ℓ)).card ≤
      ∑ j ∈ univ.filter (fun j : Fin ℓ => home hg j = a), (D j).card :=
    le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun j _ => card_image_le)
  have hU3R : ((((univ.filter fun j : Fin ℓ => home hg j = a).biUnion fun j =>
          (D j).image fun E => (Sum.inr (E, j) : Obj n ℓ)).card : ℕ) : ℝ) ≤
      (⌈10 * (n : ℝ) / g⌉₊ : ℝ) * (32 * Δ * Real.logb 2 (2 * Δ)) := by
    have h0 := (Nat.cast_le (α := ℝ)).2 hU3N
    push_cast at h0
    refine h0.trans ?_
    have hX : (0:ℝ) ≤ 32 * Δ * Real.logb 2 (2 * Δ) := by positivity
    calc _ ≤ ∑ j ∈ univ.filter (fun j : Fin ℓ => home hg j = a),
          (32 * (Δ:ℝ) * Real.logb 2 (2 * Δ)) :=
          Finset.sum_le_sum fun j _ => (hDsz j).le
      _ = ((univ.filter fun j : Fin ℓ => home hg j = a).card : ℝ) *
          (32 * Δ * Real.logb 2 (2 * Δ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast S29_home_card hg a hℓ) hX
  have hU1R : ((((univ.filter fun v : Fin n => grp v = a).biUnion fun v =>
          (Φ.filter fun E => v ∈ cvars E).image fun E => (Sum.inl E : Obj n ℓ)).card : ℕ) : ℝ) ≤
      ((univ.filter fun v : Fin n => grp v = a).card : ℝ) * Δ := by
    exact_mod_cast hU1N
  have hid : ((univ.filter fun v : Fin n => grp v = a).card : ℝ) * Δ +
      ((univ.filter fun v : Fin n => grp v = a).card : ℝ) *
        (Δ * (Real.logb 2 Φ.card + 33 * Real.logb 2 (2 * Δ) + 3)) =
      ((univ.filter fun v : Fin n => grp v = a).card : ℝ) *
        (Δ * (1 + (Real.logb 2 Φ.card + 33 * Real.logb 2 (2 * Δ) + 3))) := by ring
  linarith

private theorem S29_settings_card {n ℓ g : ℕ} (hg : 0 < g) (grp : Fin n → Fin g)
    (Φ : Finset (Clause n)) (D : Fin ℓ → Finset (Clause n)) (a : Fin g) :
    (settings hg grp Φ D a).card =
      2 ^ ((univ.filter fun v => grp v = a).card + (objsAt hg grp Φ D a).card) := by
  unfold settings
  rw [Finset.card_product, Finset.card_univ, Finset.card_powerset, pow_add]
  congr 1
  simp [GAsg, Fintype.card_subtype]

/-- Paper `prop:checks`(b). -/
theorem settings_widths (n k Δ nb g ℓ ρ : ℕ) (Φ : Finset (Clause n)) (D : Fin ℓ → Finset (Clause n)) (hg : 0 < g)
    (grp : Fin n → Fin g) (hS : SettingP n k Δ nb Φ) (hg2 : 2 ≤ g) (hgn : g ≤ n)
    (hgrp : ∀ a : Fin g, ((univ.filter fun v => grp v = a).card : ℝ) ≤ ⌈(n : ℝ) / g⌉₊)
    (hL : Light n Δ Φ D) (hρ : max 1 ℓ ≤ ρ) (i : ℕ) (hi : i ∈ ({0, 1} : Finset ℕ))
    (μ : Prof g (Mbound Φ D)) (hμ : Admissible hg grp Φ D k nb ρ i μ) :
    (∀ a, cwidthP hg grp Φ D μ a ≤ 2 * P0 n Φ.card Δ g) ∧
      ∀ a, ((settings hg grp Φ D a).card : ℝ) ≤ 2 ^ P0 n Φ.card Δ g := by
  obtain ⟨hm1, -, hΔ2, -, hdeg, -, -, -⟩ := hS
  obtain ⟨hℓ, hDΦ, hDsz, hEc⟩ := hL
  have hP : ∀ a, ((univ.filter fun v => grp v = a).card : ℝ) +
      ((objsAt hg grp Φ D a).card : ℝ) ≤ P0 n Φ.card Δ g := by
    intro a
    have hc := S29_count hg grp Φ D Δ hm1 hΔ2 hdeg hℓ hDΦ hEc hDsz a
    have hV := hgrp a
    have hΔR : (0:ℝ) ≤ Δ := by positivity
    have hΔ2R : (2:ℝ) ≤ Δ := by exact_mod_cast hΔ2
    have hlg : 0 ≤ Real.logb 2 (2 * (Δ:ℝ)) :=
      Real.logb_nonneg (by norm_num) (by linarith)
    have hlm : 0 ≤ Real.logb 2 (Φ.card : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast hm1)
    have hK : 0 ≤ 1 + (Δ : ℝ) * (Real.logb 2 (Φ.card : ℝ) + 33 * Real.logb 2 (2 * (Δ:ℝ)) + 4) := by
      have := mul_nonneg hΔR (by linarith : (0:ℝ) ≤ Real.logb 2 (Φ.card : ℝ) +
        33 * Real.logb 2 (2 * (Δ:ℝ)) + 4)
      linarith
    have hid : ((univ.filter fun v => grp v = a).card : ℝ) *
        (Δ * (1 + (Real.logb 2 Φ.card + 33 * Real.logb 2 (2 * Δ) + 3))) +
        ((univ.filter fun v => grp v = a).card : ℝ) =
        ((univ.filter fun v => grp v = a).card : ℝ) *
          (1 + (Δ : ℝ) * (Real.logb 2 (Φ.card : ℝ) + 33 * Real.logb 2 (2 * (Δ:ℝ)) + 4)) := by
      ring
    have hmul := mul_le_mul_of_nonneg_right hV hK
    unfold P0
    linarith
  refine ⟨fun a => ?_, fun a => ?_⟩
  · have h1 := S29_cwidth hg grp Φ D μ a
    have h2 := hP a
    have h3 : (0:ℝ) ≤ ((univ.filter fun v => grp v = a).card : ℝ) := Nat.cast_nonneg _
    linarith
  · rw [S29_settings_card hg grp Φ D a]
    have h := hP a
    have hcast : (((2 : ℕ) ^ ((univ.filter fun v => grp v = a).card +
        (objsAt hg grp Φ D a).card) : ℕ) : ℝ) =
        (2 : ℝ) ^ (((((univ.filter fun v => grp v = a).card +
          (objsAt hg grp Φ D a).card) : ℕ)) : ℝ) := by
      rw [Real.rpow_natCast]
      norm_cast
    rw [hcast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    linarith

end RingCSP.Steps
