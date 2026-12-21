module

public import RingCSP.Alg.CGDefs

@[expose] public section

namespace RingCSP.Alg

open RingCSP.Rcsp

/-- Helper: the list `pairs` is built from `range`-indexed blocks. -/
private theorem pairs_eq_flatMap (N : ℕ) :
    pairs N = (List.range N).flatMap fun a =>
      ((List.range N).filter fun b => decide (a < b)).map fun b => (a, b) := rfl

private theorem mem_pairs_aux (N a b : ℕ) : (a, b) ∈ pairs N ↔ a < b ∧ b < N := by
  rw [pairs_eq_flatMap]
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
    decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨x, hx, y, ⟨hy, hxy⟩, rfl, rfl⟩
    exact ⟨hxy, hy⟩
  · rintro ⟨h1, h2⟩
    exact ⟨a, by omega, b, ⟨h2, h1⟩, rfl, rfl⟩

theorem mem_pairs (N a b : ℕ) : (a, b) ∈ pairs N ↔ a < b ∧ b < N :=
  mem_pairs_aux N a b

theorem pairs_nodup (N : ℕ) : (pairs N).Nodup := by
  rw [pairs_eq_flatMap, List.nodup_flatMap]
  refine ⟨fun a _ => ?_, (List.pairwise_lt_range (n := N)).imp fun {a a'} hlt x hx hy => ?_⟩
  · exact List.Nodup.map (fun x y h => (Prod.mk.inj h).2) ((List.nodup_range (n := N)).filter _)
  · obtain ⟨b, _, rfl⟩ := List.mem_map.1 hx
    obtain ⟨c, _, h⟩ := List.mem_map.1 hy
    have := (Prod.mk.inj h).1
    omega

/-- Splitting off the last block of a `flatMap` over `range`. -/
private theorem flatMap_range_succ {β : Type} (f : ℕ → List β) (N : ℕ) :
    (List.range (N + 1)).flatMap f = (List.range N).flatMap f ++ f N := by
  rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]

private theorem sum_map_add_one_range (h : ℕ → ℕ) (N : ℕ) :
    ((List.range N).map fun a => h a + 1).sum = ((List.range N).map h).sum + N := by
  induction N with
  | zero => simp
  | succ n ih => simp [List.range_succ, ih]; omega

/-- Length of a block of `pairs (N+1)`: the block for `a` gains the pair `(a, N)`. -/
private theorem pairs_length_succ (N : ℕ) :
    (pairs (N + 1)).length = (pairs N).length + N := by
  have hblock : ∀ a ∈ List.range N,
      (((List.range (N + 1)).filter fun b => decide (a < b)).map fun b => (a, b)).length =
        (((List.range N).filter fun b => decide (a < b)).map fun b => (a, b)).length + 1 := by
    intro a ha
    rw [List.mem_range] at ha
    rw [List.range_succ, List.filter_append]
    simp [ha]
  have hlast : (((List.range (N + 1)).filter fun b => decide (N < b)).map fun b => (N, b)) = [] := by
    have : (List.range (N + 1)).filter (fun b => decide (N < b)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro b hb
      rw [List.mem_range] at hb
      simp only [decide_eq_true_eq]
      omega
    simp [this]
  rw [pairs_eq_flatMap, pairs_eq_flatMap, flatMap_range_succ]
  simp only [hlast, List.append_nil, List.length_flatMap]
  rw [List.map_congr_left hblock, sum_map_add_one_range]

theorem length_pairs (N : ℕ) : (pairs N).length = N.choose 2 := by
  induction N with
  | zero => simp [pairs]
  | succ n ih =>
    rw [pairs_length_succ, ih]
    rw [show (n + 1).choose 2 = n.choose 1 + n.choose 2 from Nat.choose_succ_succ n 1,
      Nat.choose_one_right]
    omega

theorem rects_nodup (g : ℕ) : (rects g).Nodup := by
  rw [rects, List.nodup_flatMap]
  refine ⟨fun p _ => ?_, (pairs_nodup g).imp fun {p p'} hne => ?_⟩
  · exact List.Nodup.map (fun x y h => (Prod.mk.inj h).2) (pairs_nodup g)
  · intro x hx hy
    obtain ⟨b, _, rfl⟩ := List.mem_map.1 hx
    obtain ⟨c, _, h⟩ := List.mem_map.1 hy
    exact hne (Prod.mk.inj h).1.symm

theorem nRect_eq (g : ℕ) : nRect g = (g.choose 2) ^ 2 := by
  unfold nRect rects
  simp [List.length_flatMap, length_pairs, sq]

theorem nRect_le (g : ℕ) : 4 * nRect g ≤ g ^ 4 := by
  rw [nRect_eq]
  have h3 : g * (g - 1) ≤ g * g := Nat.mul_le_mul_left g (Nat.sub_le g 1)
  have h2 : 2 * g.choose 2 ≤ g * g := by
    rw [Nat.choose_two_right]
    have : 2 * (g * (g - 1) / 2) ≤ g * (g - 1) := by
      rw [mul_comm]
      exact Nat.div_mul_le_self _ _
    exact this.trans h3
  have h4 := Nat.mul_le_mul h2 h2
  calc 4 * (g.choose 2) ^ 2 = (2 * g.choose 2) * (2 * g.choose 2) := by ring
    _ ≤ (g * g) * (g * g) := h4
    _ = g ^ 4 := by ring

/-- Membership in `rects g`. -/
private theorem mem_rects_iff (g : ℕ) (x : (ℕ × ℕ) × (ℕ × ℕ)) :
    x ∈ rects g ↔ (x.1.1 < x.1.2 ∧ x.1.2 < g) ∧ (x.2.1 < x.2.2 ∧ x.2.2 < g) := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := x
  constructor
  · intro h
    obtain ⟨p, hp, h2⟩ := List.mem_flatMap.1 h
    obtain ⟨p', hp', he⟩ := List.mem_map.1 h2
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    rw [mem_pairs] at hp hp'
    exact ⟨hp, hp'⟩
  · rintro ⟨hp, hq⟩
    exact List.mem_flatMap.2 ⟨(a, b), (mem_pairs _ _ _).2 hp,
      List.mem_map.2 ⟨(c, d), (mem_pairs _ _ _).2 hq, rfl⟩⟩

/-- The key of a Part A rectangle: its four coordinates as natural numbers. -/
private theorem key_mem {g : ℕ} (q : Grid.Rect g) :
    ((q.i.val, q.i'.val), (q.j.val, q.j'.val)) ∈ rects g := by
  rw [mem_rects_iff]
  exact ⟨⟨Fin.lt_def.mp q.2.1, q.1.1.2.isLt⟩, ⟨Fin.lt_def.mp q.2.2, q.1.2.2.isLt⟩⟩

private theorem rectIdx_lt_aux {g : ℕ} (q : Grid.Rect g) : rectIdx q < nRect g := by
  unfold rectIdx nRect
  exact List.idxOf_lt_length_iff.2 (key_mem q)

private theorem rectIdx_inj_aux (g : ℕ) : Function.Injective (rectIdx (g := g)) := by
  intro q q' h
  unfold rectIdx at h
  have e := (List.idxOf_inj (key_mem q)).1 h
  simp only [Prod.mk.injEq] at e
  obtain ⟨⟨e1, e2⟩, e3, e4⟩ := e
  exact Subtype.ext (Prod.ext (Prod.ext (Fin.ext e1) (Fin.ext e2))
    (Prod.ext (Fin.ext e3) (Fin.ext e4)))

private theorem rectIdx_surj_aux {g : ℕ} (k : ℕ) (hk : k < nRect g) :
    ∃ q : Grid.Rect g, rectIdx q = k := by
  unfold nRect at hk
  obtain ⟨x, hx, hxk⟩ : ∃ x ∈ rects g, (rects g).idxOf x = k :=
    ⟨(rects g)[k], List.getElem_mem hk, (rects_nodup g).idxOf_getElem k hk⟩
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := (mem_rects_iff g x).1 hx
  refine ⟨⟨((⟨x.1.1, by omega⟩, ⟨x.1.2, h2⟩), (⟨x.2.1, by omega⟩, ⟨x.2.2, h4⟩)),
    ⟨Fin.mk_lt_mk.2 h1, Fin.mk_lt_mk.2 h3⟩⟩, ?_⟩
  unfold rectIdx
  show (rects g).idxOf ((x.1.1, x.1.2), (x.2.1, x.2.2)) = k
  exact hxk

theorem card_rect (g : ℕ) : Fintype.card (Grid.Rect g) = nRect g := by
  have hb : Function.Bijective
      (fun q : Grid.Rect g => (⟨rectIdx q, rectIdx_lt_aux q⟩ : Fin (nRect g))) :=
    ⟨fun a b h => rectIdx_inj_aux g (congrArg Fin.val h),
      fun ⟨k, hk⟩ => by
        obtain ⟨q, hq⟩ := rectIdx_surj_aux k hk
        exact ⟨q, Fin.ext hq⟩⟩
  exact (Fintype.card_congr (Equiv.ofBijective _ hb)).trans (Fintype.card_fin _)

theorem rectIdx_lt {g : ℕ} (q : Grid.Rect g) : rectIdx q < nRect g := by
  exact rectIdx_lt_aux q

theorem rectIdx_injective (g : ℕ) : Function.Injective (rectIdx (g := g)) := by
  exact rectIdx_inj_aux g

theorem rectIdx_surj {g : ℕ} (k : ℕ) (hk : k < nRect g) : ∃ q : Grid.Rect g, rectIdx q = k := by
  exact rectIdx_surj_aux k hk

theorem rectAt_rectIdx {g : ℕ} (q : Grid.Rect g) :
    rectAt g (rectIdx q) = ((q.i.val, q.i'.val), (q.j.val, q.j'.val)) := by
  unfold rectAt rectIdx
  rw [List.getD_eq_getElem _ _ (List.idxOf_lt_length_iff.2 (key_mem q))]
  exact List.getElem_idxOf (List.idxOf_lt_length_iff.2 (key_mem q))

theorem cornerN_rectIdx {g : ℕ} (q : Grid.Rect g) (k : Fin 4) :
    cornerN g (rectIdx q) k.val = (finProdFinEquiv (q.corner k)).val := by
  have hr := rectAt_rectIdx q
  fin_cases k <;> simp [cornerN, hr, Grid.Rect.corner, cellN, finProdFinEquiv_apply_val, mul_comm]

theorem d1N_rectIdx {g : ℕ} (dN : ℕ → ℕ → ℕ) (q : Grid.Rect g) :
    d1N g dN (rectIdx q) = Grid.d1 (gridD g dN) q := by
  have h0 : cornerN g (rectIdx q) 0 = (finProdFinEquiv (q.corner 0)).val :=
    cornerN_rectIdx q 0
  have h3 : cornerN g (rectIdx q) 3 = (finProdFinEquiv (q.corner 3)).val :=
    cornerN_rectIdx q 3
  simp [d1N, dcN, Grid.d1, gridD, toSym2, h0, h3]

theorem d2N_rectIdx {g : ℕ} (dN : ℕ → ℕ → ℕ) (q : Grid.Rect g) :
    d2N g dN (rectIdx q) = Grid.d2 (gridD g dN) q := by
  have h1 : cornerN g (rectIdx q) 1 = (finProdFinEquiv (q.corner 1)).val :=
    cornerN_rectIdx q 1
  have h2 : cornerN g (rectIdx q) 2 = (finProdFinEquiv (q.corner 2)).val :=
    cornerN_rectIdx q 2
  simp [d2N, dcN, Grid.d2, gridD, toSym2, h1, h2]

/-- The rectangles with `σ (rectIdx q) = true` are counted by the list of `k < nRect` with
`σ k = true`. -/
private theorem card_filter_rect (g : ℕ) (σ : ℕ → Bool) :
    (Finset.univ.filter fun q : Grid.Rect g => σ (rectIdx q) = true).card =
      ((List.range (nRect g)).filter σ).length := by
  have h1 : ((List.range (nRect g)).filter σ).length =
      ((Finset.range (nRect g)).filter fun k => σ k = true).card := rfl
  rw [h1]
  refine Finset.card_nbij rectIdx ?_ ?_ ?_
  · intro q hq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_range] at hq ⊢
    exact ⟨rectIdx_lt_aux q, hq⟩
  · intro q _ q' _ h
    exact rectIdx_inj_aux g h
  · intro k hk
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hk
    obtain ⟨q, hq⟩ := rectIdx_surj_aux k hk.1
    refine ⟨q, ?_, hq⟩
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hq]
    exact hk.2

theorem orientN_eq (g : ℕ) (σ : ℕ → Bool) :
    orientN g σ = Grid.orient (fun q : Grid.Rect g => σ (rectIdx q)) := by
  simp only [orientN, Grid.orient, card_rect]
  rw [card_filter_rect]

/-- Bounds on the entries of the rectangle with index `q`. -/
private theorem rectAt_bounds (g q : ℕ) (hq : q < nRect g) :
    (rectAt g q).1.1 < g ∧ (rectAt g q).1.2 < g ∧ (rectAt g q).2.1 < g ∧ (rectAt g q).2.2 < g := by
  have hmem : rectAt g q ∈ rects g := by
    unfold rectAt
    unfold nRect at hq
    rw [List.getD_eq_getElem _ _ hq]
    exact List.getElem_mem _
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ := (mem_rects_iff g _).1 hmem
  exact ⟨by omega, a2, by omega, b2⟩

/-- The maps `σ : Rect g → Bool` are the bit patterns of the numbers `k < 2^{nRect g}`. -/
theorem sum_rect_bool {M : Type} [AddCommMonoid M] (g : ℕ) (f : (Grid.Rect g → Bool) → M) :
    ∑ k ∈ Finset.range (2 ^ nRect g), f (fun q => k.testBit (rectIdx q)) =
      ∑ σ : Grid.Rect g → Bool, f σ := by
  have hinj : Set.InjOn (fun (k : ℕ) (q : Grid.Rect g) => k.testBit (rectIdx q))
      (Finset.range (2 ^ nRect g) : Set ℕ) := by
    intro k hk k' hk' h
    simp only [Finset.mem_coe, Finset.mem_range] at hk hk'
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < nRect g
    · obtain ⟨q, hq⟩ := rectIdx_surj_aux i hi
      have := congrFun h q
      dsimp only at this
      rw [hq] at this
      exact this
    · have hle : 2 ^ nRect g ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hk hle),
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hk' hle)]
  have himg : (Finset.range (2 ^ nRect g)).image (fun (k : ℕ) (q : Grid.Rect g) => k.testBit (rectIdx q))
      = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_image_of_injOn hinj, Finset.card_range, Fintype.card_fun, Fintype.card_bool,
      card_rect]
  have h := Finset.sum_image (f := f) hinj
  rw [himg] at h
  exact h.symm

theorem rowMapN_lt (g : ℕ) (o : Bool) (u : ℕ) (hu : u < g * g + 2 * nRect g) :
    rowMapN g o u < g := by
  unfold rowMapN
  by_cases h1 : u < g * g
  · have hg : 0 < g := Nat.pos_of_ne_zero (by rintro rfl; simp at h1)
    rw [if_pos h1]
    cases o
    · simp only [Bool.false_eq_true, if_false]
      exact Nat.mod_lt _ hg
    · simp only [if_true]
      exact (Nat.div_lt_iff_lt_mul hg).2 h1
  · by_cases h2 : u < g * g + nRect g
    · rw [if_neg h1, if_pos h2]
      have hb := rectAt_bounds g (u - g * g) (by omega)
      cases o <;> simp [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]
    · rw [if_neg h1, if_neg h2]
      have hb := rectAt_bounds g (u - g * g - nRect g) (by omega)
      cases o <;> simp [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]

end RingCSP.Alg
