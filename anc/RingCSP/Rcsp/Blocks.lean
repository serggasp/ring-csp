module

public import RingCSP.Rcsp.RTWidths
public import RingCSP.Rcsp.GIMergeCost

@[expose] public section

namespace RingCSP.Rcsp.RT

open RingCSPSpec Finset

variable (S : Shape) (g : ℕ) (hg : 0 < g)

/-- Decidability of `Linked` on edges typed by the constraint type of `rtGI S`. -/
private instance bkDecLinked (e : Sym2 (rtGI S).ι) : DecidablePred (Linked S e) :=
  instDecidablePredFinNLinked S e

/-! ### Helpers: widths and prefix sums -/

private theorem bk_wd_nonneg (x : Fin S.n) : 0 ≤ S.width x :=
  Real.logb_nonneg (by norm_num) (by exact_mod_cast S.dom_pos x)

private theorem bk_cw_nonneg (c : Fin S.m) : 0 ≤ S.cwidth c :=
  Finset.sum_nonneg fun x _ => bk_wd_nonneg S x

private theorem bk_cw_le_max (c : Fin S.m) : S.cwidth c ≤ S.maxWidth :=
  le_ciSup (Set.finite_range _).bddAbove c

private theorem bk_pw_nonneg (i : Fin S.m) : 0 ≤ prefixW S i :=
  Finset.sum_nonneg fun c _ => bk_cw_nonneg S c

private theorem bk_pw_le_total (i : Fin S.m) : prefixW S i ≤ S.totalWidth := by
  unfold prefixW Shape.totalWidth
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun c _ _ =>
    bk_cw_nonneg S c

private theorem bk_L_pos (hS : S.Reduced) : 0 < S.totalWidth := by
  obtain ⟨hm, hne, hdom, _⟩ := hS
  obtain ⟨x, hx⟩ := hne ⟨0, hm⟩
  have hw : 0 < S.width x :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (show 1 < S.dom x by have := hdom x; omega))
  have h1 : S.width x ≤ S.cwidth ⟨0, hm⟩ :=
    Finset.single_le_sum (f := S.width) (fun y _ => bk_wd_nonneg S y) hx
  have h2 : S.cwidth ⟨0, hm⟩ ≤ S.totalWidth :=
    Finset.single_le_sum (f := S.cwidth) (fun c _ => bk_cw_nonneg S c) (Finset.mem_univ _)
  linarith

/-! ### The block sum `sum_cwidth_block_le` -/

theorem sum_cwidth_block_le (hS : S.Reduced) (b : Fin g) :
    ∑ i ∈ univ.filter (fun i => blockOf S g hg i = b), S.cwidth i ≤
      tau S.totalWidth S.maxWidth g := by
  unfold tau
  have hLpos := bk_L_pos S hS
  have hgpos : (0 : ℝ) < g := by exact_mod_cast hg
  set I := univ.filter (fun i => blockOf S g hg i = b) with hI
  rcases I.eq_empty_or_nonempty with hE | hne
  · rw [hE, Finset.sum_empty]
    have hB : 0 ≤ S.maxWidth := (bk_cw_nonneg S ⟨0, hS.1⟩).trans (bk_cw_le_max S _)
    have : 0 ≤ S.totalWidth / g := div_nonneg hLpos.le hgpos.le
    linarith
  obtain ⟨i₀, hi₀, hmin⟩ := I.exists_min_image id hne
  obtain ⟨i₁, hi₁, hmax⟩ := I.exists_max_image id hne
  have hb0 : blockOf S g hg i₀ = b := (Finset.mem_filter.mp hi₀).2
  have hb1 : blockOf S g hg i₁ = b := (Finset.mem_filter.mp hi₁).2
  have hbv : b.val < g := b.isLt
  have hv0 : min (g - 1) ⌊(g : ℝ) * prefixW S i₀ / S.totalWidth⌋₊ = b.val := by
    rw [← hb0]; rfl
  have hbL0 : (b.val : ℝ) * S.totalWidth ≤ g * prefixW S i₀ := by
    have h1 : b.val ≤ ⌊(g : ℝ) * prefixW S i₀ / S.totalWidth⌋₊ := by
      rw [← hv0]; exact min_le_right _ _
    have hx0 : 0 ≤ (g : ℝ) * prefixW S i₀ / S.totalWidth :=
      div_nonneg (mul_nonneg hgpos.le (bk_pw_nonneg S _)) hLpos.le
    have h2 : (b.val : ℝ) ≤ (g : ℝ) * prefixW S i₀ / S.totalWidth :=
      (Nat.cast_le.mpr h1).trans (Nat.floor_le hx0)
    exact (le_div_iff₀ hLpos).mp h2
  have hv1 : min (g - 1) ⌊(g : ℝ) * prefixW S i₁ / S.totalWidth⌋₊ = b.val := by
    rw [← hb1]; rfl
  have hkey : (prefixW S i₁ - prefixW S i₀) * g ≤ S.totalWidth := by
    by_cases hlt : b.val + 1 < g
    · have hf : ⌊(g : ℝ) * prefixW S i₁ / S.totalWidth⌋₊ = b.val := by
        rcases le_total (g - 1) ⌊(g : ℝ) * prefixW S i₁ / S.totalWidth⌋₊ with h | h
        · rw [min_eq_left h] at hv1; omega
        · rw [min_eq_right h] at hv1; exact hv1
      have hx1 : (g : ℝ) * prefixW S i₁ / S.totalWidth < b.val + 1 := by
        have := Nat.lt_floor_add_one ((g : ℝ) * prefixW S i₁ / S.totalWidth)
        rw [hf] at this
        exact this
      have hx1' : (g : ℝ) * prefixW S i₁ < (b.val + 1) * S.totalWidth := by
        rwa [div_lt_iff₀ hLpos] at hx1
      nlinarith [hbL0, hx1']
    · have hbg : b.val + 1 = g := by omega
      have hgR : (g : ℝ) = b.val + 1 := by exact_mod_cast hbg.symm
      have hp1 : prefixW S i₁ ≤ S.totalWidth := bk_pw_le_total S _
      have hb0' : (0 : ℝ) ≤ b.val := Nat.cast_nonneg _
      have hmul := mul_le_mul_of_nonneg_right hp1 hb0'
      rw [hgR] at hbL0 ⊢
      nlinarith [hbL0, hmul]
  have hdiff : prefixW S i₁ - prefixW S i₀ ≤ S.totalWidth / g := by
    rw [le_div_iff₀ hgpos]; exact hkey
  have hsplit : ∑ i ∈ I, S.cwidth i = S.cwidth i₁ + ∑ i ∈ I.erase i₁, S.cwidth i :=
    (Finset.add_sum_erase _ _ hi₁).symm
  have hsub : I.erase i₁ ⊆ (univ.filter (fun c => c < i₁)) \ (univ.filter (fun c => c < i₀)) := by
    intro i hi
    obtain ⟨hne', hiI⟩ := Finset.mem_erase.mp hi
    have hle : i ≤ i₁ := hmax i hiI
    have hge : i₀ ≤ i := hmin i hiI
    rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter]
    exact ⟨⟨Finset.mem_univ _, lt_of_le_of_ne hle hne'⟩, fun h => not_lt.mpr hge h.2⟩
  have hsum1 : ∑ i ∈ I.erase i₁, S.cwidth i ≤ prefixW S i₁ - prefixW S i₀ := by
    have hts : univ.filter (fun c => c < i₀) ⊆ univ.filter (fun c => c < i₁) := by
      intro c hc
      rw [Finset.mem_filter] at hc ⊢
      exact ⟨Finset.mem_univ _, lt_of_lt_of_le hc.2 (hmin i₁ hi₁)⟩
    have h1 := Finset.sum_sdiff hts (f := S.cwidth)
    have h2 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun c _ _ => bk_cw_nonneg S c)
    unfold prefixW
    linarith
  have hcw : S.cwidth i₁ ≤ S.maxWidth := bk_cw_le_max S i₁
  linarith

/-! ### Degenerate helpers -/

private theorem bk_rtD_pos (e : Sym2 (rtGI S).ι) : 0 < Fintype.card ((rtGI S).D e) := by
  haveI : Nonempty ((rtGI S).D e) := ⟨fun x => ⟨0, S.dom_pos x.1⟩⟩
  exact Fintype.card_pos

private theorem bk_G_nonneg (e : Sym2 (rtGI S).ι) : 0 ≤ Real.logb 2 (Fintype.card ((rtGI S).D e)) :=
  Real.logb_nonneg (by norm_num) (Nat.one_le_cast.mpr (bk_rtD_pos S e))

theorem one_le_card_blockD (a b : Fin g) (hab : a ≠ b) :
    1 ≤ Fintype.card (((rtGI S).merge (blockOf S g hg)).D s(a, b)) := by
  erw [GI.card_merge_D (rtGI S) (blockOf S g hg)]
  exact Finset.prod_pos (fun e _ => bk_rtD_pos S _)

/-! ### Logarithms of merged domains -/

private theorem bk_logb_merged (a b : Fin g) :
    Real.logb 2 (Fintype.card (((rtGI S).merge (blockOf S g hg)).D s(a, b))) =
      ∑ e : (rtGI S).edgesOver (blockOf S g hg) s(a, b),
        Real.logb 2 (Fintype.card ((rtGI S).D e.1.1)) := by
  erw [GI.card_merge_D (rtGI S) (blockOf S g hg)]
  rw [Nat.cast_prod, Real.logb_prod]
  all_goals first
    | rfl
    | (intro e _; exact_mod_cast (bk_rtD_pos S _).ne')

private theorem bk_pair_ne (a b : Fin g) (hab : a ≠ b) {p : Fin S.m × Fin S.m}
    (hp : p ∈ univ.filter (fun p : Fin S.m × Fin S.m =>
      blockOf S g hg p.1 = a ∧ blockOf S g hg p.2 = b)) :
    p.2 ≠ p.1 := by
  intro h
  have h1 := (Finset.mem_filter.mp hp).2.1
  have h2 := (Finset.mem_filter.mp hp).2.2
  rw [h, h1] at h2
  exact hab h2

private theorem bk_logb_merged_pair (a b : Fin g) (hab : a ≠ b) :
    Real.logb 2 (Fintype.card (((rtGI S).merge (blockOf S g hg)).D s(a, b))) =
      ∑ p : Fin S.m × Fin S.m, if blockOf S g hg p.1 = a ∧ blockOf S g hg p.2 = b then
        Real.logb 2 (Fintype.card ((rtGI S).D s(p.1, p.2))) else 0 := by
  rw [bk_logb_merged S g hg a b, ← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun p hp => (⟨⟨s(p.1, p.2), (rtGI S).mk_not_isDiag
      (bk_pair_ne S g hg a b hab hp)⟩, GI.map_mk_eq (rtGI S) (blockOf S g hg)
        (Finset.mem_filter.mp hp).2.1 (Finset.mem_filter.mp hp).2.2⟩ :
          (rtGI S).edgesOver (blockOf S g hg) s(a, b))) ?_ ?_ ?_ ?_
  · intro p hp
    exact Finset.mem_univ _
  · intro p hp q hq h
    have h' : s(p.1, p.2) = s(q.1, q.2) := congrArg (fun e => e.1.1) h
    rcases Sym2.eq_iff.mp h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exfalso
      have A1 := (Finset.mem_filter.mp hp).2.1
      have A2 := (Finset.mem_filter.mp hq).2.2
      exact hab ((A1.symm.trans (congrArg (blockOf S g hg) h1)).trans A2)
  · intro e _
    obtain ⟨x, y, hxy'⟩ : ∃ x y : Fin S.m, s(x, y) = e.1.1 := by
      obtain ⟨⟨x, y⟩, hxy⟩ := Quot.exists_rep e.1.1
      exact ⟨x, y, hxy⟩
    have he : Sym2.map (blockOf S g hg) s(x, y) = s(a, b) := by
      rw [hxy']
      exact e.2
    rw [Sym2.map_mk] at he
    rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩,
        Subtype.ext (Subtype.ext hxy')⟩
    · exact ⟨(y, x), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2, h1⟩,
        Subtype.ext (Subtype.ext (Sym2.eq_swap.trans hxy'))⟩
  · intro p hp
    rfl

private theorem bk_blocks_row (a : Fin g) :
    ∑ b ∈ univ.erase a, Real.logb 2 (Fintype.card (((rtGI S).merge (blockOf S g hg)).D s(a, b))) =
      ∑ p : Fin S.m × Fin S.m, if blockOf S g hg p.1 = a ∧ blockOf S g hg p.2 ≠ a then
        Real.logb 2 (Fintype.card ((rtGI S).D s(p.1, p.2))) else 0 := by
  rw [Finset.sum_congr rfl fun b hb =>
    bk_logb_merged_pair S g hg a b (Finset.ne_of_mem_erase hb).symm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  by_cases h1 : blockOf S g hg p.1 = a
  · simp [h1, Finset.sum_ite_eq]
  · simp [h1]

private theorem bk_inner_sum_eq (c : Fin S.m) :
    ∑ c' : Fin S.m, (if c ≠ c' then Real.logb 2 (Fintype.card ((rtGI S).D s(c, c'))) else 0) =
      ∑ c' ∈ univ.erase c, Real.logb 2 (Fintype.card ((rtGI S).D s(c, c'))) := by
  rw [← Finset.sum_filter]
  congr 1
  ext c'
  simp [Finset.mem_erase, ne_comm]

private theorem bk_ite_le {P Q : Prop} [Decidable P] [Decidable Q] (hPQ : P → Q) (x : ℝ)
    (hx : 0 ≤ x) : (if P then x else 0) ≤ (if Q then x else 0) := by
  by_cases hP : P
  · exact le_of_eq (by rw [if_pos hP, if_pos (hPQ hP)])
  · rw [if_neg hP]
    split_ifs
    · exact hx
    · exact le_rfl

/-- The whole-sum bound over the merged pairs: `Σ_{a} Σ_{b ≠ a}` of merged logarithms is at most
the sum over ordered pairs of constraints (each block row with `b ≠ a`). -/
private theorem bk_pt_le (p : Fin S.m × Fin S.m) :
    ∑ a : Fin g, (if blockOf S g hg p.1 = a ∧ blockOf S g hg p.2 ≠ a then
        Real.logb 2 (Fintype.card ((rtGI S).D s(p.1, p.2))) else 0) ≤
      (if p.1 ≠ p.2 then Real.logb 2 (Fintype.card ((rtGI S).D s(p.1, p.2))) else 0) := by
  rw [Finset.sum_eq_single (blockOf S g hg p.1)]
  · by_cases h : blockOf S g hg p.2 ≠ blockOf S g hg p.1
    · have hne : p.1 ≠ p.2 := fun e => h (congrArg (blockOf S g hg) e.symm)
      have c1 : blockOf S g hg p.1 = blockOf S g hg p.1 ∧ blockOf S g hg p.2 ≠ blockOf S g hg p.1 :=
        ⟨rfl, h⟩
      exact le_of_eq (by rw [if_pos c1, if_pos hne])
    · rw [if_neg (fun h' => h h'.2)]
      split_ifs
      · exact bk_G_nonneg S _
      · exact le_rfl
  · intro b _ hb
    rw [if_neg (fun h' => hb h'.1.symm)]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem blocks_W (hS : S.Reduced) :
    ∑ a, ∑ b ∈ univ.erase a,
        Real.logb 2 (Fintype.card (((rtGI S).merge (blockOf S g hg)).D s(a, b))) ≤
      2 * S.totalWidth := by
  erw [Finset.sum_congr rfl fun a _ => bk_blocks_row S g hg a]
  erw [Finset.sum_comm]
  calc ∑ p : Fin S.m × Fin S.m, ∑ a : Fin g, (if blockOf S g hg p.1 = a ∧
          blockOf S g hg p.2 ≠ a then Real.logb 2 (Fintype.card ((rtGI S).D s(p.1, p.2))) else 0)
      ≤ ∑ p : Fin S.m × Fin S.m, (if p.1 ≠ p.2 then
          Real.logb 2 (Fintype.card ((rtGI S).D s(p.1, p.2))) else 0) :=
        Finset.sum_le_sum fun p _ => bk_pt_le S g hg p
    _ = ∑ c, ∑ b ∈ univ.erase c, Real.logb 2 (Fintype.card ((rtGI S).D s(c, b))) := by
        rw [Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun c _ => bk_inner_sum_eq S c
    _ ≤ 2 * S.totalWidth := sum_sum_logb_card_rtD_le S

theorem blocks_P (hS : S.Reduced) (a : Fin g) :
    ∑ b ∈ univ.erase a,
        Real.logb 2 (Fintype.card (((rtGI S).merge (blockOf S g hg)).D s(a, b))) ≤
      2 * tau S.totalWidth S.maxWidth g := by
  rw [bk_blocks_row S g hg a, Fintype.sum_prod_type]
  have hc : ∀ c : Fin S.m, ∑ c' : Fin S.m,
      (if blockOf S g hg c = a ∧ blockOf S g hg c' ≠ a then
        Real.logb 2 (Fintype.card ((rtGI S).D s(c, c'))) else 0) ≤
      (if blockOf S g hg c = a then 2 * S.cwidth c else 0) := by
    intro c
    by_cases h1 : blockOf S g hg c = a
    · rw [if_pos h1]
      calc ∑ c' : Fin S.m, (if blockOf S g hg c = a ∧ blockOf S g hg c' ≠ a then
              Real.logb 2 (Fintype.card ((rtGI S).D s(c, c'))) else 0)
          ≤ ∑ c' : Fin S.m, (if c ≠ c' then
              Real.logb 2 (Fintype.card ((rtGI S).D s(c, c'))) else 0) :=
            Finset.sum_le_sum fun c' _ =>
              bk_ite_le (fun h e => h.2 (by rw [← e]; exact h1))
                _ (bk_G_nonneg S _)
        _ = ∑ c' ∈ univ.erase c, Real.logb 2 (Fintype.card ((rtGI S).D s(c, c'))) :=
            bk_inner_sum_eq S c
        _ ≤ 2 * S.cwidth c := sum_logb_card_rtD_le S c
    · simp [h1]
  have hsum_eq : ∑ c : Fin S.m, (if blockOf S g hg c = a then 2 * S.cwidth c else 0) =
      2 * ∑ c ∈ univ.filter (fun c => blockOf S g hg c = a), S.cwidth c := by
    rw [Finset.mul_sum, Finset.sum_filter]
  refine le_trans (Finset.sum_le_sum fun c _ => hc c) ?_
  rw [hsum_eq]
  exact mul_le_mul_of_nonneg_left (sum_cwidth_block_le S g hg hS a) (by norm_num)

/-! ### Internal widths of a block -/

private theorem bk_zip_fst_inj {α : Type} : ∀ (L : List α), L.Nodup →
    ∀ p ∈ L.zip L.tail, ∀ q ∈ L.zip L.tail, p.1 = q.1 → p = q
  | [], _ => by simp
  | [_], _ => by simp
  | a :: b :: M, h => by
    have hnot : a ∉ b :: M := (List.nodup_cons.mp h).1
    have ih := bk_zip_fst_inj (b :: M) (List.nodup_cons.mp h).2
    simp only [List.tail_cons] at ih
    intro p hp q hq hpq
    simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons] at hp hq
    rcases hp with rfl | hp <;> rcases hq with rfl | hq
    · rfl
    · exfalso
      have h1 := (List.of_mem_zip hq).1
      simp only at hpq
      exact hnot (by rw [hpq]; exact h1)
    · exfalso
      have h1 := (List.of_mem_zip hp).1
      simp only at hpq
      exact hnot (by rw [← hpq]; exact h1)
    · exact ih p hp q hq hpq

private theorem bk_cons_nodup (x : Fin S.n) : (cons S x).Nodup :=
  (List.nodup_finRange S.m).filter _

private theorem bk_mem_cons (x : Fin S.n) (c : Fin S.m) : c ∈ cons S x ↔ x ∈ S.scope c := by
  simp [cons]

private theorem bk_links_fst_inj (x : Fin S.n) {p q : Fin S.m × Fin S.m}
    (hp : p ∈ links S x) (hq : q ∈ links S x) (h : p.1 = q.1) : p = q :=
  bk_zip_fst_inj (cons S x) (bk_cons_nodup S x) p hp q hq h

private theorem bk_links_mem (x : Fin S.n) {p : Fin S.m × Fin S.m} (h : p ∈ links S x) :
    x ∈ S.scope p.1 := by
  have h' := h
  unfold links at h'
  exact (bk_mem_cons S x p.1).mp (List.of_mem_zip h').1

private theorem bk_card_rtD (e : Sym2 (rtGI S).ι) :
    Fintype.card ((rtGI S).D e) = ∏ x ∈ univ.filter (fun x => Linked S e x), S.dom x := by
  simp only [rtGI]
  erw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  exact (Finset.prod_subtype _ (fun x => by simp) _).symm

private theorem bk_logb_rtD (e : Sym2 (rtGI S).ι) :
    Real.logb 2 (Fintype.card ((rtGI S).D e)) =
      ∑ x, if Linked S e x then S.width x else 0 := by
  rw [bk_card_rtD, Nat.cast_prod, Real.logb_prod, ← Finset.sum_filter]
  all_goals first
    | rfl
    | (intro x _; exact_mod_cast (S.dom_pos x).ne')

private theorem bk_card_link_le (A : Fin g) (x : Fin S.n) :
    (univ.filter (fun e : (rtGI S).inner (blockOf S g hg) A => Linked S e.1.1 x)).card ≤
      (univ.filter (fun c : Fin S.m => blockOf S g hg c = A ∧ x ∈ S.scope c)).card := by
  rcases (univ.filter (fun e : (rtGI S).inner (blockOf S g hg) A =>
      Linked S e.1.1 x)).eq_empty_or_nonempty with hs | ⟨e0, he0⟩
  · rw [hs, Finset.card_empty]
    exact Nat.zero_le _
  · obtain ⟨p0, -, -⟩ := (Finset.mem_filter.mp he0).2
    refine Finset.card_le_card_of_injOn
      (fun e => if h : Linked S e.1.1 x then (Classical.choose h).1 else p0.1) ?_ ?_
    · intro e he
      have hl := (Finset.mem_filter.mp he).2
      have hmem := Classical.choose_spec hl
      have hmap : Sym2.map (blockOf S g hg) s((Classical.choose hl).1, (Classical.choose hl).2)
          = s(A, A) := by
        rw [hmem.2]
        exact e.2
      rw [Sym2.map_mk, Sym2.eq_iff] at hmap
      have hA : blockOf S g hg (Classical.choose hl).1 = A :=
        hmap.elim (fun h => h.1) (fun h => h.1)
      show (if h : Linked S e.1.1 x then (Classical.choose h).1 else p0.1) ∈ _
      rw [dif_pos hl]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA, bk_links_mem S x hmem.1⟩
    · intro e1 he1 e2 he2 heq
      have h1 := (Finset.mem_filter.mp he1).2
      have h2 := (Finset.mem_filter.mp he2).2
      have heq' : (Classical.choose h1).1 = (Classical.choose h2).1 := by
        dsimp only at heq
        rw [dif_pos h1, dif_pos h2] at heq
        exact heq
      have s1 := Classical.choose_spec h1
      have s2 := Classical.choose_spec h2
      have hp := bk_links_fst_inj S x s1.1 s2.1 heq'
      exact Subtype.ext (Subtype.ext (by rw [← s1.2, ← s2.2, hp]))

private theorem bk_inner_le (A : Fin g) :
    ∑ e : (rtGI S).inner (blockOf S g hg) A, Real.logb 2 (Fintype.card ((rtGI S).D e.1.1)) ≤
      ∑ c ∈ univ.filter (fun c => blockOf S g hg c = A), S.cwidth c := by
  simp only [bk_logb_rtD]
  rw [Finset.sum_comm]
  have hx : ∀ x : Fin S.n,
      ∑ e : (rtGI S).inner (blockOf S g hg) A, (if Linked S e.1.1 x then S.width x else 0) ≤
        ∑ c : Fin S.m, (if blockOf S g hg c = A ∧ x ∈ S.scope c then S.width x else 0) := by
    intro x
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_filter,
      Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (bk_card_link_le S g hg A x))
      (bk_wd_nonneg S x)
  refine le_trans (Finset.sum_le_sum fun x _ => hx x) (le_of_eq ?_)
  rw [Finset.sum_comm, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro c _
  by_cases h : blockOf S g hg c = A
  · simp [h, Shape.cwidth, Finset.sum_ite_mem]
  · simp [h]

theorem bk_innerAsg_card_le (hS : S.Reduced) (A : Fin g) :
    Fintype.card ((rtGI S).InnerAsg (blockOf S g hg) A) ≤
      ⌈(2 : ℝ) ^ tau S.totalWidth S.maxWidth g⌉₊ := by
  erw [GI.card_innerAsg (rtGI S) (blockOf S g hg) A]
  have hpos : 0 < ∏ e : (rtGI S).inner (blockOf S g hg) A, Fintype.card ((rtGI S).D e.1.1) :=
    Finset.prod_pos fun e _ => bk_rtD_pos S _
  have hposR : (0 : ℝ) < ((∏ e : (rtGI S).inner (blockOf S g hg) A,
      Fintype.card ((rtGI S).D e.1.1) : ℕ) : ℝ) := by
    exact_mod_cast hpos
  have hlog : Real.logb 2 ((∏ e : (rtGI S).inner (blockOf S g hg) A,
      Fintype.card ((rtGI S).D e.1.1) : ℕ) : ℝ) =
      ∑ e : (rtGI S).inner (blockOf S g hg) A, Real.logb 2 (Fintype.card ((rtGI S).D e.1.1)) := by
    rw [Nat.cast_prod, Real.logb_prod]
    all_goals first
      | rfl
      | (intro e _; exact_mod_cast (bk_rtD_pos S _).ne')
  have hbound := (bk_inner_le S g hg A).trans (sum_cwidth_block_le S g hg hS A)
  have hle : ((∏ e : (rtGI S).inner (blockOf S g hg) A,
      Fintype.card ((rtGI S).D e.1.1) : ℕ) : ℝ) ≤ (2 : ℝ) ^ tau S.totalWidth S.maxWidth g :=
    (Real.logb_le_iff_le_rpow (by norm_num) hposR).mp (by rw [hlog]; exact hbound)
  exact Nat.cast_le.mp (hle.trans (Nat.le_ceil _))

theorem blocks_FCost (hS : S.Reduced) :
    ((rtGI S).merge (blockOf S g hg)).FCost (t2 S.totalWidth S.maxWidth g S.m) := by
  intro A z
  have hB : ∀ c, S.cwidth c ≤ S.maxWidth := bk_cw_le_max S
  have h1 := GI.cost_merge_F (rtGI S) (blockOf S g hg) (FCost_rtGI S S.maxWidth hB) A z
  refine OCost.mono h1 ?_
  have hI := bk_innerAsg_card_le S g hg hS A
  have hM : @Fintype.card {a : (rtGI S).ι // blockOf S g hg a = A}
      (@Subtype.fintype (rtGI S).ι (fun a => blockOf S g hg a = A)
        (fun a => instDecidableEqFin g (blockOf S g hg a) A) (rtGI S).fι) ≤ S.m :=
    (@Fintype.card_subtype_le (rtGI S).ι (rtGI S).fι (fun a => blockOf S g hg a = A)
      (@Subtype.fintype (rtGI S).ι (fun a => blockOf S g hg a = A)
        (fun a => instDecidableEqFin g (blockOf S g hg a) A) (rtGI S).fι)).trans
      (le_of_eq (Fintype.card_fin S.m))
  unfold t2
  have h2 := Nat.mul_le_mul hI
    (Nat.add_le_add_right (Nat.mul_le_mul_right (t1 S.maxWidth + 1) hM) 2)
  exact Nat.add_le_add_right h2 1

end RingCSP.Rcsp.RT
