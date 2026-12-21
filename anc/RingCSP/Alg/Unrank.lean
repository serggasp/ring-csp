module

public import RingCSP.Alg.CombDefs

@[expose] public section

namespace RingCSP.Alg

open RingCSP.Rcsp.Cross

/-! ### Helpers on lists -/

/-- Number of nonzero entries of a list. -/
private def Unrank_nz : List ℕ → ℕ
  | [] => 0
  | a :: L => (if a = 0 then 0 else 1) + Unrank_nz L

private def Unrank_good (L : List ℕ) (i h : ℕ) : Prop :=
  L.length = i ∧ (∀ x ∈ L, x < 4) ∧ Unrank_nz L ≤ h

private theorem Unrank_cntW_pos (i h : ℕ) : 0 < cntW i h := by
  induction i generalizing h with
  | zero => simp [cntW]
  | succ i ih => cases h with
    | zero => simp [cntW]
    | succ h => simp only [cntW]; have := ih (h + 1); omega

private theorem Unrank_nz_replicate (n : ℕ) : Unrank_nz (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, Unrank_nz, ih]

private theorem Unrank_eq_replicate (L : List ℕ) (h : Unrank_nz L = 0) :
    L = List.replicate L.length 0 := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    simp only [Unrank_nz] at h
    have ha : a = 0 := by by_contra hne; simp [hne] at h
    subst ha
    simp only [ite_true, zero_add] at h
    simp [List.replicate_succ, ← ih h]

private theorem Unrank_good_unrankL (i h ℓ : ℕ) (hℓ : ℓ < cntW i h) :
    Unrank_good (unrankL i h ℓ) i h := by
  induction i generalizing h ℓ with
  | zero => simp [unrankL, Unrank_good, Unrank_nz]
  | succ i ih =>
    cases h with
    | zero =>
      refine ⟨by simp [unrankL], ?_, ?_⟩
      · intro x hx; simp [unrankL] at hx; omega
      · simp [unrankL, Unrank_nz_replicate]
    | succ h =>
      simp only [cntW] at hℓ
      simp only [unrankL]
      split_ifs with hc
      · obtain ⟨h1, h2, h3⟩ := ih (h + 1) ℓ hc
        refine ⟨by simp [h1], ?_, ?_⟩
        · intro x hx; simp at hx; rcases hx with hx | hx
          · omega
          · exact h2 x hx
        · simp [Unrank_nz, h3]
      · have hd := Unrank_cntW_pos i h
        have hq : (ℓ - cntW i (h + 1)) / cntW i h < 3 := by
          rw [Nat.div_lt_iff_lt_mul hd]; omega
        obtain ⟨h1, h2, h3⟩ := ih h ((ℓ - cntW i (h + 1)) % cntW i h) (Nat.mod_lt _ hd)
        refine ⟨by simp [h1], ?_, ?_⟩
        · intro x hx; simp at hx; rcases hx with hx | hx
          · omega
          · exact h2 x hx
        · simp only [Unrank_nz]; split_ifs <;> omega

private theorem Unrank_unrankL_inj (i h ℓ ℓ' : ℕ) (hℓ : ℓ < cntW i h) (hℓ' : ℓ' < cntW i h)
    (he : unrankL i h ℓ = unrankL i h ℓ') : ℓ = ℓ' := by
  induction i generalizing h ℓ ℓ' with
  | zero => simp [cntW] at hℓ hℓ'; omega
  | succ i ih =>
    cases h with
    | zero => simp [cntW] at hℓ hℓ'; omega
    | succ h =>
      simp only [cntW] at hℓ hℓ'
      simp only [unrankL] at he
      have hd := Unrank_cntW_pos i h
      split_ifs at he with hc hc'
      · exact ih _ _ _ hc hc' (List.cons_injective he)
      · have := (List.cons_eq_cons.mp he).1; exact absurd this.symm (by rw [Nat.add_comm]; exact Nat.succ_ne_zero _)
      · have := (List.cons_eq_cons.mp he).1; simp at this
      · obtain ⟨hq, ht⟩ := List.cons_eq_cons.mp he
        have hm := ih _ _ _ (Nat.mod_lt _ hd) (Nat.mod_lt _ hd) ht
        have e1 := Nat.div_add_mod (ℓ - cntW i (h + 1)) (cntW i h)
        have e2 := Nat.div_add_mod (ℓ' - cntW i (h + 1)) (cntW i h)
        have hq' : (ℓ - cntW i (h + 1)) / cntW i h = (ℓ' - cntW i (h + 1)) / cntW i h := by
          omega
        rw [hq', hm] at e1
        omega

private theorem Unrank_unrankL_surj (i h : ℕ) (L : List ℕ) (hL : Unrank_good L i h) :
    ∃ ℓ < cntW i h, unrankL i h ℓ = L := by
  induction i generalizing h L with
  | zero =>
    obtain ⟨h1, -, -⟩ := hL
    exact ⟨0, by simp [cntW], by simp [unrankL, List.length_eq_zero_iff.mp h1]⟩
  | succ i ih =>
    obtain ⟨h1, h2, h3⟩ := hL
    obtain ⟨a, L', rfl⟩ : ∃ a L', L = a :: L' := by
      cases L with
      | nil => simp at h1
      | cons a L' => exact ⟨a, L', rfl⟩
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h1
    cases h with
    | zero =>
      refine ⟨0, by simp [cntW], ?_⟩
      have := Unrank_eq_replicate (a :: L') (by omega)
      rw [this]; simp [unrankL, h1]
    | succ h =>
      have ha4 : a < 4 := h2 a (by simp)
      have h2' : ∀ x ∈ L', x < 4 := fun x hx => h2 x (by simp [hx])
      simp only [Unrank_nz] at h3
      have hd := Unrank_cntW_pos i h
      by_cases ha : a = 0
      · subst ha
        obtain ⟨ℓ, hℓ, he⟩ := ih (h + 1) L' ⟨h1, h2', by simpa using h3⟩
        refine ⟨ℓ, by simp only [cntW]; omega, ?_⟩
        simp [unrankL, hℓ, he]
      · simp only [ha, ite_false] at h3
        obtain ⟨m, hm, he⟩ := ih h L' ⟨h1, h2', by omega⟩
        refine ⟨cntW i (h + 1) + (cntW i h * (a - 1) + m), ?_, ?_⟩
        · simp only [cntW]
          have : cntW i h * (a - 1) ≤ cntW i h * 2 := Nat.mul_le_mul_left _ (by omega)
          omega
        · simp only [unrankL]
          have hn : ¬ (cntW i (h + 1) + (cntW i h * (a - 1) + m) < cntW i (h + 1)) := by omega
          simp only [hn, ↓reduceIte]
          rw [Nat.add_sub_cancel_left, Nat.mul_add_div hd,
            Nat.mul_add_mod, Nat.div_eq_of_lt hm, Nat.mod_eq_of_lt hm, he]
          congr 1; omega

private theorem Unrank_card_nz (L : List ℕ) (n : ℕ) (hL : L.length = n) :
    (Finset.univ.filter fun i : Fin n => L.getD i 0 ≠ 0).card = Unrank_nz L := by
  rw [Finset.card_filter]
  induction L generalizing n with
  | nil => subst hL; simp [Unrank_nz]
  | cons a L ih =>
    subst hL
    rw [List.length_cons, Fin.sum_univ_succ]
    simp only [Fin.val_zero, List.getD_cons_zero, Fin.val_succ, List.getD_cons_succ, Unrank_nz]
    rw [ih L.length rfl]
    split_ifs <;> simp_all

private theorem Unrank_ext (L L' : List ℕ) (n : ℕ) (hL : L.length = n) (hL' : L'.length = n)
    (h : ∀ i < n, L.getD i 0 = L'.getD i 0) : L = L' := by
  apply List.ext_getElem (hL.trans hL'.symm)
  intro k h1 h2
  have := h k (hL ▸ h1)
  rwa [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at this

private theorem Unrank_getD_lt (L : List ℕ) (hL : ∀ x ∈ L, x < 4) (i : ℕ) : L.getD i 0 < 4 := by
  rcases lt_or_ge i L.length with hi | hi
  · rw [List.getD_eq_getElem _ _ hi]; exact hL _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ hi]; omega

private def Unrank_rowIdx : RL → ℕ
  | .s => 0
  | .c00 => 1
  | .c11 => 2
  | .c10 => 3

private def Unrank_colIdx : CL → ℕ
  | .e => 0
  | .c11 => 1
  | .c01 => 2
  | .c10 => 3

private theorem Unrank_letterRow_rowIdx (r : RL) : letterRow (Unrank_rowIdx r) = r := by
  cases r <;> rfl

private theorem Unrank_letterCol_colIdx (r : CL) : letterCol (Unrank_colIdx r) = r := by
  cases r <;> rfl

private theorem Unrank_rowIdx_lt (r : RL) : Unrank_rowIdx r < 4 := by
  cases r <;> simp [Unrank_rowIdx]

private theorem Unrank_colIdx_lt (r : CL) : Unrank_colIdx r < 4 := by
  cases r <;> simp [Unrank_colIdx]

private theorem Unrank_letterRow_s (x : ℕ) (hx : x < 4) : letterRow x = RL.s ↔ x = 0 := by
  interval_cases x <;> simp [letterRow]

private theorem Unrank_letterCol_e (x : ℕ) (hx : x < 4) : letterCol x = CL.e ↔ x = 0 := by
  interval_cases x <;> simp [letterCol]

private theorem Unrank_letterRow_inj (x y : ℕ) (hx : x < 4) (hy : y < 4)
    (h : letterRow x = letterRow y) : x = y := by
  interval_cases x <;> interval_cases y <;> simp_all [letterRow]

private theorem Unrank_letterCol_inj (x y : ℕ) (hx : x < 4) (hy : y < 4)
    (h : letterCol x = letterCol y) : x = y := by
  interval_cases x <;> interval_cases y <;> simp_all [letterCol]

/-- Membership in `Lrow` through the list. -/
private theorem Unrank_memRow (lam : ℕ) (L : List ℕ) (hL : L.length = lam) (h4 : ∀ x ∈ L, x < 4) :
    (fun i : Fin lam => letterRow (L.getD i 0)) ∈ Lrow lam ↔ 2 * Unrank_nz L ≤ lam := by
  rw [Lrow, Finset.mem_filter, ← Unrank_card_nz L lam hL]
  simp only [Finset.mem_univ, true_and]
  rw [Finset.filter_congr (q := fun i : Fin lam => L.getD i 0 ≠ 0)]
  intro i _
  rw [Ne, Ne, Unrank_letterRow_s _ (Unrank_getD_lt L h4 i)]

private theorem Unrank_memCol (lam : ℕ) (L : List ℕ) (hL : L.length = lam) (h4 : ∀ x ∈ L, x < 4) :
    (fun i : Fin lam => letterCol (L.getD i 0)) ∈ Lcol lam ↔ 2 * Unrank_nz L < lam := by
  rw [Lcol, Finset.mem_filter, ← Unrank_card_nz L lam hL]
  simp only [Finset.mem_univ, true_and]
  rw [Finset.filter_congr (q := fun i : Fin lam => L.getD i 0 ≠ 0)]
  intro i _
  rw [Ne, Ne, Unrank_letterCol_e _ (Unrank_getD_lt L h4 i)]

private theorem Unrank_getD_ofFn {n : ℕ} (f : Fin n → ℕ) (i : Fin n) :
    (List.ofFn f).getD i 0 = f i := by
  rw [List.getD_eq_getElem _ _ (by simp)]; simp

private theorem Unrank_row_mem (lam ℓ : ℕ) (hℓ : ℓ < cntRow lam) :
    (fun i : Fin lam => unrankRow lam ℓ i) ∈ Lrow lam := by
  obtain ⟨h1, h2, h3⟩ := Unrank_good_unrankL lam (lam / 2) ℓ hℓ
  show (fun i : Fin lam => letterRow ((unrankL lam (lam / 2) ℓ).getD i 0)) ∈ Lrow lam
  rw [Unrank_memRow lam _ h1 h2]; omega

private theorem Unrank_col_mem (lam ℓ : ℕ) (hℓ : ℓ < cntCol lam) :
    (fun i : Fin lam => unrankCol lam ℓ i) ∈ Lcol lam := by
  unfold cntCol at hℓ
  split_ifs at hℓ with h0
  · omega
  obtain ⟨h1, h2, h3⟩ := Unrank_good_unrankL lam ((lam - 1) / 2) ℓ hℓ
  show (fun i : Fin lam => letterCol ((unrankL lam ((lam - 1) / 2) ℓ).getD i 0)) ∈ Lcol lam
  rw [Unrank_memCol lam _ h1 h2]; omega

private theorem Unrank_row_inj (lam ℓ ℓ' : ℕ) (hℓ : ℓ < cntRow lam) (hℓ' : ℓ' < cntRow lam)
    (h : ∀ i < lam, unrankRow lam ℓ i = unrankRow lam ℓ' i) : ℓ = ℓ' := by
  obtain ⟨h1, h2, -⟩ := Unrank_good_unrankL lam (lam / 2) ℓ hℓ
  obtain ⟨h1', h2', -⟩ := Unrank_good_unrankL lam (lam / 2) ℓ' hℓ'
  refine Unrank_unrankL_inj _ _ _ _ hℓ hℓ' (Unrank_ext _ _ lam h1 h1' fun i hi => ?_)
  exact Unrank_letterRow_inj _ _ (Unrank_getD_lt _ h2 i) (Unrank_getD_lt _ h2' i) (h i hi)

private theorem Unrank_col_inj (lam ℓ ℓ' : ℕ) (hℓ : ℓ < cntCol lam) (hℓ' : ℓ' < cntCol lam)
    (h : ∀ i < lam, unrankCol lam ℓ i = unrankCol lam ℓ' i) : ℓ = ℓ' := by
  unfold cntCol at hℓ hℓ'
  split_ifs at hℓ hℓ' with h0
  · omega
  obtain ⟨h1, h2, -⟩ := Unrank_good_unrankL lam ((lam - 1) / 2) ℓ hℓ
  obtain ⟨h1', h2', -⟩ := Unrank_good_unrankL lam ((lam - 1) / 2) ℓ' hℓ'
  refine Unrank_unrankL_inj _ _ _ _ hℓ hℓ' (Unrank_ext _ _ lam h1 h1' fun i hi => ?_)
  exact Unrank_letterCol_inj _ _ (Unrank_getD_lt _ h2 i) (Unrank_getD_lt _ h2' i) (h i hi)

private theorem Unrank_row_surj (lam : ℕ) (ω : Fin lam → RL) (hω : ω ∈ Lrow lam) :
    ∃ ℓ < cntRow lam, (fun i : Fin lam => unrankRow lam ℓ i) = ω := by
  set L := List.ofFn fun i => Unrank_rowIdx (ω i) with hLdef
  have hL : L.length = lam := by simp [L]
  have h4 : ∀ x ∈ L, x < 4 := by
    intro x hx; simp only [L, List.mem_ofFn] at hx
    obtain ⟨i, rfl⟩ := hx; exact Unrank_rowIdx_lt _
  have hfun : (fun i : Fin lam => letterRow (L.getD i 0)) = ω := by
    funext i; rw [hLdef, Unrank_getD_ofFn, Unrank_letterRow_rowIdx]
  have hm := (Unrank_memRow lam L hL h4).mp (hfun ▸ hω)
  obtain ⟨ℓ, hℓ, he⟩ := Unrank_unrankL_surj lam (lam / 2) L ⟨hL, h4, by omega⟩
  refine ⟨ℓ, hℓ, ?_⟩
  rw [← hfun]; funext i; simp only [unrankRow, he]

private theorem Unrank_col_surj (lam : ℕ) (ω : Fin lam → CL) (hω : ω ∈ Lcol lam) :
    ∃ ℓ < cntCol lam, (fun i : Fin lam => unrankCol lam ℓ i) = ω := by
  set L := List.ofFn fun i => Unrank_colIdx (ω i) with hLdef
  have hL : L.length = lam := by simp [L]
  have h4 : ∀ x ∈ L, x < 4 := by
    intro x hx; simp only [L, List.mem_ofFn] at hx
    obtain ⟨i, rfl⟩ := hx; exact Unrank_colIdx_lt _
  have hfun : (fun i : Fin lam => letterCol (L.getD i 0)) = ω := by
    funext i; rw [hLdef, Unrank_getD_ofFn, Unrank_letterCol_colIdx]
  have hm := (Unrank_memCol lam L hL h4).mp (hfun ▸ hω)
  have h0 : lam ≠ 0 := by omega
  obtain ⟨ℓ, hℓ, he⟩ := Unrank_unrankL_surj lam ((lam - 1) / 2) L ⟨hL, h4, by omega⟩
  refine ⟨ℓ, by simp only [cntCol, h0, ↓reduceIte]; exact hℓ, ?_⟩
  rw [← hfun]; funext i; simp only [unrankCol, he]

theorem cntW_eq (i h : ℕ) : cntW i h = ∑ t ∈ Finset.range (h + 1), i.choose t * 3 ^ t := by
  induction i generalizing h with
  | zero => simp [cntW, Finset.sum_range_succ']
  | succ i ih =>
    cases h with
    | zero => simp [cntW]
    | succ h =>
      rw [cntW, ih, ih, Finset.sum_range_succ' (fun t => (i + 1).choose t * 3 ^ t),
        Finset.sum_range_succ' (fun t => i.choose t * 3 ^ t)]
      simp only [Nat.choose_succ_succ, add_mul, Finset.sum_add_distrib, Finset.mul_sum, pow_succ,
        Nat.choose_zero_right, Nat.succ_eq_add_one]
      have : ∑ x ∈ Finset.range (h + 1), 3 * (i.choose x * 3 ^ x) =
          ∑ x ∈ Finset.range (h + 1), i.choose x * (3 ^ x * 3) :=
        Finset.sum_congr rfl fun x _ => by ring
      rw [this]; ring

theorem card_Lrow_eq (lam : ℕ) : (Lrow lam).card = cntRow lam := by
  rw [cntRow, ← Finset.card_range (cntW lam (lam / 2))]
  symm
  refine Finset.card_nbij (fun ℓ => fun i : Fin lam => unrankRow lam ℓ i) ?_ ?_ ?_
  · intro ℓ hℓ; exact Unrank_row_mem lam ℓ (Finset.mem_range.mp hℓ)
  · intro a ha b hb he
    exact Unrank_row_inj lam a b (Finset.mem_range.mp ha) (Finset.mem_range.mp hb)
      fun i hi => congrFun he ⟨i, hi⟩
  · intro ω hω
    obtain ⟨ℓ, hℓ, he⟩ := Unrank_row_surj lam ω hω
    exact ⟨ℓ, Finset.mem_range.mpr hℓ, he⟩

theorem card_Lcol_eq (lam : ℕ) : (Lcol lam).card = cntCol lam := by
  rw [← Finset.card_range (cntCol lam)]
  symm
  refine Finset.card_nbij (fun ℓ => fun i : Fin lam => unrankCol lam ℓ i) ?_ ?_ ?_
  · intro ℓ hℓ; exact Unrank_col_mem lam ℓ (Finset.mem_range.mp hℓ)
  · intro a ha b hb he
    exact Unrank_col_inj lam a b (Finset.mem_range.mp ha) (Finset.mem_range.mp hb)
      fun i hi => congrFun he ⟨i, hi⟩
  · intro ω hω
    obtain ⟨ℓ, hℓ, he⟩ := Unrank_col_surj lam ω hω
    exact ⟨ℓ, Finset.mem_range.mpr hℓ, he⟩

theorem unrankRow_mem (lam ℓ : ℕ) (hℓ : ℓ < cntRow lam) :
    (fun i : Fin lam => unrankRow lam ℓ i) ∈ Lrow lam := by
  exact Unrank_row_mem lam ℓ hℓ

theorem unrankCol_mem (lam ℓ : ℕ) (hℓ : ℓ < cntCol lam) :
    (fun i : Fin lam => unrankCol lam ℓ i) ∈ Lcol lam := by
  exact Unrank_col_mem lam ℓ hℓ

theorem unrankRow_inj (lam ℓ ℓ' : ℕ) (hℓ : ℓ < cntRow lam) (hℓ' : ℓ' < cntRow lam)
    (h : ∀ i < lam, unrankRow lam ℓ i = unrankRow lam ℓ' i) : ℓ = ℓ' := by
  exact Unrank_row_inj lam ℓ ℓ' hℓ hℓ' h

theorem unrankCol_inj (lam ℓ ℓ' : ℕ) (hℓ : ℓ < cntCol lam) (hℓ' : ℓ' < cntCol lam)
    (h : ∀ i < lam, unrankCol lam ℓ i = unrankCol lam ℓ' i) : ℓ = ℓ' := by
  exact Unrank_col_inj lam ℓ ℓ' hℓ hℓ' h

theorem sum_unrankRow {M : Type} [AddCommMonoid M] (lam : ℕ) (f : (Fin lam → RL) → M) :
    ∑ ℓ ∈ Finset.range (cntRow lam), f (fun i => unrankRow lam ℓ i) = ∑ ω ∈ Lrow lam, f ω := by
  refine Finset.sum_nbij (fun ℓ => fun i : Fin lam => unrankRow lam ℓ i) ?_ ?_ ?_ fun _ _ => rfl
  · intro ℓ hℓ; exact Unrank_row_mem lam ℓ (Finset.mem_range.mp hℓ)
  · intro a ha b hb he
    exact Unrank_row_inj lam a b (Finset.mem_range.mp ha) (Finset.mem_range.mp hb)
      fun i hi => congrFun he ⟨i, hi⟩
  · intro ω hω
    obtain ⟨ℓ, hℓ, he⟩ := Unrank_row_surj lam ω hω
    exact ⟨ℓ, Finset.mem_range.mpr hℓ, he⟩

theorem sum_unrankCol {M : Type} [AddCommMonoid M] (lam : ℕ) (f : (Fin lam → CL) → M) :
    ∑ ℓ ∈ Finset.range (cntCol lam), f (fun i => unrankCol lam ℓ i) = ∑ ω ∈ Lcol lam, f ω := by
  refine Finset.sum_nbij (fun ℓ => fun i : Fin lam => unrankCol lam ℓ i) ?_ ?_ ?_ fun _ _ => rfl
  · intro ℓ hℓ; exact Unrank_col_mem lam ℓ (Finset.mem_range.mp hℓ)
  · intro a ha b hb he
    exact Unrank_col_inj lam a b (Finset.mem_range.mp ha) (Finset.mem_range.mp hb)
      fun i hi => congrFun he ⟨i, hi⟩
  · intro ω hω
    obtain ⟨ℓ, hℓ, he⟩ := Unrank_col_surj lam ω hω
    exact ⟨ℓ, Finset.mem_range.mpr hℓ, he⟩

end RingCSP.Alg
