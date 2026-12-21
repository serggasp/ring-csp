module

public import RingCSP.Alg.CombDefs
public import RingCSP.Rcsp.AmpDefs

@[expose] public section

namespace RingCSP.Alg

open RingCSP.Rcsp RingCSP.Rcsp.Cross

private lemma sdp_list_sum_range (n : ℕ) (f : ℕ → ℤ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  rfl

private lemma sdp_list_prod_range (n : ℕ) (f : ℕ → ℤ) :
    ((List.range n).map f).prod = ∏ i ∈ Finset.range n, f i := by
  rfl

theorem subsetDP_length (a b : ℕ → ℤ) (i : ℕ) : (subsetDP a b i).length = i + 1 := by
  induction i with
  | zero => rfl
  | succ i _ => simp [subsetDP]

private lemma sdp_getD_eq_zero (a b : ℕ → ℤ) (j h : ℕ) (hjh : j < h) :
    (subsetDP a b j).getD h 0 = 0 := by
  rw [List.getD_eq_default _ _ (by rw [subsetDP_length]; omega)]

private lemma sdp_rhs_zero (a b : ℕ → ℤ) (i h : ℕ) (hh : i < h) :
    ∑ S ∈ (Finset.range i).powerset.filter (fun S => S.card = h),
        (∏ j ∈ S, a j) * ∏ j ∈ Finset.range i \ S, b j = 0 := by
  apply Finset.sum_eq_zero
  intro S hS
  rw [Finset.mem_filter, Finset.mem_powerset] at hS
  have hc := Finset.card_le_card hS.1
  rw [Finset.card_range] at hc
  exact absurd hS.2 (by omega)

private lemma sdp_getD_succ (a b : ℕ → ℤ) (i h : ℕ) :
    (subsetDP a b (i + 1)).getD h 0 =
      (subsetDP a b i).getD h 0 * b i +
        (if h = 0 then 0 else (subsetDP a b i).getD (h - 1) 0 * a i) := by
  by_cases hh : h < i + 2
  · simp [subsetDP, List.getD_eq_getElem?_getD, hh]
  · rw [sdp_getD_eq_zero a b i h (by omega), sdp_getD_eq_zero a b (i + 1) h (by omega),
      sdp_getD_eq_zero a b i (h - 1) (by omega)]
    simp

/-- The splitting identity for the powerset of `range (i+1)`, by membership of `i`. -/
private lemma sdp_rhs_succ (a b : ℕ → ℤ) (i h : ℕ) :
    ∑ S ∈ (Finset.range (i + 1)).powerset.filter (fun S => S.card = h),
        (∏ j ∈ S, a j) * ∏ j ∈ Finset.range (i + 1) \ S, b j =
      (∑ S ∈ (Finset.range i).powerset.filter (fun S => S.card = h),
          (∏ j ∈ S, a j) * ∏ j ∈ Finset.range i \ S, b j) * b i +
        (if h = 0 then 0 else
          ∑ S ∈ (Finset.range i).powerset.filter (fun S => S.card = h - 1),
            (∏ j ∈ S, a j) * ∏ j ∈ Finset.range i \ S, b j) * a i := by
  rw [Finset.range_add_one]
  simp only [Finset.sum_filter]
  rw [Finset.sum_powerset_insert Finset.notMem_range_self]
  have e1 : ∀ T ∈ (Finset.range i).powerset,
      (if (T).card = h then
          (∏ j ∈ T, a j) * ∏ j ∈ insert i (Finset.range i) \ T, b j else 0) =
        (if T.card = h then (∏ j ∈ T, a j) * ∏ j ∈ Finset.range i \ T, b j else 0) * b i := by
    intro T hT
    have hTs : T ⊆ Finset.range i := Finset.mem_powerset.mp hT
    have hiT : i ∉ T := fun h' => by
      have := hTs h'
      simp at this
    have hset : insert i (Finset.range i) \ T = insert i (Finset.range i \ T) := by
      ext x
      by_cases hx : x = i
      · subst hx
        simp [hiT]
      · simp [hx]
    rw [hset, Finset.prod_insert (by simp [hiT])]
    split_ifs <;> ring
  have e2 : ∀ T ∈ (Finset.range i).powerset,
      (if (insert i T).card = h then
          (∏ j ∈ insert i T, a j) * ∏ j ∈ insert i (Finset.range i) \ insert i T, b j else 0) =
        (if h = 0 then 0 else
          (if T.card = h - 1 then (∏ j ∈ T, a j) * ∏ j ∈ Finset.range i \ T, b j else 0) * a i) := by
    intro T hT
    have hTs : T ⊆ Finset.range i := Finset.mem_powerset.mp hT
    have hiT : i ∉ T := fun h' => by
      have := hTs h'
      simp at this
    have hset : insert i (Finset.range i) \ insert i T = Finset.range i \ T := by
      ext x
      by_cases hx : x = i
      · subst hx
        simp [hiT]
      · simp [hx]
    have hcard : (insert i T).card = T.card + 1 := Finset.card_insert_of_notMem hiT
    rw [hset, Finset.prod_insert hiT, hcard]
    by_cases hh : h = 0
    · subst hh
      simp
    · rw [if_neg hh]
      by_cases hc : T.card = h - 1
      · have hc' : T.card + 1 = h := by omega
        rw [if_pos hc', if_pos hc]
        ring
      · have hc' : ¬ T.card + 1 = h := by omega
        rw [if_neg hc', if_neg hc]
        simp
  rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2]
  by_cases hh : h = 0
  · simp [hh]
  · simp only [hh, if_false, Finset.sum_mul]

theorem subsetDP_getD (a b : ℕ → ℤ) (i h : ℕ) :
    (subsetDP a b i).getD h 0 =
      ∑ S ∈ (Finset.range i).powerset.filter (fun S => S.card = h),
        (∏ j ∈ S, a j) * ∏ j ∈ Finset.range i \ S, b j := by
  induction i generalizing h with
  | zero =>
    rcases Nat.eq_zero_or_pos h with rfl | hpos
    · simp [subsetDP, Finset.filter_singleton]
    · rw [sdp_getD_eq_zero a b 0 h hpos, sdp_rhs_zero a b 0 h hpos]
  | succ i ih =>
    rw [sdp_getD_succ, ih h, ih (h - 1), sdp_rhs_succ]
    by_cases hh : h = 0 <;> simp [hh]

theorem cardSum_eq (lam : ℕ) (a b : ℕ → ℤ) (P : ℕ → Bool) :
    cardSum lam a b P =
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin lam))).filter (fun S => P S.card = true),
        (∏ i ∈ S, a i) * ∏ i ∈ Sᶜ, b i := by
  have hA : cardSum lam a b P = ∑ T ∈ (Finset.range lam).powerset,
      (if P T.card = true then (∏ j ∈ T, a j) * ∏ j ∈ Finset.range lam \ T, b j else 0) := by
    calc cardSum lam a b P
        = ∑ h ∈ Finset.range (lam + 1), ∑ T ∈ ((Finset.range lam).powerset.filter
            (fun T => T.card = h)),
            (if P T.card = true then (∏ j ∈ T, a j) * ∏ j ∈ Finset.range lam \ T, b j else 0) := by
          unfold cardSum
          rw [sdp_list_sum_range]
          apply Finset.sum_congr rfl
          intro h _
          rw [subsetDP_getD]
          by_cases hP : P h = true
          · rw [if_pos hP]
            apply Finset.sum_congr rfl
            intro T hT
            rw [Finset.mem_filter] at hT
            rw [hT.2, if_pos hP]
          · rw [if_neg hP]
            symm
            apply Finset.sum_eq_zero
            intro T hT
            rw [Finset.mem_filter] at hT
            rw [hT.2, if_neg hP]
      _ = ∑ T ∈ (Finset.range lam).powerset,
            (if P T.card = true then (∏ j ∈ T, a j) * ∏ j ∈ Finset.range lam \ T, b j else 0) := by
          apply Finset.sum_fiberwise_of_maps_to (g := Finset.card)
          intro T hT
          rw [Finset.mem_range]
          have := Finset.card_le_card (Finset.mem_powerset.mp hT)
          rw [Finset.card_range] at this
          omega
  -- the bijection between subsets of `Fin lam` and subsets of `range lam`
  have hmapT : ∀ T : Finset ℕ, T ⊆ Finset.range lam →
      (Finset.univ.filter (fun x : Fin lam => x.val ∈ T)).map Fin.valEmbedding = T := by
    intro T hT
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      have hlt := hT hx
      rw [Finset.mem_range] at hlt
      exact ⟨⟨x, hlt⟩, hx, rfl⟩
  have hmapS : ∀ S : Finset (Fin lam),
      Finset.univ.filter (fun x : Fin lam => x.val ∈ S.map Fin.valEmbedding) = S := by
    intro S
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Fin.valEmbedding_apply]
    constructor
    · rintro ⟨a, ha, h⟩
      have : a = x := Fin.ext h
      rw [← this]
      exact ha
    · intro hx
      exact ⟨x, hx, rfl⟩
  have hcompl : ∀ T : Finset ℕ, T ⊆ Finset.range lam →
      (Finset.univ.filter (fun x : Fin lam => x.val ∈ T))ᶜ.map Fin.valEmbedding =
        Finset.range lam \ T := by
    intro T hT
    ext x
    simp only [Finset.mem_map, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_sdiff, Finset.mem_range, Fin.valEmbedding_apply]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a.isLt, ha⟩
    · rintro ⟨hx, hxT⟩
      exact ⟨⟨x, hx⟩, hxT, rfl⟩
  have hB : ∑ T ∈ ((Finset.range lam).powerset.filter (fun T => P T.card = true)),
        (∏ j ∈ T, a j) * ∏ j ∈ Finset.range lam \ T, b j =
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin lam))).filter (fun S => P S.card = true),
        (∏ i ∈ S, a i) * ∏ i ∈ Sᶜ, b i := by
    apply Finset.sum_nbij' (fun T : Finset ℕ => Finset.univ.filter (fun x : Fin lam => x.val ∈ T))
      (fun S : Finset (Fin lam) => S.map Fin.valEmbedding)
    · intro T hT
      rw [Finset.mem_filter, Finset.mem_powerset] at hT
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hc : (Finset.univ.filter (fun x : Fin lam => x.val ∈ T)).card = T.card := by
        rw [← Finset.card_map Fin.valEmbedding, hmapT T hT.1]
      rw [hc]
      exact hT.2
    · intro S hS
      rw [Finset.mem_filter] at hS
      rw [Finset.mem_filter, Finset.mem_powerset, Finset.card_map]
      refine ⟨?_, hS.2⟩
      intro x hx
      rw [Finset.mem_map] at hx
      obtain ⟨a, _, rfl⟩ := hx
      exact Finset.mem_range.mpr a.isLt
    · intro T hT
      rw [Finset.mem_filter, Finset.mem_powerset] at hT
      exact hmapT T hT.1
    · intro S _
      exact hmapS S
    · intro T hT
      rw [Finset.mem_filter, Finset.mem_powerset] at hT
      have hsub := hT.1
      have e1 : ∏ x ∈ Finset.univ.filter (fun x : Fin lam => x.val ∈ T), a x.val =
          ∏ j ∈ T, a j := by
        conv_rhs => rw [← hmapT T hsub]
        exact (Finset.prod_map _ Fin.valEmbedding a).symm
      have e2 : ∏ x ∈ (Finset.univ.filter (fun x : Fin lam => x.val ∈ T))ᶜ, b x.val =
          ∏ j ∈ Finset.range lam \ T, b j := by
        conv_rhs => rw [← hcompl T hsub]
        exact (Finset.prod_map _ Fin.valEmbedding b).symm
      rw [e1, e2]
  rw [hA, ← hB, Finset.sum_filter]

theorem TrowN_eq (lam x y u v : ℕ) :
    TrowN lam x y u v = Trow (bitsOf lam x) (bitsOf lam y) (bitsOf lam u) (bitsOf lam v) := by
  unfold TrowN Trow
  rw [cardSum_eq]
  simp [term, bitsOf]

theorem TcolN_eq (lam x y u v : ℕ) :
    TcolN lam x y u v = Tcol (bitsOf lam x) (bitsOf lam y) (bitsOf lam u) (bitsOf lam v) := by
  unfold TcolN Tcol
  rw [cardSum_eq]
  simp [term, bitsOf]

theorem tauRowN_eq (lam : ℕ) (ω : ℕ → RL) (x y : ℕ) :
    tauRowN lam ω x y = tauRow (fun i : Fin lam => ω i) (bitsOf lam x) (bitsOf lam y) := by
  unfold tauRowN tauRow
  rw [sdp_list_prod_range]
  exact (Fin.prod_univ_eq_prod_range (fun i => (ω i).val (x.testBit i) (y.testBit i)) lam).symm

theorem tauColN_eq (lam : ℕ) (ω : ℕ → CL) (x u : ℕ) :
    tauColN lam ω x u = tauCol (fun i : Fin lam => ω i) (bitsOf lam x) (bitsOf lam u) := by
  unfold tauColN tauCol
  rw [sdp_list_prod_range]
  exact (Fin.prod_univ_eq_prod_range (fun i => (ω i).val (x.testBit i) (u.testBit i)) lam).symm

theorem betaRowN_eq (lam : ℕ) (ω : ℕ → RL) (u v : ℕ) :
    betaRowN lam ω u v = betaRow (fun i : Fin lam => ω i) (bitsOf lam u) (bitsOf lam v) := by
  unfold betaRowN betaRow
  rw [cardSum_eq, Finset.sum_filter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro S _
  simp only [decide_eq_true_eq]
  by_cases h2 : lam ≤ 2 * S.card
  · by_cases h1 : ∀ i ∈ S, ω i = RL.s
    · rw [if_pos h2, if_pos (And.intro h1 h2)]
      congr 1
      exact Finset.prod_congr rfl fun i hi => if_pos (h1 i hi)
    · have hc : ¬ ((∀ i ∈ S, ω i = RL.s) ∧ lam ≤ 2 * S.card) := fun hh => h1 hh.1
      rw [if_pos h2, if_neg hc]
      push_neg at h1
      obtain ⟨i, hi, hne⟩ := h1
      rw [mul_eq_zero]
      left
      exact Finset.prod_eq_zero hi (by simp [hne])
  · have hc : ¬ ((∀ i ∈ S, ω i = RL.s) ∧ lam ≤ 2 * S.card) := fun hh => h2 hh.2
    rw [if_neg h2, if_neg hc]

theorem betaColN_eq (lam : ℕ) (ω : ℕ → CL) (y v : ℕ) :
    betaColN lam ω y v = betaCol (fun i : Fin lam => ω i) (bitsOf lam y) (bitsOf lam v) := by
  unfold betaColN betaCol
  rw [cardSum_eq, Finset.sum_filter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro S _
  simp only [decide_eq_true_eq]
  by_cases h2 : 2 * S.card < lam
  · by_cases h1 : ∀ i : Fin lam, ω i ≠ CL.e → i ∈ S
    · rw [if_pos h2, if_pos (And.intro h1 h2)]
      congr 1
      exact Finset.prod_congr rfl fun i hi => if_pos (by
        by_contra hne
        exact (Finset.mem_compl.mp hi) (h1 i hne))
    · have hc : ¬ ((∀ i : Fin lam, ω i ≠ CL.e → i ∈ S) ∧ 2 * S.card < lam) :=
        fun hh => h1 hh.1
      rw [if_pos h2, if_neg hc]
      push_neg at h1
      obtain ⟨i, hne, hi⟩ := h1
      rw [mul_eq_zero]
      right
      exact Finset.prod_eq_zero (Finset.mem_compl.mpr hi) (by simp [hne])
  · have hc : ¬ ((∀ i : Fin lam, ω i ≠ CL.e → i ∈ S) ∧ 2 * S.card < lam) :=
      fun hh => h2 hh.2
    rw [if_neg h2, if_neg hc]

theorem Prow_eq {g : ℕ} (lam : ℕ) (q : Grid.Rect g) (x y u v : ℕ) :
    Grid.Prow lam q x y u v = TrowN lam x y u v := by
  rw [TrowN_eq]
  rfl

theorem Pcol_eq {g : ℕ} (lam : ℕ) (q : Grid.Rect g) (x y u v : ℕ) :
    Grid.Pcol lam q x y u v = TcolN lam x y u v := by
  rw [TcolN_eq]
  rfl

end RingCSP.Alg
