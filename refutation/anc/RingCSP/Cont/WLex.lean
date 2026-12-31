module

public import RingCSP.Cont.WDefs

@[expose] public section

namespace RingCSP.Cont

open Finset

private def bnum (m : ℕ) (S : Finset ℕ) : ℕ := ∑ i ∈ S, 2 ^ (m - 1 - i)

private def cbr (m : ℕ) (S : Finset ℕ) : ℕ := ∑ i ∈ S, (2 ^ m - 2 ^ (m - 1 - i))

private lemma pow_le_of_lt {m i : ℕ} (hi : i < m) : 2 ^ (m - 1 - i) ≤ 2 ^ m :=
  Nat.pow_le_pow_right (by norm_num) (by omega)

private lemma bnum_lt (m a : ℕ) (X : Finset ℕ) (hX : ∀ j ∈ X, a ≤ j ∧ j < m) :
    bnum m X < 2 ^ (m - a) := by
  unfold bnum
  have hinj : Set.InjOn (fun j => m - 1 - j) (X : Set ℕ) := by
    intro x hx y hy hxy
    have := hX x hx; have := hX y hy
    simp only at hxy; omega
  rw [← Finset.sum_image (f := fun k => 2 ^ k) (g := fun j => m - 1 - j)
    (fun x hx y hy h => hinj hx hy h)]
  apply Nat.geomSum_lt (le_refl 2)
  intro k hk
  simp only [Finset.mem_image] at hk
  obtain ⟨j, hj, rfl⟩ := hk
  have := hX j hj; omega

private lemma cbr_add_bnum (m : ℕ) (S : Finset ℕ) (hS : S ⊆ range m) :
    cbr m S + bnum m S = S.card * 2 ^ m := by
  unfold cbr bnum
  rw [← Finset.sum_add_distrib, Finset.card_eq_sum_ones, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i < m := Finset.mem_range.mp (hS hi)
  have := pow_le_of_lt hi'
  omega

private lemma setWt_lexWt (M m : ℕ) (wt : ℕ → ℕ) (S : Finset ℕ) (hS : S ⊆ range m) :
    setWt (lexWt M m wt) S = M * setWt wt S + cbr m S := by
  unfold setWt cbr lexWt
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i < m := Finset.mem_range.mp (hS hi)
  have := pow_le_of_lt hi'
  omega

private lemma cbr_lt (m : ℕ) (hm : 0 < m) (S : Finset ℕ) (hS : S ⊆ range m) :
    cbr m S < m * 2 ^ m := by
  have h1 : cbr m S ≤ S.card * (2 ^ m - 1) := by
    unfold cbr
    rw [Finset.card_eq_sum_ones, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    have : 0 < 2 ^ (m - 1 - i) := by positivity
    omega
  have h2 : S.card ≤ m := by
    simpa using Finset.card_le_card hS
  have h3 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  calc cbr m S ≤ S.card * (2 ^ m - 1) := h1
    _ ≤ m * (2 ^ m - 1) := Nat.mul_le_mul_right _ h2
    _ < m * 2 ^ m := Nat.mul_lt_mul_of_pos_left (by omega) hm

private lemma bnum_lt_of_wit (m : ℕ) (S T : Finset ℕ) (hS : S ⊆ range m) (hT : T ⊆ range m)
    (i : ℕ) (hiS : i ∈ S) (hiT : i ∉ T) (hlt : ∀ j < i, (j ∈ S ↔ j ∈ T)) :
    bnum m T < bnum m S := by
  have him : i < m := Finset.mem_range.mp (hS hiS)
  have hA : S.filter (· < i) = T.filter (· < i) := by
    ext j; simp only [Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨(hlt j h2).mp h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨(hlt j h2).mpr h1, h2⟩
  have dS := Finset.sum_filter_add_sum_filter_not S (· < i) (fun j => 2 ^ (m - 1 - j))
  have dT := Finset.sum_filter_add_sum_filter_not T (· < i) (fun j => 2 ^ (m - 1 - j))
  have hS2 : 2 ^ (m - 1 - i) ≤ ∑ j ∈ S.filter (fun j => ¬ j < i), 2 ^ (m - 1 - j) := by
    apply Finset.single_le_sum (f := fun j => 2 ^ (m - 1 - j)) (fun _ _ => Nat.zero_le _)
    simp [hiS]
  have hT2 : bnum m (T.filter (fun j => ¬ j < i)) < 2 ^ (m - (i + 1)) := by
    apply bnum_lt
    intro j hj
    simp only [Finset.mem_filter] at hj
    have : j < m := Finset.mem_range.mp (hT hj.1)
    have : j ≠ i := by rintro rfl; exact hiT hj.1
    omega
  unfold bnum at *
  rw [hA] at dS
  have : m - (i + 1) = m - 1 - i := by omega
  rw [this] at hT2
  omega

private lemma wit_or_wit (S T : Finset ℕ) (h : S ≠ T) :
    (∃ i ∈ S, i ∉ T ∧ ∀ j < i, (j ∈ S ↔ j ∈ T)) ∨
      (∃ i ∈ T, i ∉ S ∧ ∀ j < i, (j ∈ T ↔ j ∈ S)) := by
  have hne : ((S \ T) ∪ (T \ S)).Nonempty := by
    by_contra hc
    rw [Finset.not_nonempty_iff_eq_empty, Finset.union_eq_empty, Finset.sdiff_eq_empty_iff_subset,
      Finset.sdiff_eq_empty_iff_subset] at hc
    exact h (Finset.Subset.antisymm hc.1 hc.2)
  set i := ((S \ T) ∪ (T \ S)).min' hne
  have hi : i ∈ (S \ T) ∪ (T \ S) := Finset.min'_mem _ _
  have hmin : ∀ j < i, (j ∈ S ↔ j ∈ T) := by
    intro j hj
    by_contra hc
    have : j ∈ (S \ T) ∪ (T \ S) := by
      simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
    have := Finset.min'_le _ _ this
    omega
  simp only [Finset.mem_union, Finset.mem_sdiff] at hi
  rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨i, h1, h2, hmin⟩
  · exact Or.inr ⟨i, h1, h2, fun j hj => (hmin j hj).symm⟩

private lemma cbr_lt_of_lexLt (m : ℕ) (S T : Finset ℕ) (hS : S ⊆ range m) (hT : T ⊆ range m)
    (h : LexLt S T) : cbr m S < cbr m T := by
  have eS := cbr_add_bnum m S hS
  have eT := cbr_add_bnum m T hT
  rcases h with hc | ⟨hc, i, hiS, hiT, hlt⟩
  · have hb : bnum m T < 2 ^ m := by
      have := bnum_lt m 0 T (fun j hj => ⟨Nat.zero_le _, Finset.mem_range.mp (hT hj)⟩)
      simpa using this
    have : S.card * 2 ^ m + 2 ^ m ≤ T.card * 2 ^ m := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hc
    omega
  · have := bnum_lt_of_wit m S T hS hT i hiS hiT hlt
    rw [hc] at eS
    omega

private lemma cbr_lt_iff (m : ℕ) (S T : Finset ℕ) (hS : S ⊆ range m) (hT : T ⊆ range m) :
    cbr m S < cbr m T ↔ LexLt S T := by
  refine ⟨fun h => ?_, cbr_lt_of_lexLt m S T hS hT⟩
  by_cases hST : S = T
  · subst hST; exact absurd h (lt_irrefl _)
  rcases lt_trichotomy S.card T.card with hc | hc | hc
  · exact Or.inl hc
  · rcases wit_or_wit S T hST with hw | hw
    · exact Or.inr ⟨hc, hw⟩
    · have := cbr_lt_of_lexLt m T S hT hS (Or.inr ⟨hc.symm, hw⟩)
      omega
  · have := cbr_lt_of_lexLt m T S hT hS (Or.inl hc)
    omega

theorem lexWt_pos (M m : ℕ) (wt : ℕ → ℕ) (i : ℕ) (hi : i < m) : 0 < lexWt M m wt i := by
  unfold lexWt
  have : 2 ^ (m - 1 - i) < 2 ^ m := Nat.pow_lt_pow_right (by norm_num) (by omega)
  omega

theorem lexWt_lt_iff (M m : ℕ) (wt : ℕ → ℕ) (hM : m * 2 ^ m ≤ M) (S T : Finset ℕ)
    (hS : S ⊆ range m) (hT : T ⊆ range m) :
    setWt (lexWt M m wt) S < setWt (lexWt M m wt) T ↔
      setWt wt S < setWt wt T ∨ (setWt wt S = setWt wt T ∧ LexLt S T) := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    have hS0 : S = ∅ := by simpa using hS
    have hT0 : T = ∅ := by simpa using hT
    subst hS0; subst hT0
    simp [LexLt, setWt]
  rw [setWt_lexWt M m wt S hS, setWt_lexWt M m wt T hT, ← cbr_lt_iff m S T hS hT]
  have cS := cbr_lt m hm S hS
  have cT := cbr_lt m hm T hT
  set a := setWt wt S
  set b := setWt wt T
  constructor
  · intro h
    rcases lt_trichotomy a b with hab | hab | hab
    · exact Or.inl hab
    · rw [hab] at h; right; exact ⟨hab, by omega⟩
    · have : M * b + M ≤ M * a := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hab
      omega
  · rintro (hab | ⟨hab, hc⟩)
    · have : M * a + M ≤ M * b := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hab
      omega
    · rw [hab]; omega

theorem lexWt_inj (M m : ℕ) (wt : ℕ → ℕ) (hM : m * 2 ^ m ≤ M) (S T : Finset ℕ)
    (hS : S ⊆ range m) (hT : T ⊆ range m)
    (h : setWt (lexWt M m wt) S = setWt (lexWt M m wt) T) : S = T := by
  by_contra hST
  have key : ∀ A B : Finset ℕ, A ⊆ range m → B ⊆ range m →
      setWt (lexWt M m wt) A = setWt (lexWt M m wt) B → setWt wt A ≤ setWt wt B := by
    intro A B hA hB hAB
    by_contra hc
    have := (lexWt_lt_iff M m wt hM B A hB hA).mpr (Or.inl (by omega))
    omega
  have hw : setWt wt S = setWt wt T := le_antisymm (key S T hS hT h) (key T S hT hS h.symm)
  have hlex : LexLt S T ∨ LexLt T S := by
    rcases lt_trichotomy S.card T.card with hc | hc | hc
    · exact Or.inl (Or.inl hc)
    · rcases wit_or_wit S T hST with hw' | hw'
      · exact Or.inl (Or.inr ⟨hc, hw'⟩)
      · exact Or.inr (Or.inr ⟨hc.symm, hw'⟩)
    · exact Or.inr (Or.inl hc)
  rcases hlex with hl | hl
  · have := (lexWt_lt_iff M m wt hM S T hS hT).mpr (Or.inr ⟨hw, hl⟩); omega
  · have := (lexWt_lt_iff M m wt hM T S hT hS).mpr (Or.inr ⟨hw.symm, hl⟩); omega

end RingCSP.Cont
