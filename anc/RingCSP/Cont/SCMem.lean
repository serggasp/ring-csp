module

public import RingCSP.Cont.SCIE
public import RingCSP.Cont.WLex

@[expose] public section

namespace RingCSP.Cont.SC

open Finset RingCSPSpecCont RingCSP.Cont

private theorem ieCountZ_pos (I : SCInst) (J Y : Finset ℕ) (r a : ℕ) :
    0 < ieCountZ I J Y r a ↔ ∃ J' ⊆ J, J'.card = r ∧ setWt I.wtOf J' = a ∧ Y ⊆ unionOf I J' := by
  rw [ieCountZ_eq, Nat.cast_pos, card_pos]
  constructor
  · rintro ⟨J', hJ'⟩
    simp only [mem_filter, mem_powerset] at hJ'
    exact ⟨J', hJ'.1, hJ'.2⟩
  · rintro ⟨J', h1, h2⟩
    exact ⟨J', by simp only [mem_filter, mem_powerset]; exact ⟨h1, h2⟩⟩

private theorem decomp (I : SCInst) (i : ℕ) (P Q : Finset ℕ) (hP : ∀ j ∈ P, j < i)
    (hQ : ∀ j ∈ Q, i < j) :
    (insert i P ∪ Q).card = P.card + 1 + Q.card ∧
      setWt I.wtOf (insert i P ∪ Q) = setWt I.wtOf P + I.wtOf i + setWt I.wtOf Q ∧
      unionOf I (insert i P ∪ Q) = unionOf I (insert i P) ∪ unionOf I Q := by
  have hiP : i ∉ P := fun h => lt_irrefl _ (hP i h)
  have hdis : Disjoint (insert i P) Q := by
    rw [disjoint_left]
    intro j hj hjQ
    have := hQ j hjQ
    rcases mem_insert.mp hj with rfl | hj
    · exact lt_irrefl _ this
    · exact lt_asymm this (hP j hj)
  refine ⟨?_, ?_, ?_⟩
  · rw [card_union_of_disjoint hdis, card_insert_of_notMem hiP]
  · rw [setWt, sum_union hdis, sum_insert hiP, ← setWt, ← setWt]
    ring
  · simp only [unionOf, union_biUnion]

theorem memOracle_eq (I : SCInst) (S : Finset ℕ) : memOracle I S = memSC I S := by
  unfold memOracle memSC
  rw [decide_eq_decide]
  by_cases hS : S ⊆ range I.m
  swap
  · simp [hS]
  simp only [hS, true_and, ieCountZ_pos]
  set X := unionOf I S with hX
  set J := (range I.m).filter fun j => I.setOf j ⊆ X with hJdef
  set w := setWt I.wtOf S with hw
  have hJm : J ⊆ range I.m := filter_subset _ _
  have hUJ : ∀ T ⊆ J, unionOf I T ⊆ X := by
    intro T hT x hx
    simp only [unionOf, mem_biUnion] at hx
    obtain ⟨j, hj, hxj⟩ := hx
    exact (mem_filter.mp (hT hj)).2 hxj
  have hSJ : S ⊆ J := by
    intro s hs
    refine mem_filter.mpr ⟨hS hs, ?_⟩
    intro x hx
    exact mem_biUnion.mpr ⟨s, hs, hx⟩
  have hJiff : ∀ S' : Finset ℕ, (S' ⊆ range I.m ∧ unionOf I S' = X) ↔
      (S' ⊆ J ∧ X ⊆ unionOf I S') := by
    intro S'
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun j hj => mem_filter.mpr ⟨h1 hj, ?_⟩, h2.ge⟩
      intro x hx
      rw [← h2]
      exact mem_biUnion.mpr ⟨j, hj, hx⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1.trans hJm, (hUJ S' h1).antisymm h2⟩
  have hlt : ∀ S' ⊆ range I.m, setWt (scW I) S' < setWt (scW I) S ↔
      setWt I.wtOf S' < w ∨ (setWt I.wtOf S' = w ∧ LexLt S' S) := fun S' hS' =>
    lexWt_lt_iff _ _ _ le_rfl S' S hS' hS
  -- the three cases together say: some `S' ⊆ J` covering `X` has a smaller `scW`
  have key : ((∃ a < w, ∃ r ≤ I.m, ∃ J' ⊆ J, J'.card = r ∧ setWt I.wtOf J' = a ∧ X ⊆ unionOf I J') ∨
      (∃ r < S.card, ∃ J' ⊆ J, J'.card = r ∧ setWt I.wtOf J' = w ∧ X ⊆ unionOf I J') ∨
      (∃ i ∈ J, i ∉ S ∧ (S.filter (· < i)).card + 1 ≤ S.card ∧
        setWt I.wtOf (S.filter (· < i)) + I.wtOf i ≤ w ∧
        ∃ J' ⊆ J.filter (i < ·), J'.card = S.card - (S.filter (· < i)).card - 1 ∧
          setWt I.wtOf J' = w - setWt I.wtOf (S.filter (· < i)) - I.wtOf i ∧
          X \ unionOf I (insert i (S.filter (· < i))) ⊆ unionOf I J')) ↔
      ∃ S' ⊆ J, X ⊆ unionOf I S' ∧ setWt (scW I) S' < setWt (scW I) S := by
    constructor
    · rintro (⟨a, ha, r, -, J', hJ', -, hwa, hXJ⟩ | ⟨r, hr, J', hJ', hc, hwt, hXJ⟩ |
        ⟨i, hiJ, hiS, hc, hwle, J', hJ', hc', hwt', hXJ⟩)
      · exact ⟨J', hJ', hXJ, (hlt J' (hJ'.trans hJm)).mpr (Or.inl (hwa ▸ ha))⟩
      · exact ⟨J', hJ', hXJ, (hlt J' (hJ'.trans hJm)).mpr
          (Or.inr ⟨hwt, Or.inl (hc ▸ hr)⟩)⟩
      · set P := S.filter (· < i) with hPdef
        have hP : ∀ j ∈ P, j < i := fun j hj => (mem_filter.mp hj).2
        have hQ : ∀ j ∈ J', i < j := fun j hj => (mem_filter.mp (hJ' hj)).2
        obtain ⟨hcard, hwtS, hU⟩ := decomp I i P J' hP hQ
        have hS'J : insert i P ∪ J' ⊆ J := by
          intro j hj
          rcases mem_union.mp hj with hj | hj
          · rcases mem_insert.mp hj with rfl | hj
            · exact hiJ
            · exact hSJ (mem_filter.mp hj).1
          · exact (mem_filter.mp (hJ' hj)).1
        refine ⟨insert i P ∪ J', hS'J, ?_, ?_⟩
        · intro x hx
          rw [hU, mem_union]
          by_cases hxi : x ∈ unionOf I (insert i P)
          · exact Or.inl hxi
          · exact Or.inr (hXJ (mem_sdiff.mpr ⟨hx, hxi⟩))
        · refine (hlt _ (hS'J.trans hJm)).mpr (Or.inr ⟨by omega, Or.inr ⟨by omega, i,
            mem_union_left _ (mem_insert_self _ _), hiS, ?_⟩⟩)
          intro j hj
          simp only [mem_union, mem_insert, hPdef, mem_filter]
          constructor
          · rintro ((rfl | ⟨h, -⟩) | h)
            · exact absurd hj (lt_irrefl _)
            · exact h
            · exact absurd (hQ j h) (lt_asymm hj)
          · intro h
            exact Or.inl (Or.inr ⟨h, hj⟩)
    · rintro ⟨S', hS'J, hXS', hlt'⟩
      rw [hlt S' (hS'J.trans hJm)] at hlt'
      rcases hlt' with h | ⟨hweq, h | ⟨hceq, i, hiS', hiS, hagree⟩⟩
      · refine Or.inl ⟨_, h, S'.card, ?_, S', hS'J, rfl, rfl, hXS'⟩
        simpa using card_le_card (hS'J.trans hJm)
      · exact Or.inr (Or.inl ⟨S'.card, h, S', hS'J, rfl, hweq, hXS'⟩)
      · right; right
        set P := S.filter (· < i) with hPdef
        set Q := S'.filter (i < ·) with hQdef
        have hP : ∀ j ∈ P, j < i := fun j hj => (mem_filter.mp hj).2
        have hQ : ∀ j ∈ Q, i < j := fun j hj => (mem_filter.mp hj).2
        obtain ⟨hcard, hwtS, hU⟩ := decomp I i P Q hP hQ
        have hS'eq : S' = insert i P ∪ Q := by
          ext j
          simp only [mem_union, mem_insert, hPdef, hQdef, mem_filter]
          constructor
          · intro hj
            rcases lt_trichotomy j i with h | rfl | h
            · exact Or.inl (Or.inr ⟨(hagree j h).mp hj, h⟩)
            · exact Or.inl (Or.inl rfl)
            · exact Or.inr ⟨hj, h⟩
          · rintro ((rfl | ⟨h1, h2⟩) | ⟨h1, -⟩)
            · exact hiS'
            · exact (hagree j h2).mpr h1
            · exact h1
        rw [hS'eq] at hceq hweq hXS'
        have hPe : (S.filter fun x => x < i) = P := rfl
        refine ⟨i, hS'J hiS', hiS, ?_⟩
        rw [hPe]
        refine ⟨by omega, by omega, Q, ?_, by omega, by omega, ?_⟩
        · intro j hj
          exact mem_filter.mpr ⟨hS'J (mem_filter.mp hj).1, (mem_filter.mp hj).2⟩
        · intro x hx
          have := hXS' (mem_sdiff.mp hx).1
          rw [hU, mem_union] at this
          exact this.resolve_left (mem_sdiff.mp hx).2
  rw [← not_or, ← not_or, key]
  constructor
  · intro hn S' hS' hU
    by_contra hcon
    have := (hJiff S').mp ⟨mem_powerset.mp hS', hU⟩
    exact hn ⟨S', this.1, this.2, not_le.mp hcon⟩
  · rintro h ⟨S', h1, h2, h3⟩
    have := (hJiff S').mpr ⟨h1, h2⟩
    exact absurd (h S' (mem_powerset.mpr this.1) this.2) (not_le.mpr h3)

end RingCSP.Cont.SC
