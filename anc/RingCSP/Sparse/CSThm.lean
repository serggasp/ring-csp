module

public import RingCSP.Sparse.CSRule
public import RingCSP.Sparse.CSExist
public import RingCSP.Sparse.CSWeight
public import RingCSP.Sparse.CSSteps

@[expose] public section

namespace RingCSP.Sparse

open Finset RingCSPSpecSparsify

variable {V : Type} [Fintype V] [DecidableEq V]

/-- `v ∈ C_H` iff `{v}` is not an edge of `H`. -/
theorem CSThm_mem_cSet (H : Hyp V) (v : V) : v ∈ cSet H ↔ ({v} : Finset V) ∉ H := by
  unfold cSet
  simp

/-- A hypergraph with nonempty edges is its singletons outside `C_H` together with `H^{>1}`. -/
theorem CSThm_shape (H : Hyp V) (hE : ∀ E ∈ H, E.Nonempty) :
    H = ((univ \ cSet H).image fun v => ({v} : Finset V)) ∪ big H := by
  ext E
  rw [Finset.mem_union, Finset.mem_image]
  unfold big
  rw [Finset.mem_filter]
  constructor
  · intro hEH
    by_cases h2 : 2 ≤ E.card
    · exact Or.inr ⟨hEH, h2⟩
    · have hc : E.card = 1 := by
        have := Finset.card_pos.2 (hE E hEH)
        omega
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 hc
      refine Or.inl ⟨v, ?_, rfl⟩
      rw [Finset.mem_sdiff, CSThm_mem_cSet, not_not]
      exact ⟨Finset.mem_univ _, hEH⟩
  · rintro (⟨v, hv, rfl⟩ | ⟨hEH, -⟩)
    · rw [Finset.mem_sdiff, CSThm_mem_cSet, not_not] at hv
      exact hv.2
    · exact hEH

/-- Every edge of size at least two of `H` lies in `C_H` (antichain). -/
theorem CSThm_big_sub (H : Hyp V) (hA : IsAntichain (· ⊆ ·) (H : Set (Finset V))) :
    ∀ E ∈ big H, E ⊆ cSet H := by
  intro E hE v hv
  have hEi : E ∈ H := (Finset.mem_filter.1 hE).1
  have h2 : 2 ≤ E.card := (Finset.mem_filter.1 hE).2
  rw [CSThm_mem_cSet]
  intro hvH
  have hne : ({v} : Finset V) ≠ E := by
    intro h
    have hc : ({v} : Finset V).card = E.card := by rw [h]
    rw [Finset.card_singleton] at hc
    omega
  exact hA (Finset.mem_coe.2 hvH) (Finset.mem_coe.2 hEi) hne (Finset.singleton_subset_iff.2 hv)

/-- At the end `T` of a run of a CS rule, `w_p(H^{>1}) ≤ p|C|`. -/
theorem CSThm_stopNone (r : ℕ) (hr : 2 ≤ r) (p : ℚ) (hp0 : 0 < p) (R : QueryRule V)
    (hR : IsCSRule r p R) (H : Hyp V) (hH : ∀ E ∈ H, E.card = r) (X : Finset V) :
    pw p (big (runN R H X (∑ j ∈ range r, (Fintype.card V).choose j)).2) ≤
      p * (cSet (runN R H X (∑ j ∈ range r, (Fintype.card V).choose j)).2).card := by
  have hstop := CSSteps_stop r hr p hp0 R hR H hH X
  have hinv := CSStep_inv r hr p hp0 R hR H hH X (∑ j ∈ range r, (Fintype.card V).choose j)
  rcases (hR _ _).1.mp hstop with h | h
  · exact h
  · by_contra hlt
    exact absurd (CSExist_good r hr p hp0 _ hinv.1 hinv.2.1 (not_le.1 hlt)) h

theorem CSThm_rule (r : ℕ) (hr : 2 ≤ r) (p : ℚ) (hp0 : 0 < p) (hp : p ≤ 1 / (8 * r ^ 2))
    (R : QueryRule V) (hR : IsCSRule r p R) (H : Hyp V) (hH : ∀ E ∈ H, E.card = r)
    (X : Finset V) :
    ((runN R H X (∑ j ∈ range r, (Fintype.card V).choose j)).1.card : ℚ) ≤
        8 * r ^ 2 * p * Fintype.card V ∧
      ∃ (C : Finset V) (G : Hyp V),
        (runN R H X (∑ j ∈ range r, (Fintype.card V).choose j)).2 =
            ((univ \ C).image fun v => ({v} : Finset V)) ∪ G ∧
        (∀ E ∈ G, 2 ≤ E.card ∧ E.card ≤ r ∧ E ⊆ C) ∧ pw p G ≤ p * C.card := by
  have hw := CSThm_stopNone r hr p hp0 R hR H hH X
  have hfp := CSWeight_fp r hr p hp0 hp R hR H hH X (∑ j ∈ range r, (Fintype.card V).choose j)
  have hinv := CSStep_inv r hr p hp0 R hR H hH X (∑ j ∈ range r, (Fintype.card V).choose j)
  set T := ∑ j ∈ range r, (Fintype.card V).choose j with hT
  set HT := (runN R H X T).2 with hHT
  set ST := (runN R H X T).1 with hST
  have hnonempty : ∀ E ∈ HT, E.Nonempty := fun E hE => (hinv.2.1 E hE).1
  have hshape : HT = ((univ \ cSet HT).image fun v => ({v} : Finset V)) ∪ big HT :=
    CSThm_shape HT hnonempty
  have hbigC : ∀ E ∈ big HT, E ⊆ cSet HT := CSThm_big_sub HT hinv.1
  set A := (univ \ cSet HT).image fun v => ({v} : Finset V) with hA
  have hdisj : Disjoint A (big HT) := by
    rw [Finset.disjoint_left]
    intro E hEA hEB
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hEA
    have h2 : 2 ≤ ({v} : Finset V).card := (Finset.mem_filter.1 hEB).2
    rw [Finset.card_singleton] at h2
    omega
  have hU : pw p HT = pw p A + pw p (big HT) := by
    rw [show pw p HT = pw p (A ∪ big HT) from congrArg (pw p) hshape]
    unfold pw
    exact Finset.sum_union hdisj
  have hpwA : pw p A = p * ((univ \ cSet HT).card : ℚ) := by
    unfold pw
    rw [hA, Finset.sum_image (Finset.singleton_injective.injOn)]
    have h1 : ∀ v ∈ univ \ cSet HT, p ^ ({v} : Finset V).card = p := fun v _ => by
      rw [Finset.card_singleton, pow_one]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hsub : pw p (HT.filter fun E => E.card < r) ≤ pw p HT := by
    unfold pw
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun E _ _ => pow_nonneg hp0.le _)
  have hcard : (univ \ cSet HT).card + (cSet HT).card = Fintype.card V := by
    rw [Finset.card_univ_sdiff]
    have := Finset.card_le_univ (cSet HT)
    omega
  have hcardQ : ((univ \ cSet HT).card : ℚ) + ((cSet HT).card : ℚ) = (Fintype.card V : ℚ) := by
    exact_mod_cast hcard
  have hpV : p * (Fintype.card V : ℚ) =
      p * ((univ \ cSet HT).card : ℚ) + p * ((cSet HT).card : ℚ) := by
    rw [← hcardQ]
    ring
  have hWf : pw p (HT.filter fun E => E.card < r) ≤ p * (Fintype.card V : ℚ) := by
    linarith [hsub, hU, hpwA, hw, hpV]
  refine ⟨?_, cSet HT, big HT, hshape, ?_, hw⟩
  · calc ((ST.card : ℕ) : ℚ)
        ≤ 8 * (r : ℚ) ^ 2 * pw p (HT.filter fun E => E.card < r) := hfp
      _ ≤ 8 * (r : ℚ) ^ 2 * (p * (Fintype.card V : ℚ)) :=
          mul_le_mul_of_nonneg_left hWf (by positivity)
      _ = 8 * (r : ℚ) ^ 2 * p * (Fintype.card V : ℚ) := by ring
  · intro E hE
    exact ⟨(Finset.mem_filter.1 hE).2, (hinv.2.1 E (Finset.mem_filter.1 hE).1).2,
      hbigC E hE⟩

theorem thm_campos_samotij_a : ThmCamposSamotijA := by
  unfold ThmCamposSamotijA
  intro V _ _ r H p hr hH hp0 hp
  exact ⟨csRule r p, CSRule_valid r p _ (CSRule_isCS r p),
    CSSteps_stop r hr p hp0 _ (CSRule_isCS r p) H hH,
    fun X => CSThm_rule r hr p hp0 hp _ (CSRule_isCS r p) H hH X⟩

end RingCSP.Sparse
