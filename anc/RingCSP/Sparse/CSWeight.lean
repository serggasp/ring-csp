module

public import RingCSP.Sparse.CSLink

@[expose] public section

namespace RingCSP.Sparse

open Finset RingCSPSpecSparsify

variable {V : Type} [Fintype V] [DecidableEq V]

theorem CSWeight_ite_nn (p : ℚ) (hp0 : 0 ≤ p) (P : Prop) [Decidable P] (n : ℕ) :
    (0 : ℚ) ≤ if P then p ^ n else 0 := by
  split_ifs
  · exact pow_nonneg hp0 _
  · exact le_rfl

omit [Fintype V] in
/-- The weight of the edges of `H` containing `L` with size `s`, as the link: the link of `L`
at size `s` weighs `p^{-|L|}` times this. -/
theorem CSWeight_link_sum (p : ℚ) (H : Hyp V) (L : Finset V) (s : ℕ) :
    ∑ E ∈ H.filter (fun E => E.card = s ∧ L ⊆ E), p ^ E.card
      = p ^ L.card * pw p (sLink L H s) := by
  unfold sLink pw
  rw [Finset.sum_image, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun E hE => ?_
    obtain ⟨-, -, hLE⟩ := Finset.mem_filter.1 hE
    rw [← pow_add, Finset.card_sdiff_of_subset hLE]
    congr 1
    have := Finset.card_le_card hLE
    omega
  · intro E1 hE1 E2 hE2 h
    obtain ⟨-, -, h1⟩ := Finset.mem_filter.1 hE1
    obtain ⟨-, -, h2⟩ := Finset.mem_filter.1 hE2
    have hE12 : E1 \ L = E2 \ L := h
    have hx' : ∀ x, x ∈ E1 \ L ↔ x ∈ E2 \ L := fun x => by rw [hE12]
    ext x
    by_cases hx : x ∈ L
    · exact ⟨fun _ => h2 hx, fun _ => h1 hx⟩
    · have := hx' x
      rw [Finset.mem_sdiff, Finset.mem_sdiff] at this
      exact ⟨fun hh => (this.1 ⟨hh, hx⟩).1, fun hh => (this.2 ⟨hh, hx⟩).1⟩

/-- The removed edges of size `< r`: their weight is at most half the weight of the new edges
`F`, by `CSLink_half` applied to each `L ∈ F`. -/
theorem CSWeight_removed (p : ℚ) (hp0 : 0 ≤ p) (r : ℕ) (H F : Hyp V)
    (hL : ∀ L ∈ F, ∑ s ∈ range r, pw p (sLink L H s) ≤ 1 / 2) :
    ∑ E ∈ H.filter (fun E => InUp F E), (if E.card < r then p ^ E.card else 0)
      ≤ pw p F / 2 := by
  have hpt : ∀ E ∈ H.filter (fun E => InUp F E),
      (if E.card < r then p ^ E.card else 0)
        ≤ ∑ L ∈ F, ∑ s ∈ range r, (if E.card = s ∧ L ⊆ E then p ^ E.card else 0) := by
    intro E hE
    by_cases hEr : E.card < r
    · obtain ⟨L, hLF, hLE⟩ := (Finset.mem_filter.1 hE).2
      rw [if_pos hEr]
      have h1 : (if E.card = E.card ∧ L ⊆ E then p ^ E.card else 0)
          ≤ ∑ s ∈ range r, (if E.card = s ∧ L ⊆ E then p ^ E.card else 0) :=
        Finset.single_le_sum (fun s _ => CSWeight_ite_nn p hp0 _ _) (Finset.mem_range.2 hEr)
      have h2 : ∑ s ∈ range r, (if E.card = s ∧ L ⊆ E then p ^ E.card else 0)
          ≤ ∑ L ∈ F, ∑ s ∈ range r, (if E.card = s ∧ L ⊆ E then p ^ E.card else 0) :=
        Finset.single_le_sum (fun L _ => Finset.sum_nonneg fun s _ => CSWeight_ite_nn p hp0 _ _) hLF
      rw [if_pos ⟨rfl, hLE⟩] at h1
      exact le_trans h1 h2
    · rw [if_neg hEr]
      exact Finset.sum_nonneg fun L _ => Finset.sum_nonneg fun s _ => CSWeight_ite_nn p hp0 _ _
  calc ∑ E ∈ H.filter (fun E => InUp F E), (if E.card < r then p ^ E.card else 0)
      ≤ ∑ E ∈ H.filter (fun E => InUp F E), ∑ L ∈ F, ∑ s ∈ range r,
          (if E.card = s ∧ L ⊆ E then p ^ E.card else 0) := Finset.sum_le_sum hpt
    _ = ∑ L ∈ F, ∑ s ∈ range r, ∑ E ∈ H.filter (fun E => InUp F E),
          (if E.card = s ∧ L ⊆ E then p ^ E.card else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun L _ => ?_
        rw [Finset.sum_comm]
    _ = ∑ L ∈ F, ∑ s ∈ range r, ∑ E ∈ (H.filter (fun E => InUp F E)).filter
          (fun E => E.card = s ∧ L ⊆ E), p ^ E.card := by
        refine Finset.sum_congr rfl fun L _ => Finset.sum_congr rfl fun s _ => ?_
        exact (Finset.sum_filter _ _).symm
    _ ≤ ∑ L ∈ F, ∑ s ∈ range r, p ^ L.card * pw p (sLink L H s) := by
        refine Finset.sum_le_sum fun L _ => Finset.sum_le_sum fun s _ => ?_
        rw [← CSWeight_link_sum]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun E _ _ => pow_nonneg hp0 _)
        intro E hE
        obtain ⟨hK, hc⟩ := Finset.mem_filter.1 hE
        exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hK).1, hc⟩
    _ = ∑ L ∈ F, p ^ L.card * ∑ s ∈ range r, pw p (sLink L H s) := by
        simp only [Finset.mul_sum]
    _ ≤ ∑ L ∈ F, p ^ L.card * (1 / 2) :=
        Finset.sum_le_sum fun L hLF => mul_le_mul_of_nonneg_left (hL L hLF) (pow_nonneg hp0 _)
    _ = pw p F / 2 := by
        unfold pw
        rw [← Finset.sum_mul]
        ring

/-- One query step: `w_p(H^{<r})` grows by at least `w_p(F')/2`, for `F' ∈ {F, {Q}}`. -/
theorem CSWeight_gain (p : ℚ) (hp0 : 0 ≤ p) (r : ℕ) (H F : Hyp V)
    (hsmall : ∀ E ∈ F, E.card < r)
    (hL : ∀ L ∈ F, ∑ s ∈ range r, pw p (sLink L H s) ≤ 1 / 2)
    (hH' : minH (H ∪ F) = (H.filter fun G => ¬ InUp F G) ∪ F) :
    pw p (H.filter fun E => E.card < r) + pw p F / 2
      ≤ pw p ((minH (H ∪ F)).filter fun E => E.card < r) := by
  have hdisj : Disjoint (H.filter fun G => ¬ InUp F G) F := by
    refine Finset.disjoint_left.2 fun E hA hF => ?_
    exact (Finset.mem_filter.1 hA).2 ⟨E, hF, subset_rfl⟩
  have hsplit : ∑ E ∈ H, (if E.card < r then p ^ E.card else 0)
      = ∑ E ∈ H.filter (fun E => InUp F E), (if E.card < r then p ^ E.card else 0)
        + ∑ E ∈ H.filter (fun G => ¬ InUp F G), (if E.card < r then p ^ E.card else 0) :=
    (Finset.sum_filter_add_sum_filter_not H (fun E => InUp F E) _).symm
  have hF : ∑ E ∈ F, (if E.card < r then p ^ E.card else 0) = pw p F := by
    unfold pw
    exact Finset.sum_congr rfl fun E hE => if_pos (hsmall E hE)
  have hbd := CSWeight_removed p hp0 r H F hL
  have hU : ∑ E ∈ (H.filter fun G => ¬ InUp F G) ∪ F, (if E.card < r then p ^ E.card else 0)
      = ∑ E ∈ H.filter (fun G => ¬ InUp F G), (if E.card < r then p ^ E.card else 0)
        + pw p F := by
    rw [Finset.sum_union hdisj, hF]
  have e1 : pw p (H.filter fun E => E.card < r)
      = ∑ E ∈ H, (if E.card < r then p ^ E.card else 0) := by
    unfold pw
    rw [Finset.sum_filter]
  have e2 : pw p ((minH (H ∪ F)).filter fun E => E.card < r)
      = ∑ E ∈ (H.filter fun G => ¬ InUp F G) ∪ F, (if E.card < r then p ^ E.card else 0) := by
    rw [hH']
    unfold pw
    rw [Finset.sum_filter]
  rw [e1, e2, hU]
  linarith

/-- One query of a CS rule: the state satisfies the weight bound of `CSWeight_gain`. -/
theorem CSWeight_query_step (r : ℕ) (p : ℚ) (hp0 : 0 < p) (R : QueryRule V) (hR : IsCSRule r p R)
    (H₀ H : Hyp V) (hinv : CSInv r H₀ H)
    (hhalf : ∀ L : Finset V, L.Nonempty → ¬ InUp H L → ∑ s ∈ range r, pw p (sLink L H s) ≤ 1 / 2)
    (S Q : Finset V) (F F' : Hyp V) (h : R S H = some (Q, F)) (hF' : F' = F ∨ F' = {Q}) :
    (∃ s, CSGood r p H s Q ∧ F = sLink Q H s) ∧
      pw p (H.filter fun E => E.card < r) + pw p F' / 2
        ≤ pw p ((minH (H ∪ F')).filter fun E => E.card < r) := by
  obtain ⟨s, hgood, hFs, -, hE, -, -, hmin⟩ := CSStep_query r p hp0 R hR H₀ H hinv S Q F h F' hF'
  refine ⟨⟨s, hgood, hFs⟩, CSWeight_gain p hp0.le r H F' ?_ ?_ hmin⟩
  · intro E hEF
    have h1 := (hE E hEF).2.1
    have h2 := hgood.2.1
    omega
  · intro L hLF
    obtain ⟨hne, -, hnot⟩ := hE L hLF
    exact hhalf L hne hnot

theorem CSWeight_fp (r : ℕ) (hr : 2 ≤ r) (p : ℚ) (hp0 : 0 < p) (hp : p ≤ 1 / (8 * r ^ 2))
    (R : QueryRule V) (hR : IsCSRule r p R) (H₀ : Hyp V) (hH₀ : ∀ E ∈ H₀, E.card = r)
    (X : Finset V) :
    ∀ t, ((runN R H₀ X t).1.card : ℚ) ≤
      8 * r ^ 2 * pw p ((runN R H₀ X t).2.filter fun E => E.card < r) := by
  have hr2 : (2 : ℚ) ≤ r := by exact_mod_cast hr
  have hr0 : (0 : ℚ) < r := by linarith
  intro t
  induction t with
  | zero =>
    have h0 : (runN R H₀ X 0).1 = ∅ := rfl
    rw [h0, Finset.card_empty, Nat.cast_zero]
    unfold pw
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun E _ => pow_nonneg hp0.le _)
  | succ n ih =>
    rw [QRRun_succ]
    unfold runStep
    rcases hR' : R (runN R H₀ X n).1 (runN R H₀ X n).2 with _ | ⟨Q, F⟩
    · simp only
      exact ih
    · simp only
      split_ifs with hQX
      · obtain ⟨⟨s, hgood, hFs⟩, hg⟩ :=
          CSWeight_query_step r p hp0 R hR H₀ (runN R H₀ X n).2
            (CSStep_inv r hr p hp0 R hR H₀ hH₀ X n)
            (fun L hne hnot => CSLink_half r hr p hp0 hp R hR H₀ hH₀ X n L hne hnot)
            (runN R H₀ X n).1 Q F F hR' (Or.inl rfl)
        obtain ⟨E, hEH, hEc, hQE⟩ := CSStep_exists r p _ s Q hgood
        have hQne : Q ≠ E := fun h' => hgood.2.2.2.1 (by rw [h']; exact hEH)
        have hQc : Q.card < r := by
          have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hQE, hQne⟩)
          have := hgood.2.1
          omega
        have hQc' : (Q.card : ℚ) < r := by exact_mod_cast hQc
        have hpF : 1 / (4 * (r : ℚ)) < pw p F := by
          rw [hFs]
          exact hgood.2.2.2.2
        have key : (r : ℚ) < 4 * (r : ℚ) ^ 2 * pw p F := by
          have h4 : (0 : ℚ) < 4 * (r : ℚ) ^ 2 := by positivity
          have e : 4 * (r : ℚ) ^ 2 * (1 / (4 * (r : ℚ))) = r := by
            field_simp
          calc (r : ℚ) = 4 * (r : ℚ) ^ 2 * (1 / (4 * (r : ℚ))) := e.symm
            _ < 4 * (r : ℚ) ^ 2 * pw p F := mul_lt_mul_of_pos_left hpF h4
        have hcard : (((runN R H₀ X n).1 ∪ Q).card : ℚ)
            ≤ ((runN R H₀ X n).1.card : ℚ) + Q.card := by
          exact_mod_cast Finset.card_union_le _ _
        have hmul := mul_le_mul_of_nonneg_left hg (by positivity : (0 : ℚ) ≤ 8 * (r : ℚ) ^ 2)
        have hnn : (0 : ℚ) ≤ pw p F := by
          unfold pw
          exact Finset.sum_nonneg fun E _ => pow_nonneg hp0.le _
        nlinarith [hcard, hmul, key, hQc', ih, hnn]
      · obtain ⟨-, hg⟩ :=
          CSWeight_query_step r p hp0 R hR H₀ (runN R H₀ X n).2
            (CSStep_inv r hr p hp0 R hR H₀ hH₀ X n)
            (fun L hne hnot => CSLink_half r hr p hp0 hp R hR H₀ hH₀ X n L hne hnot)
            (runN R H₀ X n).1 Q F {Q} hR' (Or.inr rfl)
        have hnn : (0 : ℚ) ≤ pw p ({Q} : Hyp V) := by
          unfold pw
          exact Finset.sum_nonneg fun E _ => pow_nonneg hp0.le _
        have hWW : pw p ((runN R H₀ X n).2.filter fun E => E.card < r)
            ≤ pw p ((minH ((runN R H₀ X n).2 ∪ {Q})).filter fun E => E.card < r) := by
          have hdiv : (0 : ℚ) ≤ pw p ({Q} : Hyp V) / 2 := div_nonneg hnn (by norm_num)
          linarith
        have hmul := mul_le_mul_of_nonneg_left hWW (by positivity : (0 : ℚ) ≤ 8 * (r : ℚ) ^ 2)
        linarith [ih, hmul]

end RingCSP.Sparse
