module

public import RingCSP.Sparse3.HBEnc
public import RingCSP.Sparse3.HBHyp

@[expose] public section

namespace RingCSP.Sparse3

open Finset RingCSPSpecSparsify RingCSP.Sparse

variable {W : Type} [Fintype W] [DecidableEq W] (num : W → ℕ)

theorem HBLink_tf (S : Finset W) : (encG num S).toFinset = S.image num := by
  unfold encG
  rw [Finset.sort_toFinset]

theorem HBLink_pw (S : Finset W) : (encG num S).Pairwise (· < ·) := by
  unfold encG
  have h1 : ((S.image num).sort (· ≤ ·)).Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  have h2 : ((S.image num).sort (· ≤ ·)).Nodup := Finset.sort_nodup _ _
  exact (h1.and h2).imp fun h => lt_of_le_of_ne h.1 h.2

theorem HBLink_mem (S : Finset W) (n : ℕ) : n ∈ encG num S ↔ ∃ w ∈ S, num w = n := by
  rw [← List.mem_toFinset, HBLink_tf, Finset.mem_image]

theorem HBLink_len (hnum : Function.Injective num) (S : Finset W) :
    (encG num S).length = S.card := by
  unfold encG
  rw [Finset.length_sort, Finset.card_image_of_injective _ hnum]

theorem HBLink_inj (hnum : Function.Injective num) (S T : Finset W)
    (h : encG num S = encG num T) : S = T := by
  have h2 := congrArg List.toFinset h
  rw [HBLink_tf, HBLink_tf] at h2
  exact Finset.image_injective hnum h2

theorem HBLink_sub (hnum : Function.Injective num) (S T : Finset W) :
    (encG num S).toFinset ⊆ (encG num T).toFinset ↔ S ⊆ T := by
  rw [HBLink_tf, HBLink_tf, Finset.image_subset_image_iff hnum]

theorem HBLink_ldiff (hnum : Function.Injective num) (S T : Finset W) :
    ldiff (encG num S) (encG num T) = encG num (S \ T) := by
  have hp := HBSet_ldiff (encG num S) (encG num T) (HBLink_pw num S)
  have hq := HBLink_pw num (S \ T)
  refine (HBSet_ext _ _ hp.1 hq).mpr ?_
  rw [hp.2, HBLink_tf, HBLink_tf, HBLink_tf, Finset.image_sdiff _ _ hnum]

theorem HBLink_count (hnum : Function.Injective num) (hl : List (List ℕ)) (H : Hyp W)
    (hH : RepG num hl H) (q : List ℕ → Bool) (P : Finset W → Prop) [DecidablePred P]
    (hq : ∀ E ∈ H, q (encG num E) = decide (P E)) :
    (hl.filter q).length = (H.filter P).card := by
  rw [← List.toFinset_card_of_nodup (hH.1.filter q)]
  have hset : (hl.filter q).toFinset = (H.filter P).image (encG num) := by
    ext e
    rw [List.mem_toFinset, List.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨he, hqe⟩
      obtain ⟨E, hE, rfl⟩ := (hH.2 e).mp he
      refine ⟨E, Finset.mem_filter.mpr ⟨hE, ?_⟩, rfl⟩
      have h1 := hq E hE
      rw [hqe] at h1
      exact of_decide_eq_true h1.symm
    · rintro ⟨E, hE, rfl⟩
      rw [Finset.mem_filter] at hE
      refine ⟨(hH.2 _).mpr ⟨E, hE.1, rfl⟩, ?_⟩
      rw [hq E hE.1]
      exact decide_eq_true hE.2
  rw [hset, Finset.card_image_of_injective _ (fun S T h => HBLink_inj num hnum S T h)]

theorem HBLink_union (hnum : Function.Injective num) (hl fl : List (List ℕ)) (H F : Hyp W)
    (hH : RepG num hl H) (hF : RepG num fl F) : RepG num (hunion hl fl) (H ∪ F) := by
  refine ⟨(HBHyp_hunion hl fl hH.1).1, fun e => ?_⟩
  rw [(HBHyp_hunion hl fl hH.1).2 e, hH.2 e, hF.2 e]
  constructor
  · rintro (⟨E, hE, rfl⟩ | ⟨E, hE, rfl⟩)
    · exact ⟨E, Finset.mem_union_left _ hE, rfl⟩
    · exact ⟨E, Finset.mem_union_right _ hE, rfl⟩
  · rintro ⟨E, hE, rfl⟩
    rcases Finset.mem_union.mp hE with h | h
    · exact Or.inl ⟨E, h, rfl⟩
    · exact Or.inr ⟨E, h, rfl⟩

theorem HBLink_ins (hnum : Function.Injective num) (hl : List (List ℕ)) (H : Hyp W) (Q : Finset W)
    (hH : RepG num hl H) : RepG num (hins (encG num Q) hl) (H ∪ {Q}) := by
  refine ⟨(HBHyp_hins _ _ hH.1).1, fun e => ?_⟩
  rw [(HBHyp_hins _ _ hH.1).2 e, hH.2 e]
  constructor
  · rintro (rfl | ⟨E, hE, rfl⟩)
    · exact ⟨Q, Finset.mem_union_right _ (Finset.mem_singleton_self Q), rfl⟩
    · exact ⟨E, Finset.mem_union_left _ hE, rfl⟩
  · rintro ⟨E, hE, rfl⟩
    rcases Finset.mem_union.mp hE with h | h
    · exact Or.inr ⟨E, h, rfl⟩
    · rw [Finset.mem_singleton] at h
      subst h
      exact Or.inl rfl

theorem HBLink_min (hnum : Function.Injective num) (hl : List (List ℕ)) (H : Hyp W)
    (hH : RepG num hl H) : RepG num (hmin hl) (minH H) := by
  refine ⟨(HBHyp_hmin hl hH.1).1, fun e => ?_⟩
  constructor
  · intro he
    obtain ⟨he1, he2⟩ := ((HBHyp_hmin hl hH.1).2 e).mp he
    obtain ⟨E, hE, rfl⟩ := (hH.2 e).mp he1
    refine ⟨E, Finset.mem_filter.mpr ⟨hE, fun E' hE' hsub => ?_⟩, rfl⟩
    exact HBLink_inj num hnum E' E
      (he2 _ ((hH.2 _).mpr ⟨E', hE', rfl⟩) ((HBLink_sub num hnum E' E).mpr hsub))
  · rintro ⟨E, hE, rfl⟩
    obtain ⟨hE1, hE2⟩ := Finset.mem_filter.mp hE
    refine ((HBHyp_hmin hl hH.1).2 _).mpr ⟨(hH.2 _).mpr ⟨E, hE1, rfl⟩, fun e' he' hsub => ?_⟩
    obtain ⟨E', hE', rfl⟩ := (hH.2 e').mp he'
    rw [hE2 E' hE' ((HBLink_sub num hnum E' E).mp hsub)]

theorem HBLink_link (hnum : Function.Injective num) (hl : List (List ℕ)) (H : Hyp W) (Q : Finset W)
    (hH : RepG num hl H) : RepG num (hlink (encG num Q) hl) (link Q H) := by
  refine ⟨(HBHyp_hlink _ _).1, fun x => ?_⟩
  constructor
  · intro hx
    obtain ⟨e, he, hsub, hne, rfl⟩ := ((HBHyp_hlink _ _).2 x).mp hx
    obtain ⟨E, hE, rfl⟩ := (hH.2 e).mp he
    have hQE : Q ⊆ E := (HBLink_sub num hnum Q E).mp hsub
    have hEQ : E ≠ Q := fun h => hne (by rw [h])
    refine ⟨E \ Q, ?_, HBLink_ldiff num hnum E Q⟩
    unfold link
    exact Finset.mem_image.mpr ⟨E, Finset.mem_filter.mpr ⟨hE, hQE, hEQ⟩, rfl⟩
  · rintro ⟨F, hF, rfl⟩
    unfold link at hF
    obtain ⟨E, hE, rfl⟩ := Finset.mem_image.mp hF
    obtain ⟨hE1, hQE, hEQ⟩ := Finset.mem_filter.mp hE
    refine ((HBHyp_hlink _ _).2 _).mpr ⟨encG num E, (hH.2 _).mpr ⟨E, hE1, rfl⟩,
      (HBLink_sub num hnum Q E).mpr hQE, fun h => hEQ (HBLink_inj num hnum E Q h),
      (HBLink_ldiff num hnum E Q).symm⟩

theorem HBLink_slink (hnum : Function.Injective num) (hl : List (List ℕ)) (H : Hyp W)
    (L : Finset W) (s : ℕ) (hH : RepG num hl H) :
    RepG num (hslink (encG num L) hl s) (sLink L H s) := by
  refine ⟨(HBHyp_hslink _ _ _).1, fun x => ?_⟩
  constructor
  · intro hx
    obtain ⟨e, he, hlen, hsub, rfl⟩ := ((HBHyp_hslink _ _ _).2 x).mp hx
    obtain ⟨E, hE, rfl⟩ := (hH.2 e).mp he
    rw [HBLink_len num hnum] at hlen
    refine ⟨E \ L, ?_, HBLink_ldiff num hnum E L⟩
    unfold sLink
    exact Finset.mem_image.mpr
      ⟨E, Finset.mem_filter.mpr ⟨hE, hlen, (HBLink_sub num hnum L E).mp hsub⟩, rfl⟩
  · rintro ⟨F, hF, rfl⟩
    unfold sLink at hF
    obtain ⟨E, hE, rfl⟩ := Finset.mem_image.mp hF
    obtain ⟨hE1, hlen, hLE⟩ := Finset.mem_filter.mp hE
    refine ((HBHyp_hslink _ _ _).2 _).mpr ⟨encG num E, (hH.2 _).mpr ⟨E, hE1, rfl⟩,
      by rw [HBLink_len num hnum]; exact hlen, (HBLink_sub num hnum L E).mpr hLE,
      (HBLink_ldiff num hnum E L).symm⟩

theorem HBLink_big (hnum : Function.Injective num) (hl : List (List ℕ)) (H : Hyp W)
    (hH : RepG num hl H) : RepG num (hbig hl) (big H) := by
  refine ⟨hH.1.filter _, fun e => ?_⟩
  unfold hbig big
  constructor
  · intro he
    simp only [List.mem_filter, decide_eq_true_eq] at he
    obtain ⟨he1, he2⟩ := he
    obtain ⟨E, hE, rfl⟩ := (hH.2 e).mp he1
    refine ⟨E, Finset.mem_filter.mpr ⟨hE, ?_⟩, rfl⟩
    rw [HBLink_len num hnum] at he2
    exact he2
  · rintro ⟨E, hE, rfl⟩
    rw [Finset.mem_filter] at hE
    simp only [List.mem_filter, decide_eq_true_eq, HBLink_len num hnum]
    exact ⟨(hH.2 _).mpr ⟨E, hE.1, rfl⟩, hE.2⟩

theorem HBLink_cset (hnum : Function.Injective num) (c : ℕ) (hlt : ∀ w, num w < c)
    (hsurj : ∀ n < c, ∃ w, num w = n) (hl : List (List ℕ)) (H : Hyp W)
    (hH : RepG num hl H) : hcsetCard c hl = (cSet H).card := by
  have hcount := HBLink_count num hnum hl H hH (fun e => e.length == 1) (fun E => E.card = 1)
    (fun E _ => by rw [HBLink_len num hnum]; exact Bool.eq_iff_iff.mpr (by simp))
  have hsing : H.filter (fun E => E.card = 1) =
      (univ.filter fun w => ({w} : Finset W) ∈ H).image (fun w => ({w} : Finset W)) := by
    ext E
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hE, hc⟩
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hc
      exact ⟨a, hE, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨ha, Finset.card_singleton a⟩
  have hcard : (univ : Finset W).card = c := by
    have himg : univ.image num = Finset.range c := by
      ext n
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range]
      constructor
      · rintro ⟨w, rfl⟩
        exact hlt w
      · intro hn
        exact hsurj n hn
    rw [← Finset.card_image_of_injective _ hnum, himg, Finset.card_range]
  have hsplit := Finset.card_filter_add_card_filter_not (s := (univ : Finset W))
    (fun w => ({w} : Finset W) ∈ H)
  unfold hcsetCard
  unfold cSet
  rw [hcount, hsing, Finset.card_image_of_injective _ Finset.singleton_injective]
  omega

theorem HBLink_wN (hnum : Function.Injective num) (hc : HCtx) (hD : 1 ≤ hcD hc)
    (hpad : hcK hc ≤ (hcPad hc).length) (hl : List (List ℕ)) (H : Hyp W)
    (hH : RepG num hl H) (hE : ∀ E ∈ H, E.card ≤ hcK hc) :
    (wN hc hl : ℚ) = (hcD hc : ℚ) ^ hcK hc * pw (1 / (hcD hc : ℚ)) H := by
  have hsum : (hl.map fun e => powP (hcPad hc) (hcD hc) (hcK hc - e.length)).sum
      = ∑ E ∈ H, powP (hcPad hc) (hcD hc) (hcK hc - E.card) := by
    have hset : hl.toFinset = H.image (encG num) := by
      ext e
      rw [List.mem_toFinset, Finset.mem_image]
      constructor
      · intro h
        obtain ⟨E, hE, rfl⟩ := (hH.2 e).mp h
        exact ⟨E, hE, rfl⟩
      · rintro ⟨E, hE, rfl⟩
        exact (hH.2 _).mpr ⟨E, hE, rfl⟩
    rw [← List.sum_toFinset _ hH.1, hset,
      Finset.sum_image (by intro S _ T _ h; exact HBLink_inj num hnum S T h)]
    apply Finset.sum_congr rfl
    intro E _
    rw [HBLink_len num hnum]
  unfold wN
  rw [hsum]
  unfold pw
  rw [Nat.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro E hEH
  have hEk := hE E hEH
  have hD0 : (hcD hc : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [HBSet_powP (hcPad hc) (hcD hc) (hcK hc - E.card) (by omega), Nat.cast_pow]
  obtain ⟨m, hm⟩ : ∃ m, hcK hc = m + E.card := ⟨hcK hc - E.card, by omega⟩
  have hm' : hcK hc - E.card = m := by omega
  rw [hm', hm, pow_add, one_div, inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hD0),
    mul_one]

theorem HBLink_deg (hnum : Function.Injective num) (hl : List (List ℕ)) (H : Hyp W)
    (hH : RepG num hl H) (w : W) : degL (num w) hl = deg H w := by
  have hq : ∀ E ∈ H, (encG num E).contains (num w) = decide (w ∈ E) := by
    intro E _
    refine Bool.eq_iff_iff.mpr ?_
    rw [List.contains_iff_mem, HBLink_mem, decide_eq_true_eq]
    constructor
    · rintro ⟨w', hw', h⟩
      rwa [hnum h] at hw'
    · intro h
      exact ⟨w, h, rfl⟩
  unfold degL deg
  exact HBLink_count num hnum hl H hH (fun e => e.contains (num w)) (fun E => w ∈ E) hq

theorem HBLink_deg_out (hl : List (List ℕ)) (H : Hyp W) (hH : RepG num hl H) (n : ℕ)
    (hn : ∀ w, num w ≠ n) : degL n hl = 0 := by
  unfold degL
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro e he hc
  obtain ⟨E, hE, rfl⟩ := (hH.2 e).mp he
  obtain ⟨w, _, hw⟩ := (HBLink_mem num E n).mp (List.contains_iff_mem.mp hc)
  exact hn w hw

end RingCSP.Sparse3
