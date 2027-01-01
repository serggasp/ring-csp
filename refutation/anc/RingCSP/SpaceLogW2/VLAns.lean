module

public import RingCSP.SpaceLogW2.VLGf
public import RingCSP.Value.PrepSem
public import RingCSP.Value.Transfer
public import RingCSP.Value.TabFacts

@[expose] public section

namespace RingCSP.SpaceLogW2

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecValue RingCSP.Unif RingCSP.Cont RingCSP.Value RingCSP.WFree

/-- **V3.** The accumulator of the loop. -/
theorem vlAcc_fold (N : ℕ) (v : ℕ → ℕ) :
    (List.range N).foldl (fun c y => vlAcc c y (v y)) false = decide (∃ i < N, v i ≠ 0) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.foldl_append, ih]
    simp only [List.foldl_cons, List.foldl_nil, vlAcc]
    rw [← Bool.decide_or, decide_eq_decide]
    constructor
    · rintro (⟨i, hi, hv⟩ | hv)
      · exact ⟨i, by omega, hv⟩
      · exact ⟨N, Nat.lt_succ_self N, hv⟩
    · rintro ⟨i, hi, hv⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h1 | h1
      · exact Or.inl ⟨i, h1, hv⟩
      · subst h1
        exact Or.inr hv

/-- Helper: the nonzero-count condition as a sum condition on the reduced shape. -/
theorem VLAns_key (dom : List ℕ) (C : List VCon) (h' : ℕ) (hR : remV h' dom C ≠ []) :
    (∃ i < ((remV h' dom C).length - 1) * h' + 1,
        (Finset.univ.filter fun φ : (vS dom (remV h' dom C)).FullAssign =>
          ∑ c, costF (vS dom (remV h' dom C)) dom (remV h' dom C) c (fun x => φ x) = h' + i).card
          ≠ 0) ↔
      ∃ φ : (vS dom (remV h' dom C)).FullAssign,
        h' ≤ ∑ c, costF (vS dom (remV h' dom C)) dom (remV h' dom C) c (fun x => φ x) := by
  simp only [ne_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ, not_forall,
    exists_prop, true_and, not_not]
  constructor
  · rintro ⟨i, -, φ, hφ⟩
    exact ⟨φ, by rw [hφ]; omega⟩
  · rintro ⟨φ, hφ⟩
    have hm : (vS dom (remV h' dom C)).m = (remV h' dom C).length := rfl
    have hpos : 0 < (remV h' dom C).length := List.length_pos_iff.mpr hR
    have hle : ∑ c, costF (vS dom (remV h' dom C)) dom (remV h' dom C) c (fun x => φ x) ≤
        (remV h' dom C).length * h' := by
      have := Finset.sum_le_card_nsmul Finset.univ
        (fun c => costF (vS dom (remV h' dom C)) dom (remV h' dom C) c (fun x => φ x)) h'
        (fun c _ => costF_le (vS dom (remV h' dom C)) dom C h' c (fun x => φ x))
      simpa [Finset.card_univ, Fintype.card_fin, smul_eq_mul, hm] using this
    obtain ⟨L, hL⟩ : ∃ L, (remV h' dom C).length = L + 1 := ⟨(remV h' dom C).length - 1, by omega⟩
    obtain ⟨s, hs⟩ : ∃ s, ∑ c, costF (vS dom (remV h' dom C)) dom (remV h' dom C) c
        (fun x => φ x) = s := ⟨_, rfl⟩
    have hexp : (L + 1) * h' = L * h' + h' := by ring
    rw [hs] at hφ hle
    rw [hL, hexp] at hle
    refine ⟨s - h', ?_, φ, ?_⟩
    · rw [hL, Nat.add_sub_cancel]
      omega
    · rw [hs]
      omega

/-- **V3.** Some round returns a nonzero coefficient iff some assignment has cost at least `h`. -/
theorem vlAns_iff (h : ℕ) (I : VInst) (hh : 1 ≤ h) (hI : I.WellFormed) (p : VPrep)
    (hp : vPrepT (h, toVT I) = .inr p) :
    (∃ i < vlLen p, gfCoef vlEv (vlBC p) (p.h' + i) ≠ 0) ↔ I.HasCost h := by
  have hg := vlBC_gfCoef h I hI p hp
  obtain ⟨hk, hR, -, hpe⟩ := vPrepT_inr hp
  have hwf : VWF I.dom (toVT I).2.2 := toVT_wf I hI
  have hdom : (toVT I).2.1 = I.dom := rfl
  rw [hdom] at hk hR hpe
  simp only [hg]
  subst hpe
  have hT := hasCost_iff_costR h I hI hk
  have hT2 := transfer_iff I.dom (toVT I).2.2 (h - kapV h I.dom (toVT I).2.2)
    (h - kapV h I.dom (toVT I).2.2) hwf hR
  rw [hT, hT2]
  exact VLAns_key I.dom (toVT I).2.2 (h - kapV h I.dom (toVT I).2.2) hR

end RingCSP.SpaceLogW2
