module

public import RingCSP.Value.Parse
public import RingCSP.Value.PrepSem
public import RingCSP.Value.Transfer
public import RingCSP.Value.TabFacts
public import RingCSP.Value.Average

@[expose] public section

namespace RingCSP.Value

open RingCSPSpec RingCSPSpecUniform RingCSPSpecValue RingCSP.Unif RingCSP.Rcsp Groundwork

/-- **V16a.** -/
theorem vPrepT_inl (h : ℕ) (I : VInst) (hh : 1 ≤ h) (hI : I.WellFormed) (b : Bool)
    (hb : vPrepT (h, toVT I) = .inl b) : b = vAns h I := by
  have hwf : VWF I.dom (toVT I).2.2 := toVT_wf I hI
  suffices hs : b = true ↔ I.HasCost h by
    cases hv : vAns h I
    · cases b
      · rfl
      · exact absurd ((vAns_eq_true h I).mpr (hs.mp rfl)) (by simp [hv])
    · exact hs.mpr ((vAns_eq_true h I).mp hv)
  have hd : (toVT I).2.1 = I.dom := rfl
  simp only [vPrepT, hd] at hb
  split_ifs at hb with h1 h2 h3
  · cases hb
    simp only [true_iff]
    exact hasCost_of_kap h I hI h1
  · cases hb
    simp only [Bool.false_eq_true, false_iff]
    rw [hasCost_iff_costR h I hI (by omega)]
    rintro ⟨φ, -, hφ⟩
    rw [List.isEmpty_iff] at h2
    rw [h2] at hφ
    simp [costR] at hφ
    omega
  · cases hb
    simp only [true_iff]
    rw [hasCost_iff_costR h I hI (by omega)]
    have hR : remV (h - kapV h I.dom (toVT I).2.2) I.dom (toVT I).2.2 ≠ [] := by
      intro he; simp [he] at h2
    rw [transfer_iff I.dom (toVT I).2.2 _ _ hwf hR]
    set h' := h - kapV h I.dom (toVT I).2.2 with hh'
    set R := remV h' I.dom (toVT I).2.2 with hRdef
    have hm : (vS I.dom R).m = R.length := rfl
    have hlen : 0 < R.length := List.length_pos_of_ne_nil hR
    have hD1 : 1 ≤ tabLenMax R := by
      have := card_assign_le I.dom (toVT I).2.2 h' hwf hR ⟨0, by rw [hm]; exact hlen⟩
      have hp : 0 < Fintype.card ((vS I.dom (remV h' I.dom (toVT I).2.2)).Assign
          ((vS I.dom (remV h' I.dom (toVT I).2.2)).scope ⟨0, by rw [hm]; exact hlen⟩)) :=
        Fintype.card_pos_iff.mpr ⟨fun x => ⟨0, (vS I.dom R).dom_pos x⟩⟩
      exact le_trans hp this
    exact exists_ge_of_avg (vS I.dom R) (costF (vS I.dom R) I.dom R) (tabLenMax R) h' hD1
      (costF_pos I.dom (toVT I).2.2 h' hwf hR (by omega))
      (card_assign_le I.dom (toVT I).2.2 h' hwf hR) (by rw [hm]; exact h3)

end RingCSP.Value
