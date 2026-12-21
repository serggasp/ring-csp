module

public import RingCSP.TSPA.SubLink
public import RingCSP.TSPA.RArith
public import RingCSP.HSM.Ref
public import RingCSP.HSM.IO
public import RingCSP.HS.EntryProps
public import RingCSP.HS.Basic

@[expose] public section

namespace RingCSP.TSPA

open RingCSPSpecCont RingCSPSpecHamSparse RingCSP.Cont RingCSP.HSM

theorem MaskProps_toZ_isArc (H : Digraph) (u v : ℕ) : (toZ H).IsArc u v ↔ H.IsArc u v := by
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨b, hb, hbe⟩ := List.mem_map.mp hc
    simp only [Prod.mk.injEq] at hbe
    obtain ⟨h1, h2, -⟩ := hbe
    exact ⟨b.2.2, by rw [show (u, v, b.2.2) = b from by rw [← h1, ← h2]]; exact hb⟩
  · rintro ⟨w, hw⟩
    exact ⟨(w : ℤ), List.mem_map.mpr ⟨(u, v, w), hw, rfl⟩⟩

theorem alsxMask_eq (G : Digraph) (i : ℕ) :
    alsxMask G i = hsRef (alsxInput (toZ G) (rA G.n) i) := by
  unfold alsxMask hsRef
  rw [hsDec_alsxInput]
  rfl

theorem alsxMask_deg {G : Digraph} (hwf : G.WellFormed) (h2 : 2 ≤ G.n) {i : ℕ} {mask : List Bool}
    (h : alsxMask G i = some mask) :
    mask.length = G.arcs.length ∧ ∀ v, (outIdx (subDig G mask) v).length ≤ tDeg G.n := by
  have hZ : (toZ G).WellFormed := toZ_wf hwf
  have h2' : 2 ≤ (toZ G).n := by rw [toZ_n]; exact h2
  have hr1 : 1 ≤ rA G.n := rA_pos (by omega)
  have hrn : rA G.n ≤ (toZ G).n := by rw [toZ_n]; exact rA_le G.n
  rw [alsxMask_eq, hsRef_alsxInput (toZ G) hZ h2' hr1 hrn] at h
  split_ifs at h with hm
  obtain ⟨hlen, hdeg⟩ := (RingCSPSpecHamSparse.ZDigraph.entry_props hZ h2' hr1 hrn).1 i mask h
  refine ⟨?_, fun v => ?_⟩
  · rw [hlen]
    simp [toZ]
  · by_cases h4 : 4 ≤ G.n
    · have hd := hdeg v
      rw [toZ_sub] at hd
      rw [outIdx_len_eq]
      exact le_trans hd (alsxD_rA_le h4)
    · have hle := outIdx_le_n (subDig_wf hwf mask) v
      rw [subDig_n] at hle
      have hlog : 1 ≤ Nat.log 2 G.n := Nat.log_pos (by norm_num) h2
      have hpow := Nat.pow_le_pow_left (show 2 ≤ Nat.log 2 G.n + 1 by omega) 4
      have h16 : 16 ≤ tDeg G.n := by
        unfold tDeg
        norm_num at hpow
        exact hpow
      omega

theorem alsxMask_complete {G : Digraph} (hwf : G.WellFormed) (h2 : 2 ≤ G.n)
    {s : Fin G.n → Fin G.n} (hs : G.IsHam s) :
    ∃ i, i < (G.n * G.n) ^ rA G.n ∧ ∃ mask, alsxMask G i = some mask ∧
      ∃ s' : Fin G.n → Fin G.n, (subDig G mask).IsHam s' ∧ (subDig G mask).hamWt s' ≤ G.hamWt s := by
  have hZ : (toZ G).WellFormed := toZ_wf hwf
  have h2' : 2 ≤ (toZ G).n := by rw [toZ_n]; exact h2
  have hr1 : 1 ≤ rA G.n := rA_pos (by omega)
  have hrn : rA G.n ≤ (toZ G).n := by rw [toZ_n]; exact rA_le G.n
  have hsZ : (toZ G).IsHam s := (toZ_isHam G s).2 hs
  have hnm : ¬ (toZ G).m < (toZ G).n := by
    have hc := RingCSPSpecHamSparse.ZDigraph.hamArcs_card hZ hsZ
    have hsub : (toZ G).hamArcs s ⊆ Finset.range (toZ G).m := by
      intro j hj
      exact Finset.mem_range.2 ((RingCSPSpecHamSparse.ZDigraph.mem_hamArcs hZ).1 hj).1
    have := Finset.card_le_card hsub
    rw [hc, Finset.card_range] at this
    omega
  obtain ⟨i, hi, mask, hm, hc⟩ :=
    (RingCSPSpecHamSparse.ZDigraph.entry_props hZ h2' hr1 hrn).2 ⟨s, hsZ⟩
  unfold RingCSPSpecHamSparse.ZDigraph.ContainsMinHam at hc
  obtain ⟨s0, hs0, hmin, harc⟩ := hc
  have hG0 : G.IsHam s0 := (toZ_isHam G s0).1 hs0
  have hArc : ∀ v : Fin G.n, (subDig G mask).IsArc (v : ℕ) (s0 v : ℕ) := by
    intro v
    have ha := harc v
    rw [toZ_sub] at ha
    exact (MaskProps_toZ_isArc _ _ _).1 ha
  have hsd : (subDig G mask).IsHam s0 := ⟨fun v => hArc v, hG0.2⟩
  refine ⟨i, hi, mask, ?_, s0, hsd, ?_⟩
  · rw [alsxMask_eq, hsRef_alsxInput (toZ G) hZ h2' hr1 hrn, if_neg hnm]
    exact hm
  · rw [(subDig_ham hwf mask s0 hsd).2]
    have h1 := hmin s hsZ
    rw [toZ_hamCost G s0, toZ_hamCost G s] at h1
    exact_mod_cast h1

end RingCSP.TSPA
