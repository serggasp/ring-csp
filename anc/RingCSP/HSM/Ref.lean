module

public import RingCSP.HSM.Count
public import RingCSP.HSM.ZDec
public import RingCSP.HSM.IO

@[expose] public section

namespace RingCSP.HSM

open RingCSPSpecHamSparse RingCSPSpecUniform Groundwork

theorem maskOf_eq (G : ZDigraph) {r : ℕ} (hrm : r ≤ G.m) (Z : List ℕ) :
    maskOf (hsI G r) Z =
      if (G.FamZ r Z.toFinset).Nonempty then some (G.maskZ r Z.toFinset) else none := by
  have hc : ∀ W : List ℕ, cntF (hsI G r) W = (G.FamZ r W.toFinset).card :=
    fun W => cntF_eq G hrm W
  have hins : ∀ j : ℕ, (Z ++ [j]).toFinset = insert j Z.toFinset := by
    intro j
    ext x
    simp
  have hne : ∀ S : Finset (Finset ℕ), S.Nonempty ↔ ¬ S.card = 0 := fun S => by
    rw [← Finset.card_pos, Nat.pos_iff_ne_zero]
  have hn : (hsI G r).2.1 = G.n := rfl
  have hr : (hsI G r).1 = r := rfl
  unfold maskOf finish
  simp only [hc, hins, hM_hsI, hn, hr]
  unfold ZDigraph.maskZ ZDigraph.InH
  simp only [hne]
  by_cases h0 : (G.FamZ r Z.toFinset).card = 0
  · simp [h0]
  · simp [h0]

theorem hsRef_alsxInput (G : ZDigraph) (hG : G.WellFormed) (h2 : 2 ≤ G.n) {r : ℕ}
    (hr1 : 1 ≤ r) (hrn : r ≤ G.n) (i : ℕ) :
    hsRef (alsxInput G r i) = if G.m < G.n then none else G.entry r i := by
  have key : hsPrep (hsI G r, i) =
      if G.n ≤ G.m then (decZ (hsI G r) i).map (fun Zl => (hsI G r, Zl)) else none := by
    unfold hsPrep
    rw [hM_hsI]
    rfl
  unfold hsRef
  rw [hsDec_alsxInput, key]
  by_cases hnm : G.n ≤ G.m
  · have hmn : ¬ G.m < G.n := by omega
    have hrm : r ≤ G.m := by omega
    rw [if_pos hnm, if_neg hmn]
    rcases h : decZ (hsI G r) i with _ | Zl
    · simp only [Option.map_none]
      symm
      unfold ZDigraph.entry
      rw [dif_neg]
      rintro ⟨Z, hZ, henc, _⟩
      have hc := decZ_complete hG h2 hrm hZ
      rw [henc, h] at hc
      cases hc
    · obtain ⟨hIsZ, henc, _⟩ := decZ_sound hG h2 hrm h
      simp only [Option.map_some]
      rw [maskOf_eq G hrm Zl]
      unfold ZDigraph.entry
      by_cases hne : (G.FamZ r Zl.toFinset).Nonempty
      · have hex : ∃ Z, G.IsZ r Z ∧ G.encZ r Z = i ∧ (G.FamZ r Z).Nonempty :=
          ⟨Zl.toFinset, hIsZ, henc, hne⟩
        have hch : hex.choose = Zl.toFinset :=
          G.encZ_inj hG h2 hex.choose_spec.1 hIsZ (hex.choose_spec.2.1.trans henc.symm)
        rw [dif_pos hex, if_pos hne, hch]
      · have hex : ¬ ∃ Z, G.IsZ r Z ∧ G.encZ r Z = i ∧ (G.FamZ r Z).Nonempty := by
          rintro ⟨Z, hZ, henc', hne'⟩
          have hZeq : Z = Zl.toFinset :=
            G.encZ_inj hG h2 hZ hIsZ (henc'.trans henc.symm)
          rw [hZeq] at hne'
          exact hne hne'
        rw [dif_neg hex, if_neg hne]
  · have hmn : G.m < G.n := by omega
    rw [if_neg hnm, if_pos hmn]

end RingCSP.HSM
