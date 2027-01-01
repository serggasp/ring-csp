import PaperII.Proofs.Enc7BijFcount

/-! `enc:bijection-fixed`: `𝔛(𝔣, T)` passes `(E)` for a pin-consistent spanning tree. -/

namespace PaperII.Batch7.Proofs.Bij

open PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6 PaperII.Batch7 PaperII.Batch7.PF
open PaperII.Batch7.Proofs PaperII.Batch7.Proofs.TreePart PaperII.Batch6.Expo
open PaperII.Batch6.ExpoBase

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ}

lemma normC_E1 {n : ℕ} (D : ℕ) (E : Expo.Cand n) : (normC D E).E1 ↔ E.E1 := Iff.rfl

lemma normC_massOf {n : ℕ} (D : ℕ) (E : Expo.Cand n) {H : Finset (Fin n)} (hH : H ⊆ E.hosts) :
    (normC D E).massOf H = E.massOf H := by
  unfold Cand.massOf
  refine Finset.sum_congr rfl fun h hh => ?_
  simp [normC, hH hh]

lemma comp_sub {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (y : Fin n) :
    comp G S y ⊆ S := by
  unfold comp; split_ifs
  · exact Finset.filter_subset _ _
  · exact Finset.empty_subset _

lemma normC_centroid {n : ℕ} (D : ℕ) (E : Expo.Cand n) {H : Finset (Fin n)} (hH : H ⊆ E.hosts)
    (c : Fin n) : (normC D E).CentroidProp H c ↔ E.CentroidProp H c := by
  unfold Cand.CentroidProp
  have hq : (normC D E).quot = E.quot := rfl
  have hcu : (normC D E).cuts = E.cuts := rfl
  rw [hq, hcu]
  constructor
  · rintro ⟨hc, hex, hh⟩
    refine ⟨hc, by simpa [normC, hH hc] using hex, fun y hy => ?_⟩
    have hs : comp E.quot (H.erase c) y ⊆ E.hosts :=
      (comp_sub _ _ _).trans ((Finset.erase_subset _ _).trans hH)
    have := hh y hy
    rwa [normC_massOf D E hs, normC_massOf D E hH] at this
  · rintro ⟨hc, hex, hh⟩
    refine ⟨hc, by simpa [normC, hH hc] using hex, fun y hy => ?_⟩
    have hs : comp E.quot (H.erase c) y ⊆ E.hosts :=
      (comp_sub _ _ _).trans ((Finset.erase_subset _ _).trans hH)
    rw [normC_massOf D E hs, normC_massOf D E hH]
    exact hh y hy

lemma normC_passes {n : ℕ} (D Be : ℕ) (E : Expo.Cand n) {H : Finset (Fin n)}
    (h : E.Passes Be H) (hH : H ⊆ E.hosts) : (normC D E).Passes Be H := by
  induction h with
  | small hm hex =>
    rename_i hh
    have hm' : hh ∈ E.hosts := hH (Finset.mem_singleton_self _)
    refine Cand.Passes.small ?_ ?_
    · simpa [normC, hm'] using hm
    · simpa [normC, hm'] using hex
  | big hm hc hmin hsub ih =>
    rename_i H' c
    refine Cand.Passes.big ?_ ((normC_centroid D E hH c).2 hc) ?_ ?_
    · rwa [normC_massOf D E hH]
    · intro c' hc'; exact hmin c' ((normC_centroid D E hH c').1 hc')
    · intro y hy
      exact ih y hy ((comp_sub _ _ _).trans ((Finset.erase_subset _ _).trans hH))

/-- **`𝔛(𝔣, T)` passes `(E)`** for a pin-consistent spanning tree containing the copy edges. -/
theorem xof_E (𝔣 : Fields x C) {T : Finset (Fin (M1 x))} (hT : T ∈ STC x) (hpc : PinCons 𝔣 T) :
    (Xof 𝔣 T).E (Be x) (D x C) := by
  have hF := frameHyp 𝔣 (stc_tree hT)
  obtain ⟨h1, h2, h3⟩ := Exposure2.encExposureII (nV x) (frame 𝔣) (gr x T) (D x C) (Be x) hF Be_pos'
  refine ⟨(normC_E1 _ _).2 h1, normC_passes _ _ _ h2 le_rfl, (normC_E3 _ _).2 (h3 ?_)⟩
  exact (pinCons_iff 𝔣 T).1 hpc

end

end PaperII.Batch7.Proofs.Bij
