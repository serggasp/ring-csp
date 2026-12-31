import PaperII.Proofs.Enc7BijSub

/-! `enc:bijection-fixed`: `F(𝔣, T) = Σ_h F_loc(Π_h) + F_ext(𝔛(𝔣, T))` (exposure (vi)). -/

namespace PaperII.Batch7.Proofs.Bij

open PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6 PaperII.Batch7 PaperII.Batch7.PF
open PaperII.Batch7.Proofs PaperII.Batch7.Proofs.TreePart PaperII.Batch6.Expo
open PaperII.Batch6.ExpoBase

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ}

lemma stc_tree {T : Finset (Fin (M1 x))} (hT : T ∈ STC x) : (gr x T).IsTree := by
  simp only [STC, Finset.mem_filter, Finset.mem_univ, true_and] at hT
  exact hT.2.1

lemma stc_copy {T : Finset (Fin (M1 x))} (hT : T ∈ STC x) (e : Fin (M1 x)) (he : IsCopy x e) :
    e ∈ T := by
  simp only [STC, Finset.mem_filter, Finset.mem_univ, true_and] at hT
  exact hT.1 (Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩)

lemma h0_of (𝔣 : Fields x C) {T : Finset (Fin (M1 x))} (hT : T ∈ STC x) :
    H0 (frame 𝔣) (gr x T) := ⟨stc_tree hT, fun _ => by simp [frame]⟩

lemma comps_gt (𝔣 : Fields x C) (T : Finset (Fin (M1 x))) (j : ℕ) :
    comps (gt 𝔣 T j) = Finset.univ.image (gcomp (Tgt (frame 𝔣) (gr x T) j)) := by
  unfold comps; rw [gr_gt_eq]

lemma fcount_eq (𝔣 : Fields x C) (T : Finset (Fin (M1 x))) :
    Fcount 𝔣 T = ∑ j ∈ Finset.Icc 1 (D x C), ((Finset.univ.image
      (gcomp (Tgt (frame 𝔣) (gr x T) j))).filter fun Y => status (frame 𝔣) Y j = .none).card := by
  unfold Fcount
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [comps_gt]

lemma pinCons_iff (𝔣 : Fields x C) (T : Finset (Fin (M1 x))) :
    PinCons 𝔣 T ↔ ∀ j ∈ Finset.Icc 1 (D x C), ∀ v,
      status (frame 𝔣) (gcomp (Tgt (frame 𝔣) (gr x T) j) v) j ≠ .conflict := by
  unfold PinCons
  refine forall₂_congr fun j _ => ?_
  rw [comps_gt]
  constructor
  · intro h v; exact h _ (Finset.mem_image_of_mem _ (Finset.mem_univ v))
  · intro h X hX
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hX
    exact h v

lemma fext_normC {n : ℕ} (D : ℕ) (E : Expo.Cand n) : (normC D E).Fext D = E.Fext D := by
  unfold Cand.Fext
  have hg : ∀ j, (normC D E).extGt j = E.extGt j := fun j => rfl
  have ht : (normC D E).terms = E.terms := rfl
  simp only [hg, ht]
  refine Finset.sum_congr rfl fun j hj => ?_
  congr 1
  apply Finset.filter_congr
  intro Y _
  refine forall₂_congr fun t ht' => ?_
  simp only [normC]
  rw [Finset.mem_Icc] at hj
  rw [if_pos ⟨(Finset.mem_inter.1 ht').2, hj⟩]

lemma sum_hosts {n : ℕ} {F : Frame n} {T : SimpleGraph (Fin n)} (hh : H0 F T) (Be D : ℕ)
    (g : Finset (Fin n) → ℕ) :
    ∑ h ∈ (extData F T Be D).hosts, g (pieceOf F T Be h) = ∑ Q ∈ pieces F T Be, g Q := by
  refine Finset.sum_bij (fun h _ => pieceOf F T Be h) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro h _; simp [pieces, (pieceOf_spec hh Be h).1]
  · intro h hh1 h' hh2 he
    rw [← (Exposure2.hosts_mem hh D).mp hh1, ← (Exposure2.hosts_mem hh D).mp hh2]
    exact (Exposure2.pieceOf_eq_iff_host hh).mp he
  · intro P hP
    have hP' : IsPiece F T Be P := by simpa [pieces] using hP
    obtain ⟨c, hc⟩ := piece_lc hh hP'
    refine ⟨c, (Exposure2.hosts_mem hh D).mpr (hostOf_eq hh hP' (lc_mem F T hc) hc), ?_⟩
    exact pieceOf_eq hh hP' (lc_mem F T hc)

/-- **`F(𝔣, T) = Σ_h F_loc(Π_h) + F_ext(𝔛(𝔣, T))`** for a pin-consistent spanning tree. -/
theorem fcount_split (𝔣 : Fields x C) {T : Finset (Fin (M1 x))} (hT : T ∈ STC x)
    (hpc : PinCons 𝔣 T) :
    Fcount 𝔣 T = ∑ h ∈ (Xof 𝔣 T).hosts, Floc (frame 𝔣) (gr x T) (Be x) (D x C)
      (pieceOf (frame 𝔣) (gr x T) (Be x) h) + (Xof 𝔣 T).Fext (D x C) := by
  have hF := frameHyp 𝔣 (stc_tree hT)
  have hvi := Exposure6.encExposureVI (nV x) (frame 𝔣) (gr x T) (D x C) (Be x) hF Be_pos'
  have hpc' := (pinCons_iff 𝔣 T).1 hpc
  rw [fcount_eq, hvi.2.2 hpc']
  unfold Xof
  rw [fext_normC]
  congr 1
  exact (sum_hosts (h0_of 𝔣 hT) (Be x) (D x C) _).symm

end

end PaperII.Batch7.Proofs.Bij
