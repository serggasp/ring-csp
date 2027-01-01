import PaperII.Proofs.Enc8BijGMainV03
import PaperII.Proofs.Enc8BijGMainV05
import PaperII.Proofs.Enc6Exposure2
import PaperII.Proofs.Enc6Exposure6

/-! `enc:bijection` (Part G), vertex part: **the candidate `𝔛(𝔣, T)` over `V^pot(𝔟)`.** It is the
exterior data of `T` for the frame `frD 𝔣` (ranks in `V^pot(𝔟)`), transported to `V^pot(𝔟)` along
the embedding (`XG`). For a spanning tree `T` and pin-consistent `(𝔣, T)` it passes (E)
(`enc:exposure` (ii)), and `F(𝔣, T) = Σ_Π F_loc(Π) + F_ext(𝔛)` (`enc:exposure` (vi)). -/

set_option linter.unusedSimpArgs false

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch5.Enc PaperII.Batch6 Enc8CopyGraph

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)} {r : ORec (keyData x C) (params x)}

lemma Be_pos' (x : RedInput) : 1 ≤ (params x).Be := by
  show 1 ≤ ell x.Ngen ^ 2
  have : 1 ≤ ell x.Ngen := Nat.clog_pos (by norm_num) (by omega)
  exact Nat.one_le_pow _ _ (by omega)

lemma DG_eq : DG x C = (CG b r).D := by unfold DG; rfl

variable (hb : b ∈ extBranches (keyData x C) (params x)) (hr : r ∈ recs (P := params x) b)

/-- The embedding as an order embedding. -/
def embO : Fin (CG b r).nV ↪o PV x C b := OrderEmbedding.ofStrictMono (emb hb hr) (emb_strictMono hb hr)

@[simp] lemma embO_apply (y : Fin (CG b r).nV) : embO hb hr y = emb hb hr y := rfl

/-- The exterior data of `(𝔣, T)` on `Fin |V(Γ)|` (ranks in `V^pot(𝔟)`). -/
def extD (𝔣 : (CG b r).Fields) (T : Finset (Fin (CG b r).M1)) : Expo.Cand (CG b r).nV :=
  Expo.extData (frD hb hr 𝔣) ((CG b r).gr T) (params x).Be (CG b r).D

/-- **The candidate `𝔛(𝔣, T)` over `V^pot(𝔟)`.** -/
def XG (𝔣 : (CG b r).Fields) (T : Finset (Fin (CG b r).M1)) : Expo.Cand (nPV x C b) :=
  Tr.cmap (embO hb hr) (extD hb hr 𝔣 T)

include hb hr in
/-- `T_{>j}` of the frame is the graph of `gt 𝔣 T j`. -/
lemma gr_gt_eq (𝔣 : (CG b r).Fields) (T : Finset (Fin (CG b r).M1)) (j : ℕ) :
    (CG b r).gr (CopyData.gt 𝔣 T j) = Expo.Tgt (CopyData.frame 𝔣) ((CG b r).gr T) j := by
  ext u v
  unfold Expo.Tgt Expo.above
  rw [CG.gr_adj, SimpleGraph.fromRel_adj]
  simp only [CG.gr_adj, Expo.Above, CopyData.gt, mem_filter]
  constructor
  · rintro ⟨e, ⟨he, hw⟩, hends⟩
    have hne : u ≠ v := by
      intro h; subst h
      exact CG.ends_ne _ e (by
        rcases Sym2.eq_iff.1 hends with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2])
    refine ⟨hne, Or.inl ⟨⟨e, he, hends⟩, ?_⟩⟩
    rw [← hends, frame_prio_ends' hb hr]; simpa [Expo.Prio.weight] using hw
  · rintro ⟨-, ⟨⟨e, he, hends⟩, hw⟩ | ⟨⟨e, he, hends⟩, hw⟩⟩
    · rw [← hends, frame_prio_ends' hb hr] at hw
      exact ⟨e, ⟨he, by simpa [Expo.Prio.weight] using hw⟩, hends⟩
    · rw [← hends, frame_prio_ends' hb hr] at hw
      exact ⟨e, ⟨he, by simpa [Expo.Prio.weight] using hw⟩, by rw [hends, Sym2.eq_swap]⟩

lemma status_frD (𝔣 : (CG b r).Fields) (Y : Finset (Fin (CG b r).nV)) (j : ℕ) :
    Expo.status (frD hb hr 𝔣) Y j = Expo.status (CopyData.frame 𝔣) Y j := rfl

/-- The components of `T_{>j}` are the components of `gt 𝔣 T j`. -/
lemma comps_gt (𝔣 : (CG b r).Fields) (T : Finset (Fin (CG b r).M1)) (j : ℕ) :
    (CG b r).comps (CopyData.gt 𝔣 T j) =
      univ.image (Expo.gcomp (Expo.Tgt (frD hb hr 𝔣) ((CG b r).gr T) j)) := by
  unfold CopyData.comps
  rw [gr_gt_eq hb hr, tgt_frD]

/-- Pin-consistency as the hypothesis of `enc:exposure` (ii). -/
lemma pinCons_iff (𝔣 : (CG b r).Fields) (T : Finset (Fin (CG b r).M1)) :
    CopyData.PinCons 𝔣 T ↔ ∀ j ∈ Icc 1 (CG b r).D, ∀ v,
      Expo.status (frD hb hr 𝔣) (Expo.gcomp (Expo.Tgt (frD hb hr 𝔣) ((CG b r).gr T) j) v) j ≠ .conflict := by
  unfold CopyData.PinCons
  refine forall₂_congr fun j _ => ?_
  rw [comps_gt hb hr]
  simp only [mem_image, mem_univ, true_and, forall_exists_index, forall_apply_eq_imp_iff, status_frD]

lemma stc_tree {T : Finset (Fin (CG b r).M1)} (hT : T ∈ CopyData.STC (CG b r)) : ((CG b r).gr T).IsTree := by
  unfold CopyData.STC at hT
  simp only [mem_filter, mem_univ, true_and] at hT
  exact hT.2.1

/-- **`𝔛(𝔣, T)` passes (E)** for a spanning tree `T` with `(𝔣, T)` pin-consistent. -/
theorem XG_E (𝔣 : (CG b r).Fields) {T : Finset (Fin (CG b r).M1)} (hT : T ∈ CopyData.STC (CG b r))
    (hpc : CopyData.PinCons 𝔣 T) : (XG hb hr 𝔣 T).E (params x).Be (DG x C) := by
  unfold XG
  rw [Tr.E_cmap, DG_eq (b := b) (r := r)]
  have H := Exposure2.encExposureII _ (frD hb hr 𝔣) ((CG b r).gr T) (CG b r).D (params x).Be
    (frD_hyp hb hr 𝔣 (stc_tree hT)) (Be_pos' x)
  exact ⟨H.1, H.2.1, H.2.2 ((pinCons_iff hb hr 𝔣 T).1 hpc)⟩

/-- **`F(𝔣, T)` is `Σ_Π F_loc(Π) + F_ext(𝔛(𝔣, T))`** for a spanning tree `T` with `(𝔣, T)`
pin-consistent. -/
theorem Fcount_eq (𝔣 : (CG b r).Fields) {T : Finset (Fin (CG b r).M1)} (hT : T ∈ CopyData.STC (CG b r))
    (hpc : CopyData.PinCons 𝔣 T) :
    CopyData.Fcount 𝔣 T = ∑ Q ∈ Expo.pieces (frD hb hr 𝔣) ((CG b r).gr T) (params x).Be,
        Expo.Floc (frD hb hr 𝔣) ((CG b r).gr T) (params x).Be (CG b r).D Q +
      (XG hb hr 𝔣 T).Fext (DG x C) := by
  unfold XG
  rw [Tr.Fext_cmap, DG_eq (b := b) (r := r)]
  have H := Exposure6.encExposureVI _ (frD hb hr 𝔣) ((CG b r).gr T) (CG b r).D (params x).Be
    (frD_hyp hb hr 𝔣 (stc_tree hT)) (Be_pos' x)
  have H2 := H.2.2 ((pinCons_iff hb hr 𝔣 T).1 hpc)
  unfold extD
  rw [← H2]
  unfold CopyData.Fcount
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [comps_gt hb hr]
  rfl

end

end PaperII.Batch8.G.BijG

#print axioms PaperII.Batch8.G.BijG.XG_E
#print axioms PaperII.Batch8.G.BijG.Fcount_eq
