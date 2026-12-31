import PaperII.Proofs.Enc8BijGMainZ03
import PaperII.Proofs.Enc8BijGMainV07
import PaperII.Proofs.Enc8BijGMainV08

/-! `enc:bijection` (Part G), vertex part: **`F_y = F_loc` computed locally.** `F_loc` is invariant
under an order embedding for a frame and a graph agreeing on the image of the piece
(`flocLocN_sm`: adjacency, priorities of the edges and pins). The terminals at a host `h` of the
exterior data are those of its piece (`termsAtN_extData`), so the terminals that the cell of `emb h`
reads from the candidate `XN 𝔣 T` are the images of the terminals of the piece (`termsAtN_XN`).
Hence, at a host, the local free count `F_y = F_loc(Π_y)` of the computed fields is `FlocLocN` of
`out_{emb y}` (the image of the piece, `asmData_out_host`) with these terminals, for every frame and
graph agreeing with `frD 𝔣` and `T` on it (`asmData_Fv_flocLocN`). -/

set_option linter.unusedSimpArgs false
set_option linter.constructorNameAsVariable false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6 PaperII.Batch6.Expo
open PaperII.Batch6.CentroidsProof

open Classical

noncomputable section

/-! ### `F_loc` along an order embedding -/

section Generic

variable {m n : ℕ} {e : Fin m ↪o Fin n}

lemma tgt_adj_iff {k : ℕ} (F : Frame k) (G : SimpleGraph (Fin k)) (j : ℕ) (u v : Fin k) :
    (Tgt F G j).Adj u v ↔ G.Adj u v ∧ j < (F.prio s(u, v)).weight := by
  unfold Tgt above
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, h | h⟩
    · exact h
    · exact ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩
  · intro h; exact ⟨h.1.ne, Or.inl h⟩

lemma restr_restr {k : ℕ} (G : SimpleGraph (Fin k)) (S : Finset (Fin k)) : restr (restr G S) S = restr G S := by
  ext u v
  simp only [restr_adj]
  tauto

lemma comp_restr {k : ℕ} (G : SimpleGraph (Fin k)) (S : Finset (Fin k)) (y : Fin k) :
    comp (restr G S) S y = comp G S y := by
  unfold comp; rw [restr_restr]

lemma restr_tgt_sm (F : Frame m) (T : SimpleGraph (Fin m)) (P : Finset (Fin m)) (Fr' : Frame n)
    (G' : SimpleGraph (Fin n)) (j : ℕ)
    (hadj : ∀ a ∈ P, ∀ c ∈ P, G'.Adj (e a) (e c) ↔ T.Adj a c)
    (hprio : ∀ a ∈ P, ∀ c ∈ P, T.Adj a c → Fr'.prio s(e a, e c) = F.prio s(a, c)) :
    restr (Tgt Fr' G' j) (Tr.sm e P) = Tr.gm e (restr (Tgt F T j) P) := by
  ext u v
  constructor
  · intro h
    rw [restr_adj] at h
    obtain ⟨h1, hu, hv⟩ := h
    obtain ⟨a, ha, rfl⟩ := Tr.mem_sm'.1 hu
    obtain ⟨c, hc, rfl⟩ := Tr.mem_sm'.1 hv
    refine Tr.gm_adj.2 ?_
    rw [restr_adj, tgt_adj_iff]
    rw [tgt_adj_iff] at h1
    have hT := (hadj a ha c hc).1 h1.1
    exact ⟨⟨hT, by rw [← hprio a ha c hc hT]; exact h1.2⟩, ha, hc⟩
  · intro h
    obtain ⟨a, c, hac, rfl, rfl⟩ := Tr.gm_adj_range h
    rw [restr_adj, tgt_adj_iff] at hac
    obtain ⟨⟨hT, hw⟩, ha, hc⟩ := hac
    rw [restr_adj, tgt_adj_iff]
    exact ⟨⟨(hadj a ha c hc).2 hT, by rw [hprio a ha c hc hT]; exact hw⟩, Tr.mem_sm.2 ha, Tr.mem_sm.2 hc⟩

lemma comp_tgt_sm (F : Frame m) (T : SimpleGraph (Fin m)) (P : Finset (Fin m)) (Fr' : Frame n)
    (G' : SimpleGraph (Fin n)) (j : ℕ)
    (hadj : ∀ a ∈ P, ∀ c ∈ P, G'.Adj (e a) (e c) ↔ T.Adj a c)
    (hprio : ∀ a ∈ P, ∀ c ∈ P, T.Adj a c → Fr'.prio s(e a, e c) = F.prio s(a, c)) (y : Fin m) :
    comp (Tgt Fr' G' j) (Tr.sm e P) (e y) = Tr.sm e (comp (Tgt F T j) P y) := by
  rw [← comp_restr, restr_tgt_sm F T P Fr' G' j hadj hprio, Tr.comp_sm, comp_restr]

lemma status_sm (F : Frame m) (Fr' : Frame n) (P Y : Finset (Fin m)) (hY : Y ⊆ P)
    (hpins : ∀ a ∈ P, Fr'.pins (e a) = F.pins a) (j : ℕ) :
    status Fr' (Tr.sm e Y) j = status F Y j := by
  unfold status
  have key : ∀ bt : Bool, (∃ v ∈ Tr.sm e Y, (j, bt) ∈ Fr'.pins v) ↔ ∃ v ∈ Y, (j, bt) ∈ F.pins v := by
    intro bt
    constructor
    · rintro ⟨v, hv, hp⟩
      obtain ⟨a, ha, rfl⟩ := Tr.mem_sm'.1 hv
      exact ⟨a, ha, by rw [← hpins a (hY ha)]; exact hp⟩
    · rintro ⟨a, ha, hp⟩
      exact ⟨e a, Tr.mem_sm.2 ha, by rw [hpins a (hY ha)]; exact hp⟩
  rw [decide_eq_decide.2 (key false), decide_eq_decide.2 (key true)]

lemma comp_subset {k : ℕ} (G : SimpleGraph (Fin k)) (S : Finset (Fin k)) (y : Fin k) : comp G S y ⊆ S := by
  unfold comp; split_ifs
  · exact filter_subset _ _
  · exact empty_subset _

/-- **`F_loc` along an order embedding**: for a frame `Fr'` and a graph `G'` on `Fin n` agreeing with
`F`, `T` on the image of `P` (adjacency, edge priorities, pins), `FlocLocN` of the images is the
`F_loc` count of `P` with terminals `Tm`. -/
theorem flocLocN_sm (F : Frame m) (T : SimpleGraph (Fin m)) (P Tm : Finset (Fin m)) (D : ℕ)
    (Fr' : Frame n) (G' : SimpleGraph (Fin n))
    (hadj : ∀ a ∈ P, ∀ c ∈ P, G'.Adj (e a) (e c) ↔ T.Adj a c)
    (hprio : ∀ a ∈ P, ∀ c ∈ P, T.Adj a c → Fr'.prio s(e a, e c) = F.prio s(a, c))
    (hpins : ∀ a ∈ P, Fr'.pins (e a) = F.pins a) :
    FlocLocN D Fr' G' (Tr.sm e P) (Tr.sm e Tm) =
      ∑ j ∈ Icc 1 D, ((P.image (comp (Tgt F T j) P)).filter fun Y =>
        Y ∩ Tm = ∅ ∧ status F Y j = .none).card := by
  unfold FlocLocN
  refine sum_congr rfl fun j _ => ?_
  have himg : (Tr.sm e P).image (comp (Tgt Fr' G' j) (Tr.sm e P)) =
      (P.image (comp (Tgt F T j) P)).image (Tr.sm e) := by
    ext Y
    constructor
    · intro hY
      obtain ⟨z, hz, rfl⟩ := mem_image.1 hY
      obtain ⟨a, ha, rfl⟩ := Tr.mem_sm'.1 hz
      exact mem_image.2 ⟨comp (Tgt F T j) P a, mem_image_of_mem _ ha,
        (comp_tgt_sm F T P Fr' G' j hadj hprio a).symm⟩
    · intro hY
      obtain ⟨Z, hZ, rfl⟩ := mem_image.1 hY
      obtain ⟨a, ha, rfl⟩ := mem_image.1 hZ
      exact mem_image.2 ⟨e a, Tr.mem_sm.2 ha, comp_tgt_sm F T P Fr' G' j hadj hprio a⟩
  rw [himg, filter_image, card_image_of_injective _ (fun A B h => Tr.sm_inj.1 h)]
  congr 1
  refine filter_congr fun Y hY => ?_
  obtain ⟨y, -, rfl⟩ := mem_image.1 hY
  simp only [Function.comp, Tr.inter_sm]
  rw [status_sm F Fr' P _ (comp_subset _ _ _) hpins]
  simp [Tr.sm]

end Generic

/-! ### Terminals at a host -/

lemma termsAtN_extData {k : ℕ} {F : Frame k} {T : SimpleGraph (Fin k)} (hh : ExpoBase.H0 F T)
    {Be D : ℕ} {h : Fin k} (hhost : hostOf F T Be h = h) :
    termsAtN (extData F T Be D) h = terminalsOf F T Be (pieceOf F T Be h) := by
  have hmemP : ∀ t, t ∈ pieceOf F T Be h ↔ hostOf F T Be t = h := by
    intro t
    constructor
    · exact Exposure2.hostOf_of_mem hh hhost
    · intro ht
      rw [← ht, Exposure2.pieceOf_hostOf hh t]
      exact (ExpoBase.pieceOf_spec hh _ t).2
  ext t
  simp only [termsAtN, extData, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and, terminalsOf, hmemP]
  constructor
  · rintro (⟨cr, ⟨⟨p, ⟨hp1, hp2⟩, rfl⟩, hcr⟩, rfl⟩ | ⟨cr, ⟨⟨p, ⟨hp1, hp2⟩, rfl⟩, hcr⟩, rfl⟩)
    · exact ⟨hcr, p.2, hp2⟩
    · exact ⟨hcr, p.1, Exposure6.isCut_symm hp2⟩
  · rintro ⟨hht, u, hu⟩
    rcases lt_or_gt_of_ne hu.1.ne with hlt | hlt
    · exact Or.inl ⟨_, ⟨⟨(t, u), ⟨hlt, hu⟩, rfl⟩, hht⟩, rfl⟩
    · exact Or.inr ⟨_, ⟨⟨(u, t), ⟨hlt, Exposure6.isCut_symm hu⟩, rfl⟩, hht⟩, rfl⟩

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)} {r : ORec (keyData x C) (params x)}
  {hb : b ∈ extBranches (keyData x C) (params x)} {hr : r ∈ recs (P := params x) b}
  {𝔣 : (CG b r).Fields} {T : Finset (Fin (CG b r).M1)}

lemma termsAtN_normC {k : ℕ} (D : ℕ) (X : Expo.Cand k) (h : Fin k) :
    termsAtN (Batch7.PF.normC D X) h = termsAtN X h := rfl

/-- **The hosts of `XN 𝔣 T`** are the images of the hosts of the exposure of `T`. -/
theorem asmData_host_iff (y : Fin (CG b r).nV) :
    emb hb hr y ∈ (XN hb hr 𝔣 T).hosts ↔ ∃ Q, IsHost (frD hb hr 𝔣) ((CG b r).gr T) (params x).Be Q y := by
  show embO hb hr y ∈ Tr.sm (embO hb hr) (extD hb hr 𝔣 T).hosts ↔ _
  rw [Tr.mem_sm]
  simp [extD, extData]

lemma asmData_host_range {z : PV x C b} (hz : z ∈ (XN hb hr 𝔣 T).hosts) : ∃ y, emb hb hr y = z := by
  have hz' : z ∈ Tr.sm (embO hb hr) (extD hb hr 𝔣 T).hosts := hz
  obtain ⟨a, -, rfl⟩ := Tr.mem_sm'.1 hz'
  exact ⟨a, rfl⟩

/-- **The terminals at a host of `XN 𝔣 T`** are the images of the terminals of its piece. -/
theorem termsAtN_XN (hT : T ∈ CopyData.STC (CG b r)) {y : Fin (CG b r).nV}
    (hy : ∃ Q, IsHost (frD hb hr 𝔣) ((CG b r).gr T) (params x).Be Q y) :
    termsAtN (XN hb hr 𝔣 T) (emb hb hr y) =
      Tr.sm (embO hb hr) (terminalsOf (frD hb hr 𝔣) ((CG b r).gr T) (params x).Be
        (pieceOf (frD hb hr 𝔣) ((CG b r).gr T) (params x).Be y)) := by
  have hh := h0_frD hb hr 𝔣 hT
  unfold XN
  rw [termsAtN_normC]
  show termsAtN (Tr.cmap (embO hb hr) (extD hb hr 𝔣 T)) (embO hb hr y) = _
  rw [Tr.termsAtN_cmap]
  unfold extD
  rw [termsAtN_extData hh ((ExpoBase.isHost_iff hh).1 hy)]

/-- **`out` at a host is the image of its piece.** -/
theorem asmData_out_host (hT : T ∈ CopyData.STC (CG b r))
    (rw : PV x C b → Batch7.PF.BW (rmaxG x C b)) (cp : Option (Batch7.PF.BW (WcG x C)))
    {y : Fin (CG b r).nV} (hy : ∃ Q, IsHost (frD hb hr 𝔣) ((CG b r).gr T) (params x).Be Q y) :
    (compA hb hr 𝔣 T rw cp y).out (emb hb hr y) =
      Tr.sm (embO hb hr) (pieceOf (frD hb hr 𝔣) ((CG b r).gr T) (params x).Be y) := by
  rw [asmData_out hT, ((asmData_facts hb hr 𝔣 hT).2.1 y).2.1 hy]

/-- **`F_y = F_loc` computed locally**: at a host `y`, for a frame `Fr'` and a graph `G'` on
`V^pot(𝔟)` agreeing with `frD 𝔣` and `T` on the image of the piece of `y` (adjacency, priorities of
the edges of `T`, pins), the local free count of the computed fields is
`FlocLocN D Fr' G' out_{emb y} (termsAtN (XN 𝔣 T) (emb y))`. -/
theorem asmData_Fv_flocLocN (hT : T ∈ CopyData.STC (CG b r))
    (rw : PV x C b → Batch7.PF.BW (rmaxG x C b)) (cp : Option (Batch7.PF.BW (WcG x C)))
    {y : Fin (CG b r).nV} (hy : ∃ Q, IsHost (frD hb hr 𝔣) ((CG b r).gr T) (params x).Be Q y)
    (Fr' : Frame (nPV x C b)) (G' : SimpleGraph (PV x C b))
    (hadj : ∀ a ∈ pieceOf (frD hb hr 𝔣) ((CG b r).gr T) (params x).Be y,
      ∀ c ∈ pieceOf (frD hb hr 𝔣) ((CG b r).gr T) (params x).Be y,
      G'.Adj (emb hb hr a) (emb hb hr c) ↔ ((CG b r).gr T).Adj a c)
    (hprio : ∀ a ∈ pieceOf (frD hb hr 𝔣) ((CG b r).gr T) (params x).Be y,
      ∀ c ∈ pieceOf (frD hb hr 𝔣) ((CG b r).gr T) (params x).Be y,
      ((CG b r).gr T).Adj a c → Fr'.prio s(emb hb hr a, emb hb hr c) = (frD hb hr 𝔣).prio s(a, c))
    (hpins : ∀ a ∈ pieceOf (frD hb hr 𝔣) ((CG b r).gr T) (params x).Be y,
      Fr'.pins (emb hb hr a) = (frD hb hr 𝔣).pins a) :
    ((compA hb hr 𝔣 T rw cp y).Fv : ℕ) =
      FlocLocN (DG x C) Fr' G' ((compA hb hr 𝔣 T rw cp y).out (emb hb hr y))
        (termsAtN (XN hb hr 𝔣 T) (emb hb hr y)) := by
  rw [asmData_Fv hT, asmData_out_host hT rw cp hy, termsAtN_XN hT hy, DG_eq (b := b) (r := r)]
  rw [flocLocN_sm (e := embO hb hr) _ _ _ _ _ Fr' G' hadj hprio hpins]
  unfold FvA
  rw [if_pos hy]
  rfl

end

end PaperII.Batch8.G.BijG

#print axioms PaperII.Batch8.G.BijG.flocLocN_sm
#print axioms PaperII.Batch8.G.BijG.termsAtN_XN
#print axioms PaperII.Batch8.G.BijG.asmData_host_iff
#print axioms PaperII.Batch8.G.BijG.asmData_Fv_flocLocN
