import PaperII.Proofs.Enc7TreeComp

/-! `enc:tree-part`: the check (C7) at a host, read in terms of the exposure of `(𝔣, T)`. -/

namespace PaperII.Batch7.Proofs.TreePart

open PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6 PaperII.Batch7 PaperII.Batch7.PF
open PaperII.Batch7.Proofs PaperII.Batch6.Expo PaperII.Batch6.Asm PaperII.Batch6.CentroidsProof
open PaperII.Batch6.ExpoBase

open Classical

variable {x : RedInput} {C : ℕ}

section Congr

variable {P : Finset (Fin (nV x))} {a b : Fields x C} {G T : SimpleGraph (Fin (nV x))}

lemma compAbove_congr (hA : FAgree P a b) (hG : G ≤ Γ x) (hr : restr G P = restr T P)
    (θ : Cutoff) (y : Fin (nV x)) :
    comp (Expo.above (frame a) G θ) P y = comp (Expo.above (frame b) T θ) P y :=
  comp_congr (restr_above_congr hr
    (fun u hu v _ huv => frame_prio_congr hA (hG huv) (Or.inl hu)) θ) subset_rfl y

lemma compTgt_congr (hA : FAgree P a b) (hG : G ≤ Γ x) (hr : restr G P = restr T P)
    (j : ℕ) (y : Fin (nV x)) :
    comp (Tgt (frame a) G j) P y = comp (Tgt (frame b) T j) P y :=
  compAbove_congr hA hG hr _ y

lemma statusP (hA : FAgree P a b) {Y : Finset (Fin (nV x))} (hY : Y ⊆ P) (j : ℕ) :
    status (frame a) Y j = status (frame b) Y j :=
  status_congr (fun _ hv => pins_congr hA (hY hv)) j

lemma flocLoc_congr (hA : FAgree P a b) (hG : G ≤ Γ x) (hr : restr G P = restr T P)
    (Tm : Finset (Fin (nV x))) :
    FlocLoc (C := C) (frame a) G P Tm = FlocLoc (C := C) (frame b) T P Tm := by
  unfold FlocLoc
  apply Finset.sum_congr rfl
  intro j _
  have hc : comp (Tgt (frame a) G j) P = comp (Tgt (frame b) T j) P :=
    funext (compTgt_congr hA hG hr j)
  rw [hc]
  congr 1
  apply Finset.filter_congr
  intro Y hY
  obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hY
  rw [statusP hA (comp_subset _ _ _) j]

lemma nuLoc_congr (X : Expo.Cand (nV x)) (hA : FAgree P a b) (hG : G ≤ Γ x)
    (hr : restr G P = restr T P) (Tm : Finset (Fin (nV x))) (θ : Cutoff) (y : Fin (nV x)) :
    nuLoc X (frame a) G P Tm θ y = nuLoc X (frame b) T P Tm θ y := by
  unfold nuLoc
  simp only [compAbove_congr hA hG hr θ y]

end Congr

lemma grS_le (S : Finset (Fin (nV x))) (T : Finset (Fin (M1 x))) : grS S T ≤ Γ x :=
  (restr_le _ _).trans (gr_le_Γ T)

variable {X : Expo.Cand (nV x)} {pr : Fin (nV x) → Prim x C} {cp : Fin (nV x) → Comp x C}

/-- **(C7) at a host in global terms**: with `F`, `T` the frame and tree of the primary fields
and `P` the piece of the host. -/
theorem c7_global (hX : X ∈ candSet x C) (hE : X.E (Be x) (D x C))
    (hP : ∀ v, PrimShape v (pr v)) (hC : ∀ v, CompShape v (cp v)) (hV : Pass X pr cp)
    {h : Fin (nV x)} (hh : h ∈ X.hosts) :
    let F := frame (primData pr).1
    let T := gr x (primData pr).2.1
    let P := pieceOf F T (Be x) h
    compTreeLoc F T P (terminalsOf F T (Be x) P) h = X.comps.filter (fun cr => cr.host = h) ∧
    (∀ t ∈ terminalsOf F T (Be x) P, ∀ j ∈ Finset.Icc 1 (D x C),
      status F (comp (Tgt F T j) P t) j = X.status t j) ∧
    (∀ j ∈ Finset.Icc 1 (D x C), ∀ y ∈ P, comp (Tgt F T j) P y ∩ terminalsOf F T (Be x) P = ∅ →
      status F (comp (Tgt F T j) P y) j ≠ .conflict) ∧
    ((cp h).Fv : ℕ) = Floc F T (Be x) (D x C) P ∧
    (∀ y ∈ P, ∀ e ∈ edgesAt x y, ¬ IsCopy x e → e ∉ (primData pr).2.1 →
      ∀ cd, (pr (ends x e).1).own.code = some cd →
      cd.1.check (wν x) (nameW x (nuLoc X F T P (terminalsOf F T (Be x) P)
        (.prio (prio (primData pr).1 e)) y))) := by
  intro F T P
  obtain ⟨ht, hag, -, hout⟩ := sound_core hX hE hP hC hV
  have hH : H0 F T := ⟨ht, fun _ => by simp [F, frame]⟩
  have hPo : (cp h).out h = P := hout h hh
  obtain ⟨vw, hvw, -, -, -, -, -, hcomp, hstat, hnoconf, hF, hc7b⟩ := (hV h).c7 hh
  obtain ⟨hA, hrestr, hmem, hcode⟩ := view_out hP hC hV h hvw
  rw [hPo] at hA hrestr hmem hcode hcomp hstat hnoconf hF hc7b
  rw [termsAt_eq hH hag hh] at hcomp hstat hnoconf hF hc7b
  have hr : restr (grS P vw.2.1) P = restr T P := by
    unfold grS; rw [restr_restr _ subset_rfl, hrestr]
  have hG := grS_le P vw.2.1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← hcomp]
    exact (compTreeLoc_congr hr (fun u hu v _ huv => frame_prio_congr hA (hG huv) (Or.inl hu))
      h).symm
  · intro t ht' j hj
    rw [← hstat t ht' j hj, compTgt_congr hA hG hr j t, statusP hA (comp_subset _ _ _) j]
  · intro j hj y hy hY
    have := hnoconf j hj y hy (by rw [compTgt_congr hA hG hr j y]; exact hY)
    rwa [compTgt_congr hA hG hr j y, statusP hA (comp_subset _ _ _) j] at this
  · rw [hF, flocLoc_congr hA hG hr]
    rfl
  · intro y hy e he hc heT cd hcd
    have hn : Near P e := by
      unfold Near; rcases mem_edgesAt_iff.1 he with h1 | h1 <;> rw [h1] <;> simp [hy]
    have := hc7b y hy e he cd (by rw [hcode e]; simp [hc, hn, hcd])
      (fun h' => heT ((hmem e hn).1 h'))
    rw [nuLoc_congr X hA hG hr, prio_congr hA hn] at this
    exact this

end PaperII.Batch7.Proofs.TreePart
