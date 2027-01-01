import PaperII.Proofs.Enc7TreeII4

/-! **`enc:tree-part`** (`PF.EncTreePartM`): assembly of parts (i) and (ii). -/

namespace PaperII.Batch7.Proofs.TreePart

open PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6 PaperII.Batch7 PaperII.Batch7.PF
open PaperII.Batch7.Proofs PaperII.Batch6.Expo PaperII.Batch6.Asm PaperII.Batch6.CentroidsProof
open PaperII.Batch6.ExpoBase

open Classical

variable {x : RedInput} {C : ℕ} {X : Expo.Cand (nV x)} {pr : Fin (nV x) → Prim x C}

lemma Hyp2.vchecks (H : Hyp2 X pr) (v : Fin (nV x)) :
    VChecks567 x C X v (pr v) (cpOf X pr v) (rcEz (zz pr (cpOf X pr)) v)
      (rcAz (zz pr (cpOf X pr)) v) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := H.checks56 v
  exact ⟨h1, h2, h3, h4, h5, h6, h7, H.check7 v⟩

/-- **enc:tree-part**. -/
theorem encTreePartM : PF.EncTreePartM := by
  intro B C x _ X hX hE
  refine ⟨fun zv hzv => ?_, fun pr hP => ?_⟩
  · have hP : ∀ v, PrimShape v ((fun v => (zv v).1.1) v) := fun v => (zv v).2.1
    have hC : ∀ v, CompShape v ((fun v => (zv v).1.2) v) := fun v => (zv v).2.2
    exact part_i hX hE hP hC hzv
  · intro d hST hXeq hPin hcodes Good
    have H : Hyp2 X pr := ⟨hX, hE, hP, hST, hXeq, hPin, hcodes⟩
    have hgood : ∀ cp, Good cp ↔ (∀ v, CompShape v (cp v)) ∧ Pass X pr cp := fun _ => Iff.rfl
    refine ⟨⟨cpOf X pr, (hgood _).2 ⟨H.compShape, H.vchecks⟩, fun cp hcp => ?_⟩, fun cp hcp v => ?_⟩
    · obtain ⟨hC, hV⟩ := (hgood _).1 hcp
      exact good_unique hX hE hP hC hV H.compShape H.vchecks
    · obtain ⟨hC, hV⟩ := (hgood _).1 hcp
      exact good_descr hX hE hP hC hV v

end PaperII.Batch7.Proofs.TreePart

#print axioms PaperII.Batch7.Proofs.TreePart.encTreePartM
