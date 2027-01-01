import PaperII.Proofs.Enc7BijTreeG
import PaperII.Proofs.Enc7BijAdm8

/-! `enc:bijection-fixed`: `TreeAll` (the compressed trees of `𝔛(𝔣, T)` are trees) and the
statement `PF.EncBijectionFixedM`. -/

namespace PaperII.Batch7.Proofs.Bij

open PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6 PaperII.Batch7 PaperII.Batch7.PF
open PaperII.Batch7.Proofs PaperII.Batch7.Proofs.TreePart PaperII.Batch6.Expo
open PaperII.Batch6.ExpoBase PaperII.Batch6.Exposure6 PaperII.Batch6.ExpoSteiner

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ}

/-- **`TreeAll`**: the compressed trees of the exterior data `𝔛(𝔣, T)` are trees. -/
theorem treeAll : TreeAll x C := by
  intro 𝔣 T hT h hhost hne
  set F := frame 𝔣 with hFdef
  set G := gr x T with hGdef
  have hF := frameHyp 𝔣 (stc_tree hT)
  have hh : H0 F G := h0_of 𝔣 hT
  have hTm := termsAt_eq hh (xof_agree 𝔣 T) hhost
  set P := pieceOf F G (Be x) h with hPdef
  have hPpiece : IsPiece F G (Be x) P := (pieceOf_spec hh (Be x) h).1
  have hhost' : hostOf F G (Be x) h = h := by
    have : h ∈ (extData F G (Be x) (D x C)).hosts := hhost
    exact (Exposure2.hosts_mem hh (D x C)).1 this
  set E := (Xof 𝔣 T).comps.filter fun cr => cr.host = h with hEdef
  -- records hosted at `h` are compressed edges of `P`
  have hrec : ∀ cr ∈ E, CompEdge F G (Be x) P cr.u cr.v cr.label := by
    intro cr hcr
    rw [Finset.mem_filter] at hcr
    obtain ⟨u, v, ℓ, -, hℓ, rfl⟩ := (mem_comps_xof hT).1 hcr.1
    have hhu : hostOf F G (Be x) u = h := hcr.2
    have hPu : pieceOf F G (Be x) u = P := by
      rw [← Exposure2.pieceOf_hostOf hh u, hhu]
    rw [hPu] at hℓ
    exact hℓ
  -- compressed edges of `P` with `u < v` are records hosted at `h`
  have hrec' : ∀ u v ℓ, u < v → CompEdge F G (Be x) P u v ℓ →
      (⟨h, u, v, ℓ⟩ : Expo.CompRec (nV x)) ∈ E := by
    intro u v ℓ huv hℓ
    have huP : u ∈ P := compEdge_mem hℓ
    have hPu : pieceOf F G (Be x) u = P := pieceOf_eq hh hPpiece huP
    have hhu : hostOf F G (Be x) u = h := Exposure2.hostOf_of_mem hh hhost' huP
    rw [Finset.mem_filter]
    refine ⟨(mem_comps_xof hT).2 ⟨u, v, ℓ, huv, by rw [hPu]; exact hℓ, by rw [hhu]⟩, rfl⟩
  -- the graph
  have hG : (SimpleGraph.fromRel fun a b => ∃ cr ∈ E, cr.u = a ∧ cr.v = b) =
      CT.Gcv F G (Be x) P := by
    ext a b
    rw [CT.gcv_adj, SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨-, ⟨cr, hcr, rfl, rfl⟩ | ⟨cr, hcr, rfl, rfl⟩⟩
      · exact ⟨_, hrec cr hcr⟩
      · exact ⟨_, compEdge_symm (hrec cr hcr)⟩
    · rintro ⟨ℓ, hℓ⟩
      refine ⟨compEdge_ne hℓ, ?_⟩
      rcases lt_or_gt_of_ne (compEdge_ne hℓ) with hlt | hlt
      · exact Or.inl ⟨_, hrec' a b ℓ hlt hℓ, rfl, rfl⟩
      · exact Or.inr ⟨_, hrec' b a ℓ hlt (compEdge_symm hℓ), rfl, rfl⟩
  have hne' : (terminalsOf F G (Be x) P).Nonempty := by rw [← hTm]; exact hne
  have htree := CT.gcv_tree hh hF.2.1 hPpiece hne'
  -- the vertex set
  have hV : termsAt (Xof 𝔣 T) h ∪ E.image Expo.CompRec.u ∪ E.image Expo.CompRec.v =
      compVerts F G (Be x) P := by
    apply Finset.Subset.antisymm
    · intro y hy
      simp only [Finset.mem_union, Finset.mem_image] at hy
      rcases hy with (hy | ⟨cr, hcr, rfl⟩) | ⟨cr, hcr, rfl⟩
      · rw [hTm] at hy
        exact Finset.mem_union_left _ hy
      · exact (hrec cr hcr).1
      · exact (hrec cr hcr).2.1
    · intro u hu
      by_cases hut : u ∈ terminalsOf F G (Be x) P
      · rw [← hTm] at hut
        exact Finset.mem_union_left _ (Finset.mem_union_left _ hut)
      · obtain ⟨t, ht⟩ := hne'
        have htc : t ∈ compVerts F G (Be x) P := Finset.mem_union_left _ ht
        have hut' : u ≠ t := fun he => hut (he ▸ ht)
        obtain ⟨w⟩ := htree.1.2 u hu t htc
        cases w with
        | nil => exact absurd rfl hut'
        | cons hadj _ =>
          have hadj' := ((CentroidsProof.restr_adj _ _ _ _).1 hadj).1
          rw [← hG, SimpleGraph.fromRel_adj] at hadj'
          rcases hadj'.2 with ⟨cr, hcr, h1, -⟩ | ⟨cr, hcr, -, h2⟩
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image.2 ⟨cr, hcr, h1⟩))
          · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨cr, hcr, h2⟩)
  show Asm.IsTreeOn (SimpleGraph.fromRel fun a b => ∃ cr ∈ E, cr.u = a ∧ cr.v = b)
    (termsAt (Xof 𝔣 T) h ∪ E.image Expo.CompRec.u ∪ E.image Expo.CompRec.v)
  rw [hG, hV]
  exact htree

end

/-- **enc:bijection-fixed** (`PF.EncBijectionFixedM`). -/
theorem encBijectionFixedM : PF.EncBijectionFixedM := fun _B _C _x hx F s E A =>
  bijection_of hx treeAll (admAll hx treeAll) F s E A

end PaperII.Batch7.Proofs.Bij

#print axioms PaperII.Batch7.Proofs.Bij.treeAll
#print axioms PaperII.Batch7.Proofs.Bij.encBijectionFixedM
