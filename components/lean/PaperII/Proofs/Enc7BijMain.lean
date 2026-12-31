import PaperII.Proofs.Enc7BijBuild

/-! `enc:bijection-fixed`, the bijection: assembly, given that compressed trees are trees
(`TreeAll`) and that the term of valid fixed data has admissible outer data. -/

namespace PaperII.Batch7.Proofs.Bij

open PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6 PaperII.Batch7 PaperII.Batch7.PF
open PaperII.Batch7.Proofs PaperII.Batch7.Proofs.TreePart PaperII.Batch6.Expo

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ}

/-- The term of valid fixed data has admissible outer data (proved in `Enc7BijAdm`). -/
def AdmAll (B C : ℕ) (x : RedInput) (hTree : TreeAll x C) : Prop :=
  ∀ (F : ℕ) (s : Bool) (E : ℕ) (a : FD x C) (ha : PL F s E a),
    (Lsys x C (Xof a.1 a.2.1)).outer (tmOf a (hyp2_of hTree ha)) ∈ admSet x C B (Xof a.1 a.2.1)

theorem bij_of {B : ℕ} (hx : PFHyp B C x) (hTree : TreeAll x C) (hAdm : AdmAll B C x hTree) (F : ℕ) (s : Bool)
    (E : ℕ) (A : (Fin (k x) → Bool) → ℕ) :
    (Ncount (C := C) x F s E (νF x C) A : ℤ) =
      ∑ o ∈ (outerSet x C B).filter (Kept x C F s E), (Qo x C o).ZA A := by
  rw [rhs_eq, lhs_eq]
  push_cast
  symm
  refine Finset.sum_bij (fun p _ => psi p) (fun p hp => psi_mem hp)
    (fun p hp p' hp' h => psi_inj hp hp' h) ?_ (fun p hp => by rw [out_psi hp])
  intro a ha
  have ha' : PL F s E a := by simpa [TL] using ha
  refine ⟨⟨Xof a.1 a.2.1, tmOf a (hyp2_of hTree ha')⟩, ?_, psi_tmOf hTree ha'⟩
  unfold TR
  refine Finset.mem_sigma.2 ⟨(hyp2_of hTree ha').hX, Finset.mem_filter.2 ⟨Finset.mem_univ _,
    tmOf_valid hx hTree ha', hAdm F s E a ha', tmOf_kept hTree ha'⟩⟩

/-- **enc:bijection-fixed**, given `TreeAll` and `AdmAll`. -/
theorem bijection_of {B : ℕ} (hx : PFHyp B C x) (hTree : TreeAll x C)
    (hAdm : AdmAll B C x hTree) (F : ℕ) (s : Bool) (E : ℕ) (A : (Fin (k x) → Bool) → ℕ) :
    (Ncount (C := C) x F s E (νF x C) A : ℤ) =
      ∑ o ∈ (outerSet x C B).filter (Kept x C F s E), (Qo x C o).ZA A ∧
    ∀ o ∈ outerSet x C B, 0 ≤ (Qo x C o).ZA A :=
  ⟨bij_of hx hTree hAdm F s E A, fun o _ => za_nonneg o A⟩

end

end PaperII.Batch7.Proofs.Bij

#print axioms PaperII.Batch7.Proofs.Bij.bijection_of
