import PaperII.Proofs.Enc8BijGRHS

/-! `enc:bijection` (Part G): **the left sides as finite sums.** `N_{σ,E}(A)` is a `finsum` over the
valid final terms and `N^tr_{σ,E}` the cardinality of a set of trial terms; once an encoding map
is a bijection onto the pairs `TRG` (resp. the trial terms `TRT`) of the right side, carrying the
weight `A(aU)` to the output weight, both sides agree. This reduces `G.EncBijectionGM` to the two
bijections. -/

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ}

/-- The valid final terms of the class `F` and the case `σE` (for the naming `ν`). -/
def SL (b : ExtBranch (keyData x C)) (ν : NamingG x C b) (nm : Nums) (F : ℕ) (σE : ℤ × ℤ) :
    Set (FinalTerm x C b) :=
  {τ : FinalTerm x C b | τ.Cond nm F ∧ τ.ValidNu ν ∧ τ.case = σE}

/-- **`N_{σ,E}(A)` as a finite sum**, given a bijection of the valid final terms onto a finset
`T` of some type, carrying the weights. -/
theorem nfinNu_eq_sum {ι : Type*} (b : ExtBranch (keyData x C)) (ν : NamingG x C b) (nm : Nums)
    (F : ℕ) (A : (Fin x.U.card → Bool) → ℕ) (σE : ℤ × ℤ) (T : Finset ι)
    (enc : FinalTerm x C b → ι) (g : ι → ℕ) (hb : Set.BijOn enc (SL b ν nm F σE) ↑T)
    (hw : ∀ τ ∈ SL b ν nm F σE, A (aUG x C b τ.r τ.f) = g (enc τ)) :
    NfinNu b ν nm F A σE = ∑ p ∈ T, g p := by
  unfold NfinNu
  rw [← finsum_mem_coe_finset]
  exact finsum_mem_eq_of_bijOn enc hb hw

/-- **The first half of `enc:bijection`** from an encoding bijection of the valid final terms onto
the pairs `TRG` of the right side that carries `A(aU)` to `A(out)`. -/
theorem lhs_main (b : ExtBranch (keyData x C)) (F : ℕ) (σE : ℤ × ℤ)
    (A : (Fin x.U.card → Bool) → ℕ)
    (enc : FinalTerm x C b → Σ X : Expo.Cand (nPV x C b), (Lsys b (rowsOf (P := params x) b) X).Term)
    (hb : Set.BijOn enc (SL b (nuPot x C b) (numsG x C b x.μ') F σE) ↑(TRG b F σE))
    (hw : ∀ τ ∈ SL b (nuPot x C b) (numsG x C b x.μ') F σE,
      A (aUG x C b τ.r τ.f) = A ((Lsys b (rowsOf (P := params x) b) (enc τ).1).out (enc τ).2)) :
    (NfinNu b (nuPot x C b) (numsG x C b x.μ') F A σE : ℤ) =
      ∑ o ∈ (outerSetG x C b).filter (KeptG x C b F σE), (Qo o).ZA A := by
  rw [rhs_eq, nfinNu_eq_sum b _ _ F A σE (TRG b F σE) enc
    (fun p => A ((Lsys b (rowsOf (P := params x) b) p.1).out p.2)) hb hw]
  push_cast
  rfl

/-- The valid trial terms of the case `σE`. -/
def SLT (b : ExtBranch (keyData x C)) (S : List (Row (keyData x C))) (Rpf0 : ℕ) (σE : ℤ × ℤ) :
    Set (TrialTerm (keyData x C) (params x) S) :=
  {τ | τ.Cond b S Rpf0 ∧ τ.Valid b ∧ τ.case = σE}

/-- **`N^tr_{σ,E}` as a cardinality**, given a bijection onto a finset. -/
theorem ntr_eq_card {ι : Type*} (b : ExtBranch (keyData x C)) (S : List (Row (keyData x C)))
    (Rpf0 : ℕ) (σE : ℤ × ℤ) (T : Finset ι) (enc : TrialTerm (keyData x C) (params x) S → ι)
    (hb : Set.BijOn enc (SLT b S Rpf0 σE) ↑T) :
    Ntr (P := params x) b S Rpf0 σE = T.card := by
  unfold Ntr
  rw [← Set.ncard_coe_finset, ← hb.image_eq]
  exact hb.injOn.ncard_image.symm

/-- **The second half of `enc:bijection`** from an encoding bijection of the valid trial terms
onto the trial terms `TRT` of the right side. -/
theorem lhs_tr_main (b : ExtBranch (keyData x C)) (S : List (Row (keyData x C))) (σE : ℤ × ℤ)
    (enc : TrialTerm (keyData x C) (params x) S → (Ltr b S).Term)
    (hb : Set.BijOn enc (SLT b S (numsG x C b 0).Rpf σE) ↑(TRT b S σE)) :
    (Ntr (P := params x) b S (numsG x C b 0).Rpf σE : ℤ) =
      ∑ o ∈ (admSetT x C b S).filter (KeptTr x C b S σE), Z0 (Qtr o) := by
  rw [rhs_tr_eq, ntr_eq_card b S _ σE _ enc hb]

end

end PaperII.Batch8.G.BijG

#print axioms PaperII.Batch8.G.BijG.lhs_main
#print axioms PaperII.Batch8.G.BijG.lhs_tr_main
