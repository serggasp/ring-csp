import PaperII.Proofs.Enc8BijGMainLenArr
import PaperII.Proofs.Enc8BijGMainLenEdge

/-! `enc:bijection` (Part G): **admissibility of a kept locally valid term of `ℒ_{𝔟,F,𝔛}`, reduced
to the assembly kind.** With the edge kind (`main_edge_len_le`) and the array and junction kind
(`main_arr_len_le`), the hypotheses of `admM_of_kept''` that remain are the length of the assembly
kind (`≤ lTm 4`) and the assembly weight `Σ_k 2^k cnt_k ≤ 4𝔡 m_tot`. -/

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6

open Classical

noncomputable section

variable {x : RedInput} {C B : ℕ} {b : ExtBranch (keyData x C)}

/-- **The lengths of the kinds edge and array of a kept locally valid term** whose record lies in
`𝓡_𝔟`, in the form of the hypothesis `hL` of `admM_of_kept''`, given the assembly kind. -/
theorem kept_len_of_asm (hH : x.Hyp B C) (hb : b ∈ extBranches (keyData x C) (params x)) {F : ℕ}
    {σE : ℤ × ℤ} {X : Expo.Cand (nPV x C b)}
    {t : (Lsys b (rowsOf (P := params x) b) X).Term} (hv : (Lsys b (rowsOf (P := params x) b) X).Valid t)
    (hr : recOf (coresM t) ∈ recs (P := params x) b)
    (hK : KeptG x C b F σE ⟨X, (Lsys b (rowsOf (P := params x) b) X).outer t⟩)
    (hL4 : ∑ γ ∈ univ.filter (fun γ : (Lsys b (rowsOf (P := params x) b) X).Chan => kindT γ.1.2.2 = 4),
        ((Lsys b (rowsOf (P := params x) b) X).outer t).len γ ≤ lTm x C b (numsG x C b x.μ') 4) :
    ∀ κ : Fin 8, (κ = 1 ∨ κ = 4 ∨ κ = 7) →
      ∑ γ ∈ univ.filter (fun γ : (Lsys b (rowsOf (P := params x) b) X).Chan => kindT γ.1.2.2 = κ),
        ((Lsys b (rowsOf (P := params x) b) X).outer t).len γ ≤ lTm x C b (numsG x C b x.μ') κ := by
  rintro κ (rfl | rfl | rfl)
  · exact main_edge_len_le hr hK
  · exact hL4
  · exact main_arr_len_le hH hb hv hr hK

/-- **Admissibility of a kept locally valid term of `ℒ_{𝔟,F,𝔛}`** whose record lies in `𝓡_𝔟`, given
the length of the assembly kind and the assembly weight. -/
theorem admM_of_kept3 (hH : x.Hyp B C) (hb : b ∈ extBranches (keyData x C) (params x)) {F : ℕ}
    {σE : ℤ × ℤ} {X : Expo.Cand (nPV x C b)}
    {t : (Lsys b (rowsOf (P := params x) b) X).Term} (hv : (Lsys b (rowsOf (P := params x) b) X).Valid t)
    (hr : recOf (coresM t) ∈ recs (P := params x) b)
    (hK : KeptG x C b F σE ⟨X, (Lsys b (rowsOf (P := params x) b) X).outer t⟩)
    (hL4 : ∑ γ ∈ univ.filter (fun γ : (Lsys b (rowsOf (P := params x) b) X).Chan => kindT γ.1.2.2 = 4),
        ((Lsys b (rowsOf (P := params x) b) X).outer t).len γ ≤ lTm x C b (numsG x C b x.μ') 4)
    (hW : ∑ γ : (Lsys b (rowsOf (P := params x) b) X).Chan,
        awG x γ.1.2.2 * ((Lsys b (rowsOf (P := params x) b) X).outer t).cnt γ ≤
      4 * ddG x * mTot (keyData x C) (params x)) :
    (Lsys b (rowsOf (P := params x) b) X).outer t ∈ admSetM x C b X :=
  admM_of_kept'' hH hv hr hK (kept_len_of_asm hH hb hv hr hK hL4) hW

end

end PaperII.Batch8.G.BijG

#print axioms PaperII.Batch8.G.BijG.kept_len_of_asm
#print axioms PaperII.Batch8.G.BijG.admM_of_kept3
