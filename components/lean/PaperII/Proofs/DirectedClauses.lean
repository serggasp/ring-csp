/-
Paper II, `cor:directed-clauses`, reduction form: proof of `PaperII.Batch2.CorDirectedClausesR`.
Does not depend on `TandonHyp`.

Informal proof (main.tex): as for thm:components-clauses (`Proofs/Clauses.lean`), with the factor
`1[D_φ has Π]` in the weight; it depends only on `φ`, and the leaf data and the folded data keep
`H`, the vertex variables, `r`, `W` and `T`.
-/
import PaperII.Proofs.Clauses

namespace PaperII.Batch2.Proofs.DirectedClauses

open PaperII PaperII.Batch1 PaperII.Batch2 PaperII.Batch1.Sparsification Finset
open PaperII.Batch2.Proofs.Clauses

variable {t : ℕ} (A : DirDataK t)

lemma toK_weight (k : ℕ) (h01 : A.toK.ZeroOne k) (φ : Fin A.Dd.D.I.nX → Bool) :
    A.toK.weight φ = A.Dd.D.weight φ * if Sat (cnfOf A.Ck) φ then 1 else 0 := by
  unfold ComponentRCSPInstanceK.weight
  rw [prod_zeroOne A.toK.Ck (fun c hc => (h01 c hc).2) φ]
  congr 1
  exact if_congr (sat_cnfOf A.Ck φ).symm rfl rfl

lemma leaf_PPi (pr : DirProp) (G : CNF A.Dd.D.I.nX) :
    (A.leaf G).PPi pr = ∑ φ : Fin A.Dd.D.I.nX → Bool,
      MvPolynomial.C ((by classical exact if A.Dd.holds pr (A.Dd.sel φ) then A.Dd.D.weight φ else 0)
        * if Sat G φ then 1 else 0) * ∏ i, MvPolynomial.X i ^ A.Dd.D.kSel φ i := by
  classical
  unfold DirData.PPi
  refine Finset.sum_congr rfl fun φ _ => ?_
  have hw := leaf_weight A.toK G φ
  by_cases hh : A.Dd.holds pr (A.Dd.sel φ)
  · have hh' : (A.leaf G).holds pr ((A.leaf G).sel φ) := by cases pr <;> exact hh
    simp only [hh, hh', ↓reduceIte]
    exact congrArg (fun w => MvPolynomial.C w * ∏ i, MvPolynomial.X i ^ A.Dd.D.kSel φ i) hw
  · have hh' : ¬ (A.leaf G).holds pr ((A.leaf G).sel φ) := by cases pr <;> exact hh
    simp only [hh, hh', ↓reduceIte, zero_mul]
    rfl

/-- **cor:directed-clauses**, reduction. -/
theorem corDirectedClausesR : CorDirectedClausesR := by
  intro k B hk hB t A hAr h01 pr
  classical
  have hk' : ∀ c ∈ A.Ck, c.scope.card ≤ k := fun c hc => (h01 c hc).1
  have hPPi : A.PPi pr = ∑ φ : Fin A.Dd.D.I.nX → Bool,
      MvPolynomial.C ((if A.Dd.holds pr (A.Dd.sel φ) then A.Dd.D.weight φ else 0) *
        if Sat (cnfOf A.Ck) φ then 1 else 0) * ∏ i, MvPolynomial.X i ^ A.Dd.D.kSel φ i := by
    unfold DirDataK.PPi
    refine Finset.sum_congr rfl fun φ _ => ?_
    rw [toK_weight A k h01 φ]
    by_cases hh : A.Dd.holds pr (A.Dd.sel φ) <;> simp [hh]
  refine ⟨fun leaves Bo hcount hleaves => ⟨?_, fun G hG => ?_⟩, ?_⟩
  · rw [hPPi]
    simp_rw [leaf_PPi]
    refine (Finset.sum_congr rfl fun φ _ => ?_).trans (sum_leaves A.toK leaves
      (fun φ => if A.Dd.holds pr (A.Dd.sel φ) then A.Dd.D.weight φ else 0)
      (fun φ => ∏ i, MvPolynomial.X i ^ A.Dd.D.kSel φ i)).symm
    erw [hcount φ]
    split_ifs <;> simp
  · obtain ⟨hkG, hoccG⟩ := hleaves G hG
    have htw := leaf_totalWidth A.toK G
    have hsv := sum_vars_le A.toK G Bo hoccG
    refine ⟨?_, fun x => ⟨⟨x, true, x, false⟩, ?_, rfl⟩, ?_, ?_⟩
    · show ∀ c ∈ A.toK.D.I.cons ++ (big A.toK G).map disjCons, c.scope.card ≤ max B k
      intro c hc
      rcases List.mem_append.1 hc with hc | hc
      · exact (hAr c hc).trans (le_max_left _ _)
      · obtain ⟨δ, hδ, rfl⟩ := List.mem_map.1 hc
        have hδG : δ ∈ G := by
          have := List.mem_of_mem_filter hδ
          exact (Finset.mem_filter.1 (Finset.mem_toList.1 this)).1
        exact (Finset.card_image_le.trans (hkG δ hδG)).trans (le_max_right _ _)
    · exact List.mem_append.2 (Or.inr (List.mem_map.2 ⟨x, List.mem_finRange x, rfl⟩))
    · have h1 : (A.leaf G).D.I.totalWidth = (leafData A.toK G).I.totalWidth := rfl
      show (leafData A.toK G).I.nX + (leafData A.toK G).I.totalWidth + (leafData A.toK G).n +
          A.Dd.nH = A.Dd.D.I.nX + A.Dd.D.I.totalWidth + A.Dd.D.n + A.Dd.nH +
            ((leafData A.toK G).I.totalWidth - A.Dd.D.I.totalWidth)
      have h2 : (leafData A.toK G).I.nX = A.Dd.D.I.nX := rfl
      have h3 : (leafData A.toK G).n = A.Dd.D.n := rfl
      have h6 : A.toK.D.I.totalWidth = A.Dd.D.I.totalWidth := rfl
      have h7 : A.toK.D.I.nX = A.Dd.D.I.nX := rfl
      have h8 : Bo * A.toK.D.I.nX = Bo * A.Dd.D.I.nX := rfl
      omega
    · show (leafData A.toK G).I.totalWidth ≤ A.Dd.D.I.totalWidth + Bo * A.Dd.D.I.nX
      have h6 : A.toK.D.I.totalWidth = A.Dd.D.I.totalWidth := rfl
      have h7 : A.toK.D.I.nX = A.Dd.D.I.nX := rfl
      have h8 : Bo * A.toK.D.I.nX = Bo * A.Dd.D.I.nX := rfl
      omega
  · refine ⟨?_, ?_, rfl, rfl, rfl, ?_⟩
    · unfold DirData.PPi DirDataK.PPi
      refine Finset.sum_congr rfl fun φ _ => ?_
      have hw := fold_weight A.toK φ
      by_cases hh : A.Dd.holds pr (A.Dd.sel φ)
      · have hh' : A.fold.holds pr (A.fold.sel φ) := by cases pr <;> exact hh
        simp only [hh, hh', ↓reduceIte]
        exact congrArg (fun w => MvPolynomial.C w * ∏ i, MvPolynomial.X i ^ A.Dd.D.kSel φ i) hw
      · have hh' : ¬ A.fold.holds pr (A.fold.sel φ) := by cases pr <;> exact hh
        simp only [hh, hh', ↓reduceIte]
        rfl
    · show ∀ c ∈ A.toK.D.I.cons ++ A.toK.Ck, c.scope.card ≤ max B k
      intro c hc
      rcases List.mem_append.1 hc with hc | hc
      · exact (hAr c hc).trans (le_max_left _ _)
      · exact (hk' c hc).trans (le_max_right _ _)
    · have hf := fold_totalWidth A.toK
      have : (A.toK.Ck.map fun c => c.scope.card).sum ≤ k * A.toK.Ck.length := by
        have := List.sum_le_length_nsmul (A.toK.Ck.map fun c => c.scope.card) k (by
          intro x hx
          obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
          exact hk' c hc)
        simpa [mul_comm] using this
      show A.toK.fold.I.nX + A.toK.fold.I.totalWidth + A.toK.fold.n + A.Dd.nH ≤
        A.Dd.D.I.nX + A.Dd.D.I.totalWidth + A.Dd.D.n + A.Dd.nH + k * A.Ck.length
      have h1 : A.toK.fold.I.nX = A.Dd.D.I.nX := rfl
      have h2 : A.toK.fold.n = A.Dd.D.n := rfl
      have h4 : A.toK.D = A.Dd.D := rfl
      have h5 : k * A.toK.Ck.length = k * A.Ck.length := rfl
      have h6 : A.toK.D.I.totalWidth = A.Dd.D.I.totalWidth := rfl
      omega

end PaperII.Batch2.Proofs.DirectedClauses

#print axioms PaperII.Batch2.Proofs.DirectedClauses.corDirectedClausesR
