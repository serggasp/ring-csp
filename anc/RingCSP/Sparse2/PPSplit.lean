module

public import RingCSP.Sparse2.PPDefs
public import RingCSP.Sparse2.LLop

@[expose] public section

namespace RingCSP.Sparse2

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecSpace2 RingCSPSpecSparsify RingCSPSpecSparsify2 RingCSP.ContSp RingCSP.WFree

/-- A set of an instance with an index below `m` lies in `[n]` and has at most `d` elements. -/
theorem PPSplit_props {I : PI} {d : ℕ} (hI : PIOK I d) {i : ℕ} (hi : i < (piSets I).length) :
    (toSP I).setOf i ⊆ Finset.Icc 1 (piN I) ∧ ((toSP I).setOf i).card ≤ d := by
  have hmem : (piSets I).getD i [] ∈ piSets I := by
    rw [List.getD_eq_getElem _ _ hi]
    exact List.getElem_mem hi
  obtain ⟨_, hc, hv⟩ := hI.2 _ hmem
  refine ⟨fun v hv' => ?_, hc⟩
  have hv'' : v ∈ (piSets I).getD i [] := List.mem_toFinset.mp hv'
  simp only [Finset.mem_Icc]
  exact hv _ hv''

theorem PPSplit_ok (ctx : PCtx) (ρ : ℕ) (hok : PCtxOK ctx ρ) (hρ : 2 ≤ ρ) :
    LCtxOK (ppLc ctx ρ (fieldOf (ppMu ctx ρ))) := by
  obtain ⟨hI, hd, hρ1, hρn, hpad, hP⟩ := hok
  have h2 : 2 * (ctx.2.2.1 * (ρ / 2)) ≤ ctx.2.2.1 * ρ := by
    calc 2 * (ctx.2.2.1 * (ρ / 2)) = ctx.2.2.1 * (2 * (ρ / 2)) := by ring
      _ ≤ ctx.2.2.1 * ρ := Nat.mul_le_mul_left _ (Nat.mul_div_le ρ 2)
  refine ⟨?_, ?_, ?_, ?_, hP, rfl⟩
  · show 1 ≤ piN ctx.2.1
    omega
  · show 1 ≤ ctx.2.2.1 * (ρ / 2)
    exact Nat.mul_pos (by omega) (by omega)
  · show ctx.2.2.1 * (ρ / 2) ≤ ctx.2.2.1 * ((ρ + 1) / 2)
    exact Nat.mul_le_mul_left _ (Nat.div_le_div_right (by omega))
  · show lPadLen (piN ctx.2.1) (ctx.2.2.1 * (ρ / 2)) ≤ ctx.1.length
    unfold ppPadLen at hpad
    unfold lPadLen lMu
    omega

theorem PPSplit_exists (ctx : PCtx) (ρ : ℕ) (hok : PCtxOK ctx ρ) (hρ : 2 ≤ ρ) (g : List ℕ)
    (F₁ F₂ : Finset ℕ) (hF : (toSP ctx.2.1).IsPackIn g.toFinset (F₁ ∪ F₂))
    (hd : Disjoint F₁ F₂) (h₁ : F₁.card = (ρ + 1) / 2) (h₂ : F₂.card = ρ / 2) :
    ∃ g' ∈ lopListC (ppLc ctx ρ (fieldOf (ppMu ctx ρ))),
      (toSP ctx.2.1).IsPackIn (lOut g g').toFinset F₁ ∧
        (toSP ctx.2.1).IsPackIn (lIn g g').toFinset F₂ := by
  have hok' := PPSplit_ok ctx ρ hok hρ
  have hI : PIOK ctx.2.1 ctx.2.2.1 := hok.1
  set X : Finset ℕ := F₂.biUnion (fun i => (toSP ctx.2.1).setOf i) with hXdef
  set Y : Finset ℕ := F₁.biUnion (fun i => (toSP ctx.2.1).setOf i) with hYdef
  have hlt : ∀ i ∈ F₁ ∪ F₂, i < (piSets ctx.2.1).length := fun i hi => hF.1 i hi |>.1
  have hXN : X ⊆ Finset.Icc 1 (piN ctx.2.1) := by
    intro v hv
    rw [hXdef, Finset.mem_biUnion] at hv
    obtain ⟨i, hi, hvi⟩ := hv
    exact (PPSplit_props hI (hlt i (Finset.mem_union_right _ hi))).1 hvi
  have hYN : Y ⊆ Finset.Icc 1 (piN ctx.2.1) := by
    intro v hv
    rw [hYdef, Finset.mem_biUnion] at hv
    obtain ⟨i, hi, hvi⟩ := hv
    exact (PPSplit_props hI (hlt i (Finset.mem_union_left _ hi))).1 hvi
  have hXc : X.card ≤ ctx.2.2.1 * (ρ / 2) := by
    calc X.card ≤ ∑ i ∈ F₂, ((toSP ctx.2.1).setOf i).card := Finset.card_biUnion_le
      _ ≤ ∑ i ∈ F₂, ctx.2.2.1 :=
          Finset.sum_le_sum (fun i hi => (PPSplit_props hI (hlt i (Finset.mem_union_right _ hi))).2)
      _ = F₂.card * ctx.2.2.1 := by rw [Finset.sum_const, smul_eq_mul]
      _ = ctx.2.2.1 * (ρ / 2) := by rw [h₂, Nat.mul_comm]
  have hYc : Y.card ≤ ctx.2.2.1 * ((ρ + 1) / 2) := by
    calc Y.card ≤ ∑ i ∈ F₁, ((toSP ctx.2.1).setOf i).card := Finset.card_biUnion_le
      _ ≤ ∑ i ∈ F₁, ctx.2.2.1 :=
          Finset.sum_le_sum (fun i hi => (PPSplit_props hI (hlt i (Finset.mem_union_left _ hi))).2)
      _ = F₁.card * ctx.2.2.1 := by rw [Finset.sum_const, smul_eq_mul]
      _ = ctx.2.2.1 * ((ρ + 1) / 2) := by rw [h₁, Nat.mul_comm]
  have hXY : Disjoint X Y := by
    rw [Finset.disjoint_left]
    intro v hvX hvY
    rw [hXdef, Finset.mem_biUnion] at hvX
    rw [hYdef, Finset.mem_biUnion] at hvY
    obtain ⟨i, hi, hvi⟩ := hvX
    obtain ⟨j, hj, hvj⟩ := hvY
    have hij : i ≠ j := by
      rintro rfl
      exact Finset.disjoint_left.mp hd hj hi
    have hdisj : Disjoint ((toSP ctx.2.1).setOf i) ((toSP ctx.2.1).setOf j) :=
      hF.2 (Finset.mem_coe.mpr (Finset.mem_union_right F₁ hi))
        (Finset.mem_coe.mpr (Finset.mem_union_left F₂ hj)) hij
    exact Finset.disjoint_left.mp hdisj hvi hvj
  obtain ⟨gl, hgl, hXg, hgY⟩ := LLop_lopsided _ hok' X Y hXN hYN hXY hXc hYc
  obtain ⟨gl', hgl', rfl⟩ := List.mem_map.mp hgl
  refine ⟨gl', hgl', ?_, ?_⟩
  · have hsub : ∀ i ∈ F₁, (toSP ctx.2.1).setOf i ⊆ (lOut g gl').toFinset := by
      intro i hi v hv
      have hvY : v ∈ Y := Finset.mem_biUnion.mpr ⟨i, hi, hv⟩
      have hvg : v ∈ g.toFinset := (hF.1 i (Finset.mem_union_left F₂ hi)).2 hv
      have hvg' : v ∉ gl'.toFinset := fun h => Finset.disjoint_left.mp hgY h hvY
      rw [List.mem_toFinset] at hvg hvg' ⊢
      unfold lOut
      rw [List.mem_filter]
      refine ⟨hvg, ?_⟩
      simpa using hvg'
    refine ⟨fun i hi => ⟨hlt i (Finset.mem_union_left F₂ hi), hsub i hi⟩, ?_⟩
    refine (hF.2).subset ?_
    intro x hx
    exact Finset.mem_coe.mpr (Finset.mem_union_left F₂ (Finset.mem_coe.mp hx))
  · have hsub : ∀ i ∈ F₂, (toSP ctx.2.1).setOf i ⊆ (lIn g gl').toFinset := by
      intro i hi v hv
      have hvX : v ∈ X := Finset.mem_biUnion.mpr ⟨i, hi, hv⟩
      have hvg : v ∈ g.toFinset := (hF.1 i (Finset.mem_union_right F₁ hi)).2 hv
      have hvg' : v ∈ gl'.toFinset := hXg hvX
      rw [List.mem_toFinset] at hvg hvg' ⊢
      unfold lIn
      rw [List.mem_filter]
      exact ⟨hvg, by simpa using hvg'⟩
    refine ⟨fun i hi => ⟨hlt i (Finset.mem_union_right F₁ hi), hsub i hi⟩, ?_⟩
    refine (hF.2).subset ?_
    intro x hx
    exact Finset.mem_coe.mpr (Finset.mem_union_right F₁ (Finset.mem_coe.mp hx))

end RingCSP.Sparse2
