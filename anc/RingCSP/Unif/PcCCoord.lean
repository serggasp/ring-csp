module

public import RingCSP.Unif.PcCGram
public import RingCSP.Rcsp.PcD6Dual
public import RingCSP.Rcsp.PcB3Coord
public import RingCSP.Rcsp.PcN1Mono

@[expose] public section

namespace RingCSP.Unif

open RingCSP.Rcsp RingCSP.Rcsp.Pc MvPolynomial

private theorem PcCCoord_ppart_mem (E i : ℕ) (hi : i < (partsL E).length) :
    ppart E i ∈ partsL E := by
  unfold ppart
  rw [List.getD_eq_getElem _ _ hi]
  exact List.getElem_mem hi

private theorem PcCCoord_parts (E i : ℕ) (hi : i < (partsL E).length) :
    (ppartP E i).parts = (ppart E i : Multiset ℕ) := by
  have h := (mem_partsL E _).1 (PcCCoord_ppart_mem E i hi)
  unfold ppartP toPart
  rw [dite_eq_left_of_eq_true (eq_true ⟨h.1, h.2.1⟩)]

private theorem PcCCoord_list_sum (d : ℕ) (f : ℕ → V) :
    ((List.range d).map f).sum = ∑ ρ ∈ Finset.range d, f ρ := by
  rw [Finset.sum_eq_multiset_sum, Finset.range_val, Multiset.range, Multiset.map_coe,
    Multiset.sum_coe]

/-- **PC09.** `fV` is `dualF`. -/
theorem toV_fV (W E : ℕ) (hE : E ≤ W) (i : ℕ) (hi : i < (partsL E).length) :
    GoodV E (fV QOps (hTab QOps W) (eTab QOps W) E i) ∧
      toV E (fV QOps (hTab QOps W) (eTab QOps W) E i) = dualF E (ppartP E i) := by
  have hl : ∀ v ∈ (List.range (partsL E).length).map (fun ρ =>
      QOps.vscale (QOps.getM (ginvC QOps (hTab QOps W) (eTab QOps W) E) i ρ)
        (productV QOps (hTab QOps W) (ppart E ρ))), GoodV E v := by
    intro v hv
    obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.1 hv
    have hρ' := List.mem_range.1 hρ
    have := (productV_hTab W E _ (PcCCoord_ppart_mem E ρ hρ') hE).1
    unfold GoodV at this ⊢
    simp [ROps.vscale, this]
  obtain ⟨hg, hv⟩ := toV_vsumN E _ hl
  refine ⟨hg, ?_⟩
  unfold fV
  rw [hv, List.map_map, PcCCoord_list_sum]
  unfold dualF
  refine Finset.sum_bij (fun ρ _ => ppartP E ρ) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro a ha b hb h
    have ha' := Finset.mem_range.1 ha
    have hb' := Finset.mem_range.1 hb
    have := toPart_injOn E (PcCCoord_ppart_mem E a ha') (PcCCoord_ppart_mem E b hb') h
    unfold ppart at this
    rw [List.getD_eq_getElem _ _ ha', List.getD_eq_getElem _ _ hb'] at this
    exact (List.Nodup.getElem_inj_iff (partsL_nodup E)).1 this
  · intro μ _
    obtain ⟨l, hl, rfl⟩ := toPart_surj E μ
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hl
    refine ⟨k, Finset.mem_range.2 hk, ?_⟩
    unfold ppartP ppart
    rw [List.getD_eq_getElem _ _ hk]
  · intro ρ hρ
    have hρ' := Finset.mem_range.1 hρ
    simp only [Function.comp_apply]
    rw [toV_vscale, (productV_hTab W E _ (PcCCoord_ppart_mem E ρ hρ') hE).2,
      ginvC_eq W E hE i ρ hi hρ', hP, PcCCoord_parts E ρ hρ', MvPolynomial.C_mul']

/-- **PC09.** `coordC` is `coordE`. -/
theorem coordC_eq (W E : ℕ) (hE : E ≤ W) (i : ℕ) (hi : i < (partsL E).length) (w : List ℚ)
    (hw : GoodV E w) :
    coordC QOps (hTab QOps W) (eTab QOps W) E i w = coordE E (ppartP E i) (toV E w) := by
  obtain ⟨hg, hf⟩ := toV_fV W E hE i hi
  have hmem : toV E w ∈ VE E := by
    unfold toV
    refine Submodule.sum_mem _ fun k hk => ?_
    have hk' := Finset.mem_range.1 hk
    rw [MvPolynomial.C_mul']
    refine Submodule.smul_mem _ _ ?_
    have h := (mem_partsL E _).1 (PcCCoord_ppart_mem E k hk')
    have := tpowM_mem_VE (ppart E k : Multiset ℕ) (fun p hp => h.1 p hp)
    rwa [Multiset.sum_coe, h.2.1] at this
  have hwc : wcomp E (toV E w) = toV E w := by
    unfold wcomp
    unfold VE at hmem
    rw [weightedHomogeneousComponent_of_mem hmem]; simp
  unfold coordC
  rw [hallV_eq E _ _ hg hw, hf, coordE_eq_hall, hwc]

end RingCSP.Unif
