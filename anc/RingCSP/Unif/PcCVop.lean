module

public import RingCSP.Unif.PcCSym
public import RingCSP.Unif.PcCApply
public import RingCSP.Unif.PcCPhi
public import RingCSP.Rcsp.PcN1Mono
public import RingCSP.Rcsp.PcO1Vop

@[expose] public section

namespace RingCSP.Unif

open RingCSP.Rcsp RingCSP.Rcsp.Pc MvPolynomial

private theorem PcCVop_sum_range {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ∑ i ∈ Finset.range n, f i = ((List.range n).map f).sum := by
  rw [Finset.sum, Finset.range_val, Multiset.range, Multiset.map_coe, Multiset.sum_coe]

private theorem PcCVop_ppart_mem (E i : ℕ) (hi : i < (partsL E).length) :
    ppart E i ∈ partsL E := by
  unfold ppart
  rw [List.getD_eq_getElem _ _ hi]
  exact List.getElem_mem hi

private theorem PcCVop_toV_mem (E : ℕ) (w : List ℚ) : toV E w ∈ VE E := by
  unfold toV
  refine Submodule.sum_mem _ fun k hk => ?_
  have hk' := Finset.mem_range.1 hk
  rw [MvPolynomial.C_mul']
  refine Submodule.smul_mem _ _ ?_
  have h := (mem_partsL E _).1 (PcCVop_ppart_mem E k hk')
  have := tpowM_mem_VE (ppart E k : Multiset ℕ) (fun p hp => h.1 p hp)
  rwa [Multiset.sum_coe, h.2.1] at this

private theorem PcCVop_symMono_length (E T : ℕ) (μ : List ℕ) :
    (symMono QOps E T μ).length = (symIdx E T).length := by
  unfold symMono
  suffices h : ∀ S : List ℚ, S.length = (symIdx E T).length →
      (μ.foldl (fun S n => jmul QOps E T n S) S).length = (symIdx E T).length from h _ (by simp)
  induction μ with
  | nil => intro S h; simpa using h
  | cons n μ ih => intro S _; simp only [List.foldl_cons]; exact ih _ (by simp [jmul])

private theorem PcCVop_sum_flatMap {M : Type} [AddCommMonoid M] (l : List ℕ) (f : ℕ → List M) :
    (l.flatMap f).sum = (l.map fun a => (f a).sum).sum := by
  rw [List.flatMap_def, List.sum_flatten, List.map_map]; rfl

private theorem PcCVop_get (v : List ℚ) (i : ℕ) : QOps.get v i = v.getD i 0 := rfl

/-- **PC13.** `vopC` is `vop`. -/
theorem toV_vopC (E : ℕ) (r : ℤ) (W : ℕ) (a : List (List ℚ)) (ha : GoodG W a) (f : List ℚ)
    (hf : GoodV E f) :
    GoodV (E + r).toNat (vopC QOps E r a f) ∧
      toV (E + r).toNat (vopC QOps E r a f) = vop (gtoV a) r (toV E f) := by
  classical
  set T := (E + r).toNat with hTdef
  set terms : List (List ℚ) := (List.range a.length).flatMap fun w =>
    (List.range (partsL w).length).map fun i =>
      QOps.vscale (QOps.get (a.getD w []) i) (applySym QOps E r (symMono QOps E T (ppart w i)) f)
    with hterms
  have hgood : ∀ v ∈ terms, GoodV T v := by
    intro v hv
    simp only [hterms, List.mem_flatMap, List.mem_map] at hv
    obtain ⟨w, _, i, _, rfl⟩ := hv
    have := (toV_applySym E r (symMono QOps E T (ppart w i)) f
      (PcCVop_symMono_length _ _ _) hf).1
    unfold GoodV at this ⊢
    simp only [ROps.vscale, List.length_map]
    exact this
  obtain ⟨hG, hV⟩ := toV_vsumN T terms hgood
  have hvop : vopC QOps E r a f = QOps.vsumN (partsL T).length terms := rfl
  rw [hvop]
  refine ⟨hG, ?_⟩
  rw [hV]
  -- the common value
  set X : V := ∑ w ∈ Finset.range a.length, ∑ i ∈ Finset.range (partsL w).length,
    (a.getD w []).getD i 0 • Nord (scomp r (toSym E T (symMono QOps E T (ppart w i)))) (toV E f)
    with hX
  have hL : (terms.map (toV T)).sum = X := by
    rw [hX, PcCVop_sum_range, hterms, List.map_flatMap, PcCVop_sum_flatMap]
    congr 1
    refine List.map_congr_left fun w _ => ?_
    rw [PcCVop_sum_range, List.map_map]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp_apply]
    rw [toV_vscale, (toV_applySym E r _ f (PcCVop_symMono_length _ _ _) hf).2, PcCVop_get,
      MvPolynomial.C_mul']
  rw [hL]
  have hmem := PcCVop_toV_mem E f
  rw [vop_trunc (gtoV a) r E E T (toV E f) hmem le_rfl (Int.self_le_toNat _)]
  set Y' : Sym := ∑ w ∈ Finset.range a.length, ∑ i ∈ Finset.range (partsL w).length,
    (a.getD w []).getD i 0 • toSym E T (symMono QOps E T (ppart w i)) with hY'
  have hJ : Yhat E T (gtoV a) - Y' ∈ Jtr E T := by
    rw [hY', gtoV, map_sum, ← Finset.sum_sub_distrib]
    refine Ideal.sum_mem _ fun w hw => ?_
    rw [toV, map_sum, ← Finset.sum_sub_distrib]
    refine Ideal.sum_mem _ fun i hi => ?_
    rw [MvPolynomial.C_mul', map_smul, ← smul_sub]
    refine Submodule.smul_of_tower_mem _ _ (symMono_eq E T _ ?_)
    have h := (mem_partsL w _).1 (PcCVop_ppart_mem w i (Finset.mem_range.1 hi))
    exact h.1
  have h0 := Nord_scomp_Jtr E T r (Int.self_le_toNat _) hJ hmem
  rw [map_sub, map_sub, LinearMap.sub_apply, sub_eq_zero] at h0
  rw [h0, hX, hY']
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]

end RingCSP.Unif
