module

public import RingCSP.Unif.PcCVop
public import RingCSP.Unif.PcCCoord
public import RingCSP.Unif.PcCNewton
public import RingCSP.Rcsp.PcA1Int
public import RingCSP.Rcsp.PcA1Mem
public import RingCSP.Rcsp.PcO1Vop

@[expose] public section

namespace RingCSP.Unif

open RingCSP.Rcsp RingCSP.Rcsp.Pc MvPolynomial

private theorem PcCVals_sum_range {M : Type} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

private theorem PcCVals_ppart_mem (E i : ℕ) (hi : i < (partsL E).length) : ppart E i ∈ partsL E := by
  unfold ppart
  rw [List.getD_eq_getElem _ _ hi]
  exact List.getElem_mem hi

private theorem PcCVals_toPart_parts (n : ℕ) {l : List ℕ} (hl : l ∈ partsL n) :
    (toPart n l).parts = (l : Multiset ℕ) := by
  rw [mem_partsL] at hl
  unfold toPart
  split_ifs with hh
  · rfl
  · exact absurd ⟨hl.1, hl.2.1⟩ hh

private theorem PcCVals_ppartP_pidx (E : ℕ) {l : List ℕ} (hl : l ∈ partsL E) :
    ppartP E (pidx E l) = toPart E l := by
  unfold ppartP ppart pidx
  rw [List.getD_eq_getElem _ _ (List.idxOf_lt_length_of_mem hl), List.getElem_idxOf]

private theorem PcCVals_pidx_lt (E : ℕ) {l : List ℕ} (hl : l ∈ partsL E) :
    pidx E l < (partsL E).length := List.idxOf_lt_length_of_mem hl

private theorem PcCVals_len_pos (lam : ℕ) : 0 < (partsL (hch lam)).length := by
  rw [length_partsL]
  exact lt_of_lt_of_le (Nat.one_le_two_pow) (hch_spec lam).2.1

private theorem PcCVals_muIdx_lt (lam x : ℕ) : muIdx (hch lam) x < (partsL (hch lam)).length :=
  Nat.mod_lt _ (PcCVals_len_pos lam)

private theorem PcCVals_muU (lam x : ℕ) : muU lam x = ppartP (hch lam) (muIdx (hch lam) x) := rfl

private theorem PcCVals_sgn (i : ℕ) : QOps.sgn i = (-1 : ℚ) ^ i := by
  unfold ROps.sgn
  simp only [QOps, ringOps]
  split_ifs with h
  · rw [Even.neg_one_pow (Nat.even_iff.2 h)]
  · rw [Odd.neg_one_pow (Nat.odd_iff.2 (by omega))]

private theorem PcCVals_goodV_vscale (E : ℕ) (c : ℚ) (a : List ℚ) (ha : GoodV E a) :
    GoodV E (QOps.vscale c a) := by
  unfold GoodV ROps.vscale at *
  rw [List.length_map, ha]

private theorem PcCVals_zeroV (E : ℕ) : GoodV E (zeroV QOps E) ∧ toV E (zeroV QOps E) = 0 := by
  refine ⟨by unfold GoodV zeroV; rw [List.length_map], ?_⟩
  unfold toV
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [Finset.mem_range] at hi
  unfold zeroV
  rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hi), List.getElem_map]
  simp [QOps, ringOps]

private theorem PcCVals_axU_mem (lam x : ℕ) : axU lam x ∈ Lam :=
  Phi_Lam (dualF_mem_Lam _ _)

private theorem PcCVals_ax (lam x : ℕ) :
    GoodG (hch lam) (axC QOps (hch lam) (hTab QOps (4 * hch lam)) (eTab QOps (4 * hch lam)) x) ∧
      gtoV (axC QOps (hch lam) (hTab QOps (4 * hch lam)) (eTab QOps (4 * hch lam)) x) =
        axU lam x := by
  obtain ⟨g1, g2⟩ := toV_fV (4 * hch lam) (hch lam) (by omega) _ (PcCVals_muIdx_lt lam x)
  obtain ⟨p1, p2⟩ := gtoV_phiV (hch lam) (hch lam) _ le_rfl g1
  refine ⟨p1, ?_⟩
  unfold axC
  rw [p2, g2]
  rfl

private theorem PcCVals_eprod (W E : ℕ) (ρ : List ℕ) (hρ : ρ ∈ partsL E) (hE : E ≤ W) :
    GoodV E (productV QOps (eTab QOps W) ρ) ∧
      toV E (productV QOps (eTab QOps W) ρ) = eP (toPart E ρ) ∧
      toV E (productV QOps (eTab QOps W) ρ) ∈ VE E ∧
      toV E (productV QOps (eTab QOps W) ρ) ∈ Lam := by
  obtain ⟨g1, g2⟩ := productV_eTab W E ρ hρ hE
  have hs : (ρ : Multiset ℕ).sum = E := by
    rw [Multiset.sum_coe]; exact ((mem_partsL E ρ).1 hρ).2.1
  refine ⟨g1, ?_, ?_, ?_⟩
  · rw [g2]; unfold eP; rw [PcCVals_toPart_parts E hρ]
  · rw [g2]; have := eM_mem_VE (ρ : Multiset ℕ); rwa [hs] at this
  · rw [g2]; exact eM_mem_Lam _

private theorem PcCVals_bv (lam v : ℕ) :
    GoodV (hch lam) (bvC QOps (hch lam) (eTab QOps (4 * hch lam)) v) ∧
      toV (hch lam) (bvC QOps (hch lam) (eTab QOps (4 * hch lam)) v) = bvU lam v ∧
      toV (hch lam) (bvC QOps (hch lam) (eTab QOps (4 * hch lam)) v) ∈ VE (hch lam) ∧
      toV (hch lam) (bvC QOps (hch lam) (eTab QOps (4 * hch lam)) v) ∈ Lam := by
  obtain ⟨g1, g2, g3, g4⟩ := PcCVals_eprod (4 * hch lam) (hch lam) _
    (PcCVals_ppart_mem _ _ (PcCVals_muIdx_lt lam v)) (by omega)
  exact ⟨g1, by unfold bvC; rw [g2]; rfl, g3, g4⟩

private theorem PcCVals_QsC (h : ℕ) (s : ℤ) (a : List (List ℚ)) (b f : List ℚ) (ha : GoodG h a)
    (hb : GoodV h b) (hf : GoodV h f) (hfE : toV h f ∈ VE h) :
    GoodV h (QsC QOps h s a (gOf QOps h b) h f) ∧
      toV h (QsC QOps h s a (gOf QOps h b) h f) = Qs (gtoV a) (toV h b) h s (toV h f) := by
  obtain ⟨gb1, gb2⟩ := gtoV_gOf h b hb
  have key : ∀ i : ℕ,
      GoodV h (if 0 ≤ (h : ℤ) + h - s - (i : ℤ) then
        QOps.vscale (QOps.sgn i)
          (vopC QOps ((h : ℤ) + h - s - i).toNat (s - h + i) (abrC QOps h a i)
            (vopC QOps h ((h : ℤ) - s - i) (gOf QOps h b) f))
        else zeroV QOps h) ∧
      toV h (if 0 ≤ (h : ℤ) + h - s - (i : ℤ) then
        QOps.vscale (QOps.sgn i)
          (vopC QOps ((h : ℤ) + h - s - i).toNat (s - h + i) (abrC QOps h a i)
            (vopC QOps h ((h : ℤ) - s - i) (gOf QOps h b) f))
        else zeroV QOps h) =
        ((-1 : ℚ) ^ i) • vop (abr (gtoV a) h i) (s - h + i) (vop (toV h b) ((h : ℤ) - s - i)
          (toV h f)) := by
    intro i
    split_ifs with hi
    · obtain ⟨i1, i2⟩ := toV_vopC h ((h : ℤ) - s - i) h (gOf QOps h b) gb1 f hf
      have e1 : ((h : ℤ) + ((h : ℤ) - s - i)).toNat = ((h : ℤ) + h - s - i).toNat := by
        congr 1; ring
      rw [e1] at i1 i2
      obtain ⟨ab1, ab2⟩ := gtoV_abrC h a ha i
      obtain ⟨o1, o2⟩ := toV_vopC (((h : ℤ) + h - s - i).toNat) (s - h + i) h _ ab1 _ i1
      have e2 : ((((h : ℤ) + h - s - i).toNat : ℕ) + (s - h + i) : ℤ).toNat = h := by omega
      rw [e2] at o1 o2
      refine ⟨PcCVals_goodV_vscale _ _ _ o1, ?_⟩
      rw [toV_vscale, o2, ab2, i2, gb2, PcCVals_sgn, C_mul']
    · rw [(PcCVals_zeroV h).2, vop_eq_zero _ _ h _ hfE (by omega), map_zero, smul_zero]
      exact ⟨(PcCVals_zeroV h).1, rfl⟩
  unfold QsC
  obtain ⟨q1, q2⟩ := toV_vsumN h _ (fun v hv => by
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 hv
    exact (key i).1)
  refine ⟨q1, ?_⟩
  rw [q2, List.map_map, PcCVals_sum_range]
  unfold Qs
  rw [LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Function.comp_apply, (key i).2]
  rfl

/-- `frC_eq` in the range `θ ≤ 4h` of the table (where all weights are `≤ 4h`). -/
private theorem PcCVals_frC_le (lam θ x y ℓ : ℕ) (hθ : θ ≤ 4 * hch lam)
    (hℓ : ℓ < (rowL (hch lam) (sθ lam θ)).length)
    (hx : x < 2 ^ lam) (hy : y < 2 ^ lam) :
    frC QOps (hch lam) (hTab QOps (4 * hch lam)) (eTab QOps (4 * hch lam)) θ x y ℓ =
      (frU lam θ x y ℓ : ℚ) := by
  have hp : (rowL (hch lam) (sθ lam θ)).getD ℓ (0, []) ∈ rowL (hch lam) (sθ lam θ) := by
    rw [List.getD_eq_getElem _ _ hℓ]; exact List.getElem_mem hℓ
  obtain ⟨hi, hnn, hmem⟩ := (mem_rowL _ _ _).1 hp
  set p := (rowL (hch lam) (sθ lam θ)).getD ℓ (0, []) with hpdef
  have hs : sθ lam θ = (θ : ℤ) - 2 * hch lam := rfl
  set E := (sθ lam θ + p.1).toNat with hE
  have hEW : E ≤ 4 * hch lam := by omega
  obtain ⟨a1, a2⟩ := PcCVals_ax lam x
  obtain ⟨ab1, ab2⟩ := gtoV_abrC (hch lam) _ a1 p.1
  obtain ⟨y1, y2, -, y4⟩ := PcCVals_bv lam y
  obtain ⟨o1, o2⟩ := toV_vopC (hch lam) (sθ lam θ - hch lam + p.1) (hch lam) _ ab1 _ y1
  have e : ((hch lam : ℤ) + (sθ lam θ - hch lam + p.1)).toNat = E := by omega
  rw [e] at o1 o2
  unfold frC
  simp only []
  rw [← hs, ← hpdef, ← hE]
  show QOps.sgn p.1 * _ = _
  rw [coordC_eq (4 * hch lam) E hEW _ (PcCVals_pidx_lt E hmem) _ o1, o2, ab2, a2, y2,
    PcCVals_ppartP_pidx E hmem, PcCVals_sgn]
  unfold frU
  rw [if_pos ⟨hℓ, hx, hy⟩, ← hpdef, ← hE]
  push_cast
  rw [toZ_coordE (claim1 (abr_mem_Lam (PcCVals_axU_mem lam x) _ _) _ (y2 ▸ y4))]

/-- `hrC_eq` in the range `θ ≤ 4h` of the table (where all weights are `≤ 4h`). -/
private theorem PcCVals_hrC_le (lam θ u v ℓ : ℕ) (hθ : θ ≤ 4 * hch lam)
    (hℓ : ℓ < (rowL (hch lam) (sθ lam θ)).length)
    (hu : u < 2 ^ lam) (hv : v < 2 ^ lam) :
    hrC QOps (hch lam) (hTab QOps (4 * hch lam)) (eTab QOps (4 * hch lam)) θ u v ℓ =
      (hrU lam θ u v ℓ : ℚ) := by
  have hp : (rowL (hch lam) (sθ lam θ)).getD ℓ (0, []) ∈ rowL (hch lam) (sθ lam θ) := by
    rw [List.getD_eq_getElem _ _ hℓ]; exact List.getElem_mem hℓ
  obtain ⟨hi, hnn, hmem⟩ := (mem_rowL _ _ _).1 hp
  set p := (rowL (hch lam) (sθ lam θ)).getD ℓ (0, []) with hpdef
  have hs : sθ lam θ = (θ : ℤ) - 2 * hch lam := rfl
  set E := (sθ lam θ + p.1).toNat with hE
  have hEW : E ≤ 4 * hch lam := by omega
  obtain ⟨b1, b2, -, b4⟩ := PcCVals_bv lam v
  obtain ⟨g1, g2⟩ := gtoV_gOf (hch lam) _ b1
  obtain ⟨e1, e2, -, e4⟩ := PcCVals_eprod (4 * hch lam) E p.2 hmem hEW
  obtain ⟨o1, o2⟩ := toV_vopC E ((hch lam : ℤ) - sθ lam θ - p.1) (hch lam) _ g1 _ e1
  have e : ((E : ℤ) + ((hch lam : ℤ) - sθ lam θ - p.1)).toNat = hch lam := by omega
  rw [e] at o1 o2
  unfold hrC
  simp only []
  rw [← hs, ← hpdef, ← hE]
  rw [coordC_eq (4 * hch lam) (hch lam) (by omega) _ (PcCVals_muIdx_lt lam u) _ o1, o2, g2, b2,
    e2]
  unfold hrU
  rw [if_pos ⟨hℓ, hu, hv⟩, ← hpdef, ← hE]
  rw [toZ_coordE (claim1 (b2 ▸ b4) _ (e2 ▸ e4))]
  rfl

/-- **PC14.** `A_θ`. -/
theorem AC_eq (lam θ x y u v : ℕ) (hx : x < 2 ^ lam) (hy : y < 2 ^ lam) (hu : u < 2 ^ lam)
    (hv : v < 2 ^ lam) :
    AC QOps (hch lam) (hTab QOps (4 * hch lam)) (eTab QOps (4 * hch lam)) θ x y u v =
      (ApcU lam θ x y u v : ℚ) := by
  obtain ⟨a1, a2⟩ := PcCVals_ax lam x
  obtain ⟨b1, b2, -, b4⟩ := PcCVals_bv lam v
  obtain ⟨y1, y2, y3, y4⟩ := PcCVals_bv lam y
  obtain ⟨q1, q2⟩ := PcCVals_QsC (hch lam) ((θ : ℤ) - 2 * hch lam) _ _ _ a1 b1 y1 y3
  unfold AC
  rw [coordC_eq (4 * hch lam) (hch lam) (by omega) _ (PcCVals_muIdx_lt lam u) _ q1, q2, a2, b2, y2]
  unfold ApcU
  rw [if_pos ⟨hx, hy, hu, hv⟩, toZ_coordE (Qs_mem_Lam (PcCVals_axU_mem lam x) (b2 ▸ b4)
    (y2 ▸ y4) _ _)]
  rfl

/-- **PC14.** The row factors (left). -/
theorem frC_eq (lam θ x y ℓ : ℕ) (hℓ : ℓ < (rowL (hch lam) (sθ lam θ)).length)
    (hx : x < 2 ^ lam) (hy : y < 2 ^ lam) (hθ : θ ≤ 4 * hch lam) :
    frC QOps (hch lam) (hTab QOps (4 * hch lam)) (eTab QOps (4 * hch lam)) θ x y ℓ =
      (frU lam θ x y ℓ : ℚ) :=
  PcCVals_frC_le lam θ x y ℓ hθ hℓ hx hy

/-- **PC14.** The row factors (right). -/
theorem hrC_eq (lam θ u v ℓ : ℕ) (hℓ : ℓ < (rowL (hch lam) (sθ lam θ)).length)
    (hu : u < 2 ^ lam) (hv : v < 2 ^ lam) (hθ : θ ≤ 4 * hch lam) :
    hrC QOps (hch lam) (hTab QOps (4 * hch lam)) (eTab QOps (4 * hch lam)) θ u v ℓ =
      (hrU lam θ u v ℓ : ℚ) :=
  PcCVals_hrC_le lam θ u v ℓ hθ hℓ hu hv

/-- **PC14.** The column factors (left). -/
theorem fcC_eq (lam θ x u ℓ : ℕ) (hℓ : ℓ < (colL (hch lam) (sθ lam θ)).length)
    (hx : x < 2 ^ lam) (hu : u < 2 ^ lam) :
    fcC QOps (hch lam) (hTab QOps (4 * hch lam)) (eTab QOps (4 * hch lam)) θ x u ℓ =
      (fcU lam θ x u ℓ : ℚ) := by
  have hp : (colL (hch lam) (sθ lam θ)).getD ℓ (0, []) ∈ colL (hch lam) (sθ lam θ) := by
    rw [List.getD_eq_getElem _ _ hℓ]; exact List.getElem_mem hℓ
  obtain ⟨hi, hnn, hmem⟩ := (mem_colL _ _ _).1 hp
  set p := (colL (hch lam) (sθ lam θ)).getD ℓ (0, []) with hpdef
  have hs : sθ lam θ = (θ : ℤ) - 2 * hch lam := rfl
  set E := (2 * (hch lam : ℤ) - sθ lam θ - p.1).toNat with hE
  have hEW : E ≤ 4 * hch lam := by omega
  obtain ⟨a1, a2⟩ := PcCVals_ax lam x
  obtain ⟨ab1, ab2⟩ := gtoV_abrC (hch lam) _ a1 p.1
  obtain ⟨e1, e2, -, e4⟩ := PcCVals_eprod (4 * hch lam) E p.2 hmem hEW
  obtain ⟨o1, o2⟩ := toV_vopC E (sθ lam θ - hch lam + p.1) (hch lam) _ ab1 _ e1
  have e : ((E : ℤ) + (sθ lam θ - hch lam + p.1)).toNat = hch lam := by omega
  rw [e] at o1 o2
  unfold fcC
  simp only []
  rw [← hs, ← hpdef]
  show QOps.sgn p.1 * _ = _
  rw [coordC_eq (4 * hch lam) (hch lam) (by omega) _ (PcCVals_muIdx_lt lam u) _ o1, o2, ab2, a2,
    e2, PcCVals_sgn]
  unfold fcU
  rw [if_pos ⟨hℓ, hx, hu⟩, ← hpdef]
  push_cast
  rw [toZ_coordE (claim1 (abr_mem_Lam (PcCVals_axU_mem lam x) _ _) _ (e2 ▸ e4))]
  rfl

/-- **PC14.** The column factors (right). -/
theorem hcC_eq (lam θ y v ℓ : ℕ) (hℓ : ℓ < (colL (hch lam) (sθ lam θ)).length)
    (hy : y < 2 ^ lam) (hv : v < 2 ^ lam) :
    hcC QOps (hch lam) (hTab QOps (4 * hch lam)) (eTab QOps (4 * hch lam)) θ y v ℓ =
      (hcU lam θ y v ℓ : ℚ) := by
  have hp : (colL (hch lam) (sθ lam θ)).getD ℓ (0, []) ∈ colL (hch lam) (sθ lam θ) := by
    rw [List.getD_eq_getElem _ _ hℓ]; exact List.getElem_mem hℓ
  obtain ⟨hi, hnn, hmem⟩ := (mem_colL _ _ _).1 hp
  set p := (colL (hch lam) (sθ lam θ)).getD ℓ (0, []) with hpdef
  have hs : sθ lam θ = (θ : ℤ) - 2 * hch lam := rfl
  set E := (2 * (hch lam : ℤ) - sθ lam θ - p.1).toNat with hE
  have hEW : E ≤ 4 * hch lam := by omega
  obtain ⟨b1, b2, -, b4⟩ := PcCVals_bv lam v
  obtain ⟨y1, y2, -, y4⟩ := PcCVals_bv lam y
  obtain ⟨g1, g2⟩ := gtoV_gOf (hch lam) _ b1
  obtain ⟨o1, o2⟩ := toV_vopC (hch lam) ((hch lam : ℤ) - sθ lam θ - p.1) (hch lam) _ g1 _ y1
  have e : ((hch lam : ℤ) + ((hch lam : ℤ) - sθ lam θ - p.1)).toNat = E := by omega
  rw [e] at o1 o2
  unfold hcC
  simp only []
  rw [← hs, ← hpdef, ← hE]
  rw [coordC_eq (4 * hch lam) E hEW _ (PcCVals_pidx_lt E hmem) _ o1, o2, g2, b2, y2,
    PcCVals_ppartP_pidx E hmem]
  unfold hcU
  rw [if_pos ⟨hℓ, hy, hv⟩, ← hpdef, ← hE]
  rw [toZ_coordE (claim1 (b2 ▸ b4) _ (y2 ▸ y4))]

end RingCSP.Unif
