module

public import RingCSP.Unif.PcBDefs
public import RingCSP.Unif.PcUParts

@[expose] public section

namespace RingCSP.Unif

open RingCSP.Rcsp RingCSP.Rcsp.Pc MvPolynomial

private theorem PcCVec_tpowM_add (s s' : Multiset ℕ) : tpowM (s + s') = tpowM s * tpowM s' := by
  simp [tpowM, Multiset.map_add, Multiset.prod_add]

private theorem PcCVec_msort_perm (l : List ℕ) : (msort l).Perm l :=
  List.perm_insertionSort _ l

private theorem PcCVec_tpowM_msort (l l' : List ℕ) :
    tpowM ((msort (l ++ l') : List ℕ) : Multiset ℕ) = tpowM (l : Multiset ℕ) * tpowM (l' : Multiset ℕ) := by
  rw [Multiset.coe_eq_coe.mpr (PcCVec_msort_perm _), ← Multiset.coe_add, PcCVec_tpowM_add]

private instance PcCVec_total : Std.Total (fun a b : ℕ => b ≤ a) := ⟨fun a b => le_total b a⟩
private instance PcCVec_trans : IsTrans ℕ (fun a b : ℕ => b ≤ a) := ⟨fun _ _ _ h1 h2 => le_trans h2 h1⟩

private theorem PcCVec_msort_mem (E1 E2 : ℕ) (l l' : List ℕ) (hl : l ∈ partsL E1)
    (hl' : l' ∈ partsL E2) : msort (l ++ l') ∈ partsL (E1 + E2) := by
  rw [mem_partsL] at hl hl' ⊢
  have hp := PcCVec_msort_perm (l ++ l')
  refine ⟨fun i hi => ?_, ?_, ?_⟩
  · rcases List.mem_append.mp (hp.subset hi) with h | h
    · exact hl.1 i h
    · exact hl'.1 i h
  · rw [hp.sum_eq, List.sum_append, hl.2.1, hl'.2.1]
  · exact List.pairwise_insertionSort (fun a b : ℕ => b ≤ a) (l ++ l')

private theorem PcCVec_ppart_mem (E i : ℕ) (hi : i < (partsL E).length) : ppart E i ∈ partsL E := by
  unfold ppart
  rw [List.getD_eq_getElem _ _ hi]
  exact List.getElem_mem hi

/-- Picking out the unique index of `x` in a duplicate-free list. -/
private theorem PcCVec_sum_pick (L : List (List ℕ)) (hL : L.Nodup) (x : List ℕ) (hx : x ∈ L)
    (g : List ℕ → V) :
    ∑ k ∈ Finset.range L.length, (if x = L.getD k [] then g (L.getD k []) else 0) = g x := by
  have hlt : L.idxOf x < L.length := List.idxOf_lt_length_iff.mpr hx
  have hget : L.getD (L.idxOf x) [] = x := by
    rw [List.getD_eq_getElem _ _ hlt, List.getElem_idxOf]
  rw [Finset.sum_eq_single_of_mem (L.idxOf x) (Finset.mem_range.mpr hlt)]
  · rw [hget]; simp
  · intro k hk hne
    have hk' := Finset.mem_range.mp hk
    rw [ite_eq_right_iff]
    intro h
    exfalso
    apply hne
    rw [List.getD_eq_getElem _ _ hk'] at h
    rw [List.getD_eq_getElem _ _ hlt] at hget
    exact (hL.getElem_inj_iff).mp (h.symm.trans hget.symm)

private theorem PcCVec_sum_range_list {β : Type*} [AddCommMonoid β] (n : ℕ) (f : ℕ → β) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

private theorem PcCVec_sum_flatMap {β : Type*} (l : List ℕ) (f : ℕ → List β) [AddMonoid β] :
    (l.flatMap f).sum = (l.map fun a => (f a).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.flatMap_cons, List.sum_append, ih, List.map_cons, List.sum_cons]

private theorem PcCVec_qsum (l : List ℚ) : QOps.sum l = l.sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show QOps.add a (QOps.sum l) = _
    rw [ih, List.sum_cons]; rfl

private theorem PcCVec_qget (v : List ℚ) (i : ℕ) : QOps.get v i = v.getD i 0 := rfl

/-- **PC05.** Lengths. -/
theorem goodV_vmul (E1 E2 : ℕ) (a b : List ℚ) : GoodV (E1 + E2) (vmul QOps E1 E2 a b) := by
  unfold GoodV vmul; simp

/-- **PC05.** Products. -/
theorem toV_vmul (E1 E2 : ℕ) (a b : List ℚ) (ha : GoodV E1 a) (hb : GoodV E2 b) :
    toV (E1 + E2) (vmul QOps E1 E2 a b) = toV E1 a * toV E2 b := by
  have hE : ∀ i j, i < (partsL E1).length → j < (partsL E2).length →
      msort (ppart E1 i ++ ppart E2 j) ∈ partsL (E1 + E2) := fun i j hi hj =>
    PcCVec_msort_mem E1 E2 _ _ (PcCVec_ppart_mem E1 i hi) (PcCVec_ppart_mem E2 j hj)
  have hent : ∀ k ∈ Finset.range (partsL (E1 + E2)).length,
      C ((vmul QOps E1 E2 a b).getD k 0) * tpowM (ppart (E1 + E2) k : Multiset ℕ) =
        ∑ i ∈ Finset.range (partsL E1).length, ∑ j ∈ Finset.range (partsL E2).length,
          (if msort (ppart E1 i ++ ppart E2 j) = ppart (E1 + E2) k then
            C (a.getD i 0 * b.getD j 0) * tpowM (ppart (E1 + E2) k : Multiset ℕ) else 0) := by
    intro k hk
    have hk' := Finset.mem_range.mp hk
    unfold vmul
    rw [List.getD_eq_getElem _ _ (by simpa using hk'), List.getElem_map, PcCVec_qsum,
      PcCVec_sum_flatMap, ← PcCVec_sum_range_list, map_list_sum, ← List.sum_map_mul_right, List.map_map]
    congr 1
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply]
    rw [← PcCVec_sum_range_list, map_list_sum, ← List.sum_map_mul_right, List.map_map]
    congr 1
    apply List.map_congr_left
    intro j _
    simp only [Function.comp_apply, PcCVec_qget, ppart, List.getD_eq_getElem _ _ hk']
    by_cases h : msort ((partsL E1).getD i [] ++ (partsL E2).getD j []) = (partsL (E1 + E2))[k]
    · simp only [h, ↓reduceIte]; simp [QOps, ringOps]
    · simp only [h, ↓reduceIte]; simp [QOps, ringOps]
  unfold toV
  rw [Finset.sum_congr rfl hent, Finset.sum_comm, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  have hm := hE i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
  have := PcCVec_sum_pick (partsL (E1 + E2)) (partsL_nodup _) _ hm
    (fun κ => C (a.getD i 0 * b.getD j 0) * tpowM (κ : Multiset ℕ))
  simp only [ppart] at this ⊢
  erw [this]
  rw [PcCVec_tpowM_msort, map_mul]
  ring

/-- **PC05.** Basis vectors. -/
theorem toV_basisV (E : ℕ) (μ : List ℕ) (hμ : μ ∈ partsL E) :
    toV E (basisV QOps E μ) = tpowM (μ : Multiset ℕ) := by
  have hent : ∀ k ∈ Finset.range (partsL E).length,
      C ((basisV QOps E μ).getD k 0) * tpowM (ppart E k : Multiset ℕ) =
        (if μ = (partsL E).getD k [] then tpowM ((partsL E).getD k [] : Multiset ℕ) else 0) := by
    intro k hk
    have hk' := Finset.mem_range.mp hk
    unfold basisV
    rw [List.getD_eq_getElem _ _ (by simpa using hk'), List.getElem_map, ppart,
      List.getD_eq_getElem _ _ hk']
    by_cases h : (partsL E)[k] = μ
    · simp [h, QOps, ringOps]
    · simp [h, Ne.symm h, QOps, ringOps]
  unfold toV
  rw [Finset.sum_congr rfl hent]
  exact PcCVec_sum_pick _ (partsL_nodup E) μ hμ (fun κ => tpowM (κ : Multiset ℕ))

/-- **PC05.** Sums. -/
theorem toV_vadd (E : ℕ) (a b : List ℚ) (ha : GoodV E a) (hb : GoodV E b) :
    GoodV E (QOps.vadd a b) ∧ toV E (QOps.vadd a b) = toV E a + toV E b := by
  have hlen : (QOps.vadd a b).length = (partsL E).length := by
    unfold ROps.vadd; rw [List.length_zipWith, ha, hb, min_self]
  refine ⟨hlen, ?_⟩
  unfold toV
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  rw [List.getD_eq_getElem _ _ (by rwa [hlen]), List.getD_eq_getElem _ _ (by rwa [ha]),
    List.getD_eq_getElem _ _ (by rwa [hb])]
  unfold ROps.vadd
  rw [List.getElem_zipWith]
  simp only [QOps, ringOps, map_add, add_mul]

/-- **PC05.** Multiples. -/
theorem toV_vscale (E : ℕ) (c : ℚ) (a : List ℚ) :
    toV E (QOps.vscale c a) = C c * toV E a := by
  unfold toV
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have : (QOps.vscale c a).getD i 0 = c * a.getD i 0 := by
    unfold ROps.vscale
    have h := List.getD_map (l := a) (n := i) (d := 0) (QOps.mul c)
    simp only [QOps, ringOps, mul_zero] at h ⊢
    exact h
  rw [this, map_mul, mul_assoc]

/-- **PC05.** Sums of lists of vectors. -/
theorem toV_vsumN (E : ℕ) (l : List (List ℚ)) (hl : ∀ v ∈ l, GoodV E v) :
    GoodV E (QOps.vsumN (partsL E).length l) ∧
      toV E (QOps.vsumN (partsL E).length l) = (l.map (toV E)).sum := by
  induction l with
  | nil =>
    refine ⟨by simp [GoodV, ROps.vsumN], ?_⟩
    unfold toV
    simp only [List.map_nil, List.sum_nil]
    apply Finset.sum_eq_zero
    intro i _
    simp [ROps.vsumN, QOps, ringOps]
  | cons v l ih =>
    obtain ⟨h1, h2⟩ := ih (fun w hw => hl w (List.mem_cons_of_mem _ hw))
    have hv := hl v (List.mem_cons_self ..)
    have hstep : QOps.vsumN (partsL E).length (v :: l) =
        QOps.vadd v (QOps.vsumN (partsL E).length l) := rfl
    obtain ⟨h3, h4⟩ := toV_vadd E v _ hv h1
    rw [hstep]
    refine ⟨h3, ?_⟩
    rw [h4, h2, List.map_cons, List.sum_cons]

end RingCSP.Unif
