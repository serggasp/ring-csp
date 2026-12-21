module

public import RingCSP.Unif.PcCVec
public import RingCSP.Rcsp.PcO0Nord

@[expose] public section

namespace RingCSP.Unif

open RingCSP.Rcsp RingCSP.Rcsp.Pc MvPolynomial

private theorem PcCApply_tpowM_cons (a : ℕ) (l : List ℕ) :
    tpowM ((a :: l : List ℕ) : Multiset ℕ) = t a * tpowM (l : Multiset ℕ) := by
  simp [tpowM]

private theorem PcCApply_tpowM_append (l l' : List ℕ) :
    tpowM ((l ++ l' : List ℕ) : Multiset ℕ) = tpowM (l : Multiset ℕ) * tpowM (l' : Multiset ℕ) := by
  rw [← Multiset.coe_add, tpowM, Multiset.map_add, Multiset.prod_add]; rfl

private theorem PcCApply_tpowM_perm {l l' : List ℕ} (h : l.Perm l') :
    tpowM (l : Multiset ℕ) = tpowM (l' : Multiset ℕ) := by
  rw [Multiset.coe_eq_coe.mpr h]

private theorem PcCApply_pderiv (b : ℕ) (hb : 0 < b) (σ : List ℕ) (hσ : ∀ i ∈ σ, 0 < i) :
    pderiv (b - 1) (tpowM (σ : Multiset ℕ)) =
      ((σ.count b : ℕ) : ℚ) • tpowM ((σ.erase b : List ℕ) : Multiset ℕ) := by
  induction σ with
  | nil => simp [tpowM]
  | cons a σ ih =>
    have ha : 0 < a := hσ a (by simp)
    have ih' := ih (fun i hi => hσ i (by simp [hi]))
    rw [PcCApply_tpowM_cons, Derivation.leibniz, ih', smul_eq_mul, smul_eq_mul, t]
    by_cases hab : a = b
    · subst hab
      rw [pderiv_X_self, List.erase_cons_head, List.count_cons_self]
      by_cases hm : a ∈ σ
      · have hp := PcCApply_tpowM_perm (List.perm_cons_erase hm)
        rw [PcCApply_tpowM_cons, t] at hp
        rw [hp]; push_cast
        rw [Algebra.smul_def, Algebra.smul_def]; simp; ring
      · rw [List.count_eq_zero_of_not_mem hm, List.erase_of_not_mem hm]; simp
    · have hne : a - 1 ≠ b - 1 := by omega
      rw [pderiv_X_of_ne hne, List.erase_cons_tail (by simpa using hab),
        List.count_cons_of_ne hab, PcCApply_tpowM_cons, t]
      simp

private theorem PcCApply_fallC_prod (σ β : List ℕ) (s : Finset ℕ) (hs : β.toFinset ⊆ s) :
    fallC σ β = ∏ k ∈ s, Nat.descFactorial (σ.count k) (β.count k) := by
  rw [fallC, ← List.prod_toFinset _ (List.nodup_dedup β), List.toFinset_dedup]
  refine Finset.prod_subset hs fun k _ hk => ?_
  rw [List.count_eq_zero_of_not_mem (l := β) (by simpa using hk), Nat.descFactorial_zero]

private theorem PcCApply_fallC_cons (σ β : List ℕ) (b : ℕ) :
    fallC σ (b :: β) = σ.count b * fallC (σ.erase b) β := by
  have hb : b ∈ insert b β.toFinset := Finset.mem_insert_self _ _
  rw [PcCApply_fallC_prod σ (b :: β) (insert b β.toFinset) (by simp),
    PcCApply_fallC_prod (σ.erase b) β (insert b β.toFinset) (Finset.subset_insert _ _),
    ← Finset.mul_prod_erase _ _ hb, ← Finset.mul_prod_erase _ _ hb, ← mul_assoc]
  congr 1
  · rw [List.count_cons_self, List.count_erase_self]
    rcases Nat.eq_zero_or_pos (σ.count b) with h | h
    · rw [h]; simp
    · obtain ⟨c, hc⟩ : ∃ c, σ.count b = c + 1 := ⟨σ.count b - 1, by omega⟩
      rw [hc, Nat.succ_descFactorial_succ]; simp
  · refine Finset.prod_congr rfl fun k hk => ?_
    have hkb : k ≠ b := Finset.ne_of_mem_erase hk
    rw [List.count_cons_of_ne hkb.symm, List.count_erase_of_ne hkb]

private theorem PcCApply_Nord_d (β : List ℕ) (hβ : ∀ i ∈ β, 0 < i) (σ : List ℕ)
    (hσ : ∀ i ∈ σ, 0 < i) :
    Nord (β.map dhat).prod (tpowM (σ : Multiset ℕ)) =
      ((fallC σ β : ℕ) : ℚ) • tpowM ((σ.diff β : List ℕ) : Multiset ℕ) := by
  induction β generalizing σ with
  | nil => simp [fallC, Nord_one]
  | cons b β ih =>
    have hb : 0 < b := hβ b (by simp)
    rw [List.map_cons, List.prod_cons, Nord_dhat_mul b hb, PcCApply_pderiv b hb σ hσ, map_smul,
      ih (fun i hi => hβ i (by simp [hi])) _ (fun i hi => hσ i (List.mem_of_mem_erase hi)),
      smul_smul, List.diff_cons, PcCApply_fallC_cons]
    push_cast; ring_nf

private theorem PcCApply_Nord_t (α : List ℕ) (hα : ∀ i ∈ α, 0 < i) (y : Sym) (f : V) :
    Nord ((α.map that).prod * y) f = tpowM (α : Multiset ℕ) * Nord y f := by
  induction α with
  | nil => simp [tpowM]
  | cons a α ih =>
    rw [List.map_cons, List.prod_cons, mul_assoc, Nord_that_mul a (hα a (by simp)),
      ih (fun i hi => hα i (by simp [hi])), PcCApply_tpowM_cons, mul_assoc]

private theorem PcCApply_homog_t (α : List ℕ) (hα : ∀ i ∈ α, 0 < i) :
    IsWeightedHomogeneous swt (α.map that).prod (α.sum : ℤ) := by
  induction α with
  | nil => simpa using isWeightedHomogeneous_one (R := ℚ) swt
  | cons a α ih =>
    have ha : 0 < a := hα a (by simp)
    have h := (isWeightedHomogeneous_X ℚ swt (Sum.inl (a - 1))).mul
      (ih fun i hi => hα i (by simp [hi]))
    have hw : swt (Sum.inl (a - 1)) + (α.sum : ℤ) = ((a :: α).sum : ℤ) := by
      simp only [swt, Sum.elim_inl, List.sum_cons]; push_cast; omega
    rw [hw] at h
    simpa [that] using h

private theorem PcCApply_homog_d (β : List ℕ) (hβ : ∀ i ∈ β, 0 < i) :
    IsWeightedHomogeneous swt (β.map dhat).prod (-(β.sum : ℤ)) := by
  induction β with
  | nil => simpa using isWeightedHomogeneous_one (R := ℚ) swt
  | cons a β ih =>
    have ha : 0 < a := hβ a (by simp)
    have h := (isWeightedHomogeneous_X ℚ swt (Sum.inr (a - 1))).mul
      (ih fun i hi => hβ i (by simp [hi]))
    have hw : swt (Sum.inr (a - 1)) + -(β.sum : ℤ) = -((a :: β).sum : ℤ) := by
      simp only [swt, Sum.elim_inr, List.sum_cons]; push_cast; omega
    rw [hw] at h
    simpa [dhat] using h

private theorem PcCApply_scomp (r : ℤ) (c : ℚ) (α β : List ℕ) (hα : ∀ i ∈ α, 0 < i)
    (hβ : ∀ i ∈ β, 0 < i) :
    scomp r (C c * ((α.map that).prod * (β.map dhat).prod)) =
      if (α.sum : ℤ) - (β.sum : ℤ) = r then C c * ((α.map that).prod * (β.map dhat).prod)
      else 0 := by
  have h := (isWeightedHomogeneous_C swt c).mul ((PcCApply_homog_t α hα).mul (PcCApply_homog_d β hβ))
  have h' : IsWeightedHomogeneous swt (C c * ((α.map that).prod * (β.map dhat).prod))
      ((α.sum : ℤ) - (β.sum : ℤ)) := by
    convert h using 1; ring
  rw [scomp, weightedHomogeneousComponent_of_mem ((mem_weightedHomogeneousSubmodule _ _ _ _).mpr h')]
  split_ifs with h1 h2 h2 <;> first | rfl | omega

private theorem PcCApply_sum_range (n : ℕ) (g : ℕ → ℚ) :
    ((List.range n).map g).sum = ∑ i ∈ Finset.range n, g i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

private theorem PcCApply_sum_flatMap (n : ℕ) (g : ℕ → List ℚ) :
    ((List.range n).flatMap g).sum = ∑ i ∈ Finset.range n, (g i).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.sum_append, ih, Finset.sum_range_succ]; simp

private theorem PcCApply_pos_allParts {N : ℕ} {l : List ℕ} (h : l ∈ allParts N) : ∀ i ∈ l, 0 < i := by
  simp only [allParts, List.mem_flatMap] at h
  obtain ⟨w, _, hw⟩ := h
  exact ((mem_partsL w l).mp hw).1

private theorem PcCApply_symAt (E T pi : ℕ) (h : pi < (symIdx E T).length) :
    (∀ i ∈ (symAt E T pi).1, 0 < i) ∧ (∀ i ∈ (symAt E T pi).2, 0 < i) := by
  have hm : symAt E T pi ∈ symIdx E T := by
    rw [symAt, List.getD_eq_getElem _ _ h]; exact List.getElem_mem h
  simp only [symIdx, List.mem_flatMap, List.mem_map] at hm
  obtain ⟨a, ha, b, hb, he⟩ := hm
  rw [← he]
  exact ⟨PcCApply_pos_allParts ha, PcCApply_pos_allParts hb⟩

private theorem PcCApply_ppart (E si : ℕ) (h : si < (partsL E).length) : ppart E si ∈ partsL E := by
  rw [ppart, List.getD_eq_getElem _ _ h]; exact List.getElem_mem h

private theorem PcCApply_key (E : ℕ) (r : ℤ) (σ α β : List ℕ) (hσ : σ ∈ partsL E)
    (hα : ∀ i ∈ α, 0 < i) (hc : (α.sum : ℤ) - (β.sum : ℤ) = r) (hz : fallC σ β ≠ 0) :
    msort (σ.diff β ++ α) ∈ partsL (E + r).toNat := by
  obtain ⟨hσ1, hσ2, -⟩ := (mem_partsL E σ).mp hσ
  have hle : ∀ x ∈ β, β.count x ≤ σ.count x := by
    intro x hx
    rw [PcCApply_fallC_prod σ β β.toFinset subset_rfl] at hz
    have := (Finset.prod_ne_zero_iff.mp hz) x (by simpa using hx)
    rw [Ne, Nat.descFactorial_eq_zero_iff_lt] at this
    omega
  have hp := List.subperm_append_diff_self_of_count_le hle
  have hs := hp.sum_eq
  rw [List.sum_append] at hs
  have hperm := List.perm_insertionSort (fun a b : ℕ => b ≤ a) (σ.diff β ++ α)
  rw [mem_partsL]
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    rw [msort, hperm.mem_iff, List.mem_append] at hi
    rcases hi with hi | hi
    · exact hσ1 i (List.diff_subset _ _ hi)
    · exact hα i hi
  · rw [msort, hperm.sum_eq, List.sum_append]
    omega
  · exact List.pairwise_insertionSort _ _

private theorem PcCApply_term (s x : ℚ) (σ α β : List ℕ) (hσ : ∀ i ∈ σ, 0 < i)
    (hα : ∀ i ∈ α, 0 < i) (hβ : ∀ i ∈ β, 0 < i) :
    Nord (C s * ((α.map that).prod * (β.map dhat).prod)) (C x * tpowM (σ : Multiset ℕ)) =
      C (s * ((fallC σ β : ℚ) * x)) * tpowM ((msort (σ.diff β ++ α) : List ℕ) : Multiset ℕ) := by
  rw [C_mul', C_mul', map_smul Nord, LinearMap.smul_apply, LinearMap.map_smul, PcCApply_Nord_t α hα,
    PcCApply_Nord_d β hβ σ hσ, msort,
    PcCApply_tpowM_perm (List.perm_insertionSort (fun a b : ℕ => b ≤ a) (σ.diff β ++ α)),
    PcCApply_tpowM_append]
  simp only [smul_eq_C_mul, map_mul, map_natCast]
  ring

/-- **PC12.** `applySym` is `Nord ∘ scomp r`. -/
theorem toV_applySym (E : ℕ) (r : ℤ) (S f : List ℚ)
    (hS : S.length = (symIdx E (E + r).toNat).length) (hf : GoodV E f) :
    GoodV (E + r).toNat (applySym QOps E r S f) ∧
      toV (E + r).toNat (applySym QOps E r S f) =
        Nord (scomp r (toSym E (E + r).toNat S)) (toV E f) := by
  set T := (E + r).toNat with hT
  have hlen : (applySym QOps E r S f).length = (partsL T).length := by simp [applySym, hT]
  refine ⟨hlen, ?_⟩
  set n := (partsL E).length with hn
  set m := (symIdx E T).length with hm
  let G : ℕ → ℕ → V := fun si pi =>
    if ((symAt E T pi).1.sum : ℤ) - ((symAt E T pi).2.sum : ℤ) = r then
      C (S.getD pi 0 * ((fallC (ppart E si) (symAt E T pi).2 : ℚ) * f.getD si 0)) *
        tpowM ((msort ((ppart E si).diff (symAt E T pi).2 ++ (symAt E T pi).1) : List ℕ) :
          Multiset ℕ)
    else 0
  have hR : Nord (scomp r (toSym E T S)) (toV E f) =
      ∑ pi ∈ Finset.range m, ∑ si ∈ Finset.range n, G si pi := by
    rw [toSym, map_sum, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun pi hpi => ?_
    have hp := PcCApply_symAt E T pi (Finset.mem_range.mp hpi)
    rw [PcCApply_scomp r _ _ _ hp.1 hp.2, toV, map_sum]
    refine Finset.sum_congr rfl fun si hsi => ?_
    have hσ := ((mem_partsL E _).mp (PcCApply_ppart E si (Finset.mem_range.mp hsi))).1
    simp only [G]
    split_ifs
    · exact PcCApply_term _ _ _ _ _ hσ hp.1 hp.2
    · simp
  have hterm : ∀ si ∈ Finset.range n, ∀ pi ∈ Finset.range m,
      ∑ k ∈ Finset.range (partsL T).length,
        (if ((symAt E T pi).1.sum : ℤ) - ((symAt E T pi).2.sum : ℤ) = r ∧
            msort ((ppart E si).diff (symAt E T pi).2 ++ (symAt E T pi).1) = ppart T k then
          C (S.getD pi 0 * ((fallC (ppart E si) (symAt E T pi).2 : ℚ) * f.getD si 0)) *
            tpowM (ppart T k : Multiset ℕ)
        else 0) = G si pi := by
    intro si hsi pi hpi
    have hp := PcCApply_symAt E T pi (Finset.mem_range.mp hpi)
    have hσ := PcCApply_ppart E si (Finset.mem_range.mp hsi)
    simp only [G]
    by_cases hc : ((symAt E T pi).1.sum : ℤ) - ((symAt E T pi).2.sum : ℤ) = r
    · simp only [hc, true_and, ↓reduceIte]
      by_cases hz : fallC (ppart E si) (symAt E T pi).2 = 0
      · simp [hz]
      · have hmem := PcCApply_key E r _ _ _ hσ hp.1 hc hz
        have hidx : (partsL T).idxOf (msort ((ppart E si).diff (symAt E T pi).2 ++
            (symAt E T pi).1)) < (partsL T).length := List.idxOf_lt_length_iff.mpr hmem
        have hpp : ppart T ((partsL T).idxOf (msort ((ppart E si).diff (symAt E T pi).2 ++
            (symAt E T pi).1))) = msort ((ppart E si).diff (symAt E T pi).2 ++
            (symAt E T pi).1) := by
          rw [ppart, List.getD_eq_getElem _ _ hidx, List.getElem_idxOf]
        rw [Finset.sum_eq_single_of_mem _ (Finset.mem_range.mpr hidx)]
        · rw [if_pos hpp.symm, hpp]
        · intro k hk hne
          rw [if_neg]
          intro h
          apply hne
          have hk' := Finset.mem_range.mp hk
          rw [h, ppart, List.getD_eq_getElem _ _ hk']
          exact ((partsL_nodup T).idxOf_getElem k hk').symm
    · simp only [hc, false_and, ↓reduceIte, Finset.sum_const_zero]
  have hL : toV T (applySym QOps E r S f) =
      ∑ si ∈ Finset.range n, ∑ pi ∈ Finset.range m, G si pi := by
    rw [toV]
    have hentry : ∀ k ∈ Finset.range (partsL T).length,
        C ((applySym QOps E r S f).getD k 0) * tpowM (ppart T k : Multiset ℕ) =
        ∑ si ∈ Finset.range n, ∑ pi ∈ Finset.range m,
          (if ((symAt E T pi).1.sum : ℤ) - ((symAt E T pi).2.sum : ℤ) = r ∧
              msort ((ppart E si).diff (symAt E T pi).2 ++ (symAt E T pi).1) = ppart T k then
            C (S.getD pi 0 * ((fallC (ppart E si) (symAt E T pi).2 : ℚ) * f.getD si 0)) *
              tpowM (ppart T k : Multiset ℕ)
          else 0) := by
      intro k hk
      have hk' := Finset.mem_range.mp hk
      have hpk : ppart T k = (partsL T)[k] := by rw [ppart, List.getD_eq_getElem _ _ hk']
      rw [List.getD_eq_getElem _ _ (by rw [hlen]; exact hk')]
      simp only [applySym, List.getElem_map]
      simp only [← hT]
      rw [← hpk]
      change C ((List.flatMap _ _).sum) * _ = _
      rw [PcCApply_sum_flatMap, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun si _ => ?_
      rw [PcCApply_sum_range, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun pi _ => ?_
      split_ifs <;> simp [QOps, ringOps, ROps.get]
    rw [Finset.sum_congr rfl hentry, Finset.sum_comm]
    refine Finset.sum_congr rfl fun si hsi => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun pi hpi => hterm si hsi pi hpi
  rw [hL, hR, Finset.sum_comm]

end RingCSP.Unif
