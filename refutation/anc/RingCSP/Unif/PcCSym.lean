module

public import RingCSP.Unif.PcBDefs
public import RingCSP.Unif.PcUParts

@[expose] public section

namespace RingCSP.Unif

open RingCSP.Rcsp RingCSP.Rcsp.Pc MvPolynomial

/-! ### Lists -/

private theorem PcCSym_mem_allParts (N : ℕ) (α : List ℕ) :
    α ∈ allParts N ↔ (∀ i ∈ α, 0 < i) ∧ α.Pairwise (· ≥ ·) ∧ α.sum ≤ N := by
  simp only [allParts, List.mem_flatMap, List.mem_range, mem_partsL]
  constructor
  · rintro ⟨n, hn, h1, h2, h3⟩; exact ⟨h1, h3, by omega⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨α.sum, by omega, h1, rfl, h2⟩

private theorem PcCSym_allParts_nodup (N : ℕ) : (allParts N).Nodup := by
  unfold allParts
  rw [List.nodup_flatMap]
  refine ⟨fun n _ => partsL_nodup n, ?_⟩
  refine List.Pairwise.imp_of_mem ?_ (List.nodup_range)
  intro a b _ _ hab l h1 h2
  rw [mem_partsL] at h1 h2
  exact hab (h1.2.1.symm.trans h2.2.1)

private theorem PcCSym_symIdx_eq (E T : ℕ) : symIdx E T = List.product (allParts T) (allParts E) :=
  rfl

private theorem PcCSym_symIdx_nodup (E T : ℕ) : (symIdx E T).Nodup := by
  rw [PcCSym_symIdx_eq]
  exact (PcCSym_allParts_nodup T).product (PcCSym_allParts_nodup E)

private theorem PcCSym_mem_symIdx (E T : ℕ) (a b : List ℕ) :
    (a, b) ∈ symIdx E T ↔ a ∈ allParts T ∧ b ∈ allParts E := by
  rw [PcCSym_symIdx_eq]
  exact List.pair_mem_product

private theorem PcCSym_eq_of_perm {a b : List ℕ} (h : a.Perm b) (ha : a.Pairwise (· ≥ ·))
    (hb : b.Pairwise (· ≥ ·)) : a = b :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h2 h1) ha hb h

private theorem PcCSym_msort_perm (l : List ℕ) : (msort l).Perm l := List.perm_insertionSort _ _

private theorem PcCSym_msort_sorted (l : List ℕ) : (msort l).Pairwise (· ≥ ·) :=
  List.pairwise_insertionSort _ _

private theorem PcCSym_msort_erase (l : ℕ) (α : List ℕ) (hα : α.Pairwise (· ≥ ·)) :
    (msort (l :: α)).erase l = α := by
  apply PcCSym_eq_of_perm _ ((PcCSym_msort_sorted _).sublist (List.erase_sublist))  hα
  have := (PcCSym_msort_perm (l :: α)).erase l
  simpa using this

private theorem PcCSym_msort_cons_erase (l : ℕ) (α : List ℕ) (hα : α.Pairwise (· ≥ ·))
    (hl : l ∈ α) : msort (l :: α.erase l) = α :=
  PcCSym_eq_of_perm ((PcCSym_msort_perm _).trans (List.perm_cons_erase hl).symm)
    (PcCSym_msort_sorted _) hα

/-! ### Monomials and the truncation ideal -/

private theorem PcCSym_prod_that (α : List ℕ) :
    (α.map that).prod =
      monomial (α.map fun a => Finsupp.single (Sum.inl (a - 1) : ℕ ⊕ ℕ) 1).sum (1 : ℚ) := by
  induction α with
  | nil => simp
  | cons a α ih => simp [ih, that, X, monomial_mul_monomial]

private theorem PcCSym_prod_dhat (α : List ℕ) :
    (α.map dhat).prod =
      monomial (α.map fun a => Finsupp.single (Sum.inr (a - 1) : ℕ ⊕ ℕ) 1).sum (1 : ℚ) := by
  induction α with
  | nil => simp
  | cons a α ih => simp [ih, dhat, X, monomial_mul_monomial]

private theorem PcCSym_tWt (α : List ℕ) (hpos : ∀ i ∈ α, 0 < i) :
    tWt (α.map fun a => Finsupp.single (Sum.inl (a - 1) : ℕ ⊕ ℕ) 1).sum = α.sum := by
  induction α with
  | nil => simp [tWt]
  | cons a α ih =>
    have ha := hpos a (by simp)
    have := ih (fun i hi => hpos i (by simp [hi]))
    simp only [tWt] at this ⊢
    rw [List.map_cons, List.sum_cons, map_add, this]
    simp [Finsupp.weight_apply, wt]
    omega

private theorem PcCSym_dWt (α : List ℕ) (hpos : ∀ i ∈ α, 0 < i) :
    dWt (α.map fun a => Finsupp.single (Sum.inr (a - 1) : ℕ ⊕ ℕ) 1).sum = α.sum := by
  induction α with
  | nil => simp [dWt]
  | cons a α ih =>
    have ha := hpos a (by simp)
    have := ih (fun i hi => hpos i (by simp [hi]))
    simp only [dWt] at this ⊢
    rw [List.map_cons, List.sum_cons, map_add, this]
    simp [Finsupp.weight_apply, wt]
    omega

private theorem PcCSym_that_mem (E T : ℕ) (α : List ℕ) (hpos : ∀ i ∈ α, 0 < i) (h : T < α.sum) :
    (α.map that).prod ∈ Jtr E T := by
  rw [PcCSym_prod_that]
  exact Ideal.subset_span ⟨_, Or.inr (by rw [PcCSym_tWt α hpos]; exact h), rfl⟩

private theorem PcCSym_dhat_mem (E T : ℕ) (α : List ℕ) (hpos : ∀ i ∈ α, 0 < i) (h : E < α.sum) :
    (α.map dhat).prod ∈ Jtr E T := by
  rw [PcCSym_prod_dhat]
  exact Ideal.subset_span ⟨_, Or.inl (by rw [PcCSym_dWt α hpos]; exact h), rfl⟩

/-! ### One side of `Ĵ_n · S` -/

private theorem PcCSym_side_l (v : ℕ → Sym) (N : ℕ) (I : Ideal Sym)
    (hI : ∀ α : List ℕ, (∀ i ∈ α, 0 < i) → N < α.sum → (α.map v).prod ∈ I)
    (c : List ℕ → ℚ) (l : ℕ) (hl : l ∈ Finset.Icc 1 N) :
    (∑ α ∈ (allParts N).toFinset, c α • (v l * (α.map v).prod)) -
      ∑ α ∈ (allParts N).toFinset with l ∈ α, c (α.erase l) • (α.map v).prod ∈ I := by
  rw [Finset.mem_Icc] at hl
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun α => l + α.sum ≤ N)]
  have h1 : ∑ α ∈ (allParts N).toFinset with l + α.sum ≤ N, c α • (v l * (α.map v).prod) =
      ∑ α ∈ (allParts N).toFinset with l ∈ α, c (α.erase l) • (α.map v).prod := by
    refine Finset.sum_nbij' (fun α => msort (l :: α)) (fun α => α.erase l) ?_ ?_ ?_ ?_ ?_
    · intro α hα
      simp only [Finset.mem_filter, List.mem_toFinset, PcCSym_mem_allParts] at hα ⊢
      have hp := PcCSym_msort_perm (l :: α)
      refine ⟨⟨fun i hi => ?_, PcCSym_msort_sorted _, ?_⟩, hp.symm.subset (by simp)⟩
      · rcases List.mem_cons.mp (hp.subset hi) with rfl | h
        · omega
        · exact hα.1.1 i h
      · rw [hp.sum_eq, List.sum_cons]; exact hα.2
    · intro α hα
      simp only [Finset.mem_filter, List.mem_toFinset, PcCSym_mem_allParts] at hα ⊢
      have hs := List.sum_erase hα.2
      refine ⟨⟨fun i hi => hα.1.1 i (List.erase_subset hi), hα.1.2.1.sublist List.erase_sublist,
        by omega⟩, by omega⟩
    · intro α hα
      simp only [Finset.mem_filter, List.mem_toFinset, PcCSym_mem_allParts] at hα
      exact PcCSym_msort_erase l α hα.1.2.1
    · intro α hα
      simp only [Finset.mem_filter, List.mem_toFinset, PcCSym_mem_allParts] at hα
      exact PcCSym_msort_cons_erase l α hα.1.2.1 hα.2
    · intro α hα
      simp only [Finset.mem_filter, List.mem_toFinset, PcCSym_mem_allParts] at hα
      rw [PcCSym_msort_erase l α hα.1.2.1, ((PcCSym_msort_perm (l :: α)).map v).prod_eq]
      simp
  rw [h1, add_sub_cancel_left]
  refine Ideal.sum_mem _ fun α hα => ?_
  simp only [Finset.mem_filter, List.mem_toFinset, PcCSym_mem_allParts] at hα
  refine Submodule.smul_of_tower_mem _ _ ?_
  have := hI (l :: α) (fun i hi => ?_) (by simp; omega)
  · simpa using this
  · rcases List.mem_cons.mp hi with rfl | h
    · omega
    · exact hα.1.1 i h

private theorem PcCSym_side (v : ℕ → Sym) (N : ℕ) (I : Ideal Sym)
    (hI : ∀ α : List ℕ, (∀ i ∈ α, 0 < i) → N < α.sum → (α.map v).prod ∈ I)
    (a : ℕ → ℚ) (c : List ℕ → ℚ) :
    (∑ l ∈ Finset.Icc 1 N, a l • v l) * (∑ α ∈ (allParts N).toFinset, c α • (α.map v).prod) -
      ∑ α ∈ (allParts N).toFinset, (∑ l ∈ α.toFinset, a l * c (α.erase l)) • (α.map v).prod
      ∈ I := by
  have e1 : (∑ l ∈ Finset.Icc 1 N, a l • v l) *
      (∑ α ∈ (allParts N).toFinset, c α • (α.map v).prod) =
      ∑ l ∈ Finset.Icc 1 N, a l • ∑ α ∈ (allParts N).toFinset, c α • (v l * (α.map v).prod) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [smul_mul_assoc, Finset.mul_sum]
    simp only [mul_smul_comm]
  have e2 : ∑ α ∈ (allParts N).toFinset, (∑ l ∈ α.toFinset, a l * c (α.erase l)) • (α.map v).prod =
      ∑ l ∈ Finset.Icc 1 N, a l •
        ∑ α ∈ (allParts N).toFinset with l ∈ α, c (α.erase l) • (α.map v).prod := by
    simp only [Finset.sum_smul, Finset.smul_sum, smul_smul]
    refine Finset.sum_comm' fun α l => ?_
    simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_Icc, PcCSym_mem_allParts]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, h2⟩, h1.1 l h2, (List.le_sum_of_mem h2).trans h1.2.2⟩
    · rintro ⟨h1, -⟩; exact h1
  rw [e1, e2, ← Finset.sum_sub_distrib]
  refine Ideal.sum_mem _ fun l hl => ?_
  rw [← smul_sub]
  exact Submodule.smul_of_tower_mem _ _ (PcCSym_side_l v N I hI c l hl)

/-! ### `toSym` as a double sum -/

private theorem PcCSym_toSym_eq (E T : ℕ) (S : List ℚ) :
    toSym E T S = ∑ α ∈ (allParts T).toFinset, ∑ β ∈ (allParts E).toFinset,
      (S.getD ((symIdx E T).idxOf (α, β)) 0) • ((α.map that).prod * (β.map dhat).prod) := by
  rw [← Finset.sum_product' (f := fun α β =>
    (S.getD ((symIdx E T).idxOf (α, β)) 0) • ((α.map that).prod * (β.map dhat).prod))]
  have hF : (allParts T).toFinset ×ˢ (allParts E).toFinset = (symIdx E T).toFinset := by
    ext ⟨a, b⟩; simp [PcCSym_mem_symIdx]
  rw [hF]
  unfold toSym
  have hnd := PcCSym_symIdx_nodup E T
  refine Finset.sum_nbij' (fun π => symAt E T π) (fun p => (symIdx E T).idxOf p) ?_ ?_ ?_ ?_ ?_
  · intro π hπ
    rw [Finset.mem_range] at hπ
    rw [List.mem_toFinset, symAt, List.getD_eq_getElem _ _ hπ]
    exact List.getElem_mem hπ
  · intro p hp
    rw [List.mem_toFinset] at hp
    simpa using List.idxOf_lt_length_of_mem hp
  · intro π hπ
    rw [Finset.mem_range] at hπ
    simp only [symAt, List.getD_eq_getElem _ _ hπ]
    exact hnd.idxOf_getElem π hπ
  · intro p hp
    rw [List.mem_toFinset] at hp
    simp only [symAt, List.getD_eq_getElem _ _ (List.idxOf_lt_length_of_mem hp)]
    exact List.getElem_idxOf _
  · intro π hπ
    rw [Finset.mem_range] at hπ
    have : (symIdx E T).idxOf (symAt E T π) = π := by
      simp only [symAt, List.getD_eq_getElem _ _ hπ]
      exact hnd.idxOf_getElem π hπ
    simp only [this, smul_eq_C_mul]

/-! ### The coefficients of `jmul` -/

private theorem PcCSym_sgn (i : ℕ) : QOps.sgn i = (-1 : ℚ) ^ i := by
  unfold ROps.sgn
  rcases Nat.even_or_odd i with h | h
  · rw [h.neg_one_pow]; simp [Nat.even_iff.mp h]; rfl
  · rw [h.neg_one_pow]; simp [show ¬ i % 2 = 0 by have := Nat.odd_iff.mp h; omega]; rfl

private theorem PcCSym_sum (l : List ℚ) : QOps.sum l = l.sum := rfl

private theorem PcCSym_jmul_get (E T n : ℕ) (S : List ℚ) (α β : List ℕ)
    (hp : (α, β) ∈ symIdx E T) :
    (jmul QOps E T n S).getD ((symIdx E T).idxOf (α, β)) 0 =
      (∑ l ∈ α.toFinset, ((l - 1).choose (n - 1) : ℚ) *
          S.getD ((symIdx E T).idxOf (α.erase l, β)) 0) +
        ∑ k ∈ β.toFinset, ((-1 : ℚ) ^ (n - 1) * ((k + n - 1).choose (n - 1) : ℚ) * (k : ℚ)) *
          S.getD ((symIdx E T).idxOf (α, β.erase k)) 0 := by
  have hlt := List.idxOf_lt_length_of_mem hp
  unfold jmul
  rw [List.getD_eq_getElem _ _ (by simpa using hlt), List.getElem_map, List.getElem_idxOf]
  simp only [← List.sum_toFinset _ (List.nodup_dedup _), List.toFinset_dedup, PcCSym_sum]
  have e1 : ∀ l, jc QOps n l = ((l - 1).choose (n - 1) : ℚ) := fun _ => rfl
  have e2 : ∀ k, jd QOps n k = (-1 : ℚ) ^ (n - 1) * ((k + n - 1).choose (n - 1) : ℚ) * (k : ℚ) := by
    intro k
    simp only [jd, PcCSym_sgn]
    change (-1 : ℚ) ^ (n - 1) * (((k + n - 1).choose (n - 1) * k : ℕ) : ℚ) = _
    push_cast; ring
  simp only [e1, e2]
  rfl

/-! ### The key step -/

private theorem PcCSym_key (E T n : ℕ) (S : List ℚ) :
    Jhat E T n * toSym E T S - toSym E T (jmul QOps E T n S) ∈ Jtr E T := by
  set c : List ℕ → List ℕ → ℚ := fun α β => S.getD ((symIdx E T).idxOf (α, β)) 0 with hc
  set at' : ℕ → ℚ := fun l => ((l - 1).choose (n - 1) : ℚ) with hat
  set ad : ℕ → ℚ := fun k => (-1 : ℚ) ^ (n - 1) * ((k + n - 1).choose (n - 1) : ℚ) * (k : ℚ)
    with had
  set Jt : Sym := ∑ l ∈ Finset.Icc 1 T, at' l • that l with hJt
  set Jd : Sym := ∑ k ∈ Finset.Icc 1 E, ad k • dhat k with hJd
  have hJ : Jhat E T n = Jt + Jd := rfl
  set AT := (allParts T).toFinset
  set AE := (allParts E).toFinset
  have h0 : toSym E T S = ∑ α ∈ AT, ∑ β ∈ AE, c α β • ((α.map that).prod * (β.map dhat).prod) :=
    PcCSym_toSym_eq E T S
  have h1 : toSym E T (jmul QOps E T n S) = ∑ α ∈ AT, ∑ β ∈ AE,
      ((∑ l ∈ α.toFinset, at' l * c (α.erase l) β) + ∑ k ∈ β.toFinset, ad k * c α (β.erase k)) •
        ((α.map that).prod * (β.map dhat).prod) := by
    rw [PcCSym_toSym_eq]
    refine Finset.sum_congr rfl fun α hα => Finset.sum_congr rfl fun β hβ => ?_
    rw [PcCSym_jmul_get E T n S α β]
    rw [PcCSym_mem_symIdx]
    exact ⟨List.mem_toFinset.mp hα, List.mem_toFinset.mp hβ⟩
  have eT : Jt * toSym E T S = ∑ β ∈ AE, (β.map dhat).prod *
      (Jt * ∑ α ∈ AT, c α β • (α.map that).prod) := by
    rw [h0, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [Finset.mul_sum, mul_smul_comm]
    refine Finset.sum_congr rfl fun α _ => ?_
    simp only [smul_eq_C_mul]; ring
  have eD : Jd * toSym E T S = ∑ α ∈ AT, (α.map that).prod *
      (Jd * ∑ β ∈ AE, c α β • (β.map dhat).prod) := by
    rw [h0, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    simp only [Finset.mul_sum, mul_smul_comm]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [smul_eq_C_mul]; ring
  have eJ : toSym E T (jmul QOps E T n S) =
      ∑ β ∈ AE, (β.map dhat).prod *
        ∑ α ∈ AT, (∑ l ∈ α.toFinset, at' l * c (α.erase l) β) • (α.map that).prod +
      ∑ α ∈ AT, (α.map that).prod *
        ∑ β ∈ AE, (∑ k ∈ β.toFinset, ad k * c α (β.erase k)) • (β.map dhat).prod := by
    rw [h1]
    simp only [add_smul, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [mul_smul_comm, mul_comm]
    · refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [mul_smul_comm]
  have hsT := fun β => PcCSym_side that T (Jtr E T) (PcCSym_that_mem E T) at' (fun α => c α β)
  have hsD := fun α => PcCSym_side dhat E (Jtr E T) (PcCSym_dhat_mem E T) ad (fun β => c α β)
  have : Jhat E T n * toSym E T S - toSym E T (jmul QOps E T n S) =
      ∑ β ∈ AE, (β.map dhat).prod * ((Jt * ∑ α ∈ AT, c α β • (α.map that).prod) -
        ∑ α ∈ AT, (∑ l ∈ α.toFinset, at' l * c (α.erase l) β) • (α.map that).prod) +
      ∑ α ∈ AT, (α.map that).prod * ((Jd * ∑ β ∈ AE, c α β • (β.map dhat).prod) -
        ∑ β ∈ AE, (∑ k ∈ β.toFinset, ad k * c α (β.erase k)) • (β.map dhat).prod) := by
    rw [hJ, add_mul, eT, eD, eJ]
    simp only [mul_sub, Finset.sum_sub_distrib]
    abel
  rw [this]
  exact Ideal.add_mem _ (Ideal.sum_mem _ fun β _ => Ideal.mul_mem_left _ _ (hsT β))
    (Ideal.sum_mem _ fun α _ => Ideal.mul_mem_left _ _ (hsD α))

/-! ### Induction -/

private theorem PcCSym_fold (E T : ℕ) (μ : List ℕ) : ∀ (Y : Sym) (S : List ℚ),
    Y - toSym E T S ∈ Jtr E T →
    Y * (μ.map (Jhat E T)).prod - toSym E T (μ.foldl (fun S n => jmul QOps E T n S) S) ∈
      Jtr E T := by
  induction μ with
  | nil => intro Y S h; simpa using h
  | cons n μ ih =>
    intro Y S h
    rw [List.foldl_cons, List.map_cons, List.prod_cons, ← mul_assoc]
    apply ih
    have : Y * Jhat E T n - toSym E T (jmul QOps E T n S) =
        Jhat E T n * (Y - toSym E T S) + (Jhat E T n * toSym E T S - toSym E T (jmul QOps E T n S)) := by
      ring
    rw [this]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h) (PcCSym_key E T n S)

private theorem PcCSym_toSym_one (E T : ℕ) :
    toSym E T ((symIdx E T).map fun p => if p = ([], []) then QOps.one else QOps.zero) = 1 := by
  rw [PcCSym_toSym_eq]
  have hn : ∀ N, [] ∈ allParts N := fun N => by
    rw [PcCSym_mem_allParts]; simp
  have hc : ∀ α β, α ∈ allParts T → β ∈ allParts E →
      ((symIdx E T).map fun p => if p = ([], []) then QOps.one else QOps.zero).getD
        ((symIdx E T).idxOf (α, β)) 0 = if (α, β) = ([], []) then 1 else 0 := by
    intro α β hα hβ
    have hp : (α, β) ∈ symIdx E T := (PcCSym_mem_symIdx E T α β).mpr ⟨hα, hβ⟩
    rw [List.getD_eq_getElem _ _ (by simpa using List.idxOf_lt_length_of_mem hp),
      List.getElem_map, List.getElem_idxOf]
    rfl
  rw [Finset.sum_eq_single []]
  · rw [Finset.sum_eq_single []]
    · rw [hc _ _ (hn T) (hn E)]; simp
    · intro β hβ hne
      rw [hc _ _ (hn T) (List.mem_toFinset.mp hβ)]; simp [hne]
    · intro h; exact absurd (List.mem_toFinset.mpr (hn E)) h
  · intro α hα hne
    refine Finset.sum_eq_zero fun β hβ => ?_
    rw [hc _ _ (List.mem_toFinset.mp hα) (List.mem_toFinset.mp hβ)]; simp [hne]
  · intro h; exact absurd (List.mem_toFinset.mpr (hn T)) h

/-- **PC11.** `Yhat (t^μ) ≡ toSym (symMono μ)` modulo the truncation ideal. -/
theorem symMono_eq (E T : ℕ) (μ : List ℕ) (hμ : ∀ i ∈ μ, 0 < i) :
    Yhat E T (tpowM (μ : Multiset ℕ)) - toSym E T (symMono QOps E T μ) ∈ Jtr E T := by
  have hY : Yhat E T (tpowM (μ : Multiset ℕ)) = (μ.map (Jhat E T)).prod := by
    rw [tpowM, Multiset.map_coe, Multiset.prod_coe, map_list_prod, List.map_map]
    congr 1
    refine List.map_congr_left fun n hn => ?_
    have := hμ n hn
    simp only [Function.comp, Yhat, t, aeval_X]
    congr 1
    omega
  rw [hY, symMono]
  have := PcCSym_fold E T μ 1 _ (by rw [PcCSym_toSym_one, sub_self]; exact Ideal.zero_mem _)
  simpa using this

end RingCSP.Unif
