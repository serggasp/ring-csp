module

public import RingCSP.Unif.PcCVec
public import RingCSP.Rcsp.PcD0Hall

@[expose] public section

namespace RingCSP.Unif

open RingCSP.Rcsp RingCSP.Rcsp.Pc MvPolynomial

private lemma PcCHall_hall_zero_left (g : V) : hall 0 g = 0 := by
  simp [hall]

private lemma PcCHall_hall_sum_left (n : ℕ) (F : ℕ → V) (g : V) :
    hall (∑ i ∈ Finset.range n, F i) g = ∑ i ∈ Finset.range n, hall (F i) g := by
  induction n with
  | zero => simp [PcCHall_hall_zero_left]
  | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, hall_add_left, ih]

private lemma PcCHall_hall_sum_right (n : ℕ) (f : V) (G : ℕ → V) :
    hall f (∑ i ∈ Finset.range n, G i) = ∑ i ∈ Finset.range n, hall f (G i) := by
  rw [hall_symm, PcCHall_hall_sum_left]
  exact Finset.sum_congr rfl fun i _ => hall_symm _ _

private lemma PcCHall_qsum (n : ℕ) (f : ℕ → ℚ) :
    QOps.sum ((List.range n).map f) = ∑ i ∈ Finset.range n, f i := by
  show (List.map f (List.range n)).sum = _
  rw [Finset.sum_eq_multiset_sum, Finset.range_val, Multiset.range, Multiset.map_coe,
    Multiset.sum_coe]

private lemma PcCHall_ppart_mem (E i : ℕ) (hi : i < (partsL E).length) :
    ppart E i ∈ partsL E := by
  unfold ppart
  rw [List.getD_eq_getElem _ _ hi]
  exact List.getElem_mem hi

private lemma PcCHall_ppart_inj (E i j : ℕ) (hi : i < (partsL E).length)
    (hj : j < (partsL E).length) :
    (ppart E i : Multiset ℕ) = (ppart E j : Multiset ℕ) ↔ i = j := by
  constructor
  · intro h
    rw [Multiset.coe_eq_coe] at h
    have hs : ∀ k, k < (partsL E).length → (ppart E k).Pairwise (· ≥ ·) := fun k hk =>
      ((mem_partsL E _).1 (PcCHall_ppart_mem E k hk)).2.2
    have heq : ppart E i = ppart E j :=
      List.Perm.eq_of_pairwise' (hs i hi) (hs j hj) h
    unfold ppart at heq
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at heq
    exact (partsL_nodup E).getElem_inj_iff.1 heq
  · rintro rfl
    rfl

private lemma PcCHall_posParts (E i : ℕ) (hi : i < (partsL E).length) :
    PosParts (ppart E i : Multiset ℕ) := fun p hp =>
  ((mem_partsL E _).1 (PcCHall_ppart_mem E i hi)).1 p (Multiset.mem_coe.1 hp)

/-- **PC07.** `z_μ`. -/
theorem zC_eq (l : List ℕ) : zC l = zM (l : Multiset ℕ) := by
  unfold zC zM
  rw [List.toFinset_coe, Finset.prod_eq_multiset_prod, List.toFinset_val]
  simp [Multiset.map_coe, Multiset.prod_coe, Multiset.coe_count]

private lemma PcCHall_term (E i j : ℕ) (x y : ℚ) (hi : i < (partsL E).length)
    (hj : j < (partsL E).length) :
    hall (C x * tpowM (ppart E i : Multiset ℕ)) (C y * tpowM (ppart E j : Multiset ℕ)) =
      if i = j then (zC (ppart E i) : ℚ) * (x * y) else 0 := by
  rw [C_mul', C_mul', hall_smul_left, hall_smul_right,
    hall_tpowM _ _ (PcCHall_posParts E i hi) (PcCHall_posParts E j hj), zC_eq]
  by_cases h : i = j
  · subst h
    simp only [if_true, smul_eq_mul, if_pos rfl]
    ring
  · rw [if_neg h, if_neg (fun e => h ((PcCHall_ppart_inj E i j hi hj).1 e))]
    simp

/-- **PC07.** `hallV` is the Hall pairing. -/
theorem hallV_eq (E : ℕ) (a b : List ℚ) (ha : GoodV E a) (hb : GoodV E b) :
    hallV QOps E a b = hall (toV E a) (toV E b) := by
  unfold hallV toV
  rw [PcCHall_qsum, PcCHall_hall_sum_left]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i < (partsL E).length := Finset.mem_range.1 hi
  rw [PcCHall_hall_sum_right]
  have hterm : ∀ j ∈ Finset.range (partsL E).length,
      hall (C (a.getD i 0) * tpowM (ppart E i : Multiset ℕ))
        (C (b.getD j 0) * tpowM (ppart E j : Multiset ℕ)) =
        if i = j then (zC (ppart E i) : ℚ) * (a.getD i 0 * b.getD j 0) else 0 :=
    fun j hj => PcCHall_term E i j _ _ hi' (Finset.mem_range.1 hj)
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq, if_pos hi]
  rfl

end RingCSP.Unif
