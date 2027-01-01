module

public import RingCSP.Unif.PcCNewton
public import RingCSP.Unif.PcCHall
public import RingCSP.Rcsp.PcD5Lex
public import RingCSP.Rcsp.PcD5Det

@[expose] public section

namespace RingCSP.Unif

open RingCSP.Rcsp RingCSP.Rcsp.Pc MvPolynomial

private theorem PcCGram_toPart_parts (n : ℕ) {l : List ℕ} (hl : l ∈ partsL n) :
    (toPart n l).parts = (l : Multiset ℕ) := by
  rw [mem_partsL] at hl
  unfold toPart
  rw [dite_eq_left_of_eq_true (eq_true ⟨hl.1, hl.2.1⟩)]

private theorem PcCGram_ppart_mem (E i : ℕ) (hi : i < (partsL E).length) :
    ppart E i ∈ partsL E := by
  unfold ppart
  rw [List.getD_eq_getElem _ _ hi]
  exact List.getElem_mem hi

private theorem PcCGram_getM_map {β : Type} (L : List β) (f : β → β → ℚ) (i j : ℕ)
    (hi : i < L.length) (hj : j < L.length) :
    QOps.getM (L.map fun μ => L.map fun ν => f μ ν) i j = f L[i] L[j] := by
  simp [ROps.getM, ROps.get, hi, hj]

/-- **PC08.** The entries of `gramC`. -/
theorem gramC_eq (W E : ℕ) (hE : E ≤ W) (i j : ℕ) (hi : i < (partsL E).length)
    (hj : j < (partsL E).length) :
    QOps.getM (gramC QOps (hTab QOps W) (eTab QOps W) E) i j = gram E (ppartP E i) (ppartP E j) := by
  have hmi := PcCGram_ppart_mem E i hi
  have hmj := PcCGram_ppart_mem E j hj
  have h1 : QOps.getM (gramC QOps (hTab QOps W) (eTab QOps W) E) i j =
      hallV QOps E (productV QOps (hTab QOps W) (ppart E i))
        (productV QOps (eTab QOps W) (ppart E j)) := by
    unfold gramC ppart
    rw [PcCGram_getM_map _ _ _ _ hi hj, List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
  obtain ⟨g1, t1⟩ := productV_hTab W E _ hmi hE
  obtain ⟨g2, t2⟩ := productV_eTab W E _ hmj hE
  rw [h1, hallV_eq E _ _ g1 g2, t1, t2]
  simp only [gram, hP, eP, ppartP, PcCGram_toPart_parts E hmi, PcCGram_toPart_parts E hmj]

/-! ### Conjugation on `partsL` -/

private def PcCGram_cnt (s : Multiset ℕ) (j : ℕ) : ℕ := (s.filter (j < ·)).card

private lemma PcCGram_len_filter_range (n c : ℕ) :
    ((List.range n).filter (fun i => decide (i < c))).length = min n c := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih]
    by_cases h : n < c <;> simp [h] <;> omega

private lemma PcCGram_conj {E : ℕ} (μ : Nat.Partition E) : ∃ M : ℕ,
    (∀ j, j < M ↔ 0 < PcCGram_cnt μ.parts j) ∧
    psort μ.conjugate = (List.range M).map (PcCGram_cnt μ.parts) := by
  have hparts : μ.parts = ↑(YoungDiagram.ofPartition μ).rowLens := by
    rw [YoungDiagram.rowLens_ofPartition_eq_sort_parts, Multiset.sort_eq]
  have hmem : ∀ i j, j < (YoungDiagram.ofPartition μ).rowLen i ↔
      i < (YoungDiagram.ofPartition μ).colLen j := fun i j =>
    YoungDiagram.mem_iff_lt_rowLen.symm.trans YoungDiagram.mem_iff_lt_colLen
  have hcnt : ∀ j, PcCGram_cnt μ.parts j = (YoungDiagram.ofPartition μ).colLen j := by
    intro j
    rw [hparts, PcCGram_cnt, Multiset.filter_coe, Multiset.coe_card, YoungDiagram.rowLens,
      List.filter_map, List.length_map]
    rw [List.filter_congr (q := fun i => decide (i < (YoungDiagram.ofPartition μ).colLen j))
      (fun i _ => by simp [hmem])]
    rw [PcCGram_len_filter_range]
    exact min_eq_right ((YoungDiagram.ofPartition μ).colLen_anti 0 j (Nat.zero_le _))
  have hT : psort μ.conjugate = (YoungDiagram.ofPartition μ).transpose.rowLens := by
    unfold psort Nat.Partition.conjugate
    rw [← YoungDiagram.rowLens_ofPartition_eq_sort_parts, YoungDiagram.ofPartition_toPartition]
  have hTl : (YoungDiagram.ofPartition μ).transpose.rowLens =
      (List.range ((YoungDiagram.ofPartition μ).rowLen 0)).map (PcCGram_cnt μ.parts) := by
    simp only [YoungDiagram.rowLens, YoungDiagram.colLen_transpose]
    congr 1
    funext j
    rw [YoungDiagram.rowLen_transpose]
    exact (hcnt j).symm
  exact ⟨(YoungDiagram.ofPartition μ).rowLen 0, fun j => by rw [hcnt, hmem], by rw [hT, hTl]⟩

private lemma PcCGram_head (l : List ℕ) (hl : l.Pairwise (· ≥ ·)) (j : ℕ) :
    0 < (l.filter (fun p => j < p)).length ↔ j < l.headD 0 := by
  cases l with
  | nil => simp
  | cons a t =>
    rw [List.pairwise_cons] at hl
    rw [List.length_pos_iff_exists_mem]
    simp only [List.mem_filter, decide_eq_true_eq, List.headD_cons]
    constructor
    · rintro ⟨p, hp, hjp⟩
      rcases List.mem_cons.mp hp with rfl | hp
      · exact hjp
      · exact lt_of_lt_of_le hjp (hl.1 p hp)
    · intro h; exact ⟨a, List.mem_cons_self, h⟩

private lemma PcCGram_conjL (E : ℕ) (l : List ℕ) (hl : l ∈ partsL E) :
    conjL l = psort (toPart E l).conjugate := by
  obtain ⟨M, hc, hps⟩ := PcCGram_conj (toPart E l)
  rw [hps, PcCGram_toPart_parts E hl]
  have hcnt : ∀ j, PcCGram_cnt (l : Multiset ℕ) j = (l.filter fun p => j < p).length := by
    intro j; simp [PcCGram_cnt, Multiset.filter_coe]
  have hpw := ((mem_partsL E l).mp hl).2.2
  have key : ∀ j, j < M ↔ j < l.headD 0 := fun j => by
    rw [hc j, PcCGram_toPart_parts E hl, hcnt, PcCGram_head l hpw]
  have hM : M = l.headD 0 := by
    apply le_antisymm
    · by_contra h; exact absurd ((key _).mp (not_le.mp h)) (lt_irrefl _)
    · by_contra h; exact absurd ((key _).mpr (not_le.mp h)) (lt_irrefl _)
  subst hM
  unfold conjL
  apply List.map_congr_left; intro j _; exact (hcnt j).symm

private lemma PcCGram_psort_mem {E : ℕ} (ν : Nat.Partition E) : psort ν ∈ partsL E := by
  rw [mem_partsL]
  refine ⟨fun i hi => ν.parts_pos ((Multiset.mem_sort _).1 hi), ?_, Multiset.pairwise_sort _ _⟩
  rw [← Multiset.sum_coe, psort, Multiset.sort_eq]; exact ν.parts_sum

private lemma PcCGram_toPart_psort {E : ℕ} (ν : Nat.Partition E) : toPart E (psort ν) = ν := by
  ext1; rw [PcCGram_toPart_parts E (PcCGram_psort_mem ν), psort, Multiset.sort_eq]

private lemma PcCGram_psort_inj {E : ℕ} : Function.Injective (psort (E := E)) := by
  intro μ ν h
  rw [← PcCGram_toPart_psort μ, ← PcCGram_toPart_psort ν, h]

private lemma PcCGram_pidx_lt (E : ℕ) (l : List ℕ) (hl : l ∈ partsL E) :
    pidx E l < (partsL E).length := List.idxOf_lt_length_of_mem hl

private lemma PcCGram_ppart_pidx (E : ℕ) (l : List ℕ) (hl : l ∈ partsL E) :
    ppart E (pidx E l) = l := by
  unfold ppart
  rw [List.getD_eq_getElem _ _ (PcCGram_pidx_lt E l hl)]
  exact List.getElem_idxOf _

private lemma PcCGram_conj_idx (E i : ℕ) (hi : i < (partsL E).length) :
    pidx E (conjL (ppart E i)) < (partsL E).length ∧
    ppartP E (pidx E (conjL (ppart E i))) = (ppartP E i).conjugate := by
  rw [PcCGram_conjL E _ (PcCGram_ppart_mem E i hi)]
  refine ⟨PcCGram_pidx_lt E _ (PcCGram_psort_mem _), ?_⟩
  unfold ppartP
  rw [PcCGram_ppart_pidx E _ (PcCGram_psort_mem _), PcCGram_toPart_psort]

private lemma PcCGram_e_bij (E : ℕ) :
    Function.Bijective (fun i : Fin (partsL E).length => ppartP E i) := by
  constructor
  · intro i j h
    have h' := toPart_injOn E (PcCGram_ppart_mem E i i.2) (PcCGram_ppart_mem E j j.2) h
    unfold ppart at h'
    rw [List.getD_eq_getElem _ _ i.2, List.getD_eq_getElem _ _ j.2] at h'
    exact Fin.ext ((List.Nodup.getElem_inj_iff (partsL_nodup E)).mp h')
  · intro μ
    obtain ⟨l, hl, rfl⟩ := toPart_surj E μ
    exact ⟨⟨pidx E l, PcCGram_pidx_lt E l hl⟩, by
      simp only [ppartP]; rw [PcCGram_ppart_pidx E l hl]⟩

/-! ### List matrices -/

private def PcCGram_Rep (d : ℕ) (L : List (List ℚ)) (M : Matrix (Fin d) (Fin d) ℚ) : Prop :=
  ∀ i j : Fin d, QOps.getM L i j = M i j

private lemma PcCGram_rep_fn (d : ℕ) (f : ℕ → ℕ → ℚ) (M : Matrix (Fin d) (Fin d) ℚ)
    (h : ∀ i j : Fin d, f i j = M i j) :
    PcCGram_Rep d ((List.range d).map fun i => (List.range d).map fun j => f i j) M := by
  intro i j
  simp [ROps.getM, ROps.get, h]

private lemma PcCGram_sum (d : ℕ) (g : ℕ → ℚ) :
    QOps.sum ((List.range d).map g) = ∑ k : Fin d, g k := by
  show ((List.range d).map g).foldr (·+·) 0 = _
  rw [← List.sum_eq_foldr]
  induction d with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Fin.sum_univ_castSucc]; simp

private lemma PcCGram_rep_mmul (d : ℕ) (X Y : List (List ℚ)) (A B : Matrix (Fin d) (Fin d) ℚ)
    (hX : PcCGram_Rep d X A) (hY : PcCGram_Rep d Y B) : PcCGram_Rep d (mmul QOps d X Y) (A * B) := by
  unfold mmul
  apply PcCGram_rep_fn
  intro i j
  rw [PcCGram_sum, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  show QOps.getM X i k * QOps.getM Y k j = _
  rw [hX, hY]

private lemma PcCGram_rep_madd (d : ℕ) (X Y : List (List ℚ)) (A B : Matrix (Fin d) (Fin d) ℚ)
    (hX : PcCGram_Rep d X A) (hY : PcCGram_Rep d Y B) : PcCGram_Rep d (madd QOps d X Y) (A + B) := by
  unfold madd
  apply PcCGram_rep_fn
  intro i j
  show QOps.getM X i j + QOps.getM Y i j = _
  rw [hX, hY]; rfl

private lemma PcCGram_rep_neumann (d : ℕ) (L : List (List ℚ)) (N : Matrix (Fin d) (Fin d) ℚ)
    (hN : PcCGram_Rep d L N) :
    PcCGram_Rep d (neumann QOps d L) (∑ k ∈ Finset.range d, N ^ k) := by
  unfold neumann
  suffices h : ∀ n, PcCGram_Rep d ((List.range n).foldl (fun (st : List (List ℚ) × List (List ℚ)) _ =>
      (madd QOps d st.1 st.2, mmul QOps d st.2 L))
      ((List.range d).map (fun _ => (List.range d).map fun _ => QOps.zero), mid QOps d)).1
        (∑ k ∈ Finset.range n, N ^ k) ∧
      PcCGram_Rep d ((List.range n).foldl (fun (st : List (List ℚ) × List (List ℚ)) _ =>
      (madd QOps d st.1 st.2, mmul QOps d st.2 L))
      ((List.range d).map (fun _ => (List.range d).map fun _ => QOps.zero), mid QOps d)).2 (N ^ n) from
    (h d).1
  intro n
  induction n with
  | zero =>
    refine ⟨?_, ?_⟩
    · simp only [List.range_zero, List.foldl_nil, Finset.range_zero, Finset.sum_empty]
      exact PcCGram_rep_fn d (fun _ _ => QOps.zero) 0 (fun _ _ => rfl)
    · simp only [List.range_zero, List.foldl_nil, pow_zero]
      unfold mid
      apply PcCGram_rep_fn
      intro i j
      rw [Matrix.one_apply]
      by_cases h : i = j
      · subst h; simp; rfl
      · have h' : (i : ℕ) ≠ j := fun h' => h (Fin.ext h')
        simp only [h', h, ite_false]; rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    refine ⟨?_, ?_⟩
    · rw [Finset.sum_range_succ]; exact PcCGram_rep_madd _ _ _ _ _ ih.1 ih.2
    · rw [pow_succ]; exact PcCGram_rep_mmul _ _ _ _ _ ih.2 hN

/-- **PC08.** The entries of `ginvC` are those of `(gram E)⁻¹`. -/
theorem ginvC_eq (W E : ℕ) (hE : E ≤ W) (i j : ℕ) (hi : i < (partsL E).length)
    (hj : j < (partsL E).length) :
    QOps.getM (ginvC QOps (hTab QOps W) (eTab QOps W) E) i j =
      (gram E)⁻¹ (ppartP E i) (ppartP E j) := by
  classical
  set d := (partsL E).length with hd
  let e : Fin d ≃ Nat.Partition E := Equiv.ofBijective _ (PcCGram_e_bij E)
  have he : ∀ k : Fin d, e k = ppartP E k := fun _ => rfl
  let cj : Nat.Partition E ≃ Nat.Partition E :=
    ⟨Nat.Partition.conjugate, Nat.Partition.conjugate, Nat.Partition.conjugate_conjugate,
      Nat.Partition.conjugate_conjugate⟩
  let σ : Fin d ≃ Fin d := (e.trans cj).trans e.symm
  have heσ : ∀ k, e (σ k) = (e k).conjugate := by
    intro k; simp only [σ, Equiv.trans_apply, Equiv.apply_symm_apply]; rfl
  have hσ : ∀ k : Fin d, (σ k : ℕ) = pidx E (conjL (ppart E k)) := by
    intro k
    obtain ⟨h1, h2⟩ := PcCGram_conj_idx E k k.2
    have : σ k = ⟨_, h1⟩ := by
      apply e.injective
      rw [heσ, he, he, h2]
    rw [this]
  let G' : Matrix (Fin d) (Fin d) ℚ := (gram E).submatrix e e
  let H : Matrix (Fin d) (Fin d) ℚ := G'.submatrix (Equiv.refl (Fin d)) σ
  let N : Matrix (Fin d) (Fin d) ℚ := 1 - H
  -- triangularity
  let key : Fin d → List ℕ := fun k => psort (e k).conjugate
  have hkey : Function.Injective key := by
    intro a b h
    apply e.injective
    rw [← Nat.Partition.conjugate_conjugate (e a), ← Nat.Partition.conjugate_conjugate (e b),
      PcCGram_psort_inj h]
  have hNlt : ∀ a b, N a b ≠ 0 → key b < key a := by
    intro a b hab
    have hHab : H a b = gram E (e a) (e b).conjugate := by
      simp only [H, G', Matrix.submatrix_apply, Equiv.refl_apply, heσ]
    by_cases h : a = b
    · subst h
      exfalso; apply hab
      simp only [N, Matrix.sub_apply, Matrix.one_apply_eq, hHab, gram_conj, sub_self]
    · have hne : gram E (e a) (e b).conjugate ≠ 0 := by
        intro h0; apply hab
        simp only [N, Matrix.sub_apply, Matrix.one_apply_ne h, hHab, h0, sub_self]
      have hle := gram_lex E _ _ hne
      exact lt_of_le_of_ne hle (fun h' => h (hkey h').symm)
  let r : Fin d → ℕ := fun k => (Finset.univ.filter fun l => key l < key k).card
  have hr : ∀ k, r k < d := by
    intro k
    calc r k < (Finset.univ : Finset (Fin d)).card := by
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
          exact ⟨k, Finset.mem_univ _, by simp⟩
      _ = d := by simp
  have hrlt : ∀ a b, key b < key a → r b < r a := by
    intro a b hab
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨b, by simp [hab], by simp⟩
    · intro x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact fun hx => lt_trans hx hab
  have hpow : ∀ k a b, (N ^ k) a b ≠ 0 → r b + k ≤ r a := by
    intro k
    induction k with
    | zero =>
      intro a b h
      by_cases hab : a = b
      · subst hab; simp
      · exact absurd (by simp [Matrix.one_apply_ne hab]) h
    | succ k ih =>
      intro a b h
      rw [pow_succ, Matrix.mul_apply] at h
      obtain ⟨l, -, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      have h1 := ih a l (left_ne_zero_of_mul hl)
      have h2 := hrlt l b (hNlt l b (right_ne_zero_of_mul hl))
      omega
  have hNd : N ^ d = 0 := by
    ext a b
    by_contra h
    have := hpow d a b h
    have := hr a
    simp only [Matrix.zero_apply] at *
    omega
  have hHinv : H⁻¹ = ∑ k ∈ Finset.range d, N ^ k := by
    apply Matrix.inv_eq_right_inv
    have : H = 1 - N := by simp [N]
    rw [this, mul_neg_geom_sum, hNd, sub_zero]
  have hHinv' : H⁻¹ = (gram E)⁻¹.submatrix (e ∘ σ) e := by
    simp only [H, G']
    rw [Matrix.inv_submatrix_equiv, Matrix.inv_submatrix_equiv]
    rfl
  -- the list side
  have hNrep : PcCGram_Rep d ((List.range d).map fun i => (List.range d).map fun j =>
      QOps.add (if i = j then QOps.one else QOps.zero)
        (QOps.neg (QOps.getM (gramC QOps (hTab QOps W) (eTab QOps W) E) i
          (pidx E (conjL (ppart E j)))))) N := by
    apply PcCGram_rep_fn
    intro a b
    have hb := (PcCGram_conj_idx E b b.2).1
    rw [gramC_eq W E hE a _ a.2 hb, ← hσ b]
    show (if (a : ℕ) = b then (1 : ℚ) else 0) + -gram E (ppartP E a) (ppartP E (σ b)) = _
    simp only [N, H, G', Matrix.sub_apply, Matrix.submatrix_apply, Equiv.refl_apply, he,
      Matrix.one_apply, Fin.val_inj]
    ring
  have hrep := PcCGram_rep_neumann d _ N hNrep
  rw [← hHinv] at hrep
  obtain ⟨hci, -⟩ := PcCGram_conj_idx E i hi
  have hL : QOps.getM (ginvC QOps (hTab QOps W) (eTab QOps W) E) i j =
      QOps.getM (neumann QOps d ((List.range d).map fun i => (List.range d).map fun j =>
      QOps.add (if i = j then QOps.one else QOps.zero)
        (QOps.neg (QOps.getM (gramC QOps (hTab QOps W) (eTab QOps W) E) i
          (pidx E (conjL (ppart E j))))))) (pidx E (conjL (ppart E i))) j := by
    unfold ginvC ROps.getM
    simp only []
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range]
  rw [hL]
  have := hrep (σ ⟨i, hi⟩) ⟨j, hj⟩
  rw [hσ] at this
  rw [this, hHinv']
  have hk : e (σ (σ ⟨i, hi⟩)) = ppartP E i := by
    rw [heσ, heσ, Nat.Partition.conjugate_conjugate]; rfl
  exact congrArg (fun x => (gram E)⁻¹ x (ppartP E j)) hk

end RingCSP.Unif
