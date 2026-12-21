module

public import RingCSP.Cont.PMLists

@[expose] public section

namespace RingCSP.Cont.Pack

open RingCSPSpecCont RingCSPSpecUniform RingCSP.Cont Groundwork

private theorem mem_elemsAll {sets : List (List ℕ)} {v : ℕ} (h : v ∈ sets.flatten) :
    v ∈ elemsAll sets := by
  unfold elemsAll
  rw [mem_sortN]
  exact List.mem_dedup.mpr h

private theorem idxOf_inj_E {sets : List (List ℕ)} {v w : ℕ} (hv : v ∈ elemsAll sets)
    (_hw : w ∈ elemsAll sets) (h : (elemsAll sets).idxOf v = (elemsAll sets).idxOf w) : v = w :=
  (List.idxOf_inj hv).mp h

private theorem length_elemsAll_le (sets : List (List ℕ)) :
    (elemsAll sets).length ≤ sets.flatten.length := by
  unfold elemsAll sortN
  rw [List.length_mergeSort]
  exact (List.dedup_sublist _).length_le

private theorem mem_flatten_of_getD {S : List (List ℕ)} {i v : ℕ} (h : v ∈ S.getD i []) :
    v ∈ S.flatten := by
  rcases getD_mem_or S i with h1 | h1
  · exact List.mem_flatten.mpr ⟨_, h1, h⟩
  · rw [h1] at h
    simp at h

private theorem compressSets_getD (S : List (List ℕ)) (i : ℕ) :
    (compressSets S).getD i [] = sortN ((S.getD i []).dedup.map fun v => (elemsAll S).idxOf v) := by
  by_cases hi : i < S.length
  · simp [compressSets, List.getD_eq_getElem?_getD, hi]
  · have h0 : S.getD i [] = [] := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : S.length ≤ i)]
    rw [h0]
    simp [compressSets, sortN, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : S.length ≤ i)]

private theorem compress_nodup (S : List (List ℕ)) (i : ℕ) :
    ((S.getD i []).dedup.map fun v => (elemsAll S).idxOf v).Nodup := by
  apply List.Nodup.map_on _ (List.nodup_dedup _)
  intro x hx y hy hxy
  apply idxOf_inj_E _ _ hxy
  · exact mem_elemsAll (mem_flatten_of_getD (List.mem_dedup.mp hx))
  · exact mem_elemsAll (mem_flatten_of_getD (List.mem_dedup.mp hy))

open RingCSPSpecCont RingCSPSpecUniform RingCSP.Cont Groundwork

private theorem mem_prep_iff (t : SCT) (i a : ℕ) :
    a ∈ (pkPrep t).2.2.1.getD i [] ↔ ∃ v ∈ t.2.2.1.getD i [],
      (elemsAll t.2.2.1).idxOf v = a := by
  show a ∈ (compressSets t.2.2.1).getD i [] ↔ _
  rw [compressSets_getD, mem_sortN, List.mem_map]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨v, List.mem_dedup.mp hv, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨v, List.mem_dedup.mpr hv, rfl⟩

private theorem compress_perm_nodup (t : SCT) (i : ℕ) :
    ((pkPrep t).2.2.1.getD i []).Nodup := by
  show ((compressSets t.2.2.1).getD i []).Nodup
  rw [compressSets_getD]
  unfold sortN
  exact (List.mergeSort_perm _ _).nodup_iff.mpr (compress_nodup t.2.2.1 i)

private theorem disj_transfer (t : SCT) (i j : ℕ) :
    Disjoint ((toPack (pkPrep t)).setOf i) ((toPack (pkPrep t)).setOf j) ↔
      Disjoint ((toPack t).setOf i) ((toPack t).setOf j) := by
  show Disjoint (((pkPrep t).2.2.1.getD i []).toFinset) (((pkPrep t).2.2.1.getD j []).toFinset) ↔
    Disjoint (((t.2.2.1).getD i []).toFinset) (((t.2.2.1).getD j []).toFinset)
  rw [Finset.disjoint_left, Finset.disjoint_left]
  constructor
  · intro h v hv hw
    have hv' := List.mem_toFinset.mp hv
    have hw' := List.mem_toFinset.mp hw
    exact h (List.mem_toFinset.mpr ((mem_prep_iff t i _).mpr ⟨v, hv', rfl⟩))
      (List.mem_toFinset.mpr ((mem_prep_iff t j _).mpr ⟨v, hw', rfl⟩))
  · intro h a ha hb
    obtain ⟨v, hv, rfl⟩ := (mem_prep_iff t i _).mp (List.mem_toFinset.mp ha)
    obtain ⟨w, hw, hvw⟩ := (mem_prep_iff t j _).mp (List.mem_toFinset.mp hb)
    have hvw' : v = w := idxOf_inj_E (mem_elemsAll (mem_flatten_of_getD hv))
      (mem_elemsAll (mem_flatten_of_getD hw)) hvw.symm
    subst hvw'
    exact h (List.mem_toFinset.mpr hv) (List.mem_toFinset.mpr hw)

private theorem foldr_max_le_of (l : List ℕ) (W : ℕ) (h : ∀ x ∈ l, x ≤ W) :
    l.foldr max 0 ≤ W := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldr_cons]
    exact max_le (h a (by simp)) (ih fun x hx => h x (by simp [hx]))

theorem pkPrep_sorted (t : SCT) : ∀ A ∈ (pkPrep t).2.2.1, A.Pairwise (· < ·) := by
  intro A hA
  have hA' : A ∈ compressSets t.2.2.1 := hA
  obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hA'
  apply sortN_sorted
  apply List.Nodup.map_on _ (List.nodup_dedup _)
  intro x hx y hy hxy
  apply idxOf_inj_E _ _ hxy
  · exact mem_elemsAll (List.mem_flatten.mpr ⟨B, hB, List.mem_dedup.mp hx⟩)
  · exact mem_elemsAll (List.mem_flatten.mpr ⟨B, hB, List.mem_dedup.mp hy⟩)

theorem pkPrep_length (t : SCT) (i : ℕ) :
    ((pkPrep t).2.2.1.getD i []).length = ((toPack t).setOf i).card := by
  show ((compressSets t.2.2.1).getD i []).length = ((t.2.2.1.getD i []).toFinset).card
  rw [compressSets_getD, List.card_toFinset]
  unfold sortN
  rw [List.length_mergeSort, List.length_map]

theorem pkPrep_m (t : SCT) : (toPack (pkPrep t)).m = (toPack t).m := by
  simp [PackInst.m, toPack, pkPrep, compressSets]

theorem pkPrep_card (t : SCT) (i : ℕ) :
    ((toPack (pkPrep t)).setOf i).card = ((toPack t).setOf i).card := by
  show (((pkPrep t).2.2.1.getD i []).toFinset).card = _
  rw [List.toFinset_card_of_nodup (compress_perm_nodup t i), pkPrep_length]

theorem pkPrep_isPacking (t : SCT) (Q : Finset ℕ) :
    (toPack (pkPrep t)).IsPacking Q ↔ (toPack t).IsPacking Q := by
  have hP : (Q : Set ℕ).PairwiseDisjoint (toPack (pkPrep t)).setOf ↔
      (Q : Set ℕ).PairwiseDisjoint (toPack t).setOf := by
    unfold Set.PairwiseDisjoint Set.Pairwise
    simp only [Function.onFun, disj_transfer]
  unfold PackInst.IsPacking
  rw [pkPrep_m, hP]
  rfl

theorem pkPrep_weight (t : SCT) (Q : Finset ℕ) : (toPack (pkPrep t)).weight Q = (toPack t).weight Q :=
  rfl

theorem pkPrep_isMax (t : SCT) (v : ℕ) :
    RingCSPSpecCont.IsMax v (toPack (pkPrep t)).IsPacking (toPack (pkPrep t)).weight ↔
      RingCSPSpecCont.IsMax v (toPack t).IsPacking (toPack t).weight := by
  unfold RingCSPSpecCont.IsMax
  simp only [pkPrep_isPacking, pkPrep_weight]

theorem pkPrep_lt (t : SCT) : ∀ A ∈ (pkPrep t).2.2.1, ∀ v ∈ A, v < t.2.2.1.flatten.length := by
  intro A hA v hv
  have hA' : A ∈ compressSets t.2.2.1 := hA
  obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hA'
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ((mem_sortN _ _).mp hv)
  exact lt_of_lt_of_le (List.idxOf_lt_length_of_mem
    (mem_elemsAll (List.mem_flatten.mpr ⟨B, hB, List.mem_dedup.mp hu⟩))) (length_elemsAll_le _)

private theorem sum_le_mul_length {α : Type} (l : List α) (f : α → ℕ) (c : ℕ)
    (h : ∀ x ∈ l, f x ≤ c) : (l.map f).sum ≤ c * l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := h a (List.mem_cons_self)
    have h2 := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    rw [Nat.mul_succ]
    linarith

private theorem mul_length_le_sum {α : Type} (l : List α) (f : α → ℕ) (c : ℕ)
    (h : ∀ x ∈ l, c ≤ f x) : c * l.length ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := h a (List.mem_cons_self)
    have h2 := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    rw [Nat.mul_succ]
    linarith

private theorem len_le_size (A : List ℕ) : A.length ≤ size A := by
  have := mul_length_le_sum A (fun x => size x + 1) 1 (fun x _ => by rw [size_nat]; omega)
  rw [size_list]
  omega

private theorem flat_le_size (S : List (List ℕ)) : S.flatten.length ≤ size S := by
  rw [List.length_flatten, size_list]
  have : (S.map List.length).sum ≤ (S.map fun A => size A + 1).sum :=
    List.sum_le_sum fun A _ => by have := len_le_size A; omega
  omega

private theorem size_compress_le (S : List (List ℕ)) (A : List ℕ) (hA : ∀ v ∈ A, v ∈ elemsAll S) :
    size (sortN (A.dedup.map fun v => (elemsAll S).idxOf v)) ≤
      (Nat.size (elemsAll S).length + 2) * size A := by
  have hgl : (sortN (A.dedup.map fun v => (elemsAll S).idxOf v)).length ≤ A.length := by
    unfold sortN
    rw [List.length_mergeSort, List.length_map]
    exact (List.dedup_sublist A).length_le
  have hbound : ((sortN (A.dedup.map fun v => (elemsAll S).idxOf v)).map fun x => size x + 1).sum ≤
      (Nat.size (elemsAll S).length + 2) *
        (sortN (A.dedup.map fun v => (elemsAll S).idxOf v)).length := by
    apply sum_le_mul_length
    intro x hx
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ((mem_sortN _ _).mp hx)
    have hlt : (elemsAll S).idxOf v < (elemsAll S).length :=
      List.idxOf_lt_length_of_mem (hA v (List.mem_dedup.mp hv))
    have := Nat.size_le_size (le_of_lt hlt)
    rw [size_nat]
    omega
  have hsumA : 2 * A.length ≤ (A.map fun x => size x + 1).sum :=
    mul_length_le_sum A (fun x => size x + 1) 2 (fun x _ => by rw [size_nat]; omega)
  have e1 : size (sortN (A.dedup.map fun v => (elemsAll S).idxOf v)) =
      ((sortN (A.dedup.map fun v => (elemsAll S).idxOf v)).map fun x => size x + 1).sum + 1 := rfl
  have e2 : size A = (A.map fun x => size x + 1).sum + 1 := rfl
  have hc : 1 ≤ Nat.size (elemsAll S).length + 2 := by omega
  rw [e1, e2]
  nlinarith [Nat.mul_le_mul_left (Nat.size (elemsAll S).length + 2) hgl,
    Nat.mul_le_mul_left (Nat.size (elemsAll S).length + 2) hsumA]

private theorem size_compressSets_le (S : List (List ℕ)) :
    size (compressSets S) ≤ (Nat.size (elemsAll S).length + 2) * size S := by
  have key : ∀ L : List (List ℕ), (∀ A ∈ L, ∀ v ∈ A, v ∈ elemsAll S) →
      ((L.map fun A => sortN (A.dedup.map fun v => (elemsAll S).idxOf v)).map
          fun x => size x + 1).sum ≤
        (Nat.size (elemsAll S).length + 2) * (L.map fun A => size A + 1).sum := by
    intro L
    induction L with
    | nil => simp
    | cons A L ih =>
      intro hL
      simp only [List.map_cons, List.sum_cons]
      have h1 := size_compress_le S A (hL A List.mem_cons_self)
      have h2 := ih fun B hB => hL B (List.mem_cons_of_mem _ hB)
      have hc : 1 ≤ Nat.size (elemsAll S).length + 2 := by omega
      nlinarith
  have hk := key S fun A hA v hv => mem_elemsAll (List.mem_flatten.mpr ⟨A, hA, hv⟩)
  have e1 : size (compressSets S) = ((compressSets S).map fun x => size x + 1).sum + 1 := rfl
  have e2 : size S = (S.map fun A => size A + 1).sum + 1 := rfl
  have hc : 1 ≤ Nat.size (elemsAll S).length + 2 := by omega
  rw [e1, e2]
  unfold compressSets
  nlinarith

theorem pkPrep_size (t : SCT) : size (pkPrep t) ≤ (size t + 1) ^ 2 := by
  have hLm : (elemsAll t.2.2.1).length ≤ size t := by
    have h1 := length_elemsAll_le t.2.2.1
    have h2 := flat_le_size t.2.2.1
    have h3 : size t.2.2.1 ≤ size t := by
      show size t.2.2.1 ≤ size t.1 + (size t.2.1 + (size t.2.2.1 + size t.2.2.2))
      omega
    omega
  have hs : Nat.size (elemsAll t.2.2.1).length ≤ (elemsAll t.2.2.1).length :=
    Nat.size_le.mpr Nat.lt_two_pow_self
  have hsz := size_compressSets_le t.2.2.1
  have e1 : size (pkPrep t) = size t.1 + (size t.2.1 + (size (compressSets t.2.2.1) + size t.2.2.2)) :=
    rfl
  have e2 : size t = size t.1 + (size t.2.1 + (size t.2.2.1 + size t.2.2.2)) := rfl
  have hc1 : (Nat.size (elemsAll t.2.2.1).length + 2) ≤ size t + 2 := by omega
  have h4 : (Nat.size (elemsAll t.2.2.1).length + 2) * size t ≤ (size t + 2) * size t :=
    Nat.mul_le_mul_right _ hc1
  have h5 : size t.1 + (size t.2.1 + size t.2.2.2) ≤
      (Nat.size (elemsAll t.2.2.1).length + 2) * (size t.1 + (size t.2.1 + size t.2.2.2)) := by
    have : 1 ≤ Nat.size (elemsAll t.2.2.1).length + 2 := by omega
    nlinarith
  have h6 : size (compressSets t.2.2.1) + (size t.1 + (size t.2.1 + size t.2.2.2)) ≤
      (Nat.size (elemsAll t.2.2.1).length + 2) * size t := by
    rw [e2]
    have := Nat.mul_le_mul_left (Nat.size (elemsAll t.2.2.1).length + 2) (Nat.le_refl (size t.2.2.1))
    nlinarith
  rw [e1]
  nlinarith

theorem pkPrep_wmax (t : SCT) : wmax (pkPrep t) = wmax t := by
  simp [wmax, pkPrep, compressSets]

theorem covTrunc_eq (d : ℕ) (I : CovInst) (hd : ∀ i < I.m, (I.setOf i).card ≤ d) :
    covTrunc d I = I := by
  cases I with
  | mk k W u sets =>
    unfold covTrunc
    have hsets : sets.map (fun A => if A.dedup.length ≤ d then A else A.dedup.take d) = sets := by
      refine (List.map_congr_left ?_).trans (List.map_id _)
      intro A hA
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hA
      have h1 := hd i (by simpa [CovInst.m] using hi)
      have h2 : (CovInst.setOf ⟨k, W, u, sets⟩ i).card = (sets[i]).dedup.length := by
        unfold CovInst.setOf
        rw [List.getD_eq_getElem _ _ hi, List.card_toFinset]
      rw [h2] at h1
      simp only [id]
      rw [if_pos h1]
    simp only [hsets]

theorem toPack_packT (I : PackInst) : toPack (packT I) = I := rfl

private theorem size_le_encNat (a : ℕ) : size a ≤ (encNat a).length := by
  have h1 : ∀ l : List Bool, (l.flatMap fun b => [true, b]).length = 2 * l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons b l ih => simp only [List.flatMap_cons, List.length_append, ih, List.length_cons,
        List.length_nil]; omega
  have h2 : (encNat a).length = 2 * (Nat.bits a).length + 1 := by
    unfold encNat
    rw [List.length_append, h1]
    rfl
  rw [size_nat, h2, Nat.size_eq_bits_len]
  omega

private theorem one_le_size (a : ℕ) : 1 ≤ size a := by
  rw [size_nat]
  omega

private theorem size_list_add_len (A : List ℕ) :
    (A.map fun x => size x + 1).sum = (A.map size).sum + A.length := by
  induction A with
  | nil => rfl
  | cons a A ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega

private theorem sets_le_flat (S : List (List ℕ)) :
    (S.map fun A => size A + 1).sum ≤
      2 * ((S.map fun A => A.length :: A).flatten.map size).sum := by
  induction S with
  | nil => simp
  | cons A S ih =>
    simp only [List.map_cons, List.flatten_cons, List.map_append, List.sum_append,
      List.sum_cons]
    have hA : size A = (A.map fun x => size x + 1).sum + 1 := rfl
    rw [size_list_add_len] at hA
    have hpos : 1 ≤ size A.length := one_le_size _
    have hl : A.length ≤ (A.map size).sum := by
      have := mul_length_le_sum A size 1 (fun x _ => one_le_size x)
      simpa using this
    omega

theorem packT_size (I : PackInst) : size (packT I) ≤ 4 * (encNats I.nats).length + 4 := by
  have hT : (I.nats.map size).sum ≤ (encNats I.nats).length := by
    unfold encNats
    rw [List.length_flatMap]
    exact List.sum_le_sum fun a _ => size_le_encNat a
  have hnats : (I.nats.map size).sum = size I.k + size I.W + size I.sets.length +
      ((I.sets.map fun A => A.length :: A).flatten.map size).sum + (I.wt.map size).sum := by
    simp [PackInst.nats, List.map_append, List.sum_append, List.sum_cons]
    omega
  have hsets := sets_le_flat I.sets
  have hwt : (I.wt.map fun x => size x + 1).sum = (I.wt.map size).sum + I.wt.length :=
    size_list_add_len I.wt
  have hwl : I.wt.length ≤ (I.wt.map size).sum := by
    have := mul_length_le_sum I.wt size 1 (fun x _ => one_le_size x)
    simpa using this
  have e1 : size (packT I) = size I.k + (size I.W + (size I.sets + size I.wt)) := rfl
  have hSets : size I.sets = (I.sets.map fun A => size A + 1).sum + 1 := rfl
  have hWt : size I.wt = (I.wt.map fun x => size x + 1).sum + 1 := rfl
  rw [e1, hSets, hWt]
  omega

theorem wmax_le (I : PackInst) (hI : I.WellFormed) : wmax (packT I) ≤ I.W := by
  unfold wmax packT
  apply foldr_max_le_of
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  have hi' : i < I.wt.length := by
    have := List.mem_range.mp hi
    rw [hI.1]
    exact this
  rw [List.getD_eq_getElem _ _ hi']
  exact hI.2 _ (List.getElem_mem hi')

end RingCSP.Cont.Pack
