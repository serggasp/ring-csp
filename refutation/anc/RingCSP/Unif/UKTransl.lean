module

public import RingCSP.Unif.UKPlusData
public import RingCSP.Unif.SWidth

@[expose] public section

namespace RingCSP.Unif

open RingCSPSpec RingCSPSpecUniform RingCSPSpecGroup2 RingCSP.Rcsp Groundwork

open RingCSP.Group2.Mps in
private theorem UKTransl_arOf (M : MPSShape) (c : Fin M.S.m) :
    arOf (ordsOf M) c = M.arity c := by
  simp [arOf, ordsOf]

open RingCSP.Group2.Mps in
private theorem UKTransl_conBase (M : MPSShape) (c : Fin M.S.m) :
    conBase (ordsOf M) c = ∑ i : Fin c, M.arity (Fin.castLE c.2.le i) := by
  have h : ∀ n, conBase (ordsOf M) n = ∑ i : Fin n, arOf (ordsOf M) i := by
    intro n
    induction n with
    | zero => simp [conBase]
    | succ n ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [← ih]
      simp [conBase, List.range_succ]
  rw [h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← UKTransl_arOf]
  rfl

open RingCSP.Group2.Mps in
private theorem UKTransl_conOf (M : MPSShape) (c : Fin M.S.m) (i : Fin (M.arity c)) :
    conOf (ordsOf M) (conEquiv M ⟨c, i⟩).val = (c.val, i.val) := by
  have hk : ((conEquiv M ⟨c, i⟩) : ℕ) = conBase (ordsOf M) c + i := by
    rw [UKTransl_conBase]
    exact finSigmaFinEquiv_apply (n := fun c => M.arity c) ⟨c, i⟩
  have hsucc : ∀ n, conBase (ordsOf M) (n + 1) = conBase (ordsOf M) n + arOf (ordsOf M) n := by
    intro n; simp [conBase, List.range_succ]
  have hmono : Monotone (conBase (ordsOf M)) :=
    monotone_nat_of_le_succ fun n => by rw [hsucc]; omega
  have har := UKTransl_arOf M c
  have hi := i.2
  have hlen : (ordsOf M).length = M.S.m := by simp [ordsOf]
  have hc := c.2
  have hfilt : (List.range (ordsOf M).length).filter
      (fun c' => decide (conBase (ordsOf M) c' ≤ (conEquiv M ⟨c, i⟩).val)) = List.range (c + 1) := by
    obtain ⟨t, ht⟩ : ∃ t, (ordsOf M).length = c.val + 1 + t := ⟨M.S.m - (c.val + 1), by omega⟩
    rw [ht, List.range_add,
      List.filter_append, List.filter_eq_self.mpr, List.filter_eq_nil_iff.mpr, List.append_nil]
    · intro a ha
      simp only [List.mem_map, List.mem_range] at ha
      obtain ⟨b, -, rfl⟩ := ha
      have := hmono (show c.val + 1 ≤ c.val + 1 + b by omega)
      rw [hsucc] at this
      simp only [decide_eq_true_eq, hk]
      omega
    · intro a ha
      simp only [List.mem_range] at ha
      have := hmono (show a ≤ c.val by omega)
      simp only [decide_eq_true_eq, hk]
      omega
  rw [hk] at hfilt
  simp only [conOf, hk, hfilt, List.length_range, Nat.add_sub_cancel]
  simp

open RingCSP.Group2.Mps in
private theorem UKTransl_e_inl (M : MPSShape) (x : Fin M.S.n) :
    (varEquiv M (.inl x)).val = x.val := rfl

open RingCSP.Group2.Mps in
private theorem UKTransl_e_inr (M : MPSShape) (c : Fin M.S.m) (b : Fin (M.arity c - 1)) :
    (varEquiv M (.inr ⟨c, b⟩)).val =
      M.S.n + ((∑ j : Fin c, (M.arity (Fin.castLE c.2.le j) - 1)) + b.val) := by
  have h : (varEquiv M (.inr ⟨c, b⟩)).val =
      M.S.n + (finSigmaFinEquiv (n := fun c => M.arity c - 1) ⟨c, b⟩).val := rfl
  rw [h]
  congr 1
  exact finSigmaFinEquiv_apply (n := fun c => M.arity c - 1) ⟨c, b⟩

open RingCSP.Group2.Mps in
private theorem UKTransl_bondVar (M : MPSShape) (c : Fin M.S.m) (j : ℕ) (v : PVar M)
    (h : v ∈ (bondVar M c j).toList) :
    ∃ b : Fin (M.arity c - 1), v = .inr ⟨c, b⟩ ∧ b.val + 1 = j := by
  unfold bondVar at h
  split_ifs at h with hj
  · simp only [Option.toList_some, List.mem_singleton] at h
    exact ⟨_, h, by simp; omega⟩
  · simp at h

private theorem UKTransl_sort {N : ℕ} (s : Finset (Fin N)) (L : List (Fin N))
    (hL : L.Pairwise (· < ·)) (hs : ∀ a, a ∈ L ↔ a ∈ s) : s.sort (· ≤ ·) = L := by
  have h1 : (s.sort (· ≤ ·)).Pairwise (· < ·) :=
    ((Finset.pairwise_sort s (· ≤ ·)).and (Finset.sort_nodup s (· ≤ ·))).imp
      fun h => lt_of_le_of_ne h.1 h.2
  exact List.Pairwise.eq_of_mem_iff h1 hL fun a => by rw [Finset.mem_sort, hs]

private theorem UKTransl_forall2 {β : Type} [DecidableEq β] (d : β → ℕ) (ys : List ℕ) (L : List β)
    (h : List.Forall₂ (fun y x => y < d x) ys L) (x : β) (hx : x ∈ L) :
    ys.getD (L.idxOf x) 0 < d x := by
  have hlen := h.length_eq
  have hi : L.idxOf x < L.length := List.idxOf_lt_length_of_mem hx
  have hget := List.forall₂_iff_get.mp h
  have := hget.2 (L.idxOf x) (by omega) hi
  simp only [List.get_eq_getElem, List.getElem_idxOf] at this
  rw [List.getD_eq_getElem _ _ (by omega)]
  exact this

open RingCSP.Group2.Mps in
private theorem UKTransl_scope (M : MPSShape) (c : Fin M.S.m) (i : Fin (M.arity c)) :
    ((pscope M ⟨c, i⟩).map (varEquiv M).toEmbedding).sort (· ≤ ·) =
      varEquiv M (.inl ((M.ord c).get i)) ::
        ((bondVar M c i).toList ++ (bondVar M c (i + 1)).toList).map (varEquiv M) := by
  have hlt0 : ∀ (x : Fin M.S.n) (w : PVar M) (hw : ∃ c' b, w = .inr ⟨c', b⟩),
      varEquiv M (.inl x) < varEquiv M w := by
    rintro x w ⟨c', b, rfl⟩
    rw [Fin.lt_def, UKTransl_e_inl, UKTransl_e_inr]
    have := x.2
    omega
  apply UKTransl_sort
  · rw [List.pairwise_cons]
    refine ⟨?_, ?_⟩
    · intro a ha
      simp only [List.mem_map, List.mem_append] at ha
      obtain ⟨w, hw, rfl⟩ := ha
      apply hlt0
      rcases hw with hw | hw
      · obtain ⟨b, rfl, -⟩ := UKTransl_bondVar M c _ w hw
        exact ⟨_, _, rfl⟩
      · obtain ⟨b, rfl, -⟩ := UKTransl_bondVar M c _ w hw
        exact ⟨_, _, rfl⟩
    · rw [List.pairwise_map, List.pairwise_append]
      refine ⟨?_, ?_, ?_⟩
      · cases bondVar M c i <;> simp
      · cases bondVar M c (i + 1) <;> simp
      · intro a ha b hb
        obtain ⟨b1, rfl, h1⟩ := UKTransl_bondVar M c _ a ha
        obtain ⟨b2, rfl, h2⟩ := UKTransl_bondVar M c _ b hb
        rw [Fin.lt_def, UKTransl_e_inr, UKTransl_e_inr]
        omega
  · intro a
    simp only [pscope, Finset.mem_map, Finset.mem_insert, Finset.mem_union, Option.mem_toFinset,
      List.mem_cons, List.mem_map, List.mem_append, Option.mem_toList, Equiv.coe_toEmbedding]
    constructor
    · rintro (rfl | ⟨w, hw, rfl⟩)
      · exact ⟨_, Or.inl rfl, rfl⟩
      · exact ⟨w, Or.inr hw, rfl⟩
    · rintro ⟨w, (rfl | hw), rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨w, hw, rfl⟩

open RingCSP.Group2.Mps in
private theorem UKTransl_query (M : MPSShape) (hp : 0 < M.p) (K : Fin (pm M)) (ys : List ℕ)
    (hys : List.Forall₂ (fun y x => y < (plusShape M hp).dom x) ys (scopeList (plusShape M hp) K)) :
    translQ (ordsOf M) (K.val, ys) =
      oinstrNats M (.query (toQuery M hp K (assignOf (plusShape M hp) K ys))) := by
  obtain ⟨⟨c, i⟩, rfl⟩ := (conEquiv M).surjective K
  have e0 : (conEquiv M).symm (conEquiv M ⟨c, i⟩) = ⟨c, i⟩ := by simp
  have hV : ∀ v ∈ pscope M ⟨c, i⟩,
      (getV M hp (conEquiv M ⟨c, i⟩) (assignOf (plusShape M hp) (conEquiv M ⟨c, i⟩) ys) v).val =
        ys.getD ((scopeList (plusShape M hp) (conEquiv M ⟨c, i⟩)).idxOf (varEquiv M v)) 0 := by
    intro v hv
    have hv' : v ∈ pscope M ((conEquiv M).symm (conEquiv M ⟨c, i⟩)) := by rw [e0]; exact hv
    simp only [getV, hv', dite_true, assignOf]
    apply Nat.mod_eq_of_lt
    apply UKTransl_forall2 _ ys _ hys
    exact (Finset.mem_sort _).mpr (Finset.mem_map_of_mem (varEquiv M).toEmbedding hv')
  have hL : scopeList (plusShape M hp) (conEquiv M ⟨c, i⟩) =
      varEquiv M (.inl ((M.ord c).get i)) ::
        ((bondVar M c i).toList ++ (bondVar M c (i + 1)).toList).map (varEquiv M) := by
    show ((pscope M ((conEquiv M).symm (conEquiv M ⟨c, i⟩))).map (varEquiv M).toEmbedding).sort
      (· ≤ ·) = _
    rw [e0]
    exact UKTransl_scope M c i
  simp only [toQuery]
  rw [e0]
  simp only [qOf, qOfB, oinstrNats, translQ, UKTransl_conOf, UKTransl_arOf]
  have hi := i.2
  have hne : ∀ (x : Fin M.S.n) (b : Fin (M.arity c - 1)),
      varEquiv M (.inl x) ≠ varEquiv M (.inr ⟨c, b⟩) := by
    intro x b h
    exact absurd ((varEquiv M).injective h) (by simp)
  have hne2 : ∀ (b1 b2 : Fin (M.arity c - 1)), b1 ≠ b2 →
      varEquiv M (.inr ⟨c, b1⟩) ≠ varEquiv M (.inr ⟨c, b2⟩) := by
    intro b1 b2 hb h
    exact hb (by simpa using (varEquiv M).injective h)
  have hx : (getV M hp (conEquiv M ⟨c, i⟩) (assignOf (plusShape M hp) (conEquiv M ⟨c, i⟩) ys)
      (.inl ((M.ord c).get i))).val = ys.getD 0 0 := by
    rw [hV _ (Finset.mem_insert_self _ _), hL, List.idxOf_cons_self]
  have hbv : ∀ (j : ℕ) (h : 1 ≤ j ∧ j < M.arity c),
      bondVar M c j = some (.inr ⟨c, ⟨j - 1, by omega⟩⟩) := by
    intro j h
    unfold bondVar
    rw [dif_pos h]
  have hbn : ∀ (j : ℕ) (h : ¬(1 ≤ j ∧ j < M.arity c)), bondVar M c j = none := by
    intro j h
    unfold bondVar
    rw [dif_neg h]
  simp only [List.cons.injEq]
  refine ⟨trivial, trivial, trivial, ?_, hx.symm, ?_, trivial⟩
  · unfold bondValB
    by_cases h2 : 1 ≤ i.val ∧ i.val < M.arity c
    · rw [dif_pos h2, if_pos (decide_eq_true h2)]
      have hm : (Sum.inr ⟨c, ⟨i.val - 1, by omega⟩⟩ : PVar M) ∈ pscope M ⟨c, i⟩ := by
        unfold pscope; rw [hbv _ h2]; simp
      refine Eq.trans ?_ (hV _ hm).symm
      rw [hL, hbv _ h2]
      simp only [Option.toList_some, List.cons_append, List.nil_append, List.map_cons]
      rw [List.idxOf_cons_ne _ (hne _ _), List.idxOf_cons_self]
    · rw [dif_neg h2, if_neg (by simpa using h2)]
  · unfold bondValB
    by_cases h3 : i.val + 1 < M.arity c
    · have h3' : 1 ≤ i.val + 1 ∧ i.val + 1 < M.arity c := ⟨by omega, h3⟩
      rw [dif_pos h3', if_pos h3]
      have hm : (Sum.inr ⟨c, ⟨i.val + 1 - 1, by omega⟩⟩ : PVar M) ∈ pscope M ⟨c, i⟩ := by
        unfold pscope; rw [hbv _ h3']; simp
      refine Eq.trans ?_ (hV _ hm).symm
      rw [hL, hbv _ h3']
      by_cases h2 : 1 ≤ i.val ∧ i.val < M.arity c
      · rw [if_pos (decide_eq_true h2), hbv _ h2]
        simp only [Option.toList_some, List.cons_append, List.nil_append, List.map_cons]
        rw [List.idxOf_cons_ne _ (hne _ _), List.idxOf_cons_ne _ (hne2 _ _ (by simp; omega)),
          List.idxOf_cons_self]
      · rw [if_neg (by simpa using h2), hbn _ h2]
        simp only [Option.toList_none, Option.toList_some, List.nil_append, List.map_cons]
        rw [List.idxOf_cons_ne _ (hne _ _), List.idxOf_cons_self]
    · rw [dif_neg (by omega), if_neg h3]
open RingCSP.Group2.Mps in
private theorem UKTransl_eval (M : MPSShape) (hp : 0 < M.p) (q : UO)
    (hq : QueryOK (plusShape M hp) q) :
    translQ (ordsOf M) q = oinstrNats M (transl M hp (toInstr (plusShape M hp) (.eval q))) := by
  obtain ⟨hk, hys⟩ := hq
  obtain ⟨k, ys⟩ := q
  simp only at hk hys
  simp only [toInstr, hk, dite_true, transl]
  exact UKTransl_query M hp ⟨k, hk⟩ ys hys

open RingCSP.Group2.Mps in
private theorem UKTransl_instr (M : MPSShape) (hp : 0 < M.p) (a : RingCSP.Rcsp.OInstr UO)
    (ha : LeafOK (plusShape M hp) a) :
    translWr (ordsOf M) a = oinstrNats M (transl M hp (toInstr (plusShape M hp) a)) := by
  cases a with
  | eval q => exact UKTransl_eval M hp q ha
  | _ => rfl

/-- **K11.** -/
theorem translWr_eq (M : MPSShape) (hp : 0 < M.p) (hS : M.S.Reduced) (P : List (RingCSP.Rcsp.OInstr UO))
    (hP : ∀ i ∈ P, LeafOK (RingCSP.Group2.Mps.plusShape M hp) i) :
    P.flatMap (translWr (ordsOf M)) =
      ((P.map (toInstr (RingCSP.Group2.Mps.plusShape M hp))).map
        (RingCSP.Group2.Mps.transl M hp)).flatMap (oinstrNats M) := by
  induction P with
  | nil => rfl
  | cons a P ih =>
    simp only [List.flatMap_cons, List.map_cons]
    rw [ih (fun i hi => hP i (List.mem_cons_of_mem _ hi)),
      UKTransl_instr M hp a (hP a List.mem_cons_self)]

end RingCSP.Unif
