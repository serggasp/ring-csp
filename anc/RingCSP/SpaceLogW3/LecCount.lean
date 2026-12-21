module

public import RingCSP.SpaceLogW3.W3Defs
public import RingCSP.SpaceLogW3.BondTwo

@[expose] public section

namespace RingCSP.SpaceLogW3

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecSpace RingCSPSpecSpace2 RingCSPSpecSpace4 RingCSPSpecWRate RingCSPSpecSpaceLogW
  RingCSPSpecSpaceLogW2 RingCSPSpecSpaceLogW3

theorem LecCount_toList_filter {α : Type} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.toList.filter fun x => decide (p x)).length = (s.filter p).card := by
  classical
  have hnd : (s.toList.filter fun x => decide (p x)).Nodup := (Finset.nodup_toList s).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext x
  simp

/-- The variables numbered as in `lecShape` (the type is `Fin (lecMPS E L).S.n`). -/
noncomputable def LecCount_idx {n m : ℕ} (E : Fin m → Fin n × Fin n) (L : Fin m → Finset ℕ) :
    LVar L ≃ Fin (lecMPS E L).S.n :=
  Fintype.equivFin (LVar L)

/-- The scope of the constraint `c` (the `c`-th list entry of `lecScopes`). -/
noncomputable def LecCount_scope {n m : ℕ} (E : Fin m → Fin n × Fin n) (L : Fin m → Finset ℕ)
    (c : Fin (lecMPS E L).S.m) : Finset (LVar L) :=
  (lecScopes E L).get ⟨c.1, c.2⟩

/-- The number of ones of an assignment in the scope `s` (a finset of variables). -/
noncomputable def LecCount_cnt {n m : ℕ} (E : Fin m → Fin n × Fin n) (L : Fin m → Finset ℕ)
    (s : Finset (LVar L)) (φ : (lecMPS E L).S.FullAssign) : ℕ :=
  (s.filter fun z => ((φ (LecCount_idx E L z) : Fin 2) : ℕ) = 1).card

theorem LecCount_bridge {n m : ℕ} (E : Fin m → Fin n × Fin n) (L : Fin m → Finset ℕ)
    (c : Fin (lecMPS E L).S.m) (φ : (lecMPS E L).S.FullAssign) :
    (((lecMPS E L).ord c).filter fun x => decide ((φ x : ℕ) = 1)).length =
      LecCount_cnt E L (LecCount_scope E L c) φ := by
  have h : (lecMPS E L).ord c =
      ((LecCount_scope E L c).map (LecCount_idx E L).toEmbedding).toList := rfl
  rw [h, LecCount_toList_filter, Finset.filter_map, Finset.card_map]
  rfl

theorem LecCount_get_edge {n m : ℕ} (E : Fin m → Fin n × Fin n) (L : Fin m → Finset ℕ)
    (j : Fin m) (hj : j.val < (lecScopes E L).length) :
    (lecScopes E L).get ⟨j.val, hj⟩ = edgeScope L j := by
  have hj' : j.val < ((List.finRange m).map (edgeScope L)).length := by simp
  simp only [lecScopes, List.get_eq_getElem]
  rw [List.getElem_append_left hj']
  simp

theorem LecCount_len_ge {n m : ℕ} (E : Fin m → Fin n × Fin n) (L : Fin m → Finset ℕ) :
    m ≤ (lecScopes E L).length := by
  simp [lecScopes]

theorem LecCount_scope_mem {n m : ℕ} (E : Fin m → Fin n × Fin n) (L : Fin m → Finset ℕ)
    (c : Fin (lecMPS E L).S.m) : LecCount_scope E L c ∈ lecScopes E L :=
  List.get_mem _ _

theorem LecCount_scope_edge {n m : ℕ} (E : Fin m → Fin n × Fin n) (L : Fin m → Finset ℕ)
    (c : Fin (lecMPS E L).S.m) (j : Fin m) (h : c.val = j.val) :
    LecCount_scope E L c = edgeScope L j := by
  have hj : j.val < (lecScopes E L).length := lt_of_lt_of_le j.isLt (LecCount_len_ge E L)
  have e1 : (⟨c.val, c.2⟩ : Fin (lecScopes E L).length) = ⟨j.val, hj⟩ := Fin.ext h
  unfold LecCount_scope
  rw [e1]
  exact LecCount_get_edge E L j hj

theorem LecCount_mem_cases {n m : ℕ} (E : Fin m → Fin n × Fin n) (L : Fin m → Finset ℕ)
    {s : Finset (LVar L)} (hs : s ∈ lecScopes E L) :
    (∃ j : Fin m, s = edgeScope L j) ∨ ∃ (v : Fin n) (k : ℕ), s = vcScope E L v k := by
  unfold lecScopes at hs
  rcases List.mem_append.mp hs with h | h
  · obtain ⟨j, _, rfl⟩ := List.mem_map.mp h
    exact Or.inl ⟨j, rfl⟩
  · obtain ⟨vc, _, rfl⟩ := List.mem_map.mp (List.mem_filter.mp h).1
    exact Or.inr ⟨vc.1, vc.2, rfl⟩

theorem LecCount_vc_mem {n m : ℕ} (E : Fin m → Fin n × Fin n) (L : Fin m → Finset ℕ)
    (v : Fin n) (k : ℕ) (hne : (vcScope E L v k).Nonempty) :
    vcScope E L v k ∈ lecScopes E L := by
  have hne' : (vcScope E L v k).Nonempty := hne
  obtain ⟨z, hz⟩ := hne
  have hk : k ∈ allColours L := by
    simp only [vcScope, Finset.mem_filter, Finset.mem_univ, true_and] at hz
    simp only [allColours, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨z.1, hz.2 ▸ z.2.2⟩
  unfold lecScopes
  have hmem : (v, k) ∈ (Finset.univ ×ˢ allColours L).toList :=
    Finset.mem_toList.mpr (Finset.mem_product.mpr ⟨Finset.mem_univ _, hk⟩)
  exact List.mem_append.mpr (Or.inr (List.mem_filter.mpr
    ⟨List.mem_map.mpr ⟨(v, k), hmem, rfl⟩, decide_eq_true hne'⟩))

theorem LecCount_ite_ite {P A B : Prop} [Decidable P] [Decidable A] [Decidable B] :
    (if P then (if A then (1 : ℤ) else 0) else (if B then 1 else 0)) =
      if (if P then A else B) then 1 else 0 := by
  by_cases hP : P <;> by_cases hA : A <;> by_cases hB : B <;> simp [hP, hA, hB]

theorem LecCount_edge_ex {n m : ℕ} (E : Fin m → Fin n × Fin n) (L : Fin m → Finset ℕ)
    (φ : (lecMPS E L).S.FullAssign) (e : Fin m)
    (h : LecCount_cnt E L (edgeScope L e) φ = 1) :
    ∃ (c : ℕ) (hc : c ∈ L e), ((φ (LecCount_idx E L ⟨e, ⟨c, hc⟩⟩) : Fin 2) : ℕ) = 1 ∧
      ∀ (c' : ℕ) (hc' : c' ∈ L e),
        ((φ (LecCount_idx E L ⟨e, ⟨c', hc'⟩⟩) : Fin 2) : ℕ) = 1 → c' = c := by
  unfold LecCount_cnt at h
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h
  have hmem : a ∈ (edgeScope L e).filter
      (fun z => ((φ (LecCount_idx E L z) : Fin 2) : ℕ) = 1) := by
    rw [ha]; exact Finset.mem_singleton_self a
  obtain ⟨hae, hone⟩ := Finset.mem_filter.mp hmem
  have hael : a.1 = e := by simpa [edgeScope] using hae
  have hac : a.2.1 ∈ L e := hael ▸ a.2.2
  have hea : (⟨e, ⟨a.2.1, hac⟩⟩ : LVar L) = a := Sigma.subtype_ext hael.symm rfl
  refine ⟨a.2.1, hac, ?_, ?_⟩
  · rw [hea]; exact hone
  · intro c' hc' hone'
    have hmem' : (⟨e, ⟨c', hc'⟩⟩ : LVar L) ∈ (edgeScope L e).filter
        (fun z => ((φ (LecCount_idx E L z) : Fin 2) : ℕ) = 1) :=
      Finset.mem_filter.mpr ⟨by simp [edgeScope], hone'⟩
    rw [ha, Finset.mem_singleton] at hmem'
    have := congrArg (fun z : LVar L => z.2.1) hmem'
    simpa using this

/-- The colour chosen on each edge (the sum is the chosen colour when there is exactly one). -/
noncomputable def LecCount_toCol {n m : ℕ} (E : Fin m → Fin n × Fin n) (L : Fin m → Finset ℕ)
    (φ : (lecMPS E L).S.FullAssign) : Fin m → ℕ :=
  fun e => ∑ z : {c // c ∈ L e},
    if ((φ (LecCount_idx E L ⟨e, z⟩) : Fin 2) : ℕ) = 1 then z.1 else 0

/-- The value of the assignment of a colouring at the variable numbered `x`. -/
noncomputable def LecCount_val {n m : ℕ} (E : Fin m → Fin n × Fin n) (L : Fin m → Finset ℕ)
    (col : Fin m → ℕ) (x : Fin (lecMPS E L).S.n) : ℕ :=
  if col ((LecCount_idx E L).symm x).1 = ((LecCount_idx E L).symm x).2.1 then 1 else 0

theorem LecCount_val_lt {n m : ℕ} (E : Fin m → Fin n × Fin n) (L : Fin m → Finset ℕ)
    (col : Fin m → ℕ) (x : Fin (lecMPS E L).S.n) : LecCount_val E L col x < 2 := by
  unfold LecCount_val
  split_ifs <;> omega

/-- The assignment of a colouring: `x_{e,c} = 1` iff `c` is the colour of `e`. -/
noncomputable def LecCount_toAsg {n m : ℕ} (E : Fin m → Fin n × Fin n) (L : Fin m → Finset ℕ)
    (col : Fin m → ℕ) : (lecMPS E L).S.FullAssign :=
  fun x => ⟨LecCount_val E L col x, LecCount_val_lt E L col x⟩

theorem LecCount_toAsg_val {n m : ℕ} (E : Fin m → Fin n × Fin n) (L : Fin m → Finset ℕ)
    (col : Fin m → ℕ) (z : LVar L) :
    ((LecCount_toAsg E L col (LecCount_idx E L z) : Fin 2) : ℕ) =
      if col z.1 = z.2.1 then 1 else 0 := by
  have hs : (LecCount_idx E L).symm (LecCount_idx E L z) = z := Equiv.symm_apply_apply _ _
  show LecCount_val E L col (LecCount_idx E L z) = _
  unfold LecCount_val
  rw [hs]

theorem LecCount_toCol_eq {n m : ℕ} (E : Fin m → Fin n × Fin n) (L : Fin m → Finset ℕ)
    (φ : (lecMPS E L).S.FullAssign) (e : Fin m) (c : ℕ) (hc : c ∈ L e)
    (hone : ((φ (LecCount_idx E L ⟨e, ⟨c, hc⟩⟩) : Fin 2) : ℕ) = 1)
    (huniq : ∀ (c' : ℕ) (hc' : c' ∈ L e),
      ((φ (LecCount_idx E L ⟨e, ⟨c', hc'⟩⟩) : Fin 2) : ℕ) = 1 → c' = c) :
    LecCount_toCol E L φ e = c := by
  unfold LecCount_toCol
  rw [Finset.sum_eq_single (⟨c, hc⟩ : {x // x ∈ L e})]
  · simp [hone]
  · intro b _ hb
    have hb1 : ¬ ((φ (LecCount_idx E L ⟨e, b⟩) : Fin 2) : ℕ) = 1 := fun h1 =>
      hb (Subtype.ext (huniq b.1 b.2 h1))
    simp [hb1]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem LecCount_edge_good_val {n m : ℕ} (E : Fin m → Fin n × Fin n) (L : Fin m → Finset ℕ)
    (φ : (lecMPS E L).S.FullAssign) (e : Fin m)
    (h : LecCount_cnt E L (edgeScope L e) φ = 1) :
    ∃ hc : LecCount_toCol E L φ e ∈ L e,
      ((φ (LecCount_idx E L ⟨e, ⟨LecCount_toCol E L φ e, hc⟩⟩) : Fin 2) : ℕ) = 1 := by
  obtain ⟨c, hc, hone, huniq⟩ := LecCount_edge_ex E L φ e h
  have hcol := LecCount_toCol_eq E L φ e c hc hone huniq
  have hc' : LecCount_toCol E L φ e ∈ L e := hcol ▸ hc
  refine ⟨hc', ?_⟩
  have key : (⟨e, ⟨LecCount_toCol E L φ e, hc'⟩⟩ : LVar L) = ⟨e, ⟨c, hc⟩⟩ := by
    exact Sigma.subtype_ext rfl hcol
  rw [key]
  exact hone

theorem LecCount_good_edge {n m : ℕ} (E : Fin m → Fin n × Fin n) (L : Fin m → Finset ℕ)
    (φ : (lecMPS E L).S.FullAssign)
    (hE : ∀ j : Fin m, LecCount_cnt E L (edgeScope L j) φ = 1) (z : LVar L) :
    ((φ (LecCount_idx E L z) : Fin 2) : ℕ) = 1 ↔ z.2.1 = LecCount_toCol E L φ z.1 := by
  obtain ⟨c, hc, hone, huniq⟩ := LecCount_edge_ex E L φ z.1 (hE z.1)
  rw [LecCount_toCol_eq E L φ z.1 c hc hone huniq]
  constructor
  · intro h
    exact huniq z.2.1 z.2.2 h
  · intro h
    have hz : z = ⟨z.1, ⟨c, hc⟩⟩ := Sigma.subtype_ext rfl h
    rw [hz]
    exact hone

theorem LecCount_toCol_mem {n m : ℕ} (E : Fin m → Fin n × Fin n) (L : Fin m → Finset ℕ)
    (φ : (lecMPS E L).S.FullAssign)
    (hE : ∀ j : Fin m, LecCount_cnt E L (edgeScope L j) φ = 1) (e : Fin m) :
    LecCount_toCol E L φ e ∈ L e :=
  (LecCount_edge_good_val E L φ e (hE e)).choose

theorem LecCount_share_vert {n m : ℕ} (E : Fin m → Fin n × Fin n) {i j : Fin m}
    (hsh : (E i).1 = (E j).1 ∨ (E i).1 = (E j).2 ∨ (E i).2 = (E j).1 ∨ (E i).2 = (E j).2) :
    ∃ v : Fin n, ((E i).1 = v ∨ (E i).2 = v) ∧ ((E j).1 = v ∨ (E j).2 = v) := by
  rcases hsh with h | h | h | h
  · exact ⟨(E i).1, Or.inl rfl, Or.inl h.symm⟩
  · exact ⟨(E i).1, Or.inl rfl, Or.inr h.symm⟩
  · exact ⟨(E i).2, Or.inr rfl, Or.inl h.symm⟩
  · exact ⟨(E i).2, Or.inr rfl, Or.inr h.symm⟩

theorem LecCount_share_of {n m : ℕ} (E : Fin m → Fin n × Fin n) {i j : Fin m} {v : Fin n}
    (h1 : (E i).1 = v ∨ (E i).2 = v) (h2 : (E j).1 = v ∨ (E j).2 = v) :
    (E i).1 = (E j).1 ∨ (E i).1 = (E j).2 ∨ (E i).2 = (E j).1 ∨ (E i).2 = (E j).2 := by
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [h1, h2]

theorem LecCount_toCol_proper {n m : ℕ} (E : Fin m → Fin n × Fin n) (L : Fin m → Finset ℕ)
    (φ : (lecMPS E L).S.FullAssign)
    (hE : ∀ j : Fin m, LecCount_cnt E L (edgeScope L j) φ = 1)
    (hV : ∀ (v : Fin n) (k : ℕ), LecCount_cnt E L (vcScope E L v k) φ ≤ 1) :
    ∀ i j : Fin m, i ≠ j →
      ((E i).1 = (E j).1 ∨ (E i).1 = (E j).2 ∨ (E i).2 = (E j).1 ∨ (E i).2 = (E j).2) →
        LecCount_toCol E L φ i ≠ LecCount_toCol E L φ j := by
  intro i j hij hsh heq
  obtain ⟨v, hvi, hvj⟩ := LecCount_share_vert E hsh
  obtain ⟨k, hk⟩ : ∃ k, LecCount_toCol E L φ i = k := ⟨_, rfl⟩
  have hki : k ∈ L i := hk ▸ LecCount_toCol_mem E L φ hE i
  have hkj_eq : k = LecCount_toCol E L φ j := hk.symm.trans heq
  have hkj : k ∈ L j := by
    rw [hkj_eq]
    exact LecCount_toCol_mem E L φ hE j
  have h1 : ((φ (LecCount_idx E L ⟨i, ⟨k, hki⟩⟩) : Fin 2) : ℕ) = 1 :=
    (LecCount_good_edge E L φ hE ⟨i, ⟨k, hki⟩⟩).mpr hk.symm
  have h2 : ((φ (LecCount_idx E L ⟨j, ⟨k, hkj⟩⟩) : Fin 2) : ℕ) = 1 :=
    (LecCount_good_edge E L φ hE ⟨j, ⟨k, hkj⟩⟩).mpr hkj_eq
  have hv1 : (⟨i, ⟨k, hki⟩⟩ : LVar L) ∈ vcScope E L v k := by
    simp [vcScope, hvi]
  have hv2 : (⟨j, ⟨k, hkj⟩⟩ : LVar L) ∈ vcScope E L v k := by
    simp [vcScope, hvj]
  have hm1 : (⟨i, ⟨k, hki⟩⟩ : LVar L) ∈ (vcScope E L v k).filter
      (fun z => ((φ (LecCount_idx E L z) : Fin 2) : ℕ) = 1) :=
    Finset.mem_filter.mpr ⟨hv1, h1⟩
  have hm2 : (⟨j, ⟨k, hkj⟩⟩ : LVar L) ∈ (vcScope E L v k).filter
      (fun z => ((φ (LecCount_idx E L z) : Fin 2) : ℕ) = 1) :=
    Finset.mem_filter.mpr ⟨hv2, h2⟩
  have hne : (⟨i, ⟨k, hki⟩⟩ : LVar L) ≠ ⟨j, ⟨k, hkj⟩⟩ := by
    intro h
    exact hij (congrArg Sigma.fst h)
  have hlt := Finset.one_lt_card.mpr ⟨_, hm1, _, hm2, hne⟩
  have := hV v k
  unfold LecCount_cnt at this
  omega

theorem LecCount_toAsg_good {n m : ℕ} (E : Fin m → Fin n × Fin n) (L : Fin m → Finset ℕ)
    (c : Fin m → ℕ) (hcm : ∀ e, c e ∈ L e)
    (hpr : ∀ i j : Fin m, i ≠ j →
      ((E i).1 = (E j).1 ∨ (E i).1 = (E j).2 ∨ (E i).2 = (E j).1 ∨ (E i).2 = (E j).2) →
        c i ≠ c j) :
    (∀ e : Fin m, LecCount_cnt E L (edgeScope L e) (LecCount_toAsg E L c) = 1) ∧
      ∀ (v : Fin n) (k : ℕ), LecCount_cnt E L (vcScope E L v k) (LecCount_toAsg E L c) ≤ 1 := by
  refine ⟨fun e => ?_, fun v k => ?_⟩
  · unfold LecCount_cnt
    rw [Finset.card_eq_one]
    refine ⟨⟨e, ⟨c e, hcm e⟩⟩, ?_⟩
    ext z
    have hz : z ∈ edgeScope L e ↔ z.1 = e := by simp [edgeScope]
    rw [Finset.mem_filter, Finset.mem_singleton, hz, LecCount_toAsg_val]
    constructor
    · rintro ⟨hz1, hz2⟩
      by_cases hcz : c z.1 = z.2.1
      · exact Sigma.subtype_ext hz1 (show z.2.1 = c e from by rw [← hcz, hz1])
      · simp [hcz] at hz2
    · rintro rfl
      simp
  · unfold LecCount_cnt
    rw [Finset.card_le_one]
    intro a ha b hb
    have pa := Finset.mem_filter.mp ha
    have pb := Finset.mem_filter.mp hb
    have hA : c a.1 = a.2.1 := by
      have h : ((LecCount_toAsg E L c (LecCount_idx E L a) : Fin 2) : ℕ) = 1 := pa.2
      rw [LecCount_toAsg_val] at h
      by_contra hne
      have hne' : ¬ c a.1 = a.2.1 := hne
      simp [hne'] at h
    have hB : c b.1 = b.2.1 := by
      have h : ((LecCount_toAsg E L c (LecCount_idx E L b) : Fin 2) : ℕ) = 1 := pb.2
      rw [LecCount_toAsg_val] at h
      by_contra hne
      have hne' : ¬ c b.1 = b.2.1 := hne
      simp [hne'] at h
    have hav : ((E a.1).1 = v ∨ (E a.1).2 = v) ∧ a.2.1 = k := by
      simpa [vcScope] using pa.1
    have hbv : ((E b.1).1 = v ∨ (E b.1).2 = v) ∧ b.2.1 = k := by
      simpa [vcScope] using pb.1
    have hab : a.1 = b.1 := by
      by_contra hne
      exact hpr a.1 b.1 hne (LecCount_share_of E hav.1 hbv.1)
        (hA.trans ((hav.2.trans hbv.2.symm).trans hB.symm))
    exact Sigma.subtype_ext hab (hav.2.trans hbv.2.symm)

theorem LecCount_left {n m : ℕ} (E : Fin m → Fin n × Fin n) (L : Fin m → Finset ℕ)
    (φ : (lecMPS E L).S.FullAssign)
    (hE : ∀ j : Fin m, LecCount_cnt E L (edgeScope L j) φ = 1) :
    LecCount_toAsg E L (LecCount_toCol E L φ) = φ := by
  funext x
  obtain ⟨z, rfl⟩ := (LecCount_idx E L).surjective x
  apply Fin.ext
  rw [LecCount_toAsg_val]
  have hlt : ((φ (LecCount_idx E L z) : Fin 2) : ℕ) < 2 := (φ (LecCount_idx E L z)).isLt
  by_cases h : ((φ (LecCount_idx E L z) : Fin 2) : ℕ) = 1
  · have hz := (LecCount_good_edge E L φ hE z).mp h
    rw [if_pos hz.symm]
    omega
  · have hz : ¬ z.2.1 = LecCount_toCol E L φ z.1 := fun h' =>
      h ((LecCount_good_edge E L φ hE z).mpr h')
    rw [if_neg (fun h' => hz h'.symm)]
    omega

theorem LecCount_right {n m : ℕ} (E : Fin m → Fin n × Fin n) (L : Fin m → Finset ℕ)
    (c : Fin m → ℕ) (hcm : ∀ e, c e ∈ L e) :
    LecCount_toCol E L (LecCount_toAsg E L c) = c := by
  funext e
  refine LecCount_toCol_eq E L _ e (c e) (hcm e) ?_ ?_
  · rw [LecCount_toAsg_val]
    simp
  · intro c' hc' h
    rw [LecCount_toAsg_val] at h
    by_contra hne
    have hne' : ¬ c e = c' := fun h' => hne h'.symm
    simp [hne'] at h

theorem LecCount_good_iff {n m : ℕ} (E : Fin m → Fin n × Fin n) (L : Fin m → Finset ℕ)
    (φ : (lecMPS E L).S.FullAssign) :
    (∀ c : Fin (lecMPS E L).S.m, (if c.val < m then LecCount_cnt E L (LecCount_scope E L c) φ = 1
        else LecCount_cnt E L (LecCount_scope E L c) φ ≤ 1)) ↔
      ((∀ j : Fin m, LecCount_cnt E L (edgeScope L j) φ = 1) ∧
        ∀ (v : Fin n) (k : ℕ), LecCount_cnt E L (vcScope E L v k) φ ≤ 1) := by
  constructor
  · intro h
    refine ⟨fun j => ?_, fun v k => ?_⟩
    · have hj' : j.val < (lecScopes E L).length :=
        lt_of_lt_of_le j.isLt (LecCount_len_ge E L)
      have hc : (if j.val < m then LecCount_cnt E L (LecCount_scope E L ⟨j.val, hj'⟩) φ = 1
          else LecCount_cnt E L (LecCount_scope E L ⟨j.val, hj'⟩) φ ≤ 1) := h ⟨j.val, hj'⟩
      rw [if_pos j.isLt, LecCount_scope_edge E L ⟨j.val, hj'⟩ j rfl] at hc
      exact hc
    · by_cases hne : (vcScope E L v k).Nonempty
      · obtain ⟨c, hc⟩ := List.mem_iff_get.mp (LecCount_vc_mem E L v k hne)
        have hc2 : LecCount_scope E L ⟨c.1, c.2⟩ = vcScope E L v k := hc
        have hc' := h ⟨c.1, c.2⟩
        rw [hc2] at hc'
        split_ifs at hc' <;> omega
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
        simp [LecCount_cnt]
  · rintro ⟨hE, hV⟩ c
    by_cases hc : c.val < m
    · rw [if_pos hc, LecCount_scope_edge E L c ⟨c.val, hc⟩ rfl]
      exact hE _
    · rw [if_neg hc]
      rcases LecCount_mem_cases E L (LecCount_scope_mem E L c) with ⟨j, hj⟩ | ⟨v, k, hvk⟩
      · simp [hj, hE j]
      · rw [hvk]
        exact hV v k

theorem LecCount_card {n m : ℕ} (E : Fin m → Fin n × Fin n) (L : Fin m → Finset ℕ) :
    (Finset.univ.filter fun φ : (lecMPS E L).S.FullAssign =>
      ∀ c : Fin (lecMPS E L).S.m, (if c.val < m then LecCount_cnt E L (LecCount_scope E L c) φ = 1
        else LecCount_cnt E L (LecCount_scope E L c) φ ≤ 1)).card = lecCount E L := by
  classical
  rw [Finset.filter_congr fun φ _ => LecCount_good_iff E L φ]
  unfold lecCount
  refine Finset.card_nbij' (LecCount_toCol E L) (LecCount_toAsg E L) ?_ ?_ ?_ ?_
  · intro φ hφ
    obtain ⟨hE, hV⟩ := (Finset.mem_filter.mp (Finset.mem_coe.mp hφ)).2
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Fintype.mem_piFinset.mpr (fun e => LecCount_toCol_mem E L φ hE e),
        LecCount_toCol_proper E L φ hE hV⟩)
  · intro c hc
    have hc2 := Finset.mem_filter.mp (Finset.mem_coe.mp hc)
    have hcm : ∀ e, c e ∈ L e := fun e => (Fintype.mem_piFinset.mp hc2.1) e
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, LecCount_toAsg_good E L c hcm hc2.2⟩)
  · intro φ hφ
    obtain ⟨hE, -⟩ := (Finset.mem_filter.mp (Finset.mem_coe.mp hφ)).2
    exact LecCount_left E L φ hE
  · intro c hc
    have hc2 := Finset.mem_filter.mp (Finset.mem_coe.mp hc)
    exact LecCount_right E L c (fun e => (Fintype.mem_piFinset.mp hc2.1) e)

/-- The partition function at the factors of `rem:bond-two` counts the list edge colourings. -/
theorem lec_partitionFn {n m : ℕ} (E : Fin m → Fin n × Fin n) (L : Fin m → Finset ℕ)
    (hE : ∀ j, (E j).1 ≠ (E j).2) (hL : ∀ j, (L j).Nonempty) :
    (lecMPS E L).partitionFn ℤ (lecFactors E L) = lecCount E L := by
  classical
  have hgood : ∀ φ : (lecMPS E L).S.FullAssign,
      (∏ c : Fin (lecMPS E L).S.m, (lecMPS E L).constraintFn (lecFactors E L) c φ) =
        if (∀ c : Fin (lecMPS E L).S.m, (if c.val < m then
            LecCount_cnt E L (LecCount_scope E L c) φ = 1
          else LecCount_cnt E L (LecCount_scope E L c) φ ≤ 1)) then 1 else 0 := by
    intro φ
    have hc : ∀ c : Fin (lecMPS E L).S.m, (lecMPS E L).constraintFn (lecFactors E L) c φ =
        if (if c.val < m then LecCount_cnt E L (LecCount_scope E L c) φ = 1
          else LecCount_cnt E L (LecCount_scope E L c) φ ≤ 1) then 1 else 0 := by
      intro c
      rw [lec_constraintFn E L hL c φ, ← LecCount_bridge E L c φ]
      split_ifs <;> simp_all
    simp only [hc]
    rw [Finset.prod_boole]
    simp only [Finset.mem_univ, true_implies]
  unfold MPSShape.partitionFn
  rw [Finset.sum_congr rfl (fun φ _ => hgood φ), Finset.sum_boole, LecCount_card E L]

end RingCSP.SpaceLogW3
