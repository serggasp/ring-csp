/-
Proof of `cor:connected-sets`, reduction forms (`PaperII.Batch3.CorConnectedSetsIR`,
`CorConnectedSetsIIR`). Does not depend on `TandonHyp`.
-/
import PaperII.Proofs.ConnCommon

namespace PaperII.Batch3.ConnSetsProof

open PaperII PaperII.Batch1 PaperII.Batch2 PaperII.VEWide PaperII.Batch3.ConnCommon

variable (X : VGraph)

lemma clauses_cover (U : Finset (Fin X.n)) :
    (∀ c ∈ ConnSets.coverClauses X, c.holds (fun x => decide (x ∈ U))) ↔ X.VertexCover U := by
  unfold ConnSets.coverClauses VGraph.VertexCover
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, Clause.holds,
    decide_eq_true_eq]
  exact forall_edgeList X.G (fun u v => u ∈ U ∨ v ∈ U) (fun _ _ h => h.symm)

lemma modeClauses_iff (md : CSMode) (U : Finset (Fin X.n)) :
    (∀ c ∈ ConnSets.modeClauses X md, c.holds (fun x => decide (x ∈ U))) ↔
      (md = .cover → X.VertexCover U) := by
  unfold ConnSets.modeClauses
  split_ifs with h
  · simp [h, clauses_cover]
  · simp [h]

lemma closedNbhd_iff (U : Finset (Fin X.n)) :
    (∀ v, (U ∩ X.closedNbhd v).Nonempty) ↔ X.Dominating U := by
  unfold VGraph.Dominating VGraph.closedNbhd VGraph.nbhd
  refine forall_congr' fun v => ?_
  constructor
  · rintro ⟨u, hu⟩
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
      true_and] at hu
    rcases hu with ⟨hu, rfl | h⟩
    · exact Or.inl hu
    · exact Or.inr ⟨u, hu, h⟩
  · rintro (h | ⟨u, hu, h⟩)
    · exact ⟨v, by simp [h]⟩
    · exact ⟨u, by simp [hu, h]⟩

lemma fam_iff (𝓕 : List (Finset (Fin X.n))) (md : CSMode) (U : Finset (Fin X.n)) :
    (∀ F ∈ 𝓕 ++ ConnSets.modeSets X md, (U ∩ F).Nonempty) ↔
      (∀ F ∈ 𝓕, (U ∩ F).Nonempty) ∧ (md = .dom → X.Dominating U) := by
  rw [List.forall_mem_append]
  refine and_congr Iff.rfl ?_
  unfold ConnSets.modeSets
  split_ifs with h
  · simp only [h, List.mem_map, List.mem_finRange, true_and, forall_exists_index,
      forall_apply_eq_imp_iff, forall_const]
    exact closedNbhd_iff X U
  · simp [h]

lemma modeCond_iff (md : CSMode) (U : Finset (Fin X.n)) :
    ConnSets.ModeCond X md U ↔ (md = .cover → X.VertexCover U) ∧ (md = .dom → X.Dominating U) := by
  cases md <;> simp [ConnSets.ModeCond]

theorem phi_data (𝓕 : List (Finset (Fin X.n))) (md : CSMode) (s h : ℤ) :
    (ConnSets.count X 𝓕 md s h : ℚ) = (ConnSets.data X 𝓕 md).Phi s h (fun _ => 1) := by
  classical
  unfold VEData.Phi ConnSets.count
  rw [Finset.sum_filter, Finset.card_filter]
  push_cast
  refine Eq.trans ?_ (sum_bool (n := X.n) _).symm
  refine Finset.sum_congr rfl fun U _ => ?_
  show _ = if ((((Finset.univ.filter fun v : Fin X.n => decide (v ∈ U) = true)).card : ℤ) = s ∧
      (costOf X.κ (Finset.univ.filter fun v : Fin X.n => decide (v ∈ U) = true) : ℤ) = h ∧
      (∀ i : Fin 1, (kInd X.G {v : Fin X.n | decide (v ∈ U) = true} : ℤ) = 1) ∧
      ∀ F ∈ 𝓕 ++ ConnSets.modeSets X md,
        ((Finset.univ.filter fun v : Fin X.n => decide (v ∈ U) = true) ∩ F).Nonempty)
    then ((if ∀ c ∈ ConnSets.modeClauses X md, c.holds (fun x => decide (x ∈ U)) then 1 else 0) *
      ([] : List ℚ).prod * ([] : List ℚ).prod) else 0
  simp only [filter_decide, setOf_decide, modeClauses_iff, fam_iff, modeCond_iff,
    Fin.forall_fin_one, List.prod_nil, mul_one]
  have hk : ((kInd X.G (U : Set (Fin X.n)) : ℤ) = 1) ↔ X.Conn U := by
    rw [VGraph.Conn, ← kInd_eq_one_iff]; omega
  simp only [hk]
  split_ifs <;> first | rfl | (exfalso; tauto)

lemma modeSets_length (md : CSMode) : (ConnSets.modeSets X md).length ≤ X.n := by
  unfold ConnSets.modeSets; split_ifs <;> simp

lemma modeClauses_length (md : CSMode) : (ConnSets.modeClauses X md).length ≤ X.n ^ 2 := by
  unfold ConnSets.modeClauses ConnSets.coverClauses
  split_ifs
  · simpa using length_edgeList_le X.G
  · simp

lemma S_data (𝓕 : List (Finset (Fin X.n))) (md : CSMode) :
    (ConnSets.data X 𝓕 md).S = 2 * X.n + 𝓕.length + (ConnSets.modeSets X md).length := by
  simp [VEData.S, ComponentRCSPInstance.S, ConnSets.data, VGraph.graphData, ComponentRCSPInstance.n,
    BoolInst.totalWidth]
  ring

/-! ## (ii) -/

lemma prod_ite_pow {α : Type*} (l : List α) (p : α → Bool) (a : ℚ) :
    (l.map fun e => if p e then a else 1).prod = a ^ l.countP p := by
  induction l with
  | nil => simp
  | cons e l ih =>
    simp only [List.map_cons, List.prod_cons, ih, List.countP_cons]
    split_ifs <;> simp [pow_succ] <;> ring
lemma edge_prod (U : Finset (Fin X.n)) (j2 j3 : ℚ) :
    ((ConnSets.edgeCons X j2 j3).map fun c => c.f fun x => decide (x.1 ∈ U)).prod =
      j2 ^ X.eIn U * j3 ^ X.bdry U := by
  unfold ConnSets.edgeCons VGraph.eIn VGraph.bdry
  rw [List.map_map, ← prod_ite_pow, ← prod_ite_pow, ← List.prod_map_mul]
  congr 1
  refine List.map_congr_left fun e _ => ?_
  simp only [Function.comp, bcOf, Finset.mem_insert, Finset.mem_singleton, true_or, or_true,
    dite_true]
  by_cases h1 : e.1 ∈ U <;> by_cases h2 : e.2 ∈ U <;> simp [h1, h2]

lemma singles_iff {n : ℕ} (K U : Finset (Fin n)) :
    (∀ F ∈ singles K, (U ∩ F).Nonempty) ↔ K ⊆ U := by
  unfold singles
  simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  constructor
  · intro h v hv
    obtain ⟨u, hu⟩ := h v hv
    simp only [Finset.mem_inter, Finset.mem_singleton] at hu
    rw [← hu.2]; exact hu.1
  · intro h v hv
    exact ⟨v, by simp [h hv]⟩

lemma length_singles {n : ℕ} (K : Finset (Fin n)) : (singles K).length = K.card := by
  unfold singles
  rw [List.length_map]
  have hnd : ((List.finRange n).filter (· ∈ K)).Nodup := (List.nodup_finRange n).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext v; simp

lemma sum_card_singles {n : ℕ} (K : Finset (Fin n)) : ((singles K).map Finset.card).sum = K.card := by
  have : (singles K).map Finset.card = (singles K).map fun _ => 1 := by
    unfold singles
    rw [List.map_map, List.map_map]
    exact List.map_congr_left fun _ _ => by simp
  rw [this, List.map_const', List.sum_replicate, length_singles, smul_eq_mul, mul_one]

open Classical in
theorem phi_data2 (K : Finset (Fin X.n)) (md : CSMode) (j2 j3 : ℕ) (s : ℤ) :
    (ConnSets.data2 X K md j2 j3).Phi s 0 (fun _ => 1) =
      ∑ U : Finset (Fin X.n), (if (U.card : ℤ) = s ∧ X.Conn U ∧ K ⊆ U ∧ ConnSets.ModeCond X md U
        then (1 : ℚ) else 0) * ((j2 : ℚ) ^ X.eIn U * (j3 : ℚ) ^ X.bdry U) := by
  classical
  unfold VEData.Phi
  rw [Finset.sum_filter]
  refine (sum_bool (n := X.n) _).trans ?_
  refine Finset.sum_congr rfl fun U _ => ?_
  show (if ((((Finset.univ.filter fun v : Fin X.n => decide (v ∈ U) = true)).card : ℤ) = s ∧
      (costOf (fun _ : Fin X.n => 0) (Finset.univ.filter fun v : Fin X.n => decide (v ∈ U) = true) : ℤ)
        = 0 ∧
      (∀ i : Fin 1, (kInd X.G {v : Fin X.n | decide (v ∈ U) = true} : ℤ) = 1) ∧
      ∀ F ∈ singles K ++ ConnSets.modeSets X md,
        ((Finset.univ.filter fun v : Fin X.n => decide (v ∈ U) = true) ∩ F).Nonempty)
    then ((if ∀ c ∈ ConnSets.modeClauses X md, c.holds (fun x => decide (x ∈ U)) then 1 else 0) *
      ((ConnSets.edgeCons X j2 j3).map fun c => c.f fun x => decide (x.1 ∈ U)).prod *
        ([] : List ℚ).prod) else 0) = _
  simp only [filter_decide, setOf_decide, modeClauses_iff, fam_iff, modeCond_iff,
    Fin.forall_fin_one, List.prod_nil, mul_one, edge_prod, singles_iff, costOf,
    Finset.sum_const_zero, Nat.cast_zero, true_and]
  have hk : ((kInd X.G (U : Set (Fin X.n)) : ℤ) = 1) ↔ X.Conn U := by
    rw [VGraph.Conn, ← kInd_eq_one_iff]; omega
  simp only [hk]
  split_ifs <;> first | (exfalso; tauto) | simp

lemma eIn_le (U : Finset (Fin X.n)) : X.eIn U ≤ X.m := List.countP_le_length
lemma bdry_le (U : Finset (Fin X.n)) : X.bdry U ≤ X.m := List.countP_le_length

theorem count2_eq (K : Finset (Fin X.n)) (md : CSMode) (s : ℤ) (i j : ℕ) :
    (ConnSets.count2 X K md s i j : ℚ) =
      ∑ j2 ∈ Finset.Icc 1 (X.m + 1), ∑ j3 ∈ Finset.Icc 1 (X.m + 1),
        nu X.m i j2 * nu X.m j j3 * (ConnSets.data2 X K md j2 j3).Phi s 0 (fun _ => 1) := by
  classical
  simp_rw [phi_data2]
  rw [interp2 _ _ (fun U => X.eIn U) (fun U => X.bdry U) X.m i j (fun U _ => eIn_le X U)
    (fun U _ => bdry_le X U)]
  unfold ConnSets.count2
  rw [Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun U _ => ?_
  split_ifs <;> first | rfl | (exfalso; tauto) | simp_all

lemma sum_nbhd : ∑ v, (X.nbhd v).card = 2 * X.m := by
  classical
  have h1 : ∀ v, (X.nbhd v).card = X.G.degree v := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
    rfl
  simp_rw [h1]
  rw [SimpleGraph.sum_degrees_eq_twice_card_edges, VGraph.m, length_edgeList,
    Set.ncard_eq_toFinset_card']
  rfl
lemma sum_closedNbhd : ∑ v, (X.closedNbhd v).card ≤ X.n + 2 * X.m := by
  rw [← sum_nbhd]
  calc ∑ v, (X.closedNbhd v).card ≤ ∑ v, ((X.nbhd v).card + 1) :=
        Finset.sum_le_sum fun v _ => Finset.card_insert_le _ _
    _ = _ := by rw [Finset.sum_add_distrib]; simp; ring

lemma scope_edgeCons (j2 j3 : ℚ) : ∀ c ∈ ConnSets.edgeCons X j2 j3, c.scope.card = 2 := by
  intro c hc
  unfold ConnSets.edgeCons at hc
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hc
  have := ((mem_edgeList X.G e).1 he).1
  simp [bcOf, Finset.card_pair this.ne]

lemma width_edgeCons (j2 j3 : ℚ) :
    ((ConnSets.edgeCons X j2 j3).map fun c => c.scope.card).sum = 2 * X.m := by
  rw [List.map_congr_left (scope_edgeCons X j2 j3), List.map_const', List.sum_replicate]
  simp [ConnSets.edgeCons, VGraph.m, mul_comm]

lemma width_edgeCons_real (j2 j3 : ℚ) :
    ((ConnSets.edgeCons X j2 j3).map fun c => (c.scope.card : ℝ)).sum = 2 * X.m := by
  have := congrArg (fun z : ℕ => (z : ℝ)) (width_edgeCons X j2 j3)
  push_cast at this
  rw [← this, List.map_map]; rfl

lemma S_data2 (K : Finset (Fin X.n)) (md : CSMode) (j2 j3 : ℕ) :
    (ConnSets.data2 X K md j2 j3).S = 2 * X.n + 2 * X.m + K.card + (ConnSets.modeSets X md).length := by
  have hw := width_edgeCons X j2 j3
  simp only [VEData.S, ComponentRCSPInstance.S, ConnSets.data2, VGraph.graphData, ComponentRCSPInstance.n,
    BoolInst.totalWidth, List.length_append, length_singles, Finset.univ_unique,
    Finset.sum_singleton] at hw ⊢
  omega

lemma m_data2 (K : Finset (Fin X.n)) (md : CSMode) (j2 j3 : ℕ) :
    (ConnSets.data2 X K md j2 j3).Dk.D.m = X.m := by
  simp [ComponentRCSPInstance.m, ConnSets.data2, VGraph.graphData, VGraph.m, length_edgeList]

lemma mode_extra (md : CSMode) :
    (ConnSets.modeSets X md).length + ((ConnSets.modeSets X md).map Finset.card).sum +
      (ConnSets.modeClauses X md).length ≤ 2 * X.n + 2 * X.m := by
  have h := sum_closedNbhd X
  unfold ConnSets.modeSets ConnSets.modeClauses ConnSets.coverClauses
  have hs : ((List.finRange X.n).map fun v => (X.closedNbhd v).card).sum =
      ∑ v, (X.closedNbhd v).card := (Fin.sum_univ_def _).symm
  cases md
  · simp
  · simp only [if_true, if_neg (show CSMode.dom ≠ CSMode.cover by decide), List.length_map,
      List.length_finRange, List.map_map, List.length_nil, add_zero, Function.comp_def]
    omega
  · simp only [if_true, if_neg (show CSMode.cover ≠ CSMode.dom by decide), List.length_map,
      List.length_nil, List.map_nil, List.sum_nil, zero_add]
    unfold VGraph.m; omega

lemma ratBits_edgeCons (j2 j3 : ℕ) (h2 : j2 ≤ X.m + 1) (h3 : j3 ≤ X.m + 1) :
    ∀ c ∈ ConnSets.edgeCons X (j2 : ℚ) (j3 : ℚ), ∀ b, ratBits (c.f b) ≤ X.m + 3 := by
  intro c hc b
  unfold ConnSets.edgeCons at hc
  obtain ⟨e, -, rfl⟩ := List.mem_map.1 hc
  have key : ∀ (P Q : Prop) [Decidable P] [Decidable Q],
      ratBits (if P then (j2 : ℚ) else if Q then (j3 : ℚ) else 1) ≤ X.m + 3 := by
    intro P Q _ _
    split_ifs
    · exact (ratBits_nat_le j2).trans (by omega)
    · exact (ratBits_nat_le j3).trans (by omega)
    · rw [ratBits_one]; omega
  exact key _ _

lemma cons_len (j2 j3 : ℕ) (h2 : j2 ≤ X.m + 1) (h3 : j3 ≤ X.m + 1) :
    ((ConnSets.edgeCons X (j2 : ℚ) (j3 : ℚ)).map boolConsLen).sum ≤
      X.m * (2 * (X.n + 1) + 4 * (X.m + 3)) := by
  have h := List.sum_le_length_nsmul ((ConnSets.edgeCons X (j2 : ℚ) (j3 : ℚ)).map boolConsLen)
    (2 * (X.n + 1) + 4 * (X.m + 3)) (by
      intro x hx
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
      refine (boolConsLen_le c _ (ratBits_edgeCons X j2 j3 h2 h3 c hc)).trans ?_
      rw [scope_edgeCons X _ _ c hc]
      have := size_le_self X.n
      omega)
  simpa [ConnSets.edgeCons, VGraph.m] using h

end PaperII.Batch3.ConnSetsProof

namespace PaperII.Batch3

open ConnSetsProof ConnCommon in
theorem corConnectedSetsIR : CorConnectedSetsIR := by
  intro C _
  refine ⟨0 + C + 3 + (0 + 23), fun X 𝓕 md hκ => ⟨fun s h _ => phi_data X 𝓕 md s h, rfl, rfl, ?_,
    fun hn => ?_⟩⟩
  · rw [S_data]; have := modeSets_length X md; omega
  · have hS := S_data X 𝓕 md
    have hnS : X.n ≤ (ConnSets.data X 𝓕 md).S := by omega
    have har : (ConnSets.data X 𝓕 md).Dk.D.Arity 1 := fun c hc => by
      exact absurd hc List.not_mem_nil
    refine ⟨le_rfl, har, fun a b h => h, fun v => (hκ v).trans (Nat.pow_le_pow_left hnS C), ?_⟩
    refine encLen_le _ 0 0 C (by omega) (by simp [ConnSets.data, VGraph.graphData]) ?_
      (by show 1 ≤ _; omega) hnS (fun v => (hκ v).trans (Nat.pow_le_pow_left hnS C))
    exact (modeClauses_length X md).trans (Nat.pow_le_pow_left hnS 2)

open ConnSetsProof ConnCommon PaperII.VEWide PaperII.Batch2 PaperII.Batch1 in
theorem corConnectedSetsIIR : CorConnectedSetsIIR := by
  refine ⟨2 + 1 + 3 + (13 + 23), fun X K md => ⟨fun s i j _ => count2_eq X K md s i j,
    fun j2 j3 _ h2 _ h3 => ?_⟩⟩
  have hS := S_data2 X K md j2 j3
  have hK : K.card ≤ X.n := (Finset.card_le_univ K).trans (by simp)
  have hms := modeSets_length X md
  have hex := mode_extra X md
  have hX : (ofVE (ConnSets.data2 X K md j2 j3)).XVeeExact := fun x => Or.inl ⟨0, x, rfl⟩
  have henc : 1 ≤ X.n → (ConnSets.data2 X K md j2 j3).encLen ≤
      (ConnSets.data2 X K md j2 j3).S ^ (2 + 1 + 3 + (13 + 23)) := by
    intro hn
    set S := (ConnSets.data2 X K md j2 j3).S
    have hcl := cons_len X j2 j3 h2 h3
    refine encLen_le _ 13 2 1 (by omega) ?_ ?_ (by show 1 ≤ S; omega) (by show X.n ≤ S; omega)
      (fun v => Nat.zero_le _)
    · show ((ConnSets.edgeCons X (j2 : ℚ) (j3 : ℚ)).map boolConsLen).sum + 0 ≤ 13 * S ^ 2
      have h1 : X.m * (2 * (X.n + 1) + 4 * (X.m + 3)) ≤ S * (8 * S) := by
        apply Nat.mul_le_mul <;> omega
      nlinarith
    · show (ConnSets.modeClauses X md).length ≤ S ^ 2
      have : S ≤ S ^ 2 := by nlinarith
      omega
  refine ⟨rfl, by omega, ?_, fun hn => ⟨le_rfl, ?_, fun a b h => h, fun _ => Nat.zero_le _,
    henc hn⟩, hX, ?_, ?_, ?_, fun hn => ?_⟩
  · simp only [VEData.S', m_data2, hS]
    show _ + (ConnSets.modeClauses X md).length +
      ((singles K ++ ConnSets.modeSets X md).map Finset.card).sum + X.m ≤ _
    rw [List.map_append, List.sum_append, sum_card_singles]
    omega
  · intro c hc
    exact le_of_eq (scope_edgeCons X _ _ c hc)
  · rw [S_ofVE]
    simp only [ConnSets.data2, VGraph.graphData, ComponentRCSPInstance.n, List.length_append,
      length_singles, Finset.univ_unique, Finset.sum_singleton]
    omega
  · rw [L_ofVE]
    show (((ConnSets.edgeCons X (j2 : ℚ) (j3 : ℚ)) ++ []).map fun c : BoolConstraint X.n ℚ => (c.scope.card : ℝ)).sum = _
    rw [List.append_nil, width_edgeCons_real]
  · refine Bw_ofVE_le _ 2 fun c hc => ?_
    exact le_of_eq (scope_edgeCons X _ _ c ((List.mem_append.1 hc).elim id
      (fun h => absurd h List.not_mem_nil)))
  · exact ofVE_ok _ 1 _ le_rfl hX (fun a b h => h) (fun _ => Nat.zero_le _) (henc hn)

end PaperII.Batch3

#print axioms PaperII.Batch3.corConnectedSetsIR
#print axioms PaperII.Batch3.corConnectedSetsIIR
