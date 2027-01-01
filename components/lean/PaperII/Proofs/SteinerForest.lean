/-
Proof of `thm:steiner-forest`, reduction form (`PaperII.Batch3.ThmSteinerForestR`). Does not depend
on `TandonHyp`.

* `kInd_sup_eq_iff`: for `U ⊇ T`, `k(G_P[U]) = k(G[U])` iff every pair of `P` lies in one component of
  `G[U]` (adding edges merges components; the map of components is a bijection exactly when no two
  are merged).
* `forest_*`: the greedy spanning forest `D'` (`forestOf`) is a sublist of `D` with at most `n` pairs
  whose equivalence closure contains every pair of `D` (invariants of the labelling).
-/
import PaperII.Proofs.ConnectedSets

namespace PaperII.Batch3.SteinerForestProof

open PaperII PaperII.Batch1 PaperII.Batch2 PaperII.Batch3.ConnCommon

/-! ## Adding edges merges components -/

section merge

variable {V : Type} [Finite V] (H H' : SimpleGraph V) (hle : H ≤ H') (U : Set V)
include hle

lemma induce_le : H.induce U ≤ H'.induce U := fun _ _ h => hle h

/-- The map of components. -/
def ccMap : (H.induce U).ConnectedComponent → (H'.induce U).ConnectedComponent :=
  SimpleGraph.ConnectedComponent.map (SimpleGraph.Hom.ofLE (induce_le H H' hle U))

lemma ccMap_mk (u : U) : ccMap H H' hle U ((H.induce U).connectedComponentMk u) =
    (H'.induce U).connectedComponentMk u := by
  simp [ccMap, SimpleGraph.ConnectedComponent.map_mk]

lemma ccMap_surj : Function.Surjective (ccMap H H' hle U) := by
  intro c
  induction c using SimpleGraph.ConnectedComponent.ind with
  | h v => exact ⟨_, ccMap_mk H H' hle U v⟩

lemma kInd_le_of_le : kInd H' U ≤ kInd H U :=
  Nat.card_le_card_of_surjective _ (ccMap_surj H H' hle U)

lemma kInd_eq_iff : kInd H' U = kInd H U ↔
    ∀ u v : U, (H'.induce U).Reachable u v → (H.induce U).Reachable u v := by
  constructor
  · intro h u v huv
    have hb := (ccMap_surj H H' hle U).bijective_of_nat_card_le (by unfold kInd at h; omega)
    have : (H.induce U).connectedComponentMk u = (H.induce U).connectedComponentMk v := by
      apply hb.1
      rw [ccMap_mk, ccMap_mk]
      exact SimpleGraph.ConnectedComponent.sound huv
    exact SimpleGraph.ConnectedComponent.exact this
  · intro h
    have hinj : Function.Injective (ccMap H H' hle U) := by
      intro c1 c2 hc
      induction c1 using SimpleGraph.ConnectedComponent.ind with
      | h u =>
        induction c2 using SimpleGraph.ConnectedComponent.ind with
        | h v =>
          rw [ccMap_mk, ccMap_mk] at hc
          exact SimpleGraph.ConnectedComponent.sound (h u v (SimpleGraph.ConnectedComponent.exact hc))
    unfold kInd
    exact (Nat.card_eq_of_bijective _ ⟨hinj, ccMap_surj H H' hle U⟩).symm

end merge

/-- Walks of `(H ⊔ fromRel Q)[U]` give walks of `H[U]` when the pairs of `Q` in `U` are joined in
`H[U]`. -/
lemma reach_sup {V : Type} (H : SimpleGraph V) (Q : V → V → Prop) (U : Set V)
    (hQ : ∀ a b (ha : a ∈ U) (hb : b ∈ U), Q a b → (H.induce U).Reachable ⟨a, ha⟩ ⟨b, hb⟩)
    (u v : U) (h : ((H ⊔ SimpleGraph.fromRel Q).induce U).Reachable u v) :
    (H.induce U).Reachable u v := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | @cons a b c hab _ ih =>
    refine SimpleGraph.Reachable.trans ?_ ih
    rw [SimpleGraph.induce_adj, SimpleGraph.sup_adj, SimpleGraph.fromRel_adj] at hab
    rcases hab with h | ⟨-, h | h⟩
    · exact (show (H.induce U).Adj a b from h).reachable
    · exact hQ _ _ a.2 b.2 h
    · exact (hQ _ _ b.2 a.2 h).symm

/-! ## The greedy spanning forest -/

section forest

variable (X : VGraph)

abbrev St := (Fin X.n → Fin X.n) × List (Fin X.n × Fin X.n)

/-- The pairs kept so far generate the relation "same label". -/
def Gen (st : St X) (u v : Fin X.n) : Prop := Relation.EqvGen (fun a b => (a, b) ∈ st.2) u v

/-- The invariant. -/
def Inv (D : List (Fin X.n × Fin X.n)) (st : St X) : Prop :=
  (∀ u v, st.1 u = st.1 v → Gen X st u v) ∧
    st.2.length + (Finset.univ.image st.1).card ≤ X.n ∧ ∀ p ∈ st.2, p ∈ D

lemma step_pres (st : St X) (p : Fin X.n × Fin X.n) {a b : Fin X.n} (h : st.1 a = st.1 b) :
    (Steiner.forestStep X st p).1 a = (Steiner.forestStep X st p).1 b := by
  unfold Steiner.forestStep
  split_ifs
  · exact h
  · simp only [h]

lemma step_eq (st : St X) (p : Fin X.n × Fin X.n) :
    (Steiner.forestStep X st p).1 p.1 = (Steiner.forestStep X st p).1 p.2 := by
  unfold Steiner.forestStep
  split_ifs with h
  · exact h
  · simp [h]

lemma step_inv (D : List (Fin X.n × Fin X.n)) (st : St X) (p : Fin X.n × Fin X.n) (hp : p ∈ D)
    (hI : Inv X D st) : Inv X D (Steiner.forestStep X st p) := by
  obtain ⟨h1, h2, h3⟩ := hI
  unfold Steiner.forestStep
  split_ifs with hp12
  · exact ⟨h1, h2, h3⟩
  · refine ⟨?_, ?_, ?_⟩
    · have hmono : ∀ u v, Gen X st u v →
          Gen X (fun w => if st.1 w = st.1 p.2 then st.1 p.1 else st.1 w, st.2 ++ [p]) u v :=
        fun u v h => Relation.EqvGen.mono (fun a b hab => List.mem_append_left _ hab) _ _ h
      have hp : Gen X (fun w => if st.1 w = st.1 p.2 then st.1 p.1 else st.1 w, st.2 ++ [p]) p.1 p.2 :=
        Relation.EqvGen.rel _ _ (List.mem_append_right _ (List.mem_singleton_self _))
      intro u v huv
      simp only at huv
      by_cases hu : st.1 u = st.1 p.2 <;> by_cases hv : st.1 v = st.1 p.2 <;>
        simp only [hu, hv, if_true, if_false] at huv
      · exact hmono _ _ (h1 u v (hu.trans hv.symm))
      · -- u ~ p.2 ~ p.1 ~ v
        exact Relation.EqvGen.trans _ _ _ (hmono _ _ (h1 _ _ hu))
          (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hp) (hmono _ _ (h1 _ _ huv)))
      · exact Relation.EqvGen.trans _ _ _ (hmono _ _ (h1 _ _ huv))
          (Relation.EqvGen.trans _ _ _ hp (hmono _ _ (h1 _ _ hv.symm)))
      · exact hmono _ _ (h1 u v huv)
    · simp only [List.length_append, List.length_singleton]
      have hsub : Finset.univ.image (fun w => if st.1 w = st.1 p.2 then st.1 p.1 else st.1 w) ⊆
          (Finset.univ.image st.1).erase (st.1 p.2) := by
        intro x hx
        simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx
        obtain ⟨w, rfl⟩ := hx
        rw [Finset.mem_erase]
        split_ifs with hw
        · exact ⟨hp12, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
        · exact ⟨hw, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _))] at this
      have hpos : 0 < (Finset.univ.image st.1).card :=
        Finset.card_pos.2 ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ p.2)⟩
      omega
    · intro q hq
      rcases List.mem_append.1 hq with hq | hq
      · exact h3 q hq
      · rw [List.mem_singleton.1 hq]; exact hp

lemma foldl_inv (D : List (Fin X.n × Fin X.n)) (L : List (Fin X.n × Fin X.n)) (hL : ∀ p ∈ L, p ∈ D)
    (st : St X) (hI : Inv X D st) : Inv X D (L.foldl (Steiner.forestStep X) st) := by
  induction L generalizing st with
  | nil => exact hI
  | cons q L ih =>
    exact ih (fun p hp => hL p (List.mem_cons_of_mem _ hp)) _
      (step_inv X D st q (hL q List.mem_cons_self) hI)

lemma foldl_pres (L : List (Fin X.n × Fin X.n)) (st : St X) {a b : Fin X.n} (h : st.1 a = st.1 b) :
    (L.foldl (Steiner.forestStep X) st).1 a = (L.foldl (Steiner.forestStep X) st).1 b := by
  induction L generalizing st with
  | nil => exact h
  | cons q L ih => exact ih _ (step_pres X st q h)

lemma foldl_eq (L : List (Fin X.n × Fin X.n)) (st : St X) (p : Fin X.n × Fin X.n) (hp : p ∈ L) :
    (L.foldl (Steiner.forestStep X) st).1 p.1 = (L.foldl (Steiner.forestStep X) st).1 p.2 := by
  induction L generalizing st with
  | nil => cases hp
  | cons q L ih =>
    rcases List.mem_cons.1 hp with rfl | hp
    · exact foldl_pres X L _ (step_eq X st p)
    · exact ih _ hp

lemma inv_init (D : List (Fin X.n × Fin X.n)) : Inv X D (id, []) := by
  refine ⟨fun u v h => ?_, ?_, fun p hp => by cases hp⟩
  · simp only [id] at h; rw [h]; exact Relation.EqvGen.refl _
  · simp only [List.length_nil, zero_add]
    exact (Finset.card_le_univ _).trans (by simp)

lemma inv_forest (D : List (Fin X.n × Fin X.n)) :
    Inv X D (D.foldl (Steiner.forestStep X) (id, [])) :=
  foldl_inv X D D (fun _ h => h) _ (inv_init X D)

lemma forest_sub (D : List (Fin X.n × Fin X.n)) : ∀ p ∈ Steiner.forestOf X D, p ∈ D :=
  (inv_forest X D).2.2

lemma forest_length (D : List (Fin X.n × Fin X.n)) : (Steiner.forestOf X D).length ≤ X.n := by
  have := (inv_forest X D).2.1
  unfold Steiner.forestOf; omega

/-- Every pair of `D` lies in the equivalence closure of the forest. -/
lemma forest_gen (D : List (Fin X.n × Fin X.n)) (p : Fin X.n × Fin X.n) (hp : p ∈ D) :
    Relation.EqvGen (fun a b => (a, b) ∈ Steiner.forestOf X D) p.1 p.2 :=
  (inv_forest X D).1 _ _ (foldl_eq X D _ p hp)

end forest

/-! ## The component count of `G_P` -/

section count

variable (X : VGraph)

lemma mem_terminals (D : List (Fin X.n × Fin X.n)) (p : Fin X.n × Fin X.n) (hp : p ∈ D) :
    p.1 ∈ Steiner.terminals X D ∧ p.2 ∈ Steiner.terminals X D := by
  unfold Steiner.terminals
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨⟨p, hp, Or.inl rfl⟩, ⟨p, hp, Or.inr rfl⟩⟩

lemma connects_terminals (D : List (Fin X.n × Fin X.n)) (U : Finset (Fin X.n))
    (h : Steiner.Connects X D U) : Steiner.terminals X D ⊆ U := by
  intro v hv
  unfold Steiner.terminals at hv
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
  obtain ⟨p, hp, h1 | h2⟩ := hv
  · obtain ⟨h1', -, -⟩ := h p hp; rwa [← h1]
  · obtain ⟨-, h2', -⟩ := h p hp; rwa [← h2]

/-- The relation "joined in `G[U]`". -/
def R (U : Finset (Fin X.n)) (u v : Fin X.n) : Prop :=
  ∃ (hu : u ∈ U) (hv : v ∈ U), (X.G.induce (U : Set (Fin X.n))).Reachable ⟨u, hu⟩ ⟨v, hv⟩

lemma kInd_P_iff (D P : List (Fin X.n × Fin X.n)) (hPD : ∀ p ∈ P, p ∈ D) (U : Finset (Fin X.n))
    (hT : Steiner.terminals X D ⊆ U) :
    kInd (X.G ⊔ Steiner.pairGraph X P) (U : Set (Fin X.n)) = kInd X.G (U : Set (Fin X.n)) ↔
      ∀ p ∈ P, R X U p.1 p.2 := by
  rw [kInd_eq_iff X.G _ le_sup_left]
  constructor
  · intro h p hp
    obtain ⟨h1, h2⟩ := mem_terminals X D p (hPD p hp)
    refine ⟨hT h1, hT h2, ?_⟩
    by_cases h12 : p.1 = p.2
    · have : (⟨p.1, hT h1⟩ : (U : Set (Fin X.n))) = ⟨p.2, hT h2⟩ := Subtype.ext h12
      rw [this]
    · apply h
      refine SimpleGraph.Adj.reachable ?_
      rw [SimpleGraph.induce_adj, SimpleGraph.sup_adj]
      right
      exact (SimpleGraph.fromRel_adj _ _ _).2 ⟨h12, Or.inl hp⟩
  · intro h u v huv
    refine reach_sup X.G (fun a b => (a, b) ∈ P) _ (fun a b ha hb hab => ?_) u v huv
    obtain ⟨_, _, hr⟩ := h (a, b) hab
    exact hr

lemma R_forest_iff (D : List (Fin X.n × Fin X.n)) (U : Finset (Fin X.n))
    (hT : Steiner.terminals X D ⊆ U) :
    (∀ p ∈ Steiner.forestOf X D, R X U p.1 p.2) ↔ ∀ p ∈ D, R X U p.1 p.2 := by
  constructor
  · intro h p hp
    have hg := forest_gen X D p hp
    have key : ∀ a b, Relation.EqvGen (fun a b => (a, b) ∈ Steiner.forestOf X D) a b →
        a = b ∨ R X U a b := by
      intro a b hab
      induction hab with
      | rel x y hxy => exact Or.inr (h _ hxy)
      | refl x => exact Or.inl rfl
      | symm x y _ ih =>
        rcases ih with rfl | ⟨hx, hy, hr⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hy, hx, hr.symm⟩
      | trans x y z _ _ ih1 ih2 =>
        rcases ih1 with rfl | ⟨hx, hy, hr1⟩
        · exact ih2
        · rcases ih2 with rfl | ⟨hy', hz, hr2⟩
          · exact Or.inr ⟨hx, hy, hr1⟩
          · exact Or.inr ⟨hx, hz, hr1.trans hr2⟩
    rcases key _ _ hg with h12 | hr
    · have h1 := hT (mem_terminals X D p hp).1
      refine ⟨h1, h12 ▸ h1, ?_⟩
      have : (⟨p.1, h1⟩ : (U : Set (Fin X.n))) = ⟨p.2, h12 ▸ h1⟩ := Subtype.ext h12
      rw [this]
    · exact hr
  · intro h p hp
    exact h p (forest_sub X D p hp)

lemma kInd_iff (D P : List (Fin X.n × Fin X.n)) (hP : P ∈ [D, Steiner.forestOf X D])
    (U : Finset (Fin X.n)) (hT : Steiner.terminals X D ⊆ U) :
    kInd (X.G ⊔ Steiner.pairGraph X P) (U : Set (Fin X.n)) = kInd X.G (U : Set (Fin X.n)) ↔
      Steiner.Connects X D U := by
  have hc : Steiner.Connects X D U ↔ ∀ p ∈ D, R X U p.1 p.2 := Iff.rfl
  rw [hc]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl
  · exact kInd_P_iff X P P (fun _ h => h) U hT
  · rw [kInd_P_iff X D _ (forest_sub X D) U hT]
    exact R_forest_iff X D U hT

end count

/-! ## `Φ` of the instance -/

section phi

variable (X : VGraph)

open Classical in
lemma phi_data (D P : List (Fin X.n × Fin X.n)) (s h : ℤ) (a : ℕ) :
    (Steiner.data X D P).Phi s h ![(a : ℤ), a] =
      ∑ U : Finset (Fin X.n), if (U.card : ℤ) = s ∧ (costOf X.κ U : ℤ) = h ∧
        (kInd X.G (U : Set (Fin X.n)) = a ∧
          kInd (X.G ⊔ Steiner.pairGraph X P) (U : Set (Fin X.n)) = a) ∧
        Steiner.terminals X D ⊆ U then (1 : ℚ) else 0 := by
  unfold VEData.Phi
  rw [Finset.sum_filter]
  refine (sum_bool (n := X.n) _).trans ?_
  refine Finset.sum_congr rfl fun U _ => ?_
  show (if ((((Finset.univ.filter fun v : Fin X.n => decide (v ∈ U) = true)).card : ℤ) = s ∧
      (costOf X.κ (Finset.univ.filter fun v : Fin X.n => decide (v ∈ U) = true) : ℤ) = h ∧
      (∀ i : Fin 2, (kInd (if i = 0 then X.G else X.G ⊔ Steiner.pairGraph X P)
        {v : Fin X.n | decide (v ∈ U) = true} : ℤ) = ![(a : ℤ), a] i) ∧
      ∀ F ∈ singles (Steiner.terminals X D),
        ((Finset.univ.filter fun v : Fin X.n => decide (v ∈ U) = true) ∩ F).Nonempty)
    then ((if ∀ c ∈ ([] : List (Clause X.n)), c.holds (fun x => decide (x ∈ U)) then 1 else 0) *
      ([] : List ℚ).prod * ([] : List ℚ).prod) else 0) = _
  simp only [filter_decide, setOf_decide, Fin.forall_fin_two, ConnSetsProof.singles_iff,
    List.prod_nil, mul_one, List.not_mem_nil, false_imp_iff, imp_true_iff, if_true,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  simp only [show ((1 : Fin 2) = 0) = False from by decide, if_false, Nat.cast_inj]

end phi

section main

variable (X : VGraph)

theorem count_eq (D P : List (Fin X.n × Fin X.n)) (hP : P ∈ [D, Steiner.forestOf X D]) (h : ℤ) :
    (Steiner.count X D h : ℚ) = ∑ s ∈ Finset.range (X.n + 1), ∑ a ∈ Finset.range (X.n + 1),
      (Steiner.data X D P).Phi s h ![(a : ℤ), a] := by
  classical
  simp_rw [phi_data]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := Finset.range (X.n + 1)) (t := Finset.univ)]
  unfold Steiner.count
  rw [Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun U _ => ?_
  have hU : U.card < X.n + 1 := Nat.lt_succ_of_le ((Finset.card_le_univ U).trans (by simp))
  have hk : kInd X.G (U : Set (Fin X.n)) < X.n + 1 :=
    Nat.lt_succ_of_le ((kInd_le_card X.G _).trans (by simp))
  rw [Finset.sum_eq_single_of_mem (kInd X.G (U : Set (Fin X.n))) (Finset.mem_range.2 hk)]
  · rw [Finset.sum_eq_single_of_mem U.card (Finset.mem_range.2 hU)]
    · by_cases hT : Steiner.terminals X D ⊆ U
      · have := kInd_iff X D P hP U hT
        by_cases hc : Steiner.Connects X D U
        · simp [hT, hc, this.2 hc]
        · have h2 : ¬ kInd (X.G ⊔ Steiner.pairGraph X P) (U : Set (Fin X.n)) =
              kInd X.G (U : Set (Fin X.n)) := fun h => hc (this.1 h)
          simp [hT, hc, h2]
      · have hc : ¬ Steiner.Connects X D U := fun h => hT (connects_terminals X D U h)
        simp [hT, hc]
    · intro s _ hs
      rw [if_neg]
      rintro ⟨h1, -⟩
      exact hs (by exact_mod_cast h1.symm)
  · intro a _ ha
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [if_neg]
    rintro ⟨-, -, ⟨h1, -⟩, -⟩
    exact ha h1.symm

end main

section sizes

variable (X : VGraph)

lemma S_data (D P : List (Fin X.n × Fin X.n)) :
    (Steiner.data X D P).S = 3 * X.n + (Steiner.terminals X D).card := by
  simp only [VEData.S, ComponentRCSPInstance.S, Steiner.data, ComponentRCSPInstance.n, BoolInst.totalWidth,
    List.map_nil, List.sum_nil, ConnSetsProof.length_singles, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]
  ring

lemma terminals_le (D : List (Fin X.n × Fin X.n)) : (Steiner.terminals X D).card ≤ X.n :=
  (Finset.card_le_univ _).trans (by simp)

lemma ncard_pairGraph (P : List (Fin X.n × Fin X.n)) :
    (Steiner.pairGraph X P).edgeSet.ncard ≤ P.length := by
  classical
  have hsub : (Steiner.pairGraph X P).edgeSet ⊆ ↑((P.map fun p => s(p.1, p.2)).toFinset) := by
    intro e he
    induction e using Sym2.ind with
    | h a b =>
      rw [SimpleGraph.mem_edgeSet, Steiner.pairGraph, SimpleGraph.fromRel_adj] at he
      simp only [List.coe_toFinset, List.mem_map, Set.mem_setOf_eq]
      rcases he.2 with h | h
      · exact ⟨(a, b), h, rfl⟩
      · exact ⟨(b, a), h, Sym2.eq_swap⟩
  calc _ ≤ ((P.map fun p => s(p.1, p.2)).toFinset : Set (Sym2 (Fin X.n))).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (P.map fun p => s(p.1, p.2)).toFinset.card := Set.ncard_coe_finset _
    _ ≤ (P.map fun p => s(p.1, p.2)).length := List.toFinset_card_le _
    _ = P.length := List.length_map _

lemma m_data (D P : List (Fin X.n × Fin X.n)) :
    (Steiner.data X D P).Dk.D.m ≤ 2 * X.m + P.length := by
  have h1 : (Steiner.data X D P).Dk.D.m = X.G.edgeSet.ncard +
      (X.G ⊔ Steiner.pairGraph X P).edgeSet.ncard := by
    simp [ComponentRCSPInstance.m, Steiner.data, Fin.sum_univ_two]
  have h2 : X.m = X.G.edgeSet.ncard := length_edgeList X.G
  have h3 := Set.ncard_union_le X.G.edgeSet (Steiner.pairGraph X P).edgeSet
  rw [← SimpleGraph.edgeSet_sup] at h3
  have := ncard_pairGraph X P
  omega

lemma veok (C : ℕ) (D P : List (Fin X.n × Fin X.n)) (hκ : CostsBounded X.κ X.n C) (hn : 1 ≤ X.n) :
    VEOk 1 C (0 + C + 3 + (0 + 23)) (Steiner.data X D P) := by
  have hS := S_data X D P
  have hnS : X.n ≤ (Steiner.data X D P).S := by omega
  have har : (Steiner.data X D P).Dk.D.Arity 1 := fun c hc => absurd hc List.not_mem_nil
  refine ⟨by norm_num, har, fun a b h => h, fun v => (hκ v).trans (Nat.pow_le_pow_left hnS C), ?_⟩
  refine encLen_le _ 0 0 C (by omega) (by simp [Steiner.data]) (by simp [Steiner.data])
    (by show 2 ≤ _; omega) hnS (fun v => (hκ v).trans (Nat.pow_le_pow_left hnS C))

end sizes

end PaperII.Batch3.SteinerForestProof

namespace PaperII.Batch3

open SteinerForestProof ConnCommon in
theorem thmSteinerForestR : ThmSteinerForestR := by
  intro C _
  refine ⟨0 + C + 3 + (0 + 23), fun X D hκ => ⟨fun P hP h => count_eq X D P hP h, ?_, ?_, ?_, ?_,
    fun hn => ⟨veok X C D D hκ hn, veok X C D _ hκ hn⟩⟩⟩
  · rw [S_data]; have := terminals_le X D; omega
  · rw [S_data]; have := terminals_le X D; omega
  · have := m_data X D (Steiner.forestOf X D)
    have := forest_length X D
    omega
  · have hm := m_data X D (Steiner.forestOf X D)
    have hl := forest_length X D
    have hT := terminals_le X D
    have hS := S_data X D (Steiner.forestOf X D)
    have hF : ((Steiner.data X D (Steiner.forestOf X D)).F.map Finset.card).sum =
        (Steiner.terminals X D).card := ConnSetsProof.sum_card_singles _
    have hc : (Steiner.data X D (Steiner.forestOf X D)).Dk.D.clauses.length = 0 := rfl
    unfold Batch2.VEData.S'
    omega

end PaperII.Batch3

#print axioms PaperII.Batch3.thmSteinerForestR
