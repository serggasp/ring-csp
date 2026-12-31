/-
Paper II, `prop:dense` and the identities it uses: proofs of `PaperII.Batch2.PropDensePottsM`,
`PaperII.Batch2.PropDenseTutteM` and `PaperII.Batch2.PropDenseR`. Do not depend on `TandonHyp`.

* Colourings (`card_const_colourings`): the maps `σ : V → [q]` that are constant on every edge of
  `A` correspond to the maps from the components of `(V, A)` to `[q]`; there are `q^{k(A)}`.
  (Proved here under its own name; the parallel components prover has a related lemma.)
* Potts: expand `Π_e (1 + b 1[σ_u = σ_v]) = Σ_A b^{|A|} 1[σ constant on A]` and count.
* Tutte: termwise, using `k(E) ≤ k(A)` and `n ≤ |A| + k(A)` (every component of a graph with `c`
  vertices has at least `c - 1` edges).
-/
import PaperII.Spec.Batch2

namespace PaperII.Batch2.Proofs.Dense

open PaperII PaperII.Batch1 PaperII.Batch2 Finset

section Graph

variable {V : Type} (G : SimpleGraph V)

/-- A map constant on edges is constant on components. -/
lemma eq_of_reachable {β : Type} (σ : V → β) (hσ : ∀ u v, G.Adj u v → σ u = σ v) {u v : V}
    (p : G.Walk u v) : σ u = σ v := by
  induction p with
  | nil => rfl
  | cons h _ ih => exact (hσ _ _ h).trans ih

/-- Maps constant on edges are the maps on components. -/
def constEquiv (β : Type) :
    {σ : V → β // ∀ u v, G.Adj u v → σ u = σ v} ≃ (G.ConnectedComponent → β) where
  toFun σ := SimpleGraph.ConnectedComponent.lift σ.1 fun _ _ p _ => eq_of_reachable G σ.1 σ.2 p
  invFun g := ⟨fun v => g (G.connectedComponentMk v), fun _ _ h =>
    congrArg g (SimpleGraph.ConnectedComponent.sound h.reachable)⟩
  left_inv σ := rfl
  right_inv g := by
    funext c
    induction c using SimpleGraph.ConnectedComponent.ind with
    | h v => rfl

lemma card_le_edges_add_comps [Finite V] :
    Nat.card V ≤ G.edgeSet.ncard + Nat.card G.ConnectedComponent := by
  have := Fintype.ofFinite G.ConnectedComponent
  rw [← G.sum_connectedComponent_ncard_edgeSet, ← G.sum_connectedComponent_ncard_supp,
    ← Fintype.card_eq_nat_card, Fintype.card_eq_sum_ones, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun c _ => ?_
  rw [SimpleGraph.ConnectedComponent.ncard_supp]
  have := c.connected_toSimpleGraph.card_vert_le_card_edgeSet_add_one
  rwa [Nat.card_coe_set_eq] at this

end Graph

namespace MG

variable {n : ℕ} (G : Multigraph n)

lemma spanning_adj (A : Finset (Fin G.m)) (u v : Fin n) :
    (G.spanning A).Adj u v ↔ u ≠ v ∧ ((∃ e ∈ A, G.edges.get e = (u, v)) ∨
      ∃ e ∈ A, G.edges.get e = (v, u)) := by
  simp [Multigraph.spanning, SimpleGraph.fromRel_adj]

lemma const_iff {β : Type} (A : Finset (Fin G.m)) (σ : Fin n → β) :
    (∀ e ∈ A, σ (G.edges.get e).1 = σ (G.edges.get e).2) ↔
      ∀ u v, (G.spanning A).Adj u v → σ u = σ v := by
  constructor
  · intro h u v huv
    rw [spanning_adj] at huv
    rcases huv.2 with ⟨e, he, hg⟩ | ⟨e, he, hg⟩
    · have := h e he; rw [hg] at this; exact this
    · have := h e he; rw [hg] at this; exact this.symm
  · intro h e he
    by_cases huv : (G.edges.get e).1 = (G.edges.get e).2
    · rw [huv]
    · exact h _ _ ((spanning_adj G A _ _).2 ⟨huv, Or.inl ⟨e, he, rfl⟩⟩)

/-- **Colourings constant on the edges of `A`**: `q^{k(A)}` of them. -/
lemma card_const_colourings (A : Finset (Fin G.m)) (q : ℕ) :
    (univ.filter fun σ : Fin n → Fin q => ∀ e ∈ A, σ (G.edges.get e).1 = σ (G.edges.get e).2).card
      = q ^ G.k A := by
  classical
  rw [← Fintype.card_subtype]
  have e1 : {σ : Fin n → Fin q // ∀ e ∈ A, σ (G.edges.get e).1 = σ (G.edges.get e).2} ≃
      ((G.spanning A).ConnectedComponent → Fin q) :=
    (Equiv.subtypeEquivRight fun σ => const_iff G A σ).trans (constEquiv _ (Fin q))
  rw [Fintype.card_eq_nat_card, Nat.card_congr e1, Nat.card_fun, Nat.card_eq_fintype_card,
    Fintype.card_fin]
  rfl

lemma ncard_edgeSet_le (A : Finset (Fin G.m)) : (G.spanning A).edgeSet.ncard ≤ A.card := by
  classical
  have hsub : (G.spanning A).edgeSet ⊆
      ((A.image fun e => s((G.edges.get e).1, (G.edges.get e).2)) : Set (Sym2 (Fin n))) := by
    intro s hs
    induction s using Sym2.ind with
    | h u v =>
      rw [SimpleGraph.mem_edgeSet, spanning_adj] at hs
      rw [Finset.mem_coe]
      rcases hs.2 with ⟨e, he, hg⟩ | ⟨e, he, hg⟩
      · exact Finset.mem_image.2 ⟨e, he, by rw [hg]⟩
      · exact Finset.mem_image.2 ⟨e, he, by rw [hg]; exact Sym2.eq_swap⟩
  calc (G.spanning A).edgeSet.ncard ≤ ((A.image fun e => s((G.edges.get e).1, (G.edges.get e).2)) :
        Set (Sym2 (Fin n))).ncard := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (A.image fun e => s((G.edges.get e).1, (G.edges.get e).2)).card := Set.ncard_coe_finset _
    _ ≤ A.card := Finset.card_image_le

/-- `n ≤ |A| + k(A)`. -/
lemma n_le_card_add_k (A : Finset (Fin G.m)) : n ≤ A.card + G.k A := by
  have := card_le_edges_add_comps (G.spanning A)
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at this
  have h2 := ncard_edgeSet_le G A
  unfold Multigraph.k kGraph
  omega

/-- `k(E) ≤ k(A)`. -/
lemma k_univ_le (A : Finset (Fin G.m)) : G.k univ ≤ G.k A := by
  unfold Multigraph.k kGraph
  refine SimpleGraph.ConnectedComponent.card_le_card_of_le ?_
  intro u v h
  rw [spanning_adj] at h ⊢
  rcases h with ⟨hne, ⟨e, _, hg⟩ | ⟨e, _, hg⟩⟩
  · exact ⟨hne, Or.inl ⟨e, mem_univ _, hg⟩⟩
  · exact ⟨hne, Or.inr ⟨e, mem_univ _, hg⟩⟩

end MG

/-- **eq:potts**. -/
theorem propDensePottsM : PropDensePottsM := by
  intro R _ n G q b _
  classical
  have hl : ∀ σ : Fin n → Fin q,
      (G.edges.map fun e => 1 + b * if σ e.1 = σ e.2 then 1 else 0).prod =
        ∑ A : Finset (Fin G.m), b ^ A.card *
          if ∀ e ∈ A, σ (G.edges.get e).1 = σ (G.edges.get e).2 then 1 else 0 := by
    intro σ
    rw [← Fin.prod_univ_fun_getElem, Finset.prod_one_add, Finset.powerset_univ]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_boole]
    congr 1
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd h1 h2
    · exact absurd h2 h1
    · rfl
  simp_rw [hl]
  rw [Finset.sum_comm]
  unfold multiTutte
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [← Finset.mul_sum, Finset.sum_boole, MG.card_const_colourings, Finset.prod_const]
  push_cast
  ring

/-- **The Tutte polynomial and `Z_G`**. -/
theorem propDenseTutteM : PropDenseTutteM := by
  intro n G x y
  unfold tutte multiTutte
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  have h1 := MG.k_univ_le G A
  have h2 := MG.n_le_card_add_k G A
  simp only [map_mul, map_pow, map_sub, MvPolynomial.aeval_X, map_one, Matrix.cons_val_zero,
    Matrix.cons_val_one, Finset.prod_const]
  have e1 : (x - 1) ^ G.k univ * (x - 1) ^ (G.k A - G.k univ) = (x - 1) ^ G.k A := by
    rw [← pow_add, Nat.add_sub_cancel' h1]
  have e2 : (y - 1) ^ n * (y - 1) ^ (A.card + G.k A - n) = (y - 1) ^ A.card * (y - 1) ^ G.k A := by
    rw [← pow_add, ← pow_add, Nat.add_sub_cancel' h2, add_comm]
  rw [mul_pow]
  linear_combination (x - 1) ^ G.k univ * (x - 1) ^ (G.k A - G.k univ) * e2 +
    (y - 1) ^ A.card * (y - 1) ^ G.k A * e1


section R

variable {α : Type}

lemma prod_flatMap_rep {M : Type} [CommMonoid M] (l : List α) (j : ℕ) (g : α → M) :
    ((l.flatMap fun e => List.replicate j e).map g).prod = (l.map fun e => g e ^ j).prod := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.prod_append, ih, List.map_replicate]

lemma prod_ite_pow {M : Type} [CommMonoid M] (l : List α) (p : α → Prop) [DecidablePred p] (a : M) :
    (l.map fun e => if p e then a else 1).prod = a ^ l.countP (fun e => decide (p e)) := by
  induction l with
  | nil => simp
  | cons b l ih =>
    simp only [List.map_cons, List.prod_cons, ih, List.countP_cons]
    by_cases hb : p b <;> simp [hb, pow_succ, mul_comm]

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

lemma cut_le_m (U : Finset (Fin n)) : Dense.cut G U ≤ Dense.m G := List.countP_le_length

lemma maxCut_le_m : Dense.maxCut G ≤ Dense.m G := Finset.sup_le fun U _ => cut_le_m G U

lemma rep_m (j : ℕ) : (Dense.rep G j).m = j * Dense.m G := by
  simp only [Multigraph.m, Dense.rep, Dense.m, List.length_flatMap, List.length_replicate,
    List.map_const', List.sum_replicate, smul_eq_mul, mul_comm]

lemma m_lt (hn : 1 ≤ n) : Dense.m G < n * n := by
  unfold Dense.m edgeList
  have hl : (List.product (List.finRange n) (List.finRange n)).length = n * n := by
    have := List.length_product (List.finRange n) (List.finRange n)
    rw [List.length_finRange] at this
    exact this
  rw [← hl]
  refine List.length_filter_lt_length_iff_exists.2 ⟨(⟨0, hn⟩, ⟨0, hn⟩), ?_, ?_⟩
  · simp
  · simp

lemma m_eq_zero (hn : n = 0) : Dense.m G = 0 := by
  subst hn
  unfold Dense.m edgeList
  simp

/-- The colour classes of a `2`-colouring. -/
def Uof (σ : Fin n → Fin 2) : Finset (Fin n) := univ.filter fun v => σ v = 0

lemma fin2_eq (a b : Fin 2) : a = b ↔ (a = 0 ↔ b = 0) := by
  fin_cases a <;> fin_cases b <;> simp

lemma potts_term (y : ℚ) (j : ℕ) (σ : Fin n → Fin 2) :
    ((Dense.rep G j).edges.map fun e => 1 + (y - 1) * if σ e.1 = σ e.2 then 1 else 0).prod =
      (y ^ j) ^ (Dense.m G - Dense.cut G (Uof σ)) := by
  simp only [Dense.rep]
  rw [prod_flatMap_rep]
  have : ∀ e : Fin n × Fin n, (1 + (y - 1) * if σ e.1 = σ e.2 then (1 : ℚ) else 0) ^ j =
      if σ e.1 = σ e.2 then y ^ j else 1 := by
    intro e; split_ifs <;> ring
  simp_rw [this]
  rw [prod_ite_pow]
  congr 1
  have h := List.length_eq_countP_add_countP (fun e : Fin n × Fin n => decide (σ e.1 = σ e.2))
    (l := edgeList G)
  have h2 : (edgeList G).countP (fun e => ¬ decide (σ e.1 = σ e.2)) = Dense.cut G (Uof σ) := by
    unfold Dense.cut
    refine List.countP_congr fun e _ => ?_
    simp only [Uof, Finset.mem_filter, Finset.mem_univ, true_and, decide_not, Bool.not_eq_true',
      decide_eq_false_iff_not, ne_eq, decide_eq_true_eq, eq_iff_iff]
    rw [fin2_eq]
  unfold Dense.m
  omega

lemma sum_colourings (f : Finset (Fin n) → ℚ) :
    ∑ σ : Fin n → Fin 2, f (Uof σ) = ∑ U : Finset (Fin n), f U := by
  refine Finset.sum_nbij' Uof (fun U v => if v ∈ U then 0 else 1) (by simp) (by simp) ?_ ?_ ?_
  · intro σ _
    funext v
    simp only [Uof, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with h
    · exact h.symm
    · revert h; generalize σ v = c; fin_cases c <;> simp
  · intro U _
    ext v
    simp only [Uof, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with h <;> simp [h]
  · intro σ _; rfl

lemma value_eq (x y : ℚ) (hxy : (x - 1) * (y - 1) = 2) (j : ℕ) :
    (x - 1) ^ (Dense.rep G j).k Finset.univ * (y - 1) ^ n *
        MvPolynomial.aeval ![x, y] (tutte (Dense.rep G j)) =
      (Dense.cutPoly G).eval (y ^ j) := by
  rw [propDenseTutteM n (Dense.rep G j) x y, hxy]
  have h2 : (2 : ℚ) = ((2 : ℕ) : ℚ) := by norm_num
  rw [h2, ← propDensePottsM ℚ n (Dense.rep G j) 2 (y - 1) (by norm_num)]
  simp_rw [potts_term G y j]
  rw [sum_colourings (fun U => (y ^ j) ^ (Dense.m G - Dense.cut G U))]
  simp [Dense.cutPoly, Polynomial.eval_finsetSum]

lemma coeff_cutPoly (d : ℕ) :
    (Dense.cutPoly G).coeff d = ((univ.filter fun U => Dense.m G - Dense.cut G U = d).card : ℚ) := by
  unfold Dense.cutPoly
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_X_pow]
  rw [Finset.sum_boole]
  congr 2
  ext U
  simp [eq_comm]

lemma natDegree_cutPoly : (Dense.cutPoly G).natDegree ≤ Dense.m G := by
  unfold Dense.cutPoly
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun U _ => ?_
  rw [Polynomial.natDegree_X_pow]
  omega

lemma numMaxCutSets_pos : 0 < Dense.numMaxCutSets G := by
  obtain ⟨U, _, hU⟩ := Finset.exists_mem_eq_sup (univ : Finset (Finset (Fin n)))
    ⟨∅, mem_univ _⟩ (Dense.cut G)
  exact Finset.card_pos.2 ⟨U, Finset.mem_filter.2 ⟨mem_univ _, hU.symm⟩⟩

lemma injOn_pow (y : ℚ) (hy1 : y ≠ 1) (hym : y ≠ -1) (hy0 : y ≠ 0) :
    Set.InjOn (fun j : ℕ => y ^ j) ↑(Finset.Icc 1 (Dense.m G + 1)) := by
  intro i _ j _ h
  have h' : |y| ^ i = |y| ^ j := by simp only at h; rw [← abs_pow, ← abs_pow, h]
  have ha1 : |y| ≠ 1 := by
    intro h1
    rcases abs_eq (zero_le_one) |>.1 h1 with h | h
    · exact hy1 h
    · exact hym h
  exact pow_right_injective₀ (abs_pos.2 hy0) ha1 h'

end R

/-- **prop:dense**, reduction. -/
theorem propDenseR : PropDenseR := by
  intro n G _ x y hxy hym hy0
  have hy1 : y ≠ 1 := by
    rintro rfl; simp at hxy
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine Lagrange.eq_interpolate_of_eval_eq _ (injOn_pow G y hy1 hym hy0) ?_ ?_
    · rw [Nat.card_Icc, Nat.add_sub_cancel]
      refine Polynomial.degree_le_natDegree.trans_lt ?_
      exact_mod_cast Nat.lt_succ_of_le (natDegree_cutPoly G)
    · intro j _
      exact (value_eq G x y hxy j).symm
  · intro j hj
    rw [Finset.mem_Icc] at hj
    rw [rep_m]
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · rw [m_eq_zero G h0]; simp
    · have h1 := m_lt G hpos
      calc j * Dense.m G ≤ (Dense.m G + 1) * Dense.m G := Nat.mul_le_mul_right _ hj.2
        _ ≤ (n * n) * (n * n) := Nat.mul_le_mul (by omega) (by omega)
        _ = n ^ 4 := by ring
  · have hne : (Dense.cutPoly G).coeff (Dense.m G - Dense.maxCut G) ≠ 0 := by
      rw [coeff_cutPoly]
      have : (univ.filter fun U => Dense.m G - Dense.cut G U = Dense.m G - Dense.maxCut G) =
          univ.filter fun U => Dense.cut G U = Dense.maxCut G := by
        ext U
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have := cut_le_m G U
        have := maxCut_le_m G
        omega
      rw [this]
      exact_mod_cast (numMaxCutSets_pos G).ne'
    refine le_antisymm (Polynomial.natTrailingDegree_le_of_ne_zero hne) ?_
    refine Polynomial.le_natTrailingDegree (fun h => hne (by rw [h, Polynomial.coeff_zero])) ?_
    intro i hi
    rw [coeff_cutPoly]
    have : (univ.filter fun U => Dense.m G - Dense.cut G U = i) = ∅ := by
      ext U
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      have : Dense.cut G U ≤ Dense.maxCut G := Finset.le_sup (f := Dense.cut G) (mem_univ U)
      have := cut_le_m G U
      omega
    rw [this]; simp
  · rw [coeff_cutPoly]
    unfold Dense.numMaxCutSets
    congr 2
    ext U
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have := cut_le_m G U
    have := maxCut_le_m G
    have : Dense.cut G U ≤ Dense.maxCut G := Finset.le_sup (f := Dense.cut G) (mem_univ U)
    omega

end PaperII.Batch2.Proofs.Dense

#print axioms PaperII.Batch2.Proofs.Dense.propDensePottsM
#print axioms PaperII.Batch2.Proofs.Dense.propDenseTutteM
#print axioms PaperII.Batch2.Proofs.Dense.propDenseR
