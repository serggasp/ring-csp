/-
Proof of `cor:oct`, reduction form (`PaperII.Batch3.CorOctR`). Does not depend on `TandonHyp`.

* `sum_proper` (graph lemma): a finite graph has `2^{k}` proper `2`-colourings if it is bipartite
  and none otherwise.
* `inner_eq`: for fixed `x`, the assignments `x^0, x^1` of nonzero weight are `x^0 = c`,
  `x^1 = x ∧ ¬c` for the proper colourings `c` of `G[{x = 1}]` (extended by `0`).
* The counts: `Σ_{a ≤ n} 2^{-a} Φ(s, h, a)` sums `2^{-k(G - U)}` times the number of colourings.
-/
import PaperII.Proofs.ConnTools

namespace PaperII.Batch3.OctProof

open PaperII PaperII.Batch1 PaperII.Batch2 PaperII.Batch3 PaperII.ConnTools

/-! ## Proper `2`-colourings -/

section Colour

variable {V : Type} [Fintype V] [DecidableEq V] (H : SimpleGraph V)

/-- A proper `2`-colouring as a Boolean function. -/
def Proper (c : V → Bool) : Prop := ∀ u v, H.Adj u v → c u ≠ c v

lemma xor_walk (c c0 : V → Bool) (hc : Proper H c) (hc0 : Proper H c0) {v w : V} (p : H.Walk v w) :
    xor (c v) (c0 v) = xor (c w) (c0 w) := by
  induction p with
  | nil => rfl
  | @cons u v w hadj _ ih =>
    rw [← ih]
    have h1 := hc u v hadj
    have h2 := hc0 u v hadj
    revert h1 h2
    cases c u <;> cases c v <;> cases c0 u <;> cases c0 v <;> simp

/-- Proper colourings and functions on the components, given one proper colouring. -/
noncomputable def properEquiv (c0 : V → Bool) (hc0 : Proper H c0) :
    {c : V → Bool // Proper H c} ≃ (H.ConnectedComponent → Bool) where
  toFun c := SimpleGraph.ConnectedComponent.lift (fun v => xor (c.1 v) (c0 v))
    (fun v w p _ => xor_walk H c.1 c0 c.2 hc0 p)
  invFun f := ⟨fun v => xor (f (H.connectedComponentMk v)) (c0 v), fun u v hadj => by
    have he : H.connectedComponentMk u = H.connectedComponentMk v :=
      SimpleGraph.ConnectedComponent.sound hadj.reachable
    show xor (f (H.connectedComponentMk u)) (c0 u) ≠ xor (f (H.connectedComponentMk v)) (c0 v)
    rw [he]
    have := hc0 u v hadj
    revert this
    cases f (H.connectedComponentMk v) <;> cases c0 u <;> cases c0 v <;> simp⟩
  left_inv c := by
    apply Subtype.ext
    funext v
    simp only [SimpleGraph.ConnectedComponent.lift_mk]
    cases c.1 v <;> cases c0 v <;> rfl
  right_inv f := by
    funext C
    induction C using SimpleGraph.ConnectedComponent.ind with
    | h v =>
      simp only [SimpleGraph.ConnectedComponent.lift_mk]
      cases f (H.connectedComponentMk v) <;> cases c0 v <;> rfl

open Classical in
lemma sum_proper :
    (∑ c : V → Bool, if Proper H c then (1 : ℚ) else 0) =
      if H.Colorable 2 then 2 ^ Nat.card H.ConnectedComponent else 0 := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  by_cases hcol : H.Colorable 2
  · rw [if_pos hcol]
    obtain ⟨C⟩ := hcol
    let c0 : V → Bool := fun v => decide (C v = 1)
    have hc0 : Proper H c0 := by
      intro u v hadj
      have := C.valid hadj
      simp only [c0]
      revert this
      generalize C u = a; generalize C v = b
      fin_cases a <;> fin_cases b <;> simp
    have : (Finset.univ.filter (Proper H)).card = Nat.card (H.ConnectedComponent → Bool) := by
      rw [Nat.card_congr (properEquiv H c0 hc0).symm, Nat.card_eq_fintype_card,
        Fintype.card_subtype]
    rw [this, Nat.card_fun, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]
    push_cast; rfl
  · rw [if_neg hcol]
    have : Finset.univ.filter (Proper H) = ∅ := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro hc
      exact hcol ⟨SimpleGraph.Coloring.mk (fun v => if c v then (1 : Fin 2) else 0) fun {u v} hadj => by
        have := hc u v hadj
        revert this
        cases c u <;> cases c v <;> simp⟩
    rw [this]; simp

end Colour

open Classical in
/-- Proper colourings of `G[W]` as functions on `Fin n` vanishing off `W`. -/
lemma sum_proper_on {n : ℕ} (G : SimpleGraph (Fin n)) (W : Finset (Fin n)) :
    (∑ c : Fin n → Bool, if (∀ v, v ∉ W → c v = false) ∧
        ∀ u v, G.Adj u v → u ∈ W → v ∈ W → c u ≠ c v then (1 : ℚ) else 0) =
      if (G.induce (W : Set (Fin n))).Colorable 2 then
        2 ^ kInd G (W : Set (Fin n)) else 0 := by
  classical
  unfold kInd
  rw [← sum_proper]
  refine sum_eq_of_section (fun d : ↥(W : Set (Fin n)) → Bool => fun v => if h : v ∈ W then d ⟨v, h⟩ else false)
    ?_ _ _ ?_ ?_
  · intro d d' h
    funext ⟨v, hv⟩
    have := congrFun h v
    simpa [show v ∈ W from hv] using this
  · intro c hc
    rw [if_neg]
    rintro ⟨h0, -⟩
    apply hc (fun v => c v.1)
    funext v
    by_cases hv : v ∈ W
    · simp [hv]
    · simp [hv, h0 v hv]
  · intro d
    refine if_congr ?_ rfl rfl
    constructor
    · rintro ⟨-, h⟩ ⟨u, hu⟩ ⟨v, hv⟩ hadj
      have := h u v hadj hu hv
      simpa [show u ∈ W from hu, show v ∈ W from hv] using this
    · intro h
      refine ⟨fun v hv => by simp [hv], fun u v hadj hu hv => ?_⟩
      simpa [hu, hv] using h ⟨u, hu⟩ ⟨v, hv⟩ hadj

/-! ## Edges, constraints and clauses -/

lemma mem_edgeList {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (e : Fin n × Fin n) :
    e ∈ edgeList G ↔ e.1 < e.2 ∧ G.Adj e.1 e.2 := by
  have hm : e ∈ List.product (List.finRange n) (List.finRange n) :=
    (List.mem_product (a := e.1) (b := e.2)).mpr ⟨List.mem_finRange _, List.mem_finRange _⟩
  simp [edgeList, hm]

lemma edge_iff {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (P : Fin n → Fin n → Prop)
    (hsym : ∀ u v, P u v → P v u) : (∀ e ∈ edgeList G, P e.1 e.2) ↔ ∀ u v, G.Adj u v → P u v := by
  constructor
  · intro h u v hadj
    rcases lt_trichotomy u v with huv | huv | huv
    · exact h (u, v) ((mem_edgeList G _).mpr ⟨huv, hadj⟩)
    · subst huv; exact absurd hadj G.irrefl
    · exact hsym _ _ (h (v, u) ((mem_edgeList G _).mpr ⟨huv, hadj.symm⟩))
  · intro h e he
    exact h _ _ ((mem_edgeList G e).mp he).2

lemma edgeList_length_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (edgeList G).length ≤ n ^ 2 := by
  unfold edgeList
  refine (List.length_filter_le _ _).trans (le_of_eq ((List.length_product _ _).trans ?_))
  simp [sq]

variable (X : VGraph)

/-- The Boolean form of the constraint `tri`. -/
def triB (a b c : Bool) : Bool := (!a && !b && !c) || (a && (b != c))

lemma tri_eval {q : ℕ} (x x0 x1 : Fin q) (v : Fin X.n) (φ : Fin (q * X.n) → Bool) :
    ((Oct.tri X x x0 x1 v).f fun z => φ z) =
      if triB (φ (xq x v)) (φ (xq x0 v)) (φ (xq x1 v)) = true then 1 else 0 := by
  unfold Oct.tri bcOf
  simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, dite_true]
  rfl

lemma colour_iff {q : ℕ} (x0 x1 : Fin q) (φ : Fin (q * X.n) → Bool) :
    (∀ c ∈ Oct.colourClauses X x0 x1, c.holds φ) ↔ ∀ u v, X.G.Adj u v →
      (φ (xq x0 u) = false ∨ φ (xq x0 v) = false) ∧ (φ (xq x1 u) = false ∨ φ (xq x1 v) = false) := by
  rw [← edge_iff X.G _ (fun u v h => ⟨h.1.symm, h.2.symm⟩)]
  simp only [Oct.colourClauses, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · intro h e he
    exact ⟨h _ ⟨e, he, Or.inl rfl⟩, h _ ⟨e, he, Or.inr rfl⟩⟩
  · rintro h c ⟨e, he, rfl | rfl⟩
    · exact (h e he).1
    · exact (h e he).2

lemma indep_iff {q : ℕ} (x : Fin q) (φ : Fin (q * X.n) → Bool) :
    (∀ c ∈ Oct.indepClauses X x, c.holds φ) ↔ ∀ u v, X.G.Adj u v →
      (φ (xq x u) = true ∨ φ (xq x v) = true) := by
  rw [← edge_iff X.G _ (fun u v h => h.symm)]
  simp only [Oct.indepClauses, List.mem_map]
  constructor
  · intro h e he
    exact h _ ⟨e, he, rfl⟩
  · rintro h c ⟨e, he, rfl⟩
    exact h e he

/-- The inner sum over `x^1`. -/
lemma inner_eq (x y0 : Fin X.n → Bool) :
    (∑ y1 : Fin X.n → Bool, if (∀ v, triB (x v) (y0 v) (y1 v) = true) ∧ (∀ u v, X.G.Adj u v →
        (y0 u = false ∨ y0 v = false) ∧ (y1 u = false ∨ y1 v = false)) then (1 : ℚ) else 0) =
      if (∀ v, v ∉ Finset.univ.filter (fun w => x w = true) → y0 v = false) ∧
        ∀ u v, X.G.Adj u v → u ∈ Finset.univ.filter (fun w => x w = true) →
          v ∈ Finset.univ.filter (fun w => x w = true) → y0 u ≠ y0 v then 1 else 0 := by
  classical
  rw [Finset.sum_congr rfl (g := fun y1 => if y1 = (fun v => x v && !y0 v) then
    (if (∀ v, v ∉ Finset.univ.filter (fun w => x w = true) → y0 v = false) ∧
        ∀ u v, X.G.Adj u v → u ∈ Finset.univ.filter (fun w => x w = true) →
          v ∈ Finset.univ.filter (fun w => x w = true) → y0 u ≠ y0 v then (1 : ℚ) else 0) else 0)]
  · rw [Finset.sum_ite_eq']; simp
  intro y1 _
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hy : y1 = fun v => x v && !y0 v
  · subst hy
    rw [if_pos rfl]
    refine if_congr ?_ rfl rfl
    beta_reduce
    constructor
    · rintro ⟨ht, hc⟩
      refine ⟨fun v hv => ?_, fun u v hadj hu hv => ?_⟩
      · have := ht v; revert this hv; cases x v <;> cases y0 v <;> simp [triB]
      · have := hc u v hadj; revert this hu hv; cases x u <;> cases x v <;> cases y0 u <;>
          cases y0 v <;> simp
    · rintro ⟨h0, hp⟩
      refine ⟨fun v => ?_, fun u v hadj => ?_⟩
      · have := h0 v; revert this; cases x v <;> cases y0 v <;> simp [triB]
      · have h0u := h0 u; have h0v := h0 v; have := hp u v hadj
        revert this h0u h0v; cases x u <;> cases x v <;> cases y0 u <;> cases y0 v <;> simp
  · rw [if_neg hy, if_neg]
    rintro ⟨ht, -⟩
    apply hy
    funext v
    have := ht v; revert this; cases x v <;> cases y0 v <;> cases y1 v <;> simp [triB]

/-! ## Decomposing assignments -/

/-- Assignments of `Fin (3n)` as triples `(x, x^0, x^1)`. -/
def E3 : ((Fin X.n → Bool) × (Fin X.n → Bool) × (Fin X.n → Bool)) ≃ (Fin (3 * X.n) → Bool) where
  toFun p y := ![p.1, p.2.1, p.2.2] (finProdFinEquiv.symm y).1 (finProdFinEquiv.symm y).2
  invFun φ := (fun v => φ (xq 0 v), fun v => φ (xq 1 v), fun v => φ (xq 2 v))
  left_inv p := by ext v <;> simp [xq]
  right_inv φ := by
    funext y
    obtain ⟨⟨j, v⟩, rfl⟩ := finProdFinEquiv.surjective y
    fin_cases j <;> simp [xq]

lemma E3_apply (p : (Fin X.n → Bool) × (Fin X.n → Bool) × (Fin X.n → Bool)) (j : Fin 3) (v : Fin X.n) :
    E3 X p (xq j v) = ![p.1, p.2.1, p.2.2] j v := by
  simp only [E3, Equiv.coe_fn_mk, xq, Equiv.symm_apply_apply]

/-- Assignments of `Fin (4n)` as quadruples `(x, x^0, x^1, x')`. -/
def E4 : ((Fin X.n → Bool) × (Fin X.n → Bool) × (Fin X.n → Bool) × (Fin X.n → Bool)) ≃
    (Fin (4 * X.n) → Bool) where
  toFun p y := ![p.1, p.2.1, p.2.2.1, p.2.2.2] (finProdFinEquiv.symm y).1 (finProdFinEquiv.symm y).2
  invFun φ := (fun v => φ (xq 0 v), fun v => φ (xq 1 v), fun v => φ (xq 2 v), fun v => φ (xq 3 v))
  left_inv p := by ext v <;> simp [xq]
  right_inv φ := by
    funext y
    obtain ⟨⟨j, v⟩, rfl⟩ := finProdFinEquiv.surjective y
    fin_cases j <;> simp [xq]

lemma E4_apply (p : (Fin X.n → Bool) × (Fin X.n → Bool) × (Fin X.n → Bool) × (Fin X.n → Bool))
    (j : Fin 4) (v : Fin X.n) : E4 X p (xq j v) = ![p.1, p.2.1, p.2.2.1, p.2.2.2] j v := by
  simp only [E4, Equiv.coe_fn_mk, xq, Equiv.symm_apply_apply]

/-- `Σ_c 1[c is a proper colouring of G[W], 0 off W]`. -/
noncomputable def colSum (W : Finset (Fin X.n)) : ℚ :=
  ∑ c : Fin X.n → Bool, if (∀ v, v ∉ W → c v = false) ∧
    ∀ u v, X.G.Adj u v → u ∈ W → v ∈ W → c u ≠ c v then 1 else 0

lemma weight1 (indep : Bool) (φ : Fin (3 * X.n) → Bool) : (Oct.data1 X indep).Dk.weight φ =
    if ((∀ v, triB (φ (xq 0 v)) (φ (xq 1 v)) (φ (xq 2 v)) = true) ∧ (∀ u v, X.G.Adj u v →
        (φ (xq 1 u) = false ∨ φ (xq 1 v) = false) ∧ (φ (xq 2 u) = false ∨ φ (xq 2 v) = false))) ∧
      (indep = true → ∀ u v, X.G.Adj u v → (φ (xq 0 u) = true ∨ φ (xq 0 v) = true))
    then 1 else 0 := by
  show (if ∀ c ∈ Oct.colourClauses X (1 : Fin 3) 2 ++ (if indep then Oct.indepClauses X (0 : Fin 3)
      else []), c.holds φ then 1 else 0) *
    (((List.finRange X.n).map (Oct.tri X 0 1 2)).map fun c => c.f fun z => φ z.1).prod *
      (([] : List (BoolConstraint (3 * X.n) ℚ)).map fun c => c.f fun z => φ z.1).prod = _
  rw [List.map_map, Function.comp_def]
  rw [prod_map_eq_ite (List.finRange X.n) _ (fun v => triB (φ (xq 0 v)) (φ (xq 1 v)) (φ (xq 2 v)) = true)
    (fun v _ => tri_eval X 0 1 2 v φ)]
  simp only [List.forall_mem_append, colour_iff, List.map_nil, List.prod_nil, mul_one,
    List.mem_finRange, true_implies]
  cases indep
  · simp only [Bool.false_eq_true, ite_false, List.not_mem_nil, false_imp_iff, imp_true_iff,
      and_true, false_implies]
    by_cases h1 : ∀ u v, X.G.Adj u v → (φ (xq 1 u) = false ∨ φ (xq 1 v) = false) ∧
      (φ (xq 2 u) = false ∨ φ (xq 2 v) = false) <;>
    by_cases h2 : ∀ v, triB (φ (xq 0 v)) (φ (xq 1 v)) (φ (xq 2 v)) = true <;> simp [h1, h2]
  · simp only [ite_true, indep_iff, true_implies]
    by_cases h1 : ∀ u v, X.G.Adj u v → (φ (xq 1 u) = false ∨ φ (xq 1 v) = false) ∧
      (φ (xq 2 u) = false ∨ φ (xq 2 v) = false) <;>
    by_cases h2 : ∀ v, triB (φ (xq 0 v)) (φ (xq 1 v)) (φ (xq 2 v)) = true <;>
    by_cases h3 : ∀ u v, X.G.Adj u v → (φ (xq 0 u) = true ∨ φ (xq 0 v) = true) <;> simp [h1, h2, h3]

lemma inner_sum (x : Fin X.n → Bool) :
    (∑ y0 : Fin X.n → Bool, ∑ y1 : Fin X.n → Bool,
      if (∀ v, triB (x v) (y0 v) (y1 v) = true) ∧ (∀ u v, X.G.Adj u v →
        (y0 u = false ∨ y0 v = false) ∧ (y1 u = false ∨ y1 v = false)) then (1 : ℚ) else 0) =
      colSum X (boolEquiv X.n x) := by
  unfold colSum
  refine Finset.sum_congr rfl fun y0 _ => ?_
  rw [inner_eq]
  rfl

lemma phi1 (indep : Bool) (s h : ℤ) (a : ℕ) : (Oct.data1 X indep).Phi s h ![(a : ℤ)] =
    ∑ x : Fin X.n → Bool, if ((boolEquiv X.n x)ᶜ.card : ℤ) = s ∧
      (costOf X.κ (boolEquiv X.n x)ᶜ : ℤ) = h ∧ kInd X.G (boolEquiv X.n x : Set (Fin X.n)) = a then
      (if (indep = true → ∀ u v, X.G.Adj u v → (x u = true ∨ x v = true)) then 1 else 0) *
        colSum X (boolEquiv X.n x) else 0 := by
  classical
  rw [phi_eq_sum]
  refine (Equiv.sum_comp (E3 X) _).symm.trans ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type]
  have hU0 : ∀ y0 y1, (Finset.univ.filter fun w => E3 X (x, y0, y1) (xq 0 w) = false) =
      (boolEquiv X.n x)ᶜ := by
    intro y0 y1; ext v; simp [E3_apply, boolEquiv]
  have hU : ∀ y0 y1, ((Oct.data1 X indep).U (E3 X (x, y0, y1))).card = ((boolEquiv X.n x)ᶜ).card :=
    fun y0 y1 => congrArg Finset.card (hU0 y0 y1)
  have hU' : ∀ y0 y1, costOf (Oct.data1 X indep).κ ((Oct.data1 X indep).U (E3 X (x, y0, y1))) =
      costOf X.κ (boolEquiv X.n x)ᶜ := fun y0 y1 => congrArg (costOf X.κ) (hU0 y0 y1)
  have hk : ∀ y0 y1, (Oct.data1 X indep).Dk.D.kSel (E3 X (x, y0, y1)) 0 =
      kInd X.G (boolEquiv X.n x : Set (Fin X.n)) := by
    intro y0 y1
    show kInd X.G {v | E3 X (x, y0, y1) (xq 0 v) = true} = _
    congr 1; ext v; simp [E3_apply, boolEquiv]
  have hF : (Oct.data1 X indep).F = [] := rfl
  simp only [hU, hU', hk, hF, Fin.forall_fin_one, List.not_mem_nil, false_imp_iff, imp_true_iff,
    and_true, weight1, E3_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Nat.cast_inj]
  by_cases hP : ((boolEquiv X.n x)ᶜ.card : ℤ) = s ∧ (costOf X.κ (boolEquiv X.n x)ᶜ : ℤ) = h ∧
      kInd X.G (boolEquiv X.n x : Set (Fin X.n)) = a
  · rw [if_pos hP]
    simp only [hP, and_self, if_true]
    rw [← inner_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y0 _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y1 _ => ?_
    rw [ite_and]
    split_ifs <;> simp
  · rw [if_neg hP]
    simp only [hP, if_false, Finset.sum_const_zero]

lemma weight3 (φ : Fin (4 * X.n) → Bool) : (Oct.data3 X).Dk.weight φ =
    if ((∀ v, triB (φ (xq 0 v)) (φ (xq 1 v)) (φ (xq 2 v)) = true) ∧ (∀ u v, X.G.Adj u v →
        (φ (xq 1 u) = false ∨ φ (xq 1 v) = false) ∧ (φ (xq 2 u) = false ∨ φ (xq 2 v) = false))) ∧
      (∀ v, φ (xq 0 v) ≠ φ (xq 3 v))
    then 1 else 0 := by
  show (if ∀ c ∈ Oct.colourClauses X (1 : Fin 4) 2, c.holds φ then 1 else 0) *
    ((((List.finRange X.n).map (Oct.tri X 0 1 2)) ++ (List.finRange X.n).map fun v =>
        bcOf {xq (0 : Fin 4) v, xq (3 : Fin 4) v} fun B =>
          if B (xq (0 : Fin 4) v) != B (xq (3 : Fin 4) v) then (1 : ℚ) else 0).map
      fun (c : BoolConstraint (4 * X.n) ℚ) => c.f fun z => φ z.1).prod *
      (([] : List (BoolConstraint (4 * X.n) ℚ)).map fun c => c.f fun z => φ z.1).prod = _
  rw [List.map_append, List.prod_append, List.map_map, List.map_map, Function.comp_def,
    Function.comp_def]
  rw [prod_map_eq_ite (List.finRange X.n) _ (fun v => triB (φ (xq 0 v)) (φ (xq 1 v)) (φ (xq 2 v)) = true)
    (fun v _ => tri_eval X 0 1 2 v φ)]
  rw [prod_map_eq_ite (List.finRange X.n) _ (fun v => φ (xq 0 v) ≠ φ (xq 3 v)) (fun v _ => by
    simp only [bcOf, Finset.mem_insert, Finset.mem_singleton, true_or, or_true, dite_true]
    congr 1; apply propext; cases φ (xq 0 v) <;> cases φ (xq 3 v) <;> simp)]
  simp only [colour_iff, List.map_nil, List.prod_nil, mul_one, List.mem_finRange, true_implies]
  by_cases h1 : ∀ u v, X.G.Adj u v → (φ (xq 1 u) = false ∨ φ (xq 1 v) = false) ∧
      (φ (xq 2 u) = false ∨ φ (xq 2 v) = false) <;>
    by_cases h2 : ∀ v, triB (φ (xq 0 v)) (φ (xq 1 v)) (φ (xq 2 v)) = true <;>
    by_cases h3 : ∀ v, φ (xq 0 v) ≠ φ (xq 3 v) <;> simp [h1, h2, h3]

lemma phi3 (s h : ℤ) (a : ℕ) : (Oct.data3 X).Phi s h ![(a : ℤ), 1] =
    ∑ x : Fin X.n → Bool, if ((boolEquiv X.n x)ᶜ.card : ℤ) = s ∧
      (costOf X.κ (boolEquiv X.n x)ᶜ : ℤ) = h ∧ kInd X.G (boolEquiv X.n x : Set (Fin X.n)) = a ∧
      kInd X.G (((boolEquiv X.n x)ᶜ : Finset (Fin X.n)) : Set (Fin X.n)) = 1 then
      colSum X (boolEquiv X.n x) else 0 := by
  classical
  rw [phi_eq_sum]
  refine (Equiv.sum_comp (E4 X) _).symm.trans ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type]
  have hU0 : ∀ y0 y1 x', (Finset.univ.filter fun w => E4 X (x, y0, y1, x') (xq 0 w) = false) =
      (boolEquiv X.n x)ᶜ := by
    intro y0 y1 x'; ext v; simp [E4_apply, boolEquiv]
  have hU : ∀ y0 y1 x', ((Oct.data3 X).U (E4 X (x, y0, y1, x'))).card = ((boolEquiv X.n x)ᶜ).card :=
    fun y0 y1 x' => congrArg Finset.card (hU0 y0 y1 x')
  have hU' : ∀ y0 y1 x', costOf (Oct.data3 X).κ ((Oct.data3 X).U (E4 X (x, y0, y1, x'))) =
      costOf X.κ (boolEquiv X.n x)ᶜ := fun y0 y1 x' => congrArg (costOf X.κ) (hU0 y0 y1 x')
  have hk0 : ∀ y0 y1 x', (Oct.data3 X).Dk.D.kSel (E4 X (x, y0, y1, x')) 0 =
      kInd X.G (boolEquiv X.n x : Set (Fin X.n)) := by
    intro y0 y1 x'
    show kInd X.G {v | E4 X (x, y0, y1, x') (if (0 : Fin 2) = 0 then xq 0 v else xq 3 v) = true} = _
    congr 1; ext v; simp [E4_apply, boolEquiv]
  have hk1 : ∀ y0 y1 x', (Oct.data3 X).Dk.D.kSel (E4 X (x, y0, y1, x')) 1 =
      kInd X.G {v | x' v = true} := by
    intro y0 y1 x'
    show kInd X.G {v | E4 X (x, y0, y1, x') (if (1 : Fin 2) = 0 then xq 0 v else xq 3 v) = true} = _
    congr 1; ext v; simp [E4_apply]
  have hF : (Oct.data3 X).F = [] := rfl
  simp only [hU, hU', Fin.forall_fin_two, hk0, hk1, hF, List.not_mem_nil, false_imp_iff,
    imp_true_iff, and_true, weight3, E4_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Nat.cast_inj,
    Nat.cast_eq_one]
  rw [← inner_sum]
  by_cases hP : ((boolEquiv X.n x)ᶜ.card : ℤ) = s ∧ (costOf X.κ (boolEquiv X.n x)ᶜ : ℤ) = h ∧
      kInd X.G (boolEquiv X.n x : Set (Fin X.n)) = a ∧
      kInd X.G (((boolEquiv X.n x)ᶜ : Finset (Fin X.n)) : Set (Fin X.n)) = 1
  · rw [if_pos hP]
    refine Finset.sum_congr rfl fun y0 _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y1 _ => ?_
    rw [Finset.sum_congr rfl (g := fun x' => if x' = (fun v => !x v) then
      (if (∀ v, triB (x v) (y0 v) (y1 v) = true) ∧ (∀ u v, X.G.Adj u v →
        (y0 u = false ∨ y0 v = false) ∧ (y1 u = false ∨ y1 v = false)) then (1 : ℚ) else 0) else 0)]
    · rw [Finset.sum_ite_eq']; simp
    intro x' _
    by_cases hx : x' = fun v => !x v
    · subst hx
      have hset : {v | (fun v => !x v) v = true} =
          (((boolEquiv X.n x)ᶜ : Finset (Fin X.n)) : Set (Fin X.n)) := by
        ext v; simp [boolEquiv]
      rw [if_pos rfl, hset]
      have hne : ∀ v, x v ≠ !x v := fun v => by cases x v <;> simp
      simp only [hP, and_true, if_true]
      simp [hne]
    · rw [if_neg hx]
      have : ¬ ∀ v, x v ≠ x' v := fun h' => hx (funext fun v => by
        have := h' v; revert this; cases x v <;> cases x' v <;> simp)
      simp [this]
  · rw [if_neg hP]
    refine Finset.sum_eq_zero fun y0 _ => Finset.sum_eq_zero fun p _ => ?_
    split_ifs with h1 h2 <;> try rfl
    exfalso; apply hP
    have hx' : p.2 = fun v => !x v := funext fun v => by
      have := h2.2 v; revert this; cases x v <;> cases p.2 v <;> simp
    have hset : {v | p.2 v = true} = (((boolEquiv X.n x)ᶜ : Finset (Fin X.n)) : Set (Fin X.n)) := by
      rw [hx']; ext v; simp [boolEquiv]
    exact ⟨h1.1, h1.2.1, h1.2.2.1, hset ▸ h1.2.2.2⟩

/-! ## The weighted sums over `a` -/

lemma sum_a {α : Type} [Fintype α] (N : ℕ) (k : α → ℕ) (hk : ∀ x, k x ≤ N) (f : α → ℕ → ℚ)
    (g : α → ℚ) (hf : ∀ x a, f x a = if k x = a then g x else 0) :
    ∑ a ∈ Finset.range (N + 1), ((2 : ℚ) ^ a)⁻¹ * ∑ x, f x a = ∑ x, ((2 : ℚ) ^ k x)⁻¹ * g x := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [hf, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq]
  rw [if_pos (Finset.mem_range.mpr (Nat.lt_succ_of_le (hk x)))]

lemma kInd_le (W : Set (Fin X.n)) : kInd X.G W ≤ X.n := by
  unfold kInd
  calc Nat.card (X.G.induce W).ConnectedComponent ≤ Nat.card ↥W := by
        refine Nat.card_le_card_of_surjective (X.G.induce W).connectedComponentMk fun c => ?_
        induction c using SimpleGraph.ConnectedComponent.ind with
        | h u => exact ⟨u, rfl⟩
    _ ≤ Nat.card (Fin X.n) := Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    _ = X.n := by simp

open Classical in
lemma colSum_eq (W : Finset (Fin X.n)) :
    ((2 : ℚ) ^ kInd X.G (W : Set (Fin X.n)))⁻¹ * colSum X W =
      if (X.G.induce (W : Set (Fin X.n))).Colorable 2 then 1 else 0 := by
  calc ((2 : ℚ) ^ kInd X.G (W : Set (Fin X.n)))⁻¹ * colSum X W
      = ((2 : ℚ) ^ kInd X.G (W : Set (Fin X.n)))⁻¹ *
        (if (X.G.induce (W : Set (Fin X.n))).Colorable 2 then 2 ^ kInd X.G (W : Set (Fin X.n))
          else 0) := by
        congr 1; unfold colSum; convert sum_proper_on X.G W
    _ = _ := by split_ifs <;> simp

/-- Sets `U` and assignments `x` with `U = {v : x_v = 0}`. -/
def eU (n : ℕ) : (Fin n → Bool) ≃ Finset (Fin n) :=
  (boolEquiv n).trans (Function.Involutive.toPerm _ compl_compl)

lemma eU_apply (n : ℕ) (x : Fin n → Bool) : eU n x = (boolEquiv n x)ᶜ := rfl

lemma count_indep (indep : Bool) (s h : ℤ) :
    (Oct.count X (if indep then .indep else .plain) s h : ℚ) =
      ∑ a ∈ Finset.range (X.n + 1), ((2 : ℚ) ^ a)⁻¹ * (Oct.data1 X indep).Phi s h ![(a : ℤ)] := by
  classical
  simp only [phi1]
  rw [sum_a X.n (fun x => kInd X.G (boolEquiv X.n x : Set (Fin X.n))) (fun x => kInd_le X _) _
    (fun x => if ((boolEquiv X.n x)ᶜ.card : ℤ) = s ∧ (costOf X.κ (boolEquiv X.n x)ᶜ : ℤ) = h then
      (if (indep = true → ∀ u v, X.G.Adj u v → (x u = true ∨ x v = true)) then 1 else 0) *
        colSum X (boolEquiv X.n x) else 0)]
  swap
  · intro x a
    by_cases h1 : ((boolEquiv X.n x)ᶜ.card : ℤ) = s ∧ (costOf X.κ (boolEquiv X.n x)ᶜ : ℤ) = h <;>
      by_cases h2 : kInd X.G (boolEquiv X.n x : Set (Fin X.n)) = a <;> simp [h1, h2]
  rw [Oct.count, card_filter_eq_sum]
  refine (Equiv.sum_comp (eU X.n) _).symm.trans ?_
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [eU_apply, compl_compl]
  have hmode : Oct.ModeCond X (if indep then .indep else .plain) (boolEquiv X.n x)ᶜ ↔
      (indep = true → ∀ u v, X.G.Adj u v → (x u = true ∨ x v = true)) := by
    cases indep
    · simp [Oct.ModeCond]
    · simp only [Oct.ModeCond, if_true, true_implies]
      constructor
      · intro hI u v hadj
        by_contra hc
        push_neg at hc
        exact hI u (by simp [boolEquiv, hc.1]) v (by simp [boolEquiv, hc.2]) hadj
      · intro hI u hu v hv hadj
        simp [boolEquiv] at hu hv
        rcases hI u v hadj with h' | h' <;> simp_all
  by_cases h1 : ((boolEquiv X.n x)ᶜ.card : ℤ) = s ∧ (costOf X.κ (boolEquiv X.n x)ᶜ : ℤ) = h
  · simp only [h1, if_true, and_self, true_and]
    rw [mul_comm ((2 : ℚ) ^ _)⁻¹, mul_assoc, mul_comm (colSum X _), colSum_eq]
    simp only [hmode]
    split_ifs <;> simp_all
  · simp only [h1, if_false, mul_zero]
    rw [if_neg]
    exact fun h' => h1 ⟨h'.1, h'.2.1⟩

lemma count_conn (s h : ℤ) :
    (Oct.count X .conn s h : ℚ) =
      ∑ a ∈ Finset.range (X.n + 1), ((2 : ℚ) ^ a)⁻¹ * (Oct.data3 X).Phi s h ![(a : ℤ), 1] := by
  classical
  simp only [phi3]
  rw [sum_a X.n (fun x => kInd X.G (boolEquiv X.n x : Set (Fin X.n))) (fun x => kInd_le X _) _
    (fun x => if ((boolEquiv X.n x)ᶜ.card : ℤ) = s ∧ (costOf X.κ (boolEquiv X.n x)ᶜ : ℤ) = h ∧
      kInd X.G (((boolEquiv X.n x)ᶜ : Finset (Fin X.n)) : Set (Fin X.n)) = 1 then
        colSum X (boolEquiv X.n x) else 0)]
  swap
  · intro x a
    by_cases h1 : ((boolEquiv X.n x)ᶜ.card : ℤ) = s ∧ (costOf X.κ (boolEquiv X.n x)ᶜ : ℤ) = h ∧
      kInd X.G (((boolEquiv X.n x)ᶜ : Finset (Fin X.n)) : Set (Fin X.n)) = 1 <;>
      by_cases h2 : kInd X.G (boolEquiv X.n x : Set (Fin X.n)) = a <;> simp_all
  rw [Oct.count, card_filter_eq_sum]
  refine (Equiv.sum_comp (eU X.n) _).symm.trans ?_
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [eU_apply, compl_compl]
  have hmode : Oct.ModeCond X .conn (boolEquiv X.n x)ᶜ ↔
      kInd X.G (((boolEquiv X.n x)ᶜ : Finset (Fin X.n)) : Set (Fin X.n)) = 1 := by
    simp only [Oct.ModeCond, VGraph.Conn]; rw [kInd_eq_one_iff]
  rw [mul_ite, mul_zero, colSum_eq]
  simp only [hmode]
  split_ifs <;> simp_all

/-! ## Sizes and the encoding -/

lemma xq_inj {q : ℕ} {j j' : Fin q} {v v' : Fin X.n} (h : xq j v = xq j' v') : j = j' ∧ v = v' :=
  Prod.ext_iff.mp (finProdFinEquiv.injective h)

lemma tri_card {q : ℕ} (x x0 x1 : Fin q) (hx : x ≠ x0) (hx' : x ≠ x1) (h01 : x0 ≠ x1)
    (v : Fin X.n) : (Oct.tri X x x0 x1 v).scope.card = 3 := by
  simp only [Oct.tri, bcOf]
  rw [Finset.card_insert_of_notMem, Finset.card_pair]
  · exact fun h => h01 (xq_inj X h).1
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => hx (xq_inj X h).1, fun h => hx' (xq_inj X h).1⟩

lemma S1 (indep : Bool) : (Oct.data1 X indep).S = 7 * X.n := by
  show 3 * X.n + (((List.finRange X.n).map (Oct.tri X 0 1 2)).map fun c => c.scope.card).sum +
    ∑ _i : Fin 1, X.n + 0 = 7 * X.n
  rw [List.map_map]
  have : ((fun c : BoolConstraint (3 * X.n) ℚ => c.scope.card) ∘ Oct.tri X 0 1 2) = fun _ => 3 := by
    funext v; exact tri_card X 0 1 2 (by decide) (by decide) (by decide) v
  rw [this]; simp; ring

lemma S3 : (Oct.data3 X).S = 11 * X.n := by
  show 4 * X.n + ((((List.finRange X.n).map (Oct.tri X 0 1 2)) ++ (List.finRange X.n).map fun v =>
        bcOf {xq (0 : Fin 4) v, xq (3 : Fin 4) v} fun B =>
          if B (xq (0 : Fin 4) v) != B (xq (3 : Fin 4) v) then (1 : ℚ) else 0).map
      fun (c : BoolConstraint (4 * X.n) ℚ) => c.scope.card).sum + ∑ _i : Fin 2, X.n + 0 = 11 * X.n
  rw [List.map_append, List.sum_append, List.map_map, List.map_map]
  have h1 : ((fun c : BoolConstraint (4 * X.n) ℚ => c.scope.card) ∘ Oct.tri X 0 1 2) = fun _ => 3 := by
    funext v; exact tri_card X 0 1 2 (by decide) (by decide) (by decide) v
  have h2 : ((fun c : BoolConstraint (4 * X.n) ℚ => c.scope.card) ∘ fun v =>
        bcOf {xq (0 : Fin 4) v, xq (3 : Fin 4) v} fun B =>
          if B (xq (0 : Fin 4) v) != B (xq (3 : Fin 4) v) then (1 : ℚ) else 0) = fun _ => 2 := by
    funext v
    simp only [Function.comp, bcOf]
    exact Finset.card_pair fun h => absurd (xq_inj X h).1 (by decide)
  rw [h1, h2]; simp; ring

theorem corOctR : CorOctR := by
  intro C hC
  refine ⟨C + 3 + (2 * 3 + 2 ^ 3 * 3 + 16 + 0 + 0), fun X hκ => ?_⟩
  have hcl : ∀ q : ℕ, (edgeList X.G).length ≤ X.n ^ 2 := fun _ => edgeList_length_le X.G
  refine ⟨count_indep X, count_conn X, fun indep => ⟨S1 X indep, fun hn => ?_⟩, S3 X, fun hn => ?_⟩
  · have hS := S1 X indep
    have hcons : ∀ c ∈ (Oct.data1 X indep).Dk.D.I.cons, c.scope.card ≤ 3 ∧ ∀ x, ratBits (c.f x) ≤ 3 := by
      show ∀ c ∈ (List.finRange X.n).map (Oct.tri X 0 1 2), _
      intro c hc
      rw [List.mem_map] at hc
      obtain ⟨v, -, rfl⟩ := hc
      exact ⟨(tri_card X 0 1 2 (by decide) (by decide) (by decide) v).le,
        fun x => by simp only [Oct.tri, bcOf]; exact ratBits_ite01 _⟩
    refine ⟨le_rfl, fun c hc => (hcons c hc).1, fun a b h => (xq_inj X h).2, fun v => ?_, ?_⟩
    · exact (hκ v).trans (Nat.pow_le_pow_left (by omega) C)
    · refine absorb (by omega) (encLen_bound _ _ 3 3 C 0 0 (by omega) ?_ ?_ ?_ ?_ hcons ?_
        ?_ ?_ ?_ ?_)
      · show 3 * X.n ≤ _; omega
      · omega
      · intro i; show X.n ≤ _; omega
      · show X.n ≤ _; omega
      · show ((List.finRange X.n).map (Oct.tri X 0 1 2)).length ≤ _; simp; omega
      · show (Oct.colourClauses X (1 : Fin 3) 2 ++
          (if indep then Oct.indepClauses X (0 : Fin 3) else [])).length ≤ _
        have h1 : (Oct.colourClauses X (1 : Fin 3) 2).length = 2 * (edgeList X.G).length := by
          simp [Oct.colourClauses, List.length_flatMap]; ring
        have h2 : (if indep then Oct.indepClauses X (0 : Fin 3) else []).length ≤
            (edgeList X.G).length := by
          split_ifs <;> simp [Oct.indepClauses]
        rw [List.length_append, h1, hS]
        have := hcl 0
        nlinarith
      · intro v; exact (hκ v).trans (Nat.pow_le_pow_left (by omega) C)
      · simp [Oct.data1]
      · simp [Oct.data1]
  · have hS := S3 X
    have hcons : ∀ c ∈ (Oct.data3 X).Dk.D.I.cons, c.scope.card ≤ 3 ∧ ∀ x, ratBits (c.f x) ≤ 3 := by
      show ∀ c : BoolConstraint (4 * X.n) ℚ, c ∈ ((List.finRange X.n).map (Oct.tri X 0 1 2)) ++
        (List.finRange X.n).map (fun v =>
        bcOf {xq (0 : Fin 4) v, xq (3 : Fin 4) v} fun B =>
          if B (xq (0 : Fin 4) v) != B (xq (3 : Fin 4) v) then (1 : ℚ) else 0) →
        c.scope.card ≤ 3 ∧ ∀ x, ratBits (c.f x) ≤ 3
      intro c hc
      rw [List.mem_append, List.mem_map, List.mem_map] at hc
      rcases hc with ⟨v, -, rfl⟩ | ⟨v, -, rfl⟩
      · exact ⟨(tri_card X 0 1 2 (by decide) (by decide) (by decide) v).le,
          fun x => by simp only [Oct.tri, bcOf]; exact ratBits_ite01 _⟩
      · refine ⟨?_, fun x => by simp only [bcOf]; exact ratBits_ite01 _⟩
        simp only [bcOf]; exact Finset.card_le_two.trans (by norm_num)
    refine ⟨by norm_num, fun c hc => (hcons c hc).1, fun a b h => (xq_inj X h).2, fun v => ?_, ?_⟩
    · exact (hκ v).trans (Nat.pow_le_pow_left (by omega) C)
    · refine absorb (by omega) (encLen_bound _ _ 3 3 C 0 0 (by omega) ?_ ?_ ?_ ?_ hcons ?_
        ?_ ?_ ?_ ?_)
      · show 4 * X.n ≤ _; omega
      · omega
      · intro i; show X.n ≤ _; omega
      · show X.n ≤ _; omega
      · show (((List.finRange X.n).map (Oct.tri X 0 1 2)) ++ (List.finRange X.n).map (fun v =>
          bcOf {xq (0 : Fin 4) v, xq (3 : Fin 4) v} fun B =>
            if B (xq (0 : Fin 4) v) != B (xq (3 : Fin 4) v) then (1 : ℚ) else 0)).length ≤ _
        simp; omega
      · show (Oct.colourClauses X (1 : Fin 4) 2).length ≤ _
        have h1 : (Oct.colourClauses X (1 : Fin 4) 2).length = 2 * (edgeList X.G).length := by
          simp [Oct.colourClauses, List.length_flatMap]; ring
        rw [h1, hS]
        have := hcl 0
        nlinarith
      · intro v; exact (hκ v).trans (Nat.pow_le_pow_left (by omega) C)
      · simp [Oct.data3]
      · simp [Oct.data3]

end PaperII.Batch3.OctProof

#print axioms PaperII.Batch3.OctProof.corOctR
