/-
Proof of `cor:components-csp`, reduction forms (`PaperII.Batch2.CorComponentsCspCompressR`,
`PaperII.Batch2.CorComponentsCspR`). Does not depend on `TandonHyp`.

* `poly_compress`: the polynomial depends on `φ` only through its restriction to `used`, so it is
  `2^{|X| - |used|}` times the polynomial of `compress`.
* `kInd_subdiv` (reusable): in the subdivision of a multigraph (a vertex `n + e` on every edge
  `e`, adjacent to the ends of `e`), the subgraph induced by all original vertices and the edge
  vertices of a set `S` of edges has `k(S)` components.
-/
import PaperII.Proofs.Components

namespace PaperII.Batch2.ComponentsCspProof

open PaperII PaperII.Batch1 PaperII.Batch2.ComponentsProof

/-! ## Removal of unused variables -/

namespace Compress

variable (A : SelEdgeData)

lemma usedIso_symm_val (x : Fin A.I.nX) (h : x ∈ A.used) :
    ((A.usedIso (A.usedIso.symm ⟨x, h⟩)) : Fin A.I.nX) = x := by simp

lemma weight_compress (φ : Fin A.I.nX → Bool) :
    A.compress.I.weight (fun i => φ (A.usedIso i)) = A.I.weight φ := by
  unfold BoolInst.weight SelEdgeData.compress
  simp only [List.map_map]
  rw [← List.attach_map_val (l := A.I.cons) (f := fun c => c.f fun x => φ x)]
  congr 1
  refine List.map_congr_left fun c _ => ?_
  simp

lemma kSel_compress (φ : Fin A.I.nX → Bool) :
    A.compress.kSel (fun i => φ (A.usedIso i)) = A.kSel φ := by
  unfold SelEdgeData.kSel SelEdgeData.compress
  simp

lemma card_foldr_le {nX : ℕ} (l : List (BoolConstraint nX ℚ)) :
    ((l.map fun c : BoolConstraint nX ℚ => c.scope).foldr (fun a b : Finset (Fin nX) => a ∪ b) ∅).card ≤
      (l.map fun c => c.scope.card).sum := by
  induction l with
  | nil => simp
  | cons c l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (Finset.card_union_le _ _).trans (by omega)

lemma mem_foldr {nX : ℕ} (l : List (BoolConstraint nX ℚ)) (x : Fin nX)
    (h : x ∈ (l.map fun c : BoolConstraint nX ℚ => c.scope).foldr (fun a b : Finset (Fin nX) => a ∪ b) ∅) :
    ∃ c ∈ l, x ∈ c.scope := by
  induction l with
  | nil => simp at h
  | cons c l ih =>
    simp only [List.map_cons, List.foldr_cons, Finset.mem_union] at h
    rcases h with h | h
    · exact ⟨c, List.mem_cons_self .., h⟩
    · obtain ⟨d, hd, hx⟩ := ih h
      exact ⟨d, List.mem_cons_of_mem _ hd, hx⟩

lemma card_used_le : A.used.card ≤ A.I.totalWidth + A.E.length := by
  unfold SelEdgeData.used BoolInst.totalWidth
  refine (Finset.card_union_le _ _).trans (add_le_add (card_foldr_le _) ?_)
  exact Finset.card_image_le.trans (by simp)

lemma poly_compress :
    A.poly = Polynomial.C ((2 : ℚ) ^ (A.I.nX - A.used.card)) * A.compress.poly := by
  classical
  set H : (Fin A.compress.I.nX → Bool) → Polynomial ℚ :=
    fun ψ => Polynomial.C (A.compress.I.weight ψ) * Polynomial.X ^ A.compress.kSel ψ
  have hG : ∀ φ : Fin A.I.nX → Bool,
      Polynomial.C (A.I.weight φ) * Polynomial.X ^ A.kSel φ = H (fun i => φ (A.usedIso i)) := by
    intro φ; simp only [H, weight_compress, kSel_compress]
  unfold SelEdgeData.poly
  simp_rw [hG]
  let e := Equiv.piEquivPiSubtypeProd (fun x : Fin A.I.nX => x ∈ A.used) (fun _ => Bool)
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  have h1 : ∀ (f : {x // x ∈ A.used} → Bool) (g : {x // x ∉ A.used} → Bool),
      H (fun i => e.symm (f, g) (A.usedIso i)) = H (fun i => f (A.usedIso i)) := by
    intro f g
    congr 1; funext i
    simp [e, Equiv.piEquivPiSubtypeProd, (A.usedIso i).2]
  simp_rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Finset.mul_sum]
  have h2 : ∑ f : {x // x ∈ A.used} → Bool, H (fun i => f (A.usedIso i)) =
      ∑ ψ : Fin A.compress.I.nX → Bool, H ψ :=
    Fintype.sum_equiv (A.usedIso.toEquiv.symm.arrowCongr (Equiv.refl Bool)) _ _
      (fun f => by congr 1)
  rw [h2]
  congr 1
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype_compl, Fintype.card_coe,
    Fintype.card_fin]
  simp only [map_pow, map_ofNat]; push_cast; rfl

lemma compress_cons (c : BoolConstraint A.compress.I.nX ℚ) (hc : c ∈ A.compress.I.cons) :
    ∃ c0 : BoolConstraint A.I.nX ℚ, ∃ h0 : c0 ∈ A.I.cons,
      c.scope = Finset.univ.filter fun i => (A.usedIso i).1 ∈ c0.scope := by
  obtain ⟨⟨c0, h0⟩, _, rfl⟩ := List.mem_map.1 hc
  exact ⟨c0, h0, rfl⟩

lemma card_filter_eq (c0 : BoolConstraint A.I.nX ℚ) (h0 : c0 ∈ A.I.cons) :
    (Finset.univ.filter fun i => (A.usedIso i).1 ∈ c0.scope).card = c0.scope.card := by
  refine Finset.card_bij (fun i _ => (A.usedIso i).1) ?_ ?_ ?_
  · intro i hi; simpa using hi
  · intro i _ j _ h; exact A.usedIso.injective (Subtype.ext h)
  · intro x hx
    refine ⟨A.usedIso.symm ⟨x, A.scope_sub_used h0 hx⟩, by simpa using hx, by simp⟩

lemma compress_used : A.compress.Used := by
  intro i
  have hi := (A.usedIso i).2
  unfold SelEdgeData.used at hi
  rcases Finset.mem_union.1 hi with h | h
  · obtain ⟨c0, h0, hx⟩ := mem_foldr _ _ h
    left
    exact ⟨_, List.mem_map.2 ⟨⟨c0, h0⟩, List.mem_attach _ _, rfl⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩⟩
  · obtain ⟨e, _, he⟩ := Finset.mem_image.1 h
    right
    refine ⟨e, ?_⟩
    apply A.usedIso.injective
    exact (A.usedIso.apply_symm_apply _).trans (Subtype.ext he)

lemma compress_arity (B : ℕ) (hB : A.Arity B) : A.compress.Arity B := by
  intro c hc
  obtain ⟨c0, h0, hs⟩ := compress_cons A c hc
  rw [hs]
  exact (card_filter_eq A c0 h0).le.trans (hB c0 h0)

lemma compress_totalWidth : A.compress.I.totalWidth = A.I.totalWidth := by
  unfold BoolInst.totalWidth SelEdgeData.compress
  simp only [List.map_map]
  rw [← List.attach_map_val (l := A.I.cons) (f := fun c => c.scope.card)]
  congr 1
  refine List.map_congr_left fun c _ => ?_
  exact card_filter_eq A c.1 c.2

end Compress

theorem corComponentsCspCompressR : CorComponentsCspCompressR := by
  intro B A hB
  exact ⟨Compress.poly_compress A, Compress.compress_used A, Compress.compress_arity A B hB,
    Compress.compress_totalWidth A, rfl, rfl, Compress.card_used_le A⟩

/-! ## Components of a subdivision -/

namespace Subdiv

variable {n : ℕ} (E : List (Fin n × Fin n))

/-- The subdivision of the multigraph with edge list `E`: vertices `Fin n` and a vertex `n + e`
on every edge `e`, adjacent to the ends of `e`. -/
def subdiv : SimpleGraph (Fin (n + E.length)) :=
  SimpleGraph.fromRel fun a b => ∃ e : Fin E.length, (b : ℕ) = n + e ∧
    (((E.get e).1 : ℕ) = a ∨ ((E.get e).2 : ℕ) = a)

/-- All original vertices and the edge vertices of the edges in `S`. -/
def selU (S : Finset (Fin E.length)) : Set (Fin (n + E.length)) :=
  {a | (a : ℕ) < n ∨ ∃ e ∈ S, (a : ℕ) = n + e}

variable (S : Finset (Fin E.length))

/-- The induced subdivision. -/
abbrev HH : SimpleGraph ↥(selU E S) := (subdiv E).induce (selU E S)
/-- The spanning subgraph `(V, S)`. -/
abbrev KK : SimpleGraph (Fin n) := (Multigraph.mk E).spanning S

/-- An original vertex as a vertex of the induced subdivision. -/
def vtx (v : Fin n) : selU E S := ⟨Fin.castAdd _ v, Or.inl v.isLt⟩

/-- The edge vertex of `e ∈ S`. -/
def evx (e : Fin E.length) (he : e ∈ S) : selU E S :=
  ⟨⟨n + e, by omega⟩, Or.inr ⟨e, he, rfl⟩⟩

lemma adj_vtx_evx (e : Fin E.length) (he : e ∈ S) (v : Fin n)
    (hv : v = (E.get e).1 ∨ v = (E.get e).2) : (HH E S).Adj (vtx E S v) (evx E S e he) := by
  rw [SimpleGraph.induce_adj]
  refine (SimpleGraph.fromRel_adj _ _ _).2 ⟨?_, Or.inl ⟨e, rfl, ?_⟩⟩
  · intro h
    have := congrArg Fin.val h
    simp [vtx, evx] at this
    omega
  · rcases hv with rfl | rfl
    · left; rfl
    · right; rfl

lemma reach_ends (e : Fin E.length) (he : e ∈ S) :
    (HH E S).Reachable (vtx E S (E.get e).1) (vtx E S (E.get e).2) :=
  (adj_vtx_evx E S e he _ (Or.inl rfl)).reachable.trans
    (adj_vtx_evx E S e he _ (Or.inr rfl)).reachable.symm

lemma K_reach_ends (e : Fin E.length) (he : e ∈ S) :
    (KK E S).Reachable (E.get e).1 (E.get e).2 := by
  by_cases h : (E.get e).1 = (E.get e).2
  · rw [h]
  · exact SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj _ _ _).2
      ⟨h, Or.inl ⟨e, he, rfl⟩⟩)

lemma F_adj (u v : Fin n) (h : (KK E S).Adj u v) :
    (HH E S).connectedComponentMk (vtx E S u) = (HH E S).connectedComponentMk (vtx E S v) := by
  apply SimpleGraph.ConnectedComponent.sound
  obtain ⟨_, ⟨e, he, hr⟩ | ⟨e, he, hr⟩⟩ := (SimpleGraph.fromRel_adj _ _ _).1 h
  · have := reach_ends E S e he
    rw [hr] at this; exact this
  · have := reach_ends E S e he
    rw [hr] at this; exact this.symm

/-- The map from components of `(V, S)` to components of the induced subdivision. -/
noncomputable def F : (KK E S).ConnectedComponent → (HH E S).ConnectedComponent :=
  SimpleGraph.ConnectedComponent.lift (fun v => (HH E S).connectedComponentMk (vtx E S v))
    fun _ _ p _ => eq_of_reachable (F_adj E S) ⟨p⟩

/-- Back: an original vertex to its component, an edge vertex to the component of its first
end. -/
noncomputable def back (a : selU E S) : (KK E S).ConnectedComponent :=
  if h : (a.1 : ℕ) < n then (KK E S).connectedComponentMk ⟨a.1, h⟩
  else (KK E S).connectedComponentMk (E.get ⟨a.1 - n, by have := a.1.isLt; omega⟩).1

lemma back_rel (a b : selU E S) (h : ∃ e : Fin E.length, (b.1 : ℕ) = n + e ∧
    (((E.get e).1 : ℕ) = a.1 ∨ ((E.get e).2 : ℕ) = a.1)) : back E S a = back E S b := by
  obtain ⟨e, hb, ha⟩ := h
  have hea : (a.1 : ℕ) < n := by rcases ha with h | h <;> rw [← h] <;> exact Fin.isLt _
  have heS : e ∈ S := by
    rcases b.2 with h | ⟨e', he', h⟩
    · omega
    · have : e = e' := Fin.ext (by omega)
      rwa [this]
  unfold back
  rw [dif_pos hea, dif_neg (by omega)]
  have hidx : (⟨b.1 - n, by have := b.1.isLt; omega⟩ : Fin E.length) = e := Fin.ext (by simp; omega)
  rw [hidx]
  apply SimpleGraph.ConnectedComponent.sound
  rcases ha with h | h
  · have : (⟨a.1, hea⟩ : Fin n) = (E.get e).1 := Fin.ext h.symm
    rw [this]
  · have : (⟨a.1, hea⟩ : Fin n) = (E.get e).2 := Fin.ext h.symm
    rw [this]; exact (K_reach_ends E S e heS).symm

lemma back_adj (a b : selU E S) (h : (HH E S).Adj a b) : back E S a = back E S b := by
  rw [SimpleGraph.induce_adj] at h
  obtain ⟨_, h | h⟩ := (SimpleGraph.fromRel_adj _ _ _).1 h
  · exact back_rel E S a b h
  · exact (back_rel E S b a h).symm

/-- The inverse map. -/
noncomputable def G : (HH E S).ConnectedComponent → (KK E S).ConnectedComponent :=
  SimpleGraph.ConnectedComponent.lift (back E S) fun _ _ p _ => eq_of_reachable (back_adj E S) ⟨p⟩

lemma G_F (c : (KK E S).ConnectedComponent) : G E S (F E S c) = c := by
  induction c using SimpleGraph.ConnectedComponent.ind with
  | h v =>
    simp only [F, G, SimpleGraph.ConnectedComponent.lift_mk, back, vtx, Fin.coe_castAdd,
      v.isLt, dif_pos]

lemma F_surj : Function.Surjective (F E S) := by
  intro c
  induction c using SimpleGraph.ConnectedComponent.ind with
  | h a =>
    by_cases ha : (a.1 : ℕ) < n
    · refine ⟨(KK E S).connectedComponentMk ⟨a.1, ha⟩, ?_⟩
      simp only [F, SimpleGraph.ConnectedComponent.lift_mk]
      congr 1
    · obtain ⟨e, he, hae⟩ : ∃ e ∈ S, (a.1 : ℕ) = n + e := by
        rcases a.2 with h | h
        · exact absurd h ha
        · exact h
      refine ⟨(KK E S).connectedComponentMk (E.get e).1, ?_⟩
      simp only [F, SimpleGraph.ConnectedComponent.lift_mk]
      apply SimpleGraph.ConnectedComponent.sound
      have : a = evx E S e he := Subtype.ext (Fin.ext hae)
      rw [this]
      exact (adj_vtx_evx E S e he _ (Or.inl rfl)).reachable

/-- **Components of a subdivision** (reusable). -/
theorem kInd_subdiv : kInd (subdiv E) (selU E S) = (Multigraph.mk E).k S := by
  unfold kInd Multigraph.k kGraph
  exact (Nat.card_eq_of_bijective (F E S)
    ⟨Function.LeftInverse.injective (G_F E S), F_surj E S⟩).symm

end Subdiv

/-! ## The component RCSP instance of the proof -/

namespace Csp

variable (A : SelEdgeData)

lemma subdivGraph_eq : A.subdivGraph = Subdiv.subdiv A.E := rfl

lemma sel_iff (φ : Fin A.I.nX → Bool) (a : Fin (A.nV + A.E.length)) :
    Fin.append φ (fun _ : Fin A.nV => true) (A.subdivData.var 0 a) = true ↔
      a ∈ Subdiv.selU A.E (Finset.univ.filter fun e => φ (A.xe e) = true) := by
  unfold SelEdgeData.subdivData Subdiv.selU
  dsimp only
  simp only [Set.mem_setOf_eq, Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs with h
  · simp only [h, true_or, iff_true]
    exact Fin.append_right (u := φ) (fun _ : Fin A.nV => true) ⟨a, h⟩
  · rw [Fin.append_left]
    constructor
    · intro hφ
      exact Or.inr ⟨_, hφ, by simp; omega⟩
    · rintro (h' | ⟨e, he, hae⟩)
      · exact absurd h' h
      · convert he using 3
        exact Fin.ext (by simp; omega)

lemma kSel_subdiv (φ : Fin A.I.nX → Bool) :
    A.subdivData.kSel (Fin.append φ fun _ => true) 0 = A.kSel φ := by
  unfold ComponentRCSPInstance.kSel SelEdgeData.kSel
  have : {v | Fin.append φ (fun _ : Fin A.nV => true) (A.subdivData.var 0 v) = true} =
      Subdiv.selU A.E (Finset.univ.filter fun e => φ (A.xe e) = true) :=
    Set.ext fun a => sel_iff A φ a
  rw [this]
  exact Subdiv.kInd_subdiv A.E _

lemma weight_subdiv (φ : Fin A.I.nX → Bool) (g : Fin A.nV → Bool) :
    A.subdivData.weight (Fin.append φ g) =
      A.I.weight φ * if ∀ v, g v = true then 1 else 0 := by
  unfold ComponentRCSPInstance.weight
  erw [if_pos (fun c hc => (List.not_mem_nil hc).elim), one_mul]
  show (((A.I.cons.map (liftC A.nV) ++ (List.finRange A.nV).map fun v =>
    unaryC (Fin.natAdd A.I.nX v) 1 0).map fun c => c.f fun x => Fin.append φ g x).prod) = _
  rw [List.map_append, List.prod_append, List.map_map, List.map_map]
  unfold BoolInst.weight
  congr 1
  · congr 1
    refine List.map_congr_left fun c _ => ?_
    simp [liftC]
  · have : ((List.finRange A.nV).map fun v => if g v = true then (1 : ℚ) else 0).prod =
        if ∀ v, g v = true then 1 else 0 := by
      rw [prod_ind]; simp
    rw [← this]
    congr 1
    refine List.map_congr_left fun v _ => ?_
    simp [unaryC, Fin.append_right]

lemma poly_subdiv : toPoly1 A.subdivData.P = A.poly := by
  unfold ComponentRCSPInstance.P SelEdgeData.poly
  simp only [map_sum, map_mul, Fin.prod_univ_one, map_pow, toPoly1, MvPolynomial.aeval_C,
    MvPolynomial.aeval_X, MvPolynomial.algebraMap_eq]
  refine (Fintype.sum_equiv (Fin.appendEquiv A.I.nX A.nV).symm _
    (fun p => Polynomial.C (A.I.weight p.1 * if ∀ v, p.2 v = true then 1 else 0) *
      Polynomial.X ^ A.kSel p.1) fun ψ => ?_).trans ?_
  · obtain ⟨⟨φ, g⟩, rfl⟩ := (Fin.appendEquiv A.I.nX A.nV).surjective ψ
    rw [Equiv.symm_apply_apply]
    show algebraMap ℚ (Polynomial ℚ) (A.subdivData.weight (Fin.append φ g)) *
      Polynomial.X ^ A.subdivData.kSel (Fin.append φ g) 0 = _
    rw [weight_subdiv]
    by_cases hg : ∀ v, g v = true
    · have : g = fun _ => true := funext hg
      subst this
      rw [kSel_subdiv]
      rfl
    · simp [hg]
  · rw [Fintype.sum_prod_type]
    refine Fintype.sum_congr _ _ fun φ => ?_
    rw [Fintype.sum_eq_single (fun _ => true)]
    · simp
    · intro g hg
      have : ¬ ∀ v, g v = true := fun h => hg (funext h)
      simp [this]

lemma card_liftC {nX : ℕ} (k : ℕ) (c : BoolConstraint nX ℚ) :
    (liftC k c).scope.card = c.scope.card := Finset.card_map _

lemma arity_subdiv (B : ℕ) (hB1 : 1 ≤ B) (hB : A.Arity B) : A.subdivData.Arity B := by
  intro c hc
  rcases List.mem_append.1 hc with hc | hc
  · obtain ⟨c0, h0, rfl⟩ := List.mem_map.1 hc
    exact (card_liftC A.nV c0).le.trans (hB c0 h0)
  · obtain ⟨v, _, rfl⟩ := List.mem_map.1 hc
    exact (Finset.card_singleton _).le.trans hB1

lemma totalWidth_subdiv : A.subdivData.I.totalWidth = A.I.totalWidth + A.nV := by
  show ((A.I.cons.map (liftC A.nV) ++ (List.finRange A.nV).map fun v =>
    unaryC (Fin.natAdd A.I.nX v) 1 0).map fun c => c.scope.card).sum = _
  rw [List.map_append, List.sum_append, List.map_map, List.map_map]
  unfold BoolInst.totalWidth
  congr 1
  · congr 1
    exact List.map_congr_left fun c _ => card_liftC _ c
  · have : ((List.finRange A.nV).map ((fun c : BoolConstraint A.subdivData.I.nX ℚ =>
        c.scope.card) ∘ fun v => unaryC (Fin.natAdd A.I.nX v) 1 0)) =
        (List.finRange A.nV).map fun _ => 1 :=
      List.map_congr_left fun v _ => Finset.card_singleton _
    erw [this]; simp

lemma nX_le (hU : A.Used) : A.I.nX ≤ A.I.totalWidth + A.E.length := by
  have : (Finset.univ : Finset (Fin A.I.nX)) ⊆ A.used := by
    intro x _
    rcases hU x with ⟨c, hc, hx⟩ | ⟨e, he⟩
    · exact A.scope_sub_used hc hx
    · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨e, Finset.mem_univ _, he⟩)
  have h := (Finset.card_le_card this).trans (Compress.card_used_le A)
  simpa using h

lemma n_subdiv : A.subdivData.n = A.nV + A.E.length := by
  simp [ComponentRCSPInstance.n, SelEdgeData.subdivData]

lemma S_subdiv : A.subdivData.S = (A.I.nX + A.nV) + (A.I.totalWidth + A.nV) +
    (A.nV + A.E.length) := by
  unfold ComponentRCSPInstance.S
  rw [totalWidth_subdiv, n_subdiv]
  rfl

lemma S_subdiv_le (hU : A.Used) : A.subdivData.S ≤ 3 * A.S := by
  rw [S_subdiv]
  have := nX_le A hU
  unfold SelEdgeData.S
  omega

lemma m_subdiv : A.subdivData.m ≤ 2 * A.E.length := by
  classical
  let f : Fin A.E.length × Bool → Sym2 (Fin (A.nV + A.E.length)) := fun p =>
    s(Fin.castAdd _ (if p.2 then (A.E.get p.1).1 else (A.E.get p.1).2),
      ⟨A.nV + p.1, by omega⟩)
  have hsub : A.subdivGraph.edgeSet ⊆ ↑(Finset.univ.image f) := by
    intro e he
    induction e using Sym2.ind with
    | h a b =>
      rw [SimpleGraph.mem_edgeSet, subdivGraph_eq, Subdiv.subdiv,
        SimpleGraph.fromRel_adj] at he
      simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range]
      have key : ∀ x y : Fin (A.nV + A.E.length), (∃ e : Fin A.E.length,
          (y : ℕ) = A.nV + e ∧ (((A.E.get e).1 : ℕ) = x ∨ ((A.E.get e).2 : ℕ) = x)) →
          ∃ p, f p = s(x, y) := by
        rintro x y ⟨e, hy, hx | hx⟩
        · exact ⟨(e, true), by simp only [f, if_true]; congr 1 <;> ext <;> simp at hx ⊢ <;> omega⟩
        · exact ⟨(e, false), by simp only [f, Bool.false_eq_true, if_false]; congr 1 <;> ext <;>
            simp at hx ⊢ <;> omega⟩
      rcases he.2 with h | h
      · exact key a b h
      · obtain ⟨p, hp⟩ := key b a h
        exact ⟨p, hp.trans Sym2.eq_swap⟩
  have h1 := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset] at h1
  have h2 := (Finset.card_image_le (s := Finset.univ) (f := f))
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at h2
  have : A.subdivData.m = A.subdivGraph.edgeSet.ncard := by
    simp [ComponentRCSPInstance.m, SelEdgeData.subdivData]
  omega

lemma sum_liftC {nX : ℕ} (k : ℕ) (c : BoolConstraint nX ℚ) :
    ∑ b : (liftC k c).scope → Bool, ratBits ((liftC k c).f b) =
      ∑ b : c.scope → Bool, ratBits (c.f b) := by
  let σ : ↥c.scope ≃ ↥(liftC k c).scope := Equiv.ofBijective
    (fun x => ⟨Fin.castAdd k x.1, Finset.mem_map_of_mem _ x.2⟩) ⟨fun x y h => by
      have := congrArg (fun z : (liftC k c).scope => (z.1 : ℕ)) h
      exact Subtype.ext (Fin.ext (by simpa using this)), fun y => by
      obtain ⟨x, hx, hxy⟩ := Finset.mem_map.1 y.2
      exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩
  exact Fintype.sum_equiv (σ.arrowCongr (Equiv.refl Bool)).symm _ _ fun b => rfl

lemma boolConsLen_liftC {nX : ℕ} (k : ℕ) (c : BoolConstraint nX ℚ) :
    boolConsLen (liftC k c) ≤ boolConsLen c * (Nat.size (nX + k) + 1) := by
  unfold boolConsLen
  rw [sum_liftC, card_liftC]
  have : c.scope.card * (Nat.size (nX + k) + 1) ≤
      c.scope.card * (Nat.size nX + 1) * (Nat.size (nX + k) + 1) :=
    Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by omega))
  rw [add_mul]
  exact add_le_add this (Nat.le_mul_of_pos_right _ (by omega))

lemma boolConsLen_unaryC {nX : ℕ} (x : Fin nX) :
    boolConsLen (unaryC x 1 0) ≤ Nat.size nX + 7 := by
  unfold boolConsLen
  have h1 : (unaryC x 1 0).scope.card = 1 := Finset.card_singleton _
  have h2 : ∑ b : (unaryC x 1 0).scope → Bool, ratBits ((unaryC x 1 0).f b) ≤
      Fintype.card ((unaryC x 1 0).scope → Bool) * 3 := by
    rw [← smul_eq_mul, ← Finset.card_univ]
    exact Finset.sum_le_card_nsmul _ _ _ fun b _ => by
      show ratBits (if _ then _ else _) ≤ 3
      exact ratBits_ite_le _
  have h3 : Fintype.card ((unaryC x 1 0).scope → Bool) = 2 := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, h1]; rfl
  rw [h1]; omega

lemma S_ge_two (hU : A.Used) (hS : 1 ≤ A.S) : 2 ≤ A.subdivData.S := by
  rw [S_subdiv]
  unfold SelEdgeData.S at hS
  by_cases hv : 1 ≤ A.nV
  · omega
  by_cases he : 1 ≤ A.E.length
  · have := (A.xe ⟨0, he⟩).isLt
    omega
  · have hL : A.I.totalWidth ≤ A.I.cons.length * A.I.nX := by
      unfold BoolInst.totalWidth
      exact sum_map_le _ _ _ fun c _ => (Finset.card_le_univ _).trans (by simp)
    have : 1 ≤ A.I.nX := by
      by_contra h
      have h0 : A.I.nX = 0 := by omega
      have : A.I.cons.length * A.I.nX = 0 := Nat.mul_eq_zero.2 (Or.inr h0)
      omega
    omega

lemma encLen_subdiv (c : ℕ) (hU : A.Used) (hE : A.encLen ≤ A.S ^ c) (hS : 1 ≤ A.S) :
    ComponentRCSPInstance.encLen A.subdivData ≤ A.subdivData.S ^ (c + 6) := by
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = A.subdivData.S := ⟨_, rfl⟩
  have hQ2 : 2 ≤ Q := hQ ▸ S_ge_two A hU hS
  have hSQ : A.S ≤ Q := by rw [hQ, S_subdiv]; unfold SelEdgeData.S; omega
  have hQS := S_subdiv A
  have hsz : Nat.size (A.I.nX + A.nV) ≤ Q := by
    have : Nat.size (A.I.nX + A.nV) ≤ A.I.nX + A.nV := Nat.size_le.2 Nat.lt_two_pow_self
    omega
  -- constraints
  have hcons : (A.subdivData.I.cons.map boolConsLen).sum ≤ A.encLen * (Q + 1) + A.nV * (Q + 7) := by
    show ((A.I.cons.map (liftC A.nV) ++ (List.finRange A.nV).map fun v =>
      unaryC (Fin.natAdd A.I.nX v) 1 0).map boolConsLen).sum ≤ _
    rw [List.map_append, List.sum_append, List.map_map, List.map_map]
    have h1 : (A.I.cons.map (boolConsLen ∘ liftC A.nV)).sum ≤
        (A.I.cons.map boolConsLen).sum * (Q + 1) := by
      calc (A.I.cons.map (boolConsLen ∘ liftC A.nV)).sum
          ≤ (A.I.cons.map fun c => boolConsLen c * (Q + 1)).sum :=
            List.sum_le_sum fun c _ => (boolConsLen_liftC A.nV c).trans
              (Nat.mul_le_mul_left _ (by omega))
        _ = _ := List.sum_map_mul_right _ _ _
    have h2 : ((List.finRange A.nV).map (boolConsLen ∘ fun v =>
        unaryC (Fin.natAdd A.I.nX v) 1 0)).sum ≤ A.nV * (Q + 7) := by
      have := sum_map_le (List.finRange A.nV) (boolConsLen ∘ fun v =>
        unaryC (Fin.natAdd A.I.nX v) 1 0) (Q + 7) fun v _ =>
          (boolConsLen_unaryC _).trans (by omega)
      simpa using this
    have h3 : (A.I.cons.map boolConsLen).sum ≤ A.encLen := by
      unfold SelEdgeData.encLen; omega
    have h4 := Nat.mul_le_mul_right (Q + 1) h3
    omega
  have hEQ : A.encLen ≤ Q ^ c := hE.trans (Nat.pow_le_pow_left hSQ c)
  have hn : A.subdivData.n = A.nV + A.E.length := n_subdiv A
  have henc : ComponentRCSPInstance.encLen A.subdivData = 1 + (A.I.nX + A.nV) +
      (A.subdivData.I.cons.map boolConsLen).sum + 0 +
      ((A.nV + A.E.length) + (A.nV + A.E.length) ^ 2 +
        (A.nV + A.E.length) * (Nat.size (A.I.nX + A.nV) + 1)) := by
    unfold ComponentRCSPInstance.encLen
    simp [SelEdgeData.subdivData]
  rw [henc]
  have hnQ : A.nV + A.E.length ≤ Q := by omega
  have hvQ : A.nV ≤ Q := by omega
  have hxQ : A.I.nX + A.nV ≤ Q := by omega
  have hQ1 : 1 ≤ Q := by omega
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = Q ^ (c + 2) := ⟨_, rfl⟩
  have z0 : 1 ≤ Z := hZ ▸ Nat.one_le_pow _ _ (by omega)
  have z1 : Q ≤ Z := by
    rw [hZ]; calc Q = Q ^ 1 := (pow_one Q).symm
      _ ≤ _ := Nat.pow_le_pow_right hQ1 (by omega)
  have z2 : Q ^ 2 ≤ Z := by rw [hZ]; exact Nat.pow_le_pow_right hQ1 (by omega)
  have z3 : Q ^ c * Q ≤ Z := by rw [hZ, ← pow_succ]; exact Nat.pow_le_pow_right hQ1 (by omega)
  have z4 : Q ^ c ≤ Z := by rw [hZ]; exact Nat.pow_le_pow_right hQ1 (by omega)
  have e1 : A.encLen * (Q + 1) ≤ Q ^ c * Q + Q ^ c := by
    calc A.encLen * (Q + 1) ≤ Q ^ c * (Q + 1) := Nat.mul_le_mul_right _ hEQ
      _ = Q ^ c * Q + Q ^ c := by ring
  have e2 : A.nV * (Q + 7) ≤ Q ^ 2 + 7 * Q := by
    calc A.nV * (Q + 7) ≤ Q * (Q + 7) := Nat.mul_le_mul_right _ hvQ
      _ = Q ^ 2 + 7 * Q := by ring
  have e3 : (A.nV + A.E.length) ^ 2 ≤ Q ^ 2 := Nat.pow_le_pow_left hnQ 2
  have e4 : (A.nV + A.E.length) * (Nat.size (A.I.nX + A.nV) + 1) ≤ Q ^ 2 + Q := by
    calc (A.nV + A.E.length) * (Nat.size (A.I.nX + A.nV) + 1) ≤ Q * (Q + 1) :=
          Nat.mul_le_mul hnQ (by omega)
      _ = Q ^ 2 + Q := by ring
  have hsum : 1 + (A.I.nX + A.nV) + (A.subdivData.I.cons.map boolConsLen).sum + 0 +
      ((A.nV + A.E.length) + (A.nV + A.E.length) ^ 2 +
        (A.nV + A.E.length) * (Nat.size (A.I.nX + A.nV) + 1)) ≤ 16 * Z := by
    omega
  have h16 : 16 ≤ Q ^ 4 := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ Q ^ 4 := Nat.pow_le_pow_left hQ2 4
  calc _ ≤ 16 * Z := hsum
    _ ≤ Q ^ 4 * Z := Nat.mul_le_mul_right _ h16
    _ = Q ^ (c + 6) := by rw [hZ, ← pow_add]; ring_nf
    _ = A.subdivData.S ^ (c + 6) := by rw [hQ]

end Csp

end PaperII.Batch2.ComponentsCspProof

namespace PaperII.Batch2

theorem corComponentsCspCompressR : CorComponentsCspCompressR :=
  ComponentsCspProof.corComponentsCspCompressR

open ComponentsCspProof in
theorem corComponentsCspR : CorComponentsCspR := by
  intro B c hB1
  refine ⟨c + 6, fun A hB hU hE => ⟨Csp.poly_subdiv A, Csp.arity_subdiv A B hB1 hB, rfl,
    Csp.S_subdiv_le A hU, Csp.m_subdiv A, fun hS => Csp.encLen_subdiv A c hU hE hS⟩⟩

end PaperII.Batch2

#print axioms PaperII.Batch2.corComponentsCspCompressR
#print axioms PaperII.Batch2.corComponentsCspR
