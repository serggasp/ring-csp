/-
Proof of `cor:connected-partitions`, reduction form (`PaperII.Batch3.CorConnectedPartitionsR`). Does
not depend on `TandonHyp`.

The assignments with nonzero weight are `φ_π` (`x_{v,i} = 1[π(v) = i]`) for maps `π : V(G) → [r]`;
`U_{φ_π}` has `n` elements and cost `Σ_i (n+1)^{i-1} |V_i|`, which determines `(|V_i|)_i` when the
sizes are at most `n` (`code_inj`); the components of `G'[U_{φ_π}]` map onto the copies `[r]` when
every part is nonempty, bijectively exactly when every `G[V_i]` is connected (`kInd_iff`).
-/
import PaperII.Proofs.ConnectedSets

namespace PaperII.Batch3.ConnPartProof

open PaperII PaperII.Batch1 PaperII.Batch2 PaperII.VEWide PaperII.Batch3.ConnCommon

variable (X : VGraph) (r : ℕ)

/-- Vertex of `G` of a variable. -/
def p1 (a : Fin (X.n * r)) : Fin X.n := (finProdFinEquiv.symm a).1
/-- Copy of a variable. -/
def p2 (a : Fin (X.n * r)) : Fin r := (finProdFinEquiv.symm a).2

@[simp] lemma p1_xi (v : Fin X.n) (i : Fin r) : p1 X r (ConnPart.xi X r v i) = v := by
  simp [p1, ConnPart.xi]
@[simp] lemma p2_xi (v : Fin X.n) (i : Fin r) : p2 X r (ConnPart.xi X r v i) = i := by
  simp [p2, ConnPart.xi]
lemma xi_p (a : Fin (X.n * r)) : ConnPart.xi X r (p1 X r a) (p2 X r a) = a := by
  simp only [p1, p2, ConnPart.xi, Prod.mk.eta, Equiv.apply_symm_apply]
lemma xi_inj {v w : Fin X.n} {i j : Fin r} (h : ConnPart.xi X r v i = ConnPart.xi X r w j) :
    v = w ∧ i = j := by
  have := congrArg finProdFinEquiv.symm h
  simp only [ConnPart.xi, Equiv.symm_apply_apply, Prod.mk.injEq] at this
  exact this

/-- The assignment of a map `π`. -/
def phiOf (π : Fin X.n → Fin r) : Fin (X.n * r) → Bool := fun a => decide (π (p1 X r a) = p2 X r a)

lemma phiOf_inj : Function.Injective (phiOf X r) := by
  intro π π' h
  funext v
  have := congrFun h (ConnPart.xi X r v (π v))
  simp [phiOf] at this
  exact this.symm

/-- `x_{v,i} = 1` for exactly one `i`. -/
def One (φ : Fin (X.n * r) → Bool) (v : Fin X.n) : Prop :=
  ((List.finRange r).filter fun i => φ (ConnPart.xi X r v i)).length = 1

instance (φ : Fin (X.n * r) → Bool) (v : Fin X.n) : Decidable (One X r φ v) := by
  unfold One; infer_instance

lemma length_filter_eq (l : List (Fin r)) (hl : l.Nodup) (p : Fin r → Bool) :
    (l.filter p).length = (l.toFinset.filter fun i => p i).card := by
  rw [← List.toFinset_card_of_nodup (hl.filter p)]
  congr 1; ext; simp

lemma one_iff (φ : Fin (X.n * r) → Bool) : (∀ v, One X r φ v) ↔ ∃ π, φ = phiOf X r π := by
  unfold One
  simp_rw [length_filter_eq r _ (List.nodup_finRange r), List.toFinset_finRange,
    Finset.card_eq_one]
  constructor
  · intro h
    choose π hπ using h
    refine ⟨π, funext fun a => ?_⟩
    have := hπ (p1 X r a)
    rw [Finset.ext_iff] at this
    have h2 := this (p2 X r a)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, xi_p] at h2
    unfold phiOf
    by_cases ha : φ a = true
    · simp [ha, h2.1 ha]
    · have : ¬ π (p1 X r a) = p2 X r a := fun h => ha (h2.2 h.symm)
      simp only [this, decide_false]
      simpa using ha
  · rintro ⟨π, rfl⟩ v
    refine ⟨π v, Finset.ext fun i => ?_⟩
    simp [phiOf, eq_comm]

/-- `U_{φ_π}`. -/
def Upi (π : Fin X.n → Fin r) : Finset (Fin (X.n * r)) :=
  Finset.univ.filter fun a => π (p1 X r a) = p2 X r a

lemma Upi_eq_image (π : Fin X.n → Fin r) :
    Upi X r π = Finset.univ.image fun v => ConnPart.xi X r v (π v) := by
  ext a
  simp only [Upi, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · intro h; exact ⟨p1 X r a, by rw [h, xi_p]⟩
  · rintro ⟨v, rfl⟩; simp

lemma card_Upi (π : Fin X.n → Fin r) : (Upi X r π).card = X.n := by
  rw [Upi_eq_image, Finset.card_image_of_injective _ (fun v w h => (xi_inj X r h).1)]
  simp

lemma cost_Upi (π : Fin X.n → Fin r) :
    costOf (fun a => (X.n + 1) ^ ((finProdFinEquiv.symm a).2 : ℕ)) (Upi X r π) =
      ∑ i : Fin r, (X.n + 1) ^ (i : ℕ) * (ConnPart.part X r π i).card := by
  unfold costOf
  rw [Upi_eq_image, Finset.sum_image (fun v _ w _ h => (xi_inj X r h).1)]
  simp only [ConnPart.xi, Equiv.symm_apply_apply]
  rw [← Finset.sum_fiberwise Finset.univ π]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => (X.n + 1) ^ (i : ℕ))]
  · simp [ConnPart.part, mul_comm]
  · intro v hv; simp only [Finset.mem_filter] at hv; rw [hv.2]

/-- Base-`(n+1)` digits are unique. -/
lemma code_inj (n : ℕ) : ∀ (r : ℕ) (c s : Fin r → ℤ), (∀ i, 0 ≤ c i ∧ c i ≤ n) →
    (∀ i, 0 ≤ s i ∧ s i ≤ n) →
    ∑ i : Fin r, ((n : ℤ) + 1) ^ (i : ℕ) * c i = ∑ i : Fin r, ((n : ℤ) + 1) ^ (i : ℕ) * s i →
    c = s := by
  intro r
  induction r with
  | zero => intro c s _ _ _; funext i; exact i.elim0
  | succ r ih =>
    intro c s hc hs h
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at h
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, pow_succ] at h
    have e : ∀ t : Fin (r + 1) → ℤ, ∑ i : Fin r, ((n : ℤ) + 1) ^ (i : ℕ) * (n + 1) * t i.succ =
        (n + 1) * ∑ i : Fin r, ((n : ℤ) + 1) ^ (i : ℕ) * t i.succ := by
      intro t; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [e, e] at h
    set A := ∑ i : Fin r, ((n : ℤ) + 1) ^ (i : ℕ) * c i.succ
    set B := ∑ i : Fin r, ((n : ℤ) + 1) ^ (i : ℕ) * s i.succ
    have h0 := hc 0
    have h0' := hs 0
    have hAB : A = B := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have : (n + 1 : ℤ) * A + (n + 1) ≤ (n + 1) * B := by nlinarith
        linarith
      · have : (n + 1 : ℤ) * B + (n + 1) ≤ (n + 1) * A := by nlinarith
        linarith
    have hc0 : c 0 = s 0 := by rw [hAB] at h; linarith
    have htail := ih (fun i => c i.succ) (fun i => s i.succ) (fun i => hc _) (fun i => hs _) hAB
    funext i
    refine Fin.cases hc0 (fun j => ?_) i
    exact congrFun htail j

/-! ## Components of `G'[U_{φ_π}]` -/

lemma adj_copies {a b : Fin (X.n * r)} (h : (ConnPart.copies X r).Adj a b) :
    p2 X r a = p2 X r b ∧ X.G.Adj (p1 X r a) (p1 X r b) := by
  unfold ConnPart.copies at h
  rw [SimpleGraph.fromRel_adj] at h
  rcases h.2 with h | h
  · exact h
  · exact ⟨h.1.symm, h.2.symm⟩

lemma copies_adj {v w : Fin X.n} (i : Fin r) (h : X.G.Adj v w) :
    (ConnPart.copies X r).Adj (ConnPart.xi X r v i) (ConnPart.xi X r w i) := by
  unfold ConnPart.copies
  rw [SimpleGraph.fromRel_adj]
  refine ⟨fun e => (h.ne (xi_inj X r e).1), Or.inl ⟨by simp [ConnPart.xi], by simpa [ConnPart.xi] using h⟩⟩

variable (π : Fin X.n → Fin r)

lemma mem_Upi (a : Fin (X.n * r)) : a ∈ Upi X r π ↔ p1 X r a ∈ ConnPart.part X r π (p2 X r a) := by
  simp [Upi, ConnPart.part]

lemma xi_mem_Upi {v : Fin X.n} {i : Fin r} (h : v ∈ ConnPart.part X r π i) :
    ConnPart.xi X r v i ∈ Upi X r π := by
  rw [mem_Upi]; simpa using h

/-- Joined in `G[V_i]`. -/
def Ri (i : Fin r) (u v : Fin X.n) : Prop :=
  ∃ (hu : u ∈ ConnPart.part X r π i) (hv : v ∈ ConnPart.part X r π i),
    (X.G.induce (ConnPart.part X r π i : Set (Fin X.n))).Reachable ⟨u, hu⟩ ⟨v, hv⟩

lemma reach_fwd (a b : (Upi X r π : Set (Fin (X.n * r))))
    (h : ((ConnPart.copies X r).induce (Upi X r π : Set (Fin (X.n * r)))).Reachable a b) :
    p2 X r a = p2 X r b ∧ Ri X r π (p2 X r a) (p1 X r a) (p1 X r b) := by
  obtain ⟨p⟩ := h
  induction p with
  | @nil a =>
    have ha := (mem_Upi X r π a).1 a.2
    exact ⟨rfl, ha, ha, SimpleGraph.Reachable.refl _⟩
  | @cons a c b hac _ ih =>
    obtain ⟨h2, hG⟩ := adj_copies X r hac
    have h2' : p2 X r a = p2 X r c := h2
    rw [← h2'] at ih
    obtain ⟨e, hc, hb, hr⟩ := ih
    have ha := (mem_Upi X r π a).1 a.2
    refine ⟨e, ha, hb, SimpleGraph.Reachable.trans ?_ hr⟩
    exact SimpleGraph.Adj.reachable (show X.G.Adj _ _ from hG)

lemma reach_bwd (i : Fin r) (v w : (ConnPart.part X r π i : Set (Fin X.n)))
    (h : (X.G.induce (ConnPart.part X r π i : Set (Fin X.n))).Reachable v w) :
    ((ConnPart.copies X r).induce (Upi X r π : Set (Fin (X.n * r)))).Reachable
      ⟨ConnPart.xi X r v i, xi_mem_Upi X r π v.2⟩ ⟨ConnPart.xi X r w i, xi_mem_Upi X r π w.2⟩ := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | @cons a c b hac _ ih =>
    refine SimpleGraph.Reachable.trans ?_ ih
    exact SimpleGraph.Adj.reachable (show (ConnPart.copies X r).Adj _ _ from copies_adj X r i hac)

/-- The copy of a component. -/
noncomputable def iota :
    ((ConnPart.copies X r).induce (Upi X r π : Set (Fin (X.n * r)))).ConnectedComponent → Fin r :=
  SimpleGraph.ConnectedComponent.lift (fun a => p2 X r a) fun a b p _ =>
    (reach_fwd X r π a b ⟨p⟩).1

lemma iota_mk (a : (Upi X r π : Set (Fin (X.n * r)))) :
    iota X r π (((ConnPart.copies X r).induce _).connectedComponentMk a) = p2 X r a := rfl

lemma iota_surj (hne : ∀ i, (ConnPart.part X r π i).Nonempty) : Function.Surjective (iota X r π) := by
  intro i
  obtain ⟨v, hv⟩ := hne i
  exact ⟨_, (iota_mk X r π ⟨_, xi_mem_Upi X r π hv⟩).trans (p2_xi X r v i)⟩

lemma iota_inj_iff : Function.Injective (iota X r π) ↔
    ∀ i, (X.G.induce (ConnPart.part X r π i : Set (Fin X.n))).Preconnected := by
  constructor
  · intro h i v w
    have e := h ((iota_mk X r π ⟨_, xi_mem_Upi X r π v.2⟩).trans
      ((p2_xi X r v.1 i).trans ((p2_xi X r w.1 i).symm.trans
        (iota_mk X r π ⟨_, xi_mem_Upi X r π w.2⟩).symm)))
    have hR := (reach_fwd X r π _ _ (SimpleGraph.ConnectedComponent.exact e)).2
    simp only [p2_xi, p1_xi] at hR
    obtain ⟨hv, hw, hr⟩ := hR
    exact hr
  · intro h c1 c2 hc
    induction c1 using SimpleGraph.ConnectedComponent.ind with
    | h a =>
      induction c2 using SimpleGraph.ConnectedComponent.ind with
      | h b =>
        rw [iota_mk, iota_mk] at hc
        apply SimpleGraph.ConnectedComponent.sound
        have ha := (mem_Upi X r π a).1 a.2
        have hb := (mem_Upi X r π b).1 b.2
        rw [← hc] at hb
        have hr := reach_bwd X r π (p2 X r a) ⟨_, ha⟩ ⟨_, hb⟩ (h (p2 X r a) _ _)
        have ea : (⟨ConnPart.xi X r (p1 X r a) (p2 X r a), xi_mem_Upi X r π ha⟩ :
            (Upi X r π : Set (Fin (X.n * r)))) = a := Subtype.ext (xi_p X r a)
        have eb : (⟨ConnPart.xi X r (p1 X r b) (p2 X r a), xi_mem_Upi X r π hb⟩ :
            (Upi X r π : Set (Fin (X.n * r)))) = b := Subtype.ext (by
              show ConnPart.xi X r (p1 X r b) (p2 X r a) = b
              rw [hc]; exact xi_p X r b)
        rw [ea, eb] at hr
        exact hr

lemma kInd_iff (hne : ∀ i, (ConnPart.part X r π i).Nonempty) :
    kInd (ConnPart.copies X r) (Upi X r π : Set (Fin (X.n * r))) = r ↔
      ∀ i, X.Conn (ConnPart.part X r π i) := by
  have hs := iota_surj X r π hne
  have hconn : (∀ i, X.Conn (ConnPart.part X r π i)) ↔
      ∀ i, (X.G.induce (ConnPart.part X r π i : Set (Fin X.n))).Preconnected := by
    refine forall_congr' fun i => ?_
    rw [VGraph.Conn, SimpleGraph.connected_iff]
    obtain ⟨v, hv⟩ := hne i
    exact ⟨fun h => h.1, fun h => ⟨h, ⟨⟨v, hv⟩⟩⟩⟩
  rw [hconn, ← iota_inj_iff]
  unfold kInd
  constructor
  · intro h
    exact (hs.bijective_of_nat_card_le (by rw [h, Nat.card_eq_fintype_card, Fintype.card_fin])).1
  · intro h
    rw [Nat.card_eq_of_bijective _ ⟨h, hs⟩, Nat.card_eq_fintype_card, Fintype.card_fin]

/-! ## `Φ` of the instances -/

lemma prod_ite_all {α : Type*} (l : List α) (p : α → Prop) [DecidablePred p] :
    (l.map fun x => if p x then (1 : ℚ) else 0).prod = if ∀ x ∈ l, p x then 1 else 0 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.prod_cons, ih, List.forall_mem_cons]
    by_cases hx : p x <;> simp [hx]

lemma vertCons_val (φ : Fin (X.n * r) → Bool) (v : Fin X.n) :
    (ConnPart.vertCons X r v).f (fun x => φ x) = if One X r φ v then 1 else 0 := by
  simp [ConnPart.vertCons, bcOf, One]

lemma vert_prod (φ : Fin (X.n * r) → Bool) :
    (((List.finRange X.n).map (ConnPart.vertCons X r)).map fun c => c.f fun x => φ x).prod =
      if ∀ v, One X r φ v then 1 else 0 := by
  rw [List.map_map]
  have : ((fun c : BoolConstraint (X.n * r) ℚ => c.f fun x => φ x) ∘ ConnPart.vertCons X r) =
      fun v => if One X r φ v then 1 else 0 := funext (vertCons_val X r φ)
  rw [this, prod_ite_all]
  simp

lemma edge_prod (j0 : ℚ) (π : Fin X.n → Fin r) :
    ((ConnPart.edgeCons X r j0).map fun c => c.f fun x => phiOf X r π x).prod =
      j0 ^ ConnPart.cut X r π := by
  unfold ConnPart.edgeCons ConnPart.cut
  rw [List.map_map, ← ConnSetsProof.prod_ite_pow]
  congr 1
  refine List.map_congr_left fun e _ => ?_
  dsimp only [Function.comp_def]
  simp only [bcOf, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
    exists_apply_eq_apply, true_or, or_true, dite_true, phiOf, p1_xi, p2_xi, List.any_eq_true,
    List.mem_finRange, Bool.and_eq_true, decide_eq_true_eq]
  by_cases h : π e.1 = π e.2
  · simp [h]
  · simp [h]
    intro h'; exact absurd h'.symm h

lemma sum_phi (f : (Fin (X.n * r) → Bool) → ℚ) (hf : ∀ φ, ¬ (∀ v, One X r φ v) → f φ = 0) :
    ∑ φ, f φ = ∑ π : Fin X.n → Fin r, f (phiOf X r π) := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (phiOf X r)))]
  · rw [Finset.sum_image (fun π _ π' _ h => phiOf_inj X r h)]
  · intro φ _ hφ
    refine hf φ fun h => hφ ?_
    obtain ⟨π, rfl⟩ := (one_iff X r φ).1 h
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)

lemma U_phiOf (cons : List (BoolConstraint (X.n * r) ℚ)) (π : Fin X.n → Fin r) :
    (ConnPart.data X r cons).U (phiOf X r π) = Upi X r π := by
  show (Finset.univ.filter fun a : Fin (X.n * r) => phiOf X r π a = true) = Upi X r π
  ext a; simp [phiOf, Upi]

open Classical in
/-- `Φ` of an instance whose constraints are the vertex constraints and `extra`. -/
lemma phi_gen (extra : List (BoolConstraint (X.n * r) ℚ)) (s h : ℤ) :
    (ConnPart.data X r ((List.finRange X.n).map (ConnPart.vertCons X r) ++ extra)).Phi s h
      (fun _ => r) =
      ∑ π : Fin X.n → Fin r, if (X.n : ℤ) = s ∧
        (∑ i : Fin r, (X.n + 1) ^ (i : ℕ) * (ConnPart.part X r π i).card : ℕ) = h ∧
        kInd (ConnPart.copies X r) (Upi X r π : Set (Fin (X.n * r))) = r
      then (extra.map fun c => c.f fun x => phiOf X r π x).prod else 0 := by
  unfold VEData.Phi
  rw [Finset.sum_filter]
  refine (sum_phi X r _ ?_).trans ?_
  rotate_left
  · refine Finset.sum_congr rfl fun π _ => ?_
    show (if ((Finset.univ.filter fun a : Fin (X.n * r) => phiOf X r π a = true).card : ℤ) = s ∧
      ((costOf (fun a : Fin (X.n * r) => (X.n + 1) ^ ((finProdFinEquiv.symm a).2 : ℕ))
        (Finset.univ.filter fun a : Fin (X.n * r) => phiOf X r π a = true) : ℕ) : ℤ) = h ∧
      (∀ i : Fin 1, (kInd (ConnPart.copies X r) {a : Fin (X.n * r) | phiOf X r π a = true} : ℤ) =
        (r : ℤ)) ∧
      ∀ F ∈ ([] : List (Finset (Fin (X.n * r)))),
        ((Finset.univ.filter fun a : Fin (X.n * r) => phiOf X r π a = true) ∩ F).Nonempty
      then ((if ∀ c ∈ ([] : List (Clause (X.n * r))), c.holds (phiOf X r π) then 1 else 0) *
        ((((List.finRange X.n).map (ConnPart.vertCons X r)) ++ extra).map
          fun c => c.f fun x => phiOf X r π x).prod * ([] : List ℚ).prod) else 0) = _
    have hU : (Finset.univ.filter fun a : Fin (X.n * r) => phiOf X r π a = true) = Upi X r π := by
      ext a; simp [phiOf, Upi]
    have hU' : {a : Fin (X.n * r) | phiOf X r π a = true} = (Upi X r π : Set (Fin (X.n * r))) := by
      ext a; simp [phiOf, Upi]
    rw [hU, hU', cost_Upi, card_Upi, List.map_append, List.prod_append, vert_prod,
      if_pos ((one_iff X r _).2 ⟨π, rfl⟩)]
    simp only [List.not_mem_nil, false_imp_iff, imp_true_iff, if_true, one_mul, List.prod_nil,
      mul_one, Fin.forall_fin_one, and_true, Nat.cast_inj]
  · intro φ hφ
    have : (((List.finRange X.n).map (ConnPart.vertCons X r) ++ extra).map
        fun c => c.f fun x => φ x).prod = 0 := by
      rw [List.map_append, List.prod_append, vert_prod, if_neg hφ, zero_mul]
    show (if _ then ((if ∀ c ∈ ([] : List (Clause (X.n * r))), c.holds φ then 1 else 0) *
        ((((List.finRange X.n).map (ConnPart.vertCons X r)) ++ extra).map
          fun c : BoolConstraint (X.n * r) ℚ => c.f fun x => φ x).prod * ([] : List ℚ).prod)
          else 0) = 0
    rw [this]; simp

lemma part_card_le (π : Fin X.n → Fin r) (i : Fin r) : (ConnPart.part X r π i).card ≤ X.n :=
  (Finset.card_le_univ _).trans (by simp)

/-- The condition of the counts is the condition of `Φ` at `φ_π`. -/
lemma cond_iff (s : Fin r → ℤ) (hs : ∀ i, 1 ≤ s i ∧ s i ≤ X.n) (π : Fin X.n → Fin r) :
    (∀ i, ((ConnPart.part X r π i).card : ℤ) = s i ∧ X.Conn (ConnPart.part X r π i)) ↔
      (((∑ i : Fin r, (X.n + 1) ^ (i : ℕ) * (ConnPart.part X r π i).card : ℕ) : ℤ) =
        ConnPart.code X r s ∧
        kInd (ConnPart.copies X r) (Upi X r π : Set (Fin (X.n * r))) = r) := by
  have hcast : (((∑ i : Fin r, (X.n + 1) ^ (i : ℕ) * (ConnPart.part X r π i).card : ℕ) : ℤ)) =
      ∑ i : Fin r, ((X.n : ℤ) + 1) ^ (i : ℕ) * ((ConnPart.part X r π i).card : ℤ) := by
    push_cast; rfl
  rw [hcast]
  constructor
  · intro h
    have hne : ∀ i, (ConnPart.part X r π i).Nonempty := fun i => by
      rw [← Finset.card_pos]; have := (h i).1; have := (hs i).1; omega
    refine ⟨?_, (kInd_iff X r π hne).2 fun i => (h i).2⟩
    unfold ConnPart.code
    exact Finset.sum_congr rfl fun i _ => by rw [(h i).1]
  · rintro ⟨h1, h2⟩
    have hc := code_inj X.n r (fun i => ((ConnPart.part X r π i).card : ℤ)) s
      (fun i => ⟨by positivity, by exact_mod_cast part_card_le X r π i⟩)
      (fun i => ⟨by have := (hs i).1; omega, (hs i).2⟩) h1
    have hne : ∀ i, (ConnPart.part X r π i).Nonempty := fun i => by
      rw [← Finset.card_pos]
      have h1 : ((ConnPart.part X r π i).card : ℤ) = s i := congrFun hc i
      have := (hs i).1; omega
    have hconn := (kInd_iff X r π hne).1 h2
    exact fun i => ⟨congrFun hc i, hconn i⟩

theorem count1_eq (s : Fin r → ℤ) (hs : ∀ i, 1 ≤ s i ∧ s i ≤ X.n) :
    (ConnPart.count1 X r s : ℚ) = (ConnPart.data1 X r).Phi X.n (ConnPart.code X r s) (fun _ => r) := by
  classical
  have hd : ConnPart.data1 X r =
      ConnPart.data X r ((List.finRange X.n).map (ConnPart.vertCons X r) ++ []) := by
    simp [ConnPart.data1]
  rw [hd, phi_gen]
  unfold ConnPart.count1
  rw [Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun π _ => ?_
  simp only [List.map_nil, List.prod_nil, true_and]
  have := cond_iff X r s hs π
  push_cast at this
  by_cases hq : ∀ i, ((ConnPart.part X r π i).card : ℤ) = s i ∧ X.Conn (ConnPart.part X r π i)
  · rw [if_pos hq, if_pos (this.1 hq)]
  · rw [if_neg hq, if_neg (fun h => hq (this.2 h))]

theorem count2_eq (s : Fin r → ℤ) (j : ℕ) (hs : ∀ i, 1 ≤ s i ∧ s i ≤ X.n) :
    (ConnPart.count2 X r s j : ℚ) = ∑ j0 ∈ Finset.Icc 1 (X.m + 1),
      nu X.m j j0 * (ConnPart.data2 X r j0).Phi X.n (ConnPart.code X r s) (fun _ => r) := by
  classical
  have e : ∀ j0 : ℕ, (ConnPart.data2 X r j0).Phi X.n (ConnPart.code X r s) (fun _ => r) =
      ∑ π : Fin X.n → Fin r, (if ((∑ i : Fin r, (X.n + 1) ^ (i : ℕ) *
        (ConnPart.part X r π i).card : ℕ) : ℤ) = ConnPart.code X r s ∧
        kInd (ConnPart.copies X r) (Upi X r π : Set (Fin (X.n * r))) = r then (1 : ℚ) else 0) *
        (j0 : ℚ) ^ ConnPart.cut X r π := by
    intro j0
    unfold ConnPart.data2
    rw [phi_gen]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [edge_prod]
    simp only [true_and]
    split_ifs <;> simp
  simp_rw [e]
  rw [interp1 _ _ (fun π => ConnPart.cut X r π) X.m j (fun π _ => List.countP_le_length)]
  unfold ConnPart.count2
  rw [Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun π _ => ?_
  have := cond_iff X r s hs π
  push_cast at this
  by_cases hq : ∀ i, ((ConnPart.part X r π i).card : ℤ) = s i ∧ X.Conn (ConnPart.part X r π i)
  · rw [if_pos (this.1 hq)]
    by_cases hj : ConnPart.cut X r π = j
    · simp [hq, hj]
    · simp [hq, hj]
  · rw [if_neg (fun h => hq (this.2 h))]
    simp [hq]

/-! ## Sizes -/

lemma card_vert (v : Fin X.n) : (ConnPart.vertCons X r v).scope.card = r := by
  simp only [ConnPart.vertCons, bcOf]
  rw [Finset.card_image_of_injective _ (fun i j h => (xi_inj X r h).2)]
  simp

lemma card_edge (j0 : ℚ) : ∀ c ∈ ConnPart.edgeCons X r j0, c.scope.card = 2 * r := by
  intro c hc
  unfold ConnPart.edgeCons at hc
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hc
  have hne : e.1 ≠ e.2 := ((mem_edgeList X.G e).1 he).1.ne
  simp only [bcOf]
  rw [Finset.card_union_of_disjoint]
  · rw [Finset.card_image_of_injective _ (fun i j h => (xi_inj X r h).2),
      Finset.card_image_of_injective _ (fun i j h => (xi_inj X r h).2)]
    simp; ring
  · rw [Finset.disjoint_left]
    intro a ha hb
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at ha hb
    obtain ⟨i, rfl⟩ := ha
    obtain ⟨j, hj⟩ := hb
    exact hne (xi_inj X r hj).1.symm

lemma width_vert : (((List.finRange X.n).map (ConnPart.vertCons X r)).map
    fun c => c.scope.card).sum = X.n * r := by
  rw [List.map_map]
  have : ((fun c : BoolConstraint (X.n * r) ℚ => c.scope.card) ∘ ConnPart.vertCons X r) =
      fun _ => r := funext (card_vert X r)
  rw [this, List.map_const', List.sum_replicate]; simp

lemma width_edge (j0 : ℚ) : ((ConnPart.edgeCons X r j0).map fun c => c.scope.card).sum =
    2 * r * X.m := by
  rw [List.map_congr_left (card_edge X r j0), List.map_const', List.sum_replicate]
  simp [ConnPart.edgeCons, VGraph.m, mul_comm]

lemma S_data (cons : List (BoolConstraint (X.n * r) ℚ)) :
    (ConnPart.data X r cons).S = 2 * (X.n * r) + (cons.map fun c => c.scope.card).sum := by
  simp only [VEData.S, ComponentRCSPInstance.S, ConnPart.data, ComponentRCSPInstance.n, BoolInst.totalWidth,
    List.length_nil, Finset.univ_unique, Finset.sum_singleton, add_zero]
  ring

lemma m_copies : (ConnPart.data X r []).Dk.D.m ≤ r * X.m := by
  classical
  let f : Fin r × (Fin X.n × Fin X.n) → Sym2 (Fin (X.n * r)) := fun p =>
    s(ConnPart.xi X r p.2.1 p.1, ConnPart.xi X r p.2.2 p.1)
  have hsub : (ConnPart.copies X r).edgeSet ⊆
      ↑((Finset.univ ×ˢ (edgeList X.G).toFinset).image f) := by
    intro e he
    induction e using Sym2.ind with
    | h a b =>
      rw [SimpleGraph.mem_edgeSet] at he
      obtain ⟨h2, hG⟩ := adj_copies X r he
      simp only [Finset.coe_image, Finset.coe_product, Finset.coe_univ, List.coe_toFinset,
        Set.mem_image, Set.mem_prod, Set.mem_univ, true_and, Set.mem_setOf_eq, Prod.exists]
      rcases lt_or_gt_of_ne hG.ne with hlt | hlt
      · refine ⟨p2 X r a, p1 X r a, p1 X r b, (mem_edgeList X.G _).2 ⟨hlt, hG⟩, ?_⟩
        simp only [f]
        rw [xi_p, h2, xi_p]
      · refine ⟨p2 X r a, p1 X r b, p1 X r a, (mem_edgeList X.G _).2 ⟨hlt, hG.symm⟩, ?_⟩
        simp only [f]
        rw [h2, xi_p, ← h2, xi_p, Sym2.eq_swap]
  have h1 := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset] at h1
  have h2 := Finset.card_image_le (s := Finset.univ ×ˢ (edgeList X.G).toFinset) (f := f)
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fin] at h2
  have h3 : (edgeList X.G).toFinset.card ≤ X.m := List.toFinset_card_le _
  have : (ConnPart.data X r []).Dk.D.m = (ConnPart.copies X r).edgeSet.ncard := by
    simp [ComponentRCSPInstance.m, ConnPart.data]
  rw [this]
  calc _ ≤ _ := h1
    _ ≤ _ := h2
    _ ≤ r * X.m := Nat.mul_le_mul_left _ h3

lemma m_data (cons : List (BoolConstraint (X.n * r) ℚ)) :
    (ConnPart.data X r cons).Dk.D.m = (ConnPart.data X r []).Dk.D.m := rfl

lemma ratBits_vert (v : Fin X.n) (b) : ratBits ((ConnPart.vertCons X r v).f b) ≤ 3 := by
  simp only [ConnPart.vertCons, bcOf]
  split_ifs
  · rw [ratBits_one]
  · rw [ratBits_zero]; omega

lemma ratBits_edge (j0 : ℕ) : ∀ c ∈ ConnPart.edgeCons X r (j0 : ℚ), ∀ b,
    ratBits (c.f b) ≤ j0 + 3 := by
  intro c hc b
  unfold ConnPart.edgeCons at hc
  obtain ⟨e, -, rfl⟩ := List.mem_map.1 hc
  have key : ∀ (P : Prop) [Decidable P], ratBits (if P then (1 : ℚ) else (j0 : ℚ)) ≤ j0 + 3 := by
    intro P _; split_ifs
    · rw [ratBits_one]; omega
    · exact (ratBits_nat_le j0).trans (by omega)
  exact key _

lemma cast_width (l : List (BoolConstraint (X.n * r) ℚ)) :
    (l.map fun c => (c.scope.card : ℝ)).sum = (((l.map fun c => c.scope.card).sum : ℕ) : ℝ) := by
  induction l with
  | nil => simp
  | cons c l ih => simp [ih]

/-- Generic encoding bound for the instances. -/
lemma enc_data (cons : List (BoolConstraint (X.n * r) ℚ)) (hn : 1 ≤ X.n) (hr : 2 ≤ r)
    (hB : ∀ c ∈ cons, c.scope.card ≤ 2 * r)
    (hR : ∀ c ∈ cons, ∀ b, ratBits (c.f b) ≤ (ConnPart.data X r cons).S + 3)
    (hlen : cons.length ≤ (ConnPart.data X r cons).S) :
    (ConnPart.data X r cons).encLen ≤
      (ConnPart.data X r cons).S ^ (3 + r + 3 + ((4 + 4 ^ (r + 1)) + 23)) := by
  set S := (ConnPart.data X r cons).S with hSdef
  have hS := S_data X r cons
  have hnr : X.n * r ≤ S := by omega
  have hrS : r ≤ S := by nlinarith
  have hn1 : X.n + 1 ≤ S := by nlinarith
  have hS1 : 1 ≤ S := by omega
  refine encLen_le _ (4 + 4 ^ (r + 1)) 3 r (by omega) ?_ (by simp [ConnPart.data])
    (by show 1 ≤ S; omega) (by show X.n * r ≤ S; exact hnr) ?_
  · show (cons.map boolConsLen).sum + 0 ≤ _
    have hc : ∀ c ∈ cons, boolConsLen c ≤ (4 + 4 ^ (r + 1)) * S ^ 2 := by
      intro c hc
      refine (boolConsLen_le c _ (hR c hc)).trans ?_
      have h1 : c.scope.card * (Nat.size (X.n * r) + 1) ≤ (2 * S) * (S + 1) :=
        Nat.mul_le_mul (by have := hB c hc; omega) (by have := size_le_self (X.n * r); omega)
      have h2 : 2 ^ c.scope.card ≤ 4 ^ r := by
        calc 2 ^ c.scope.card ≤ 2 ^ (2 * r) := Nat.pow_le_pow_right (by norm_num) (hB c hc)
          _ = 4 ^ r := by rw [pow_mul]; norm_num
      have h3 : 2 ^ c.scope.card * (S + 3) ≤ 4 ^ r * (4 * S) :=
        Nat.mul_le_mul h2 (by omega)
      have h4 : 4 ^ r * (4 * S) ≤ 4 ^ (r + 1) * S ^ 2 := by
        have hSS : S ≤ S ^ 2 := by nlinarith
        calc 4 ^ r * (4 * S) ≤ 4 ^ r * (4 * S ^ 2) := Nat.mul_le_mul_left _ (by omega)
          _ = 4 ^ (r + 1) * S ^ 2 := by ring
      nlinarith
    have := List.sum_le_length_nsmul (cons.map boolConsLen) _ (by
      intro x hx; obtain ⟨c, hc', rfl⟩ := List.mem_map.1 hx; exact hc c hc')
    simp only [List.length_map, smul_eq_mul] at this
    calc _ ≤ cons.length * ((4 + 4 ^ (r + 1)) * S ^ 2) := by omega
      _ ≤ S * ((4 + 4 ^ (r + 1)) * S ^ 2) := Nat.mul_le_mul_right _ hlen
      _ = (4 + 4 ^ (r + 1)) * S ^ 3 := by ring
  · intro a
    show (X.n + 1) ^ ((finProdFinEquiv.symm a).2 : ℕ) ≤ S ^ r
    calc (X.n + 1) ^ ((finProdFinEquiv.symm a).2 : ℕ) ≤ (X.n + 1) ^ r :=
          Nat.pow_le_pow_right (by omega) (finProdFinEquiv.symm a).2.isLt.le
      _ ≤ S ^ r := Nat.pow_le_pow_left hn1 r

end PaperII.Batch3.ConnPartProof

namespace PaperII.Batch3

open ConnPartProof ConnCommon PaperII.VEWide PaperII.Batch2 PaperII.Batch1 in
theorem corConnectedPartitionsR : CorConnectedPartitionsR := by
  intro r hr
  set c := 3 + r + 3 + ((4 + 4 ^ (r + 1)) + 23) with hc
  refine ⟨c, fun X => ⟨fun s hs => count1_eq X r s hs, fun s j hs => count2_eq X r s j hs, ?_, ?_, ?_⟩⟩
  · show (ConnPart.data X r _).S = _
    rw [S_data, width_vert]; ring
  · intro hn
    have hS : (ConnPart.data1 X r).S = 3 * (X.n * r) := by
      show (ConnPart.data X r _).S = _
      rw [S_data, width_vert]; ring
    have hn1 : X.n + 1 ≤ (ConnPart.data1 X r).S := by rw [hS]; nlinarith
    refine ⟨le_rfl, fun c hc => ?_, fun a b h => h, fun a => ?_, ?_⟩
    · obtain ⟨v, -, rfl⟩ := List.mem_map.1 hc
      exact le_of_eq (card_vert X r v)
    · show (X.n + 1) ^ ((finProdFinEquiv.symm a).2 : ℕ) ≤ _
      exact (Nat.pow_le_pow_right (by omega) (finProdFinEquiv.symm a).2.isLt.le).trans
        (Nat.pow_le_pow_left hn1 r)
    · refine enc_data X r _ hn hr (fun c hc => ?_) (fun c hc b => ?_) ?_
      · obtain ⟨v, -, rfl⟩ := List.mem_map.1 hc
        rw [card_vert]; omega
      · obtain ⟨v, -, rfl⟩ := List.mem_map.1 hc
        exact (ratBits_vert X r v b).trans (by omega)
      · show _ ≤ (ConnPart.data1 X r).S
        rw [hS]; simp; nlinarith
  · intro j0 _ hj0
    have hS : (ConnPart.data2 X r j0).S = 3 * (X.n * r) + 2 * r * X.m := by
      show (ConnPart.data X r _).S = _
      rw [S_data, List.map_append, List.sum_append, width_vert, width_edge]; ring
    have hmc := m_copies X r
    have hB : ∀ c ∈ (List.finRange X.n).map (ConnPart.vertCons X r) ++
        ConnPart.edgeCons X r (j0 : ℚ), c.scope.card ≤ 2 * r := by
      intro c hc
      rcases List.mem_append.1 hc with hc | hc
      · obtain ⟨v, -, rfl⟩ := List.mem_map.1 hc
        rw [card_vert]; omega
      · rw [card_edge X r _ c hc]
    have henc : 1 ≤ X.n → (ConnPart.data2 X r j0).encLen ≤ (ConnPart.data2 X r j0).S ^ c := by
      intro hn
      refine enc_data X r _ hn hr hB (fun c hc b => ?_) ?_
      · have hS' : (ConnPart.data X r ((List.finRange X.n).map (ConnPart.vertCons X r) ++
            ConnPart.edgeCons X r (j0 : ℚ))).S = 3 * (X.n * r) + 2 * r * X.m := hS
        rw [hS']
        rcases List.mem_append.1 hc with hc | hc
        · obtain ⟨v, -, rfl⟩ := List.mem_map.1 hc
          exact (ratBits_vert X r v b).trans (by omega)
        · refine (ratBits_edge X r j0 c hc b).trans ?_
          have : X.m + 1 ≤ 3 * (X.n * r) + 2 * r * X.m := by nlinarith
          omega
      · show _ ≤ (ConnPart.data2 X r j0).S
        rw [hS]; simp [ConnPart.edgeCons, VGraph.m]; nlinarith
    have hκ : ∀ a : Fin (X.n * r), (X.n + 1) ^ ((finProdFinEquiv.symm a).2 : ℕ) ≤ (X.n + 1) ^ r :=
      fun a => Nat.pow_le_pow_right (by omega) (finProdFinEquiv.symm a).2.isLt.le
    have hSo : (ofVE (ConnPart.data2 X r j0)).S = 2 * r * X.n := by
      rw [S_ofVE]
      simp [ConnPart.data2, ConnPart.data, ComponentRCSPInstance.n]; ring
    refine ⟨by rw [hS]; nlinarith, ?_, fun hn => ⟨le_rfl, fun c hc => hB c hc, fun a b h => h,
      fun a => ?_, henc hn⟩, hSo, ?_, ?_, fun hn => ?_⟩
    · unfold VEData.S'
      have hm2 : (ConnPart.data2 X r j0).Dk.D.m ≤ r * X.m := hmc
      have hcl : (ConnPart.data2 X r j0).Dk.D.clauses.length = 0 := rfl
      have hF : ((ConnPart.data2 X r j0).F.map Finset.card).sum = 0 := rfl
      rw [hS, hcl, hF]
      nlinarith
    · have hn1 : X.n + 1 ≤ (ConnPart.data2 X r j0).S := by
        rw [hS]; nlinarith
      exact (hκ a).trans (Nat.pow_le_pow_left hn1 r)
    · rw [L_ofVE]
      show ((((List.finRange X.n).map (ConnPart.vertCons X r) ++
        ConnPart.edgeCons X r (j0 : ℚ)) ++ []).map
          fun c : BoolConstraint (X.n * r) ℚ => (c.scope.card : ℝ)).sum = _
      rw [List.append_nil, List.map_append, List.sum_append, cast_width, cast_width, width_vert,
        width_edge]
      push_cast; ring
    · have hBw := Bw_ofVE_le (ConnPart.data2 X r j0) (2 * r) fun c hc => by
        have hc' : c ∈ (List.finRange X.n).map (ConnPart.vertCons X r) ++
            ConnPart.edgeCons X r (j0 : ℚ) :=
          (List.mem_append.1 hc).elim id (fun h => absurd h List.not_mem_nil)
        exact hB c hc'
      push_cast at hBw
      exact hBw
    · refine ofVE_ok _ r c (le_rfl) (fun x => Or.inl ⟨0, x, rfl⟩) (fun a b h => h) (fun a => ?_)
        (henc hn)
      have hn1 : X.n + 1 ≤ (ofVE (ConnPart.data2 X r j0)).S := by rw [hSo]; nlinarith
      exact (hκ a).trans (Nat.pow_le_pow_left hn1 r)

end PaperII.Batch3

#print axioms PaperII.Batch3.corConnectedPartitionsR
