/-
Proof of `cor:connected-separators`, reduction form (`PaperII.Batch3.CorConnectedSeparatorsR`).
Does not depend on `TandonHyp`.

* `sum_section`: the assignments of nonzero weight are `x_v = 1[v ∈ U]`, `x'_v = 1 - x_v`.
* `reach_iff` (graph lemma): in `G - U` plus a path through the vertices of `T`, two vertices are
  joined iff they are joined in `G - U` or both reach `T` there.
* `card_sup_path`: `k((G + path)[W]) - 1 = k(G[W]) - (number of components of G[W] meeting T)`,
  so `k((G + path)[W]) = k(G[W]) - |T| + 1` iff the vertices of `T` lie in distinct components.
-/
import PaperII.Proofs.ConnTools

namespace PaperII.Batch3.SepProof

open PaperII PaperII.Batch1 PaperII.Batch2 PaperII.Batch3 PaperII.ConnTools

/-! ## Adding a path through `T` -/

section Path

variable {n : ℕ} (G : SimpleGraph (Fin n)) (L : List (Fin n)) (W : Set (Fin n))

/-- The path through the list `L`. -/
def pathOf : SimpleGraph (Fin n) := SimpleGraph.fromRel fun a b => (a, b) ∈ L.zip L.tail

lemma mem_of_pathOf {a b : Fin n} (h : (pathOf L).Adj a b) : a ∈ L ∧ b ∈ L := by
  rw [pathOf, SimpleGraph.fromRel_adj] at h
  rcases h.2 with h' | h'
  · have := List.of_mem_zip h'
    exact ⟨this.1, List.mem_of_mem_tail this.2⟩
  · have := List.of_mem_zip h'
    exact ⟨List.mem_of_mem_tail this.2, this.1⟩

lemma le_sup_induce : G.induce W ≤ (G ⊔ pathOf L).induce W := fun _ _ h => Or.inl h

variable (hW : ∀ x ∈ L, x ∈ W)
include hW

lemma reach_list (hnd : L.Nodup) (i : ℕ) (hi : i < L.length) :
    ((G ⊔ pathOf L).induce W).Reachable ⟨L[0], hW _ (List.getElem_mem _)⟩
      ⟨L[i], hW _ (List.getElem_mem _)⟩ := by
  induction i with
  | zero => rfl
  | succ i ih =>
    refine (ih (by omega)).trans (SimpleGraph.Adj.reachable ?_)
    show (G ⊔ pathOf L).Adj L[i] L[i + 1]
    right
    rw [pathOf, SimpleGraph.fromRel_adj]
    refine ⟨fun h => ?_, Or.inl ?_⟩
    · have := (List.Nodup.getElem_inj_iff hnd).mp h; omega
    · have hz : i < (L.zip L.tail).length := by simp; omega
      have := List.getElem_mem hz
      simpa [List.getElem_zip, List.getElem_tail] using this

lemma reach_mem (hnd : L.Nodup) (a b : Fin n) (ha : a ∈ L) (hb : b ∈ L) :
    ((G ⊔ pathOf L).induce W).Reachable ⟨a, hW a ha⟩ ⟨b, hW b hb⟩ := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
  exact (reach_list G L W hW hnd i hi).symm.trans (reach_list G L W hW hnd j hj)

/-- "`u` reaches the list in `G[W]`". -/
def ReachL (u : W) : Prop := ∃ t, ∃ ht : t ∈ L, (G.induce W).Reachable u ⟨t, hW t ht⟩

lemma reach_iff (hnd : L.Nodup) (u v : W) :
    ((G ⊔ pathOf L).induce W).Reachable u v ↔
      (G.induce W).Reachable u v ∨ (ReachL G L W hW u ∧ ReachL G L W hW v) := by
  constructor
  · rintro ⟨w⟩
    induction w with
    | nil => exact Or.inl (SimpleGraph.Reachable.refl _)
    | @cons u w v hadj _ ih =>
      rcases hadj with hG | hP
      · have hr : (G.induce W).Reachable u w := SimpleGraph.Adj.reachable hG
        rcases ih with h | ⟨⟨t, ht, hwt⟩, hv⟩
        · exact Or.inl (hr.trans h)
        · exact Or.inr ⟨⟨t, ht, hr.trans hwt⟩, hv⟩
      · obtain ⟨hu, hw⟩ := mem_of_pathOf L hP
        have hu' : ReachL G L W hW u := ⟨u, hu, SimpleGraph.Reachable.refl _⟩
        rcases ih with h | ⟨_, hv⟩
        · exact Or.inr ⟨hu', ⟨w, hw, h.symm⟩⟩
        · exact Or.inr ⟨hu', hv⟩
  · rintro (h | ⟨⟨t, ht, hut⟩, ⟨t', ht', hvt⟩⟩)
    · exact h.mono (le_sup_induce G L W)
    · exact (hut.mono (le_sup_induce G L W)).trans
        ((reach_mem G L W hW hnd t t' ht ht').trans (hvt.mono (le_sup_induce G L W)).symm)

open Classical in
/-- The components of `G[W]` meeting the list. -/
noncomputable def compsL : Finset (G.induce W).ConnectedComponent :=
  L.toFinset.attach.image fun t => (G.induce W).connectedComponentMk ⟨t.1, hW t.1 (List.mem_toFinset.mp t.2)⟩

open Classical in
lemma card_sup_path (hnd : L.Nodup) (hne : L ≠ []) :
    Nat.card (G.induce W).ConnectedComponent =
      (compsL G L W hW).card + (Nat.card ((G ⊔ pathOf L).induce W).ConnectedComponent - 1) := by
  classical
  set K := G.induce W
  set K3 := (G ⊔ pathOf L).induce W
  have hle : K ≤ K3 := le_sup_induce G L W
  let f := SimpleGraph.ConnectedComponent.map (SimpleGraph.Hom.ofLE hle)
  have hf : ∀ u : W, f (K.connectedComponentMk u) = K3.connectedComponentMk u := fun u => rfl
  obtain ⟨t0, ht0⟩ : ∃ t0, t0 ∈ L := List.exists_mem_of_ne_nil L hne
  let d0 := K3.connectedComponentMk ⟨t0, hW t0 ht0⟩
  have hA : ∀ c, c ∈ compsL G L W hW ↔ ∃ u, c = K.connectedComponentMk u ∧ ReachL G L W hW u := by
    intro c
    simp only [compsL, Finset.mem_image, Finset.mem_attach, true_and]
    constructor
    · rintro ⟨⟨t, ht⟩, rfl⟩
      exact ⟨_, rfl, t, by simpa using ht, SimpleGraph.Reachable.refl _⟩
    · rintro ⟨u, rfl, t, ht, hut⟩
      exact ⟨⟨t, by simpa using ht⟩, (SimpleGraph.ConnectedComponent.sound hut).symm⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    ← Finset.card_univ, ← Finset.card_univ (α := K3.ConnectedComponent)]
  rw [← Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := (· ∈ compsL G L W hW))]
  have h1 : (Finset.univ.filter (· ∈ compsL G L W hW)) = compsL G L W hW := by ext; simp
  rw [h1]
  congr 1
  rw [← Finset.card_erase_of_mem (Finset.mem_univ d0)]
  refine Finset.card_bij (fun c _ => f c) ?_ ?_ ?_
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    intro hfc
    induction c using SimpleGraph.ConnectedComponent.ind with
    | h u =>
      rw [hf] at hfc
      have := SimpleGraph.ConnectedComponent.exact hfc
      rw [reach_iff G L W hW hnd] at this
      rcases this with h | ⟨h, -⟩
      · exact hc ((hA _).mpr ⟨u, rfl, t0, ht0, h⟩)
      · exact hc ((hA _).mpr ⟨u, rfl, h⟩)
  · intro c hc c' hc' hcc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc hc'
    induction c using SimpleGraph.ConnectedComponent.ind with
    | h u =>
    induction c' using SimpleGraph.ConnectedComponent.ind with
    | h u' =>
      have := SimpleGraph.ConnectedComponent.exact
        (show K3.connectedComponentMk u = K3.connectedComponentMk u' from hcc)
      rw [reach_iff G L W hW hnd] at this
      rcases this with h | ⟨h, -⟩
      · exact SimpleGraph.ConnectedComponent.sound h
      · exact (hc ((hA _).mpr ⟨u, rfl, h⟩)).elim
  · intro d hd
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hd
    obtain ⟨c, rfl⟩ := SimpleGraph.ConnectedComponent.surjective_map_ofLE hle d
    refine ⟨c, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro hc
    obtain ⟨u, rfl, t, ht, hut⟩ := (hA c).mp hc
    apply hd
    show f (K.connectedComponentMk u) = d0
    rw [hf]
    exact SimpleGraph.ConnectedComponent.sound
      ((hut.mono hle).trans (reach_mem G L W hW hnd t t0 ht ht0))

open Classical in
lemma compsL_card_le : (compsL G L W hW).card ≤ L.toFinset.card := by
  unfold compsL
  exact Finset.card_image_le.trans (by simp)

open Classical in
lemma compsL_pos (hne : L ≠ []) : 1 ≤ (compsL G L W hW).card := by
  obtain ⟨t0, ht0⟩ : ∃ t0, t0 ∈ L := List.exists_mem_of_ne_nil L hne
  refine Finset.card_pos.mpr ⟨_, Finset.mem_image.mpr ⟨⟨t0, List.mem_toFinset.mpr ht0⟩,
    Finset.mem_attach _ _, rfl⟩⟩

open Classical in
lemma compsL_card_iff : (compsL G L W hW).card = L.toFinset.card ↔
    ∀ t (ht : t ∈ L) t' (ht' : t' ∈ L), t ≠ t' →
      ¬ (G.induce W).Reachable ⟨t, hW t ht⟩ ⟨t', hW t' ht'⟩ := by
  classical
  unfold compsL
  rw [← Finset.card_attach (s := L.toFinset)]
  rw [Finset.card_image_iff]
  constructor
  · intro hinj t ht t' ht' hne hr
    have := hinj (Finset.mem_coe.mpr (Finset.mem_attach _ ⟨t, List.mem_toFinset.mpr ht⟩))
      (Finset.mem_coe.mpr (Finset.mem_attach _ ⟨t', List.mem_toFinset.mpr ht'⟩))
      (SimpleGraph.ConnectedComponent.sound hr)
    exact hne (congrArg Subtype.val this)
  · intro h a _ b _ hab
    by_contra hne
    exact h a.1 (List.mem_toFinset.mp a.2) b.1 (List.mem_toFinset.mp b.2)
      (fun e => hne (Subtype.ext e)) (SimpleGraph.ConnectedComponent.exact hab)

lemma card_comp_le_W : Nat.card (G.induce W).ConnectedComponent ≤ Nat.card ↥W := by
  refine Nat.card_le_card_of_surjective (G.induce W).connectedComponentMk fun c => ?_
  induction c using SimpleGraph.ConnectedComponent.ind with
  | h u => exact ⟨u, rfl⟩

lemma card_comp_pos (hne : L ≠ []) (G' : SimpleGraph (Fin n)) :
    1 ≤ Nat.card (G'.induce W).ConnectedComponent := by
  obtain ⟨t0, ht0⟩ : ∃ t0, t0 ∈ L := List.exists_mem_of_ne_nil L hne
  have : Nonempty (G'.induce W).ConnectedComponent :=
    ⟨(G'.induce W).connectedComponentMk ⟨t0, hW t0 ht0⟩⟩
  exact Nat.card_pos

open Classical in
/-- The sum over `q` in the proof: `Σ_{q ∈ [N]} 1[k = q, k₃ = q - p + 1] = 1[distinct components]`. -/
lemma sum_q (hnd : L.Nodup) (hne : L ≠ []) (N : ℕ) (hN : Nat.card ↥W ≤ N) :
    (∑ q ∈ Finset.Icc 1 N, if (kInd G W : ℤ) = q ∧
        (kInd (G ⊔ pathOf L) W : ℤ) = q - L.toFinset.card + 1 then (1 : ℚ) else 0) =
      if ∀ t (ht : t ∈ L) t' (ht' : t' ∈ L), t ≠ t' →
        ¬ (G.induce W).Reachable ⟨t, hW t ht⟩ ⟨t', hW t' ht'⟩ then 1 else 0 := by
  classical
  have hk := card_sup_path G L W hW hnd hne
  have hk3 := card_comp_pos L W hW hne (G ⊔ pathOf L)
  have hA1 := compsL_pos G L W hW hne
  have hA2 := compsL_card_le G L W hW
  have hkW := card_comp_le_W G L W hW
  unfold kInd
  set k := Nat.card (G.induce W).ConnectedComponent
  set k3 := Nat.card ((G ⊔ pathOf L).induce W).ConnectedComponent
  rw [Finset.sum_congr rfl (g := fun q => if q = k then
      (if (k3 : ℤ) = k - L.toFinset.card + 1 then (1 : ℚ) else 0) else 0)]
  · rw [Finset.sum_ite_eq']
    rw [if_pos (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
    congr 1
    rw [← compsL_card_iff G L W hW]
    apply propext
    constructor <;> intro h <;> omega
  · intro q _
    by_cases hq : q = k
    · subst hq; simp
    · have : ¬ ((k : ℤ) = q) := by exact_mod_cast (Ne.symm hq)
      simp [hq, this]

end Path

/-! ## The instances -/

variable (X : VGraph)

/-- The assignment `x_v = x v`, `x'_v = ¬x v`. -/
def ι (x : Fin X.n → Bool) : Fin (2 * X.n) → Bool := fun y =>
  if (finProdFinEquiv.symm y).1 = 0 then x (finProdFinEquiv.symm y).2 else !x (finProdFinEquiv.symm y).2

lemma ι_0 (x : Fin X.n → Bool) (v : Fin X.n) : ι X x (xq (0 : Fin 2) v) = x v := by
  simp [ι, xq]

lemma ι_1 (x : Fin X.n → Bool) (v : Fin X.n) : ι X x (xq (1 : Fin 2) v) = !x v := by
  simp [ι, xq]

lemma ι_inj : Function.Injective (ι X) := fun x x' h => by
  funext v; have := congrFun h (xq 0 v); rwa [ι_0, ι_0] at this

lemma eq_ι (φ : Fin (2 * X.n) → Bool) (h : ∀ v, φ (xq (0 : Fin 2) v) ≠ φ (xq (1 : Fin 2) v)) :
    φ = ι X (fun v => φ (xq 0 v)) := by
  funext y
  obtain ⟨⟨j, v⟩, rfl⟩ := finProdFinEquiv.surjective y
  have hy : finProdFinEquiv (j, v) = xq j v := rfl
  rw [hy]
  fin_cases j
  · simp [ι_0]
  · have := h v
    simp only [Fin.mk_one, ι_1]
    revert this; cases φ (xq 0 v) <;> cases φ (xq 1 v) <;> simp

lemma pairCons_eval (T : Finset (Fin X.n)) (v : Fin X.n) (φ : Fin (2 * X.n) → Bool) :
    ((Sep.pairCons X T v).f fun x => φ x) =
      if φ (xq (0 : Fin 2) v) ≠ φ (xq (1 : Fin 2) v) ∧ ¬ (v ∈ T ∧ φ (xq (0 : Fin 2) v) = true)
      then 1 else 0 := by
  unfold Sep.pairCons bcOf
  simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, dite_true]
  congr 1
  apply propext
  cases φ (xq 0 v) <;> cases φ (xq 1 v) <;> simp

lemma weight_pairs (T : Finset (Fin X.n)) (φ : Fin (2 * X.n) → Bool) :
    (((List.finRange X.n).map (Sep.pairCons X T)).map fun c => c.f fun x => φ x).prod =
      if ∀ v, φ (xq (0 : Fin 2) v) ≠ φ (xq (1 : Fin 2) v) ∧ ¬ (v ∈ T ∧ φ (xq (0 : Fin 2) v) = true)
      then 1 else 0 := by
  rw [List.map_map]
  convert prod_map_eq_ite (List.finRange X.n) _ (fun v => φ (xq (0 : Fin 2) v) ≠ φ (xq (1 : Fin 2) v) ∧
    ¬ (v ∈ T ∧ φ (xq (0 : Fin 2) v) = true)) (fun v _ => pairCons_eval X T v φ) using 1
  · rfl
  · simp

lemma set_ι0 (x : Fin X.n → Bool) :
    {v | ι X x (xq (0 : Fin 2) v) = true} = ((boolEquiv X.n x : Finset (Fin X.n)) : Set (Fin X.n)) := by
  ext v; simp [ι_0, boolEquiv]

lemma set_ι1 (x : Fin X.n → Bool) :
    {v | ι X x (xq (1 : Fin 2) v) = true} = (((boolEquiv X.n x)ᶜ : Finset (Fin X.n)) : Set (Fin X.n)) := by
  ext v; simp [ι_1, boolEquiv]

lemma U1 (x : Fin X.n → Bool) : (Sep.data1 X).U (ι X x) = boolEquiv X.n x := by
  show Finset.univ.filter (fun v => ι X x (xq 0 v) = true) = Finset.univ.filter fun v => x v = true
  simp [ι_0]

lemma U2 (T : Finset (Fin X.n)) (x : Fin X.n → Bool) : (Sep.data2 X T).U (ι X x) = boolEquiv X.n x := by
  show Finset.univ.filter (fun v => ι X x (xq 0 v) = true) = Finset.univ.filter fun v => x v = true
  simp [ι_0]

lemma weight1 (φ : Fin (2 * X.n) → Bool) : (Sep.data1 X).Dk.weight φ =
    if ∀ v, φ (xq (0 : Fin 2) v) ≠ φ (xq (1 : Fin 2) v) ∧ ¬ (v ∈ (∅ : Finset (Fin X.n)) ∧
      φ (xq (0 : Fin 2) v) = true) then 1 else 0 := by
  show (if ∀ c ∈ ([] : List (Clause (2 * X.n))), c.holds φ then 1 else 0) *
    (((List.finRange X.n).map (Sep.pairCons X ∅)).map fun c => c.f fun x => φ x).prod *
      (([] : List (BoolConstraint (2 * X.n) ℚ)).map fun c => c.f fun x => φ x).prod = _
  rw [weight_pairs]; simp

lemma weight2 (T : Finset (Fin X.n)) (φ : Fin (2 * X.n) → Bool) : (Sep.data2 X T).Dk.weight φ =
    if ∀ v, φ (xq (0 : Fin 2) v) ≠ φ (xq (1 : Fin 2) v) ∧ ¬ (v ∈ T ∧
      φ (xq (0 : Fin 2) v) = true) then 1 else 0 := by
  show (if ∀ c ∈ ([] : List (Clause (2 * X.n))), c.holds φ then 1 else 0) *
    (((List.finRange X.n).map (Sep.pairCons X T)).map fun c => c.f fun x => φ x).prod *
      (([] : List (BoolConstraint (2 * X.n) ℚ)).map fun c => c.f fun x => φ x).prod = _
  rw [weight_pairs]; simp

lemma ι_ne (x : Fin X.n → Bool) (v : Fin X.n) : ι X x (xq (0 : Fin 2) v) ≠ ι X x (xq (1 : Fin 2) v) := by
  rw [ι_0, ι_1]; cases x v <;> simp

lemma count1_eq (s h a b : ℤ) : (Sep.count1 X s h a b : ℚ) = (Sep.data1 X).Phi s h ![a, b] := by
  classical
  rw [phi_eq_sum, Sep.count1, card_filter_eq_sum]
  symm
  refine (sum_eq_of_section (ι X) (ι_inj X) _ (fun x => if (boolEquiv X.n x).card = s ∧
      (costOf X.κ (boolEquiv X.n x) : ℤ) = h ∧ (kInd X.G (boolEquiv X.n x : Set (Fin X.n)) : ℤ) = a ∧
      (kInd X.G (((boolEquiv X.n x)ᶜ : Finset (Fin X.n)) : Set (Fin X.n)) : ℤ) = b then 1 else 0)
      ?_ ?_).trans (Equiv.sum_comp (boolEquiv X.n) (fun U => if (U.card : ℤ) = s ∧
        (costOf X.κ U : ℤ) = h ∧ (kInd X.G (U : Set (Fin X.n)) : ℤ) = a ∧
        (kInd X.G ((Uᶜ : Finset (Fin X.n)) : Set (Fin X.n)) : ℤ) = b then 1 else 0))
  · intro φ hφ
    have hw : (Sep.data1 X).Dk.weight φ = 0 := by
      have : ¬ ∀ v, φ (xq (0 : Fin 2) v) ≠ φ (xq (1 : Fin 2) v) := fun h' => hφ _ (eq_ι X φ h').symm
      push_neg at this
      obtain ⟨v, hv⟩ := this
      rw [weight1, if_neg (fun h' => (h' v).1 hv)]
    simp [hw]
  · intro x
    have hw : (Sep.data1 X).Dk.weight (ι X x) = 1 := by
      rw [weight1, if_pos]
      intro v; exact ⟨ι_ne X x v, by simp⟩
    have hk0 : (Sep.data1 X).Dk.D.kSel (ι X x) 0 = kInd X.G (boolEquiv X.n x : Set (Fin X.n)) := by
      show kInd X.G {v | ι X x (xq (0 : Fin 2) v) = true} = _; rw [set_ι0]
    have hk1 : (Sep.data1 X).Dk.D.kSel (ι X x) 1 =
        kInd X.G (((boolEquiv X.n x)ᶜ : Finset (Fin X.n)) : Set (Fin X.n)) := by
      show kInd X.G {v | ι X x (xq (1 : Fin 2) v) = true} = _; rw [set_ι1]
    have hF : (Sep.data1 X).F = [] := rfl
    rw [hw, U1]
    simp only [Fin.forall_fin_two, hk0, hk1, hF, List.not_mem_nil, false_imp_iff, imp_true_iff,
      and_true]
    simp [Sep.data1]

lemma U2' (T : Finset (Fin X.n)) (x : Fin X.n → Bool) :
    (Disjoint (boolEquiv X.n x) T) ↔ ∀ v, ¬ (v ∈ T ∧ x v = true) := by
  rw [Finset.disjoint_left]
  simp only [boolEquiv, Equiv.coe_fn_mk, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h v hv => h hv.2 hv.1, fun h v hv hT => h v ⟨hT, hv⟩⟩

lemma phi2_eq (T : Finset (Fin X.n)) (s h a b c : ℤ) : (Sep.data2 X T).Phi s h ![a, b, c] =
    ∑ x : Fin X.n → Bool, if Disjoint (boolEquiv X.n x) T ∧ ((boolEquiv X.n x).card : ℤ) = s ∧
      (costOf X.κ (boolEquiv X.n x) : ℤ) = h ∧ (kInd X.G (boolEquiv X.n x : Set (Fin X.n)) : ℤ) = a ∧
      (kInd X.G (((boolEquiv X.n x)ᶜ : Finset (Fin X.n)) : Set (Fin X.n)) : ℤ) = b ∧
      (kInd (X.G ⊔ Sep.pathT X T) (((boolEquiv X.n x)ᶜ : Finset (Fin X.n)) : Set (Fin X.n)) : ℤ) = c
    then 1 else 0 := by
  classical
  rw [phi_eq_sum]
  refine sum_eq_of_section (ι X) (ι_inj X) _ _ ?_ ?_
  · intro φ hφ
    have hw : (Sep.data2 X T).Dk.weight φ = 0 := by
      have : ¬ ∀ v, φ (xq (0 : Fin 2) v) ≠ φ (xq (1 : Fin 2) v) := fun h' => hφ _ (eq_ι X φ h').symm
      push_neg at this
      obtain ⟨v, hv⟩ := this
      rw [weight2, if_neg (fun h' => (h' v).1 hv)]
    simp [hw]
  · intro x
    have hw : (Sep.data2 X T).Dk.weight (ι X x) =
        if Disjoint (boolEquiv X.n x) T then 1 else 0 := by
      rw [weight2]
      by_cases hD : Disjoint (boolEquiv X.n x) T
      · rw [if_pos hD, if_pos]
        intro v; exact ⟨ι_ne X x v, by rw [ι_0]; exact (U2' X T x).mp hD v⟩
      · rw [if_neg hD, if_neg]
        intro h'; apply hD; rw [U2']; intro v; have := (h' v).2; rwa [ι_0] at this
    have hk0 : (Sep.data2 X T).Dk.D.kSel (ι X x) 0 = kInd X.G (boolEquiv X.n x : Set (Fin X.n)) := by
      show kInd X.G {v | ι X x (xq (0 : Fin 2) v) = true} = _; rw [set_ι0]
    have hk1 : (Sep.data2 X T).Dk.D.kSel (ι X x) 1 =
        kInd X.G (((boolEquiv X.n x)ᶜ : Finset (Fin X.n)) : Set (Fin X.n)) := by
      show kInd X.G {v | ι X x (xq (1 : Fin 2) v) = true} = _; rw [set_ι1]
    have hk2 : (Sep.data2 X T).Dk.D.kSel (ι X x) 2 =
        kInd (X.G ⊔ Sep.pathT X T) (((boolEquiv X.n x)ᶜ : Finset (Fin X.n)) : Set (Fin X.n)) := by
      show kInd (X.G ⊔ Sep.pathT X T) {v | ι X x (xq (1 : Fin 2) v) = true} = _; rw [set_ι1]
    have hF : (Sep.data2 X T).F = [] := rfl
    rw [hw, U2]
    simp only [Fin.forall_fin_succ, hF, List.not_mem_nil, false_imp_iff,
      imp_true_iff, and_true]
    have e1 : (Fin.succ (0 : Fin 2) : Fin 3) = 1 := rfl
    have e2 : (Fin.succ (1 : Fin 2) : Fin 3) = 2 := rfl
    have e3 : (Fin.succ (0 : Fin 1) : Fin 2) = 1 := rfl
    have e4 : (Fin.succ (Fin.succ (0 : Fin 1)) : Fin 3) = 2 := rfl
    simp only [e3, e1, e2, hk0, hk1, hk2]
    by_cases hD : Disjoint (boolEquiv X.n x) T <;> simp [hD, Sep.data2]

lemma listT_toFinset (T : Finset (Fin X.n)) : (Sep.listT X T).toFinset = T := by
  ext v; simp [Sep.listT]

lemma count2_eq (T : Finset (Fin X.n)) (hT : 2 ≤ T.card) (s h a : ℤ) :
    (Sep.count2 X T s h a : ℚ) =
      ∑ q ∈ Finset.Icc 1 X.n, (Sep.data2 X T).Phi s h ![a, (q : ℤ), (q : ℤ) - T.card + 1] := by
  classical
  simp only [phi2_eq]
  rw [Finset.sum_comm, Sep.count2, card_filter_eq_sum]
  refine (Equiv.sum_comp (boolEquiv X.n) _).symm.trans ?_
  refine Finset.sum_congr rfl fun x _ => ?_
  generalize boolEquiv X.n x = U
  by_cases hP : Disjoint U T ∧ (U.card : ℤ) = s ∧ (costOf X.κ U : ℤ) = h ∧
      (kInd X.G (U : Set (Fin X.n)) : ℤ) = a
  · obtain ⟨hD, h1, h2, h3⟩ := hP
    let L := Sep.listT X T
    let W : Set (Fin X.n) := ((Uᶜ : Finset (Fin X.n)) : Set (Fin X.n))
    have hW : ∀ x ∈ L, x ∈ W := by
      intro v hv
      have hvT : v ∈ T := by simpa [L, Sep.listT] using hv
      simp only [W, Finset.coe_compl, Set.mem_compl_iff, Finset.mem_coe]
      exact Finset.disjoint_right.mp hD hvT
    have hnd : L.Nodup := (List.nodup_finRange _).filter _
    have hne : L ≠ [] := by
      intro hL
      have : T = ∅ := by rw [← listT_toFinset X T]; show L.toFinset = ∅; rw [hL]; rfl
      rw [this] at hT; simp at hT
    have hNW : Nat.card ↥W ≤ X.n := by
      calc Nat.card ↥W ≤ Nat.card (Fin X.n) :=
            Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
        _ = X.n := by simp
    have hs := sum_q X.G L W hW hnd hne X.n hNW
    have hpath : Sep.pathT X T = pathOf L := rfl
    have hcard : L.toFinset.card = T.card := by rw [listT_toFinset]
    rw [hpath]
    rw [hcard] at hs
    simp only [hD, h1, h2, h3, true_and]
    rw [hs]
    congr 1
    apply propext
    constructor
    · intro hall t ht t' ht' hne'
      exact hall t (by simpa [L, Sep.listT] using ht) t' (by simpa [L, Sep.listT] using ht') hne' _ _
    · intro hall t ht t' ht' hne' htU ht'U
      exact hall t (by simpa [L, Sep.listT] using ht) t' (by simpa [L, Sep.listT] using ht') hne'
  · have : ∀ q : ℕ, ¬ (Disjoint U T ∧ (U.card : ℤ) = s ∧ (costOf X.κ U : ℤ) = h ∧
        (kInd X.G (U : Set (Fin X.n)) : ℤ) = a ∧
        (kInd X.G ((Uᶜ : Finset (Fin X.n)) : Set (Fin X.n)) : ℤ) = q ∧
        (kInd (X.G ⊔ Sep.pathT X T) ((Uᶜ : Finset (Fin X.n)) : Set (Fin X.n)) : ℤ) =
          q - T.card + 1) := fun q h' => hP ⟨h'.1, h'.2.1, h'.2.2.1, h'.2.2.2.1⟩
    simp only [this, if_false, Finset.sum_const_zero]
    symm
    rw [if_neg]
    exact fun h' => hP ⟨h'.1, h'.2.1, h'.2.2.1, h'.2.2.2.1⟩

/-! ## Sizes and the encoding -/

lemma xq_ne (v : Fin X.n) : xq (0 : Fin 2) v ≠ xq (1 : Fin 2) v := by
  intro h
  have := congrArg Prod.fst (finProdFinEquiv.injective h)
  simp at this

lemma width_pairs (T : Finset (Fin X.n)) :
    (((List.finRange X.n).map (Sep.pairCons X T)).map fun c => c.scope.card).sum = 2 * X.n := by
  rw [List.map_map]
  have : ((fun c : BoolConstraint (2 * X.n) ℚ => c.scope.card) ∘ Sep.pairCons X T) = fun _ => 2 := by
    funext v
    simp only [Function.comp, Sep.pairCons, bcOf]
    exact Finset.card_pair (xq_ne X v)
  rw [this]; simp; ring

lemma S1 : (Sep.data1 X).S = 6 * X.n := by
  show 2 * X.n + (((List.finRange X.n).map (Sep.pairCons X ∅)).map fun c => c.scope.card).sum +
    ∑ _i : Fin 2, X.n + 0 = 6 * X.n
  rw [width_pairs]; simp; ring

lemma S2 (T : Finset (Fin X.n)) : (Sep.data2 X T).S = 7 * X.n := by
  show 2 * X.n + (((List.finRange X.n).map (Sep.pairCons X T)).map fun c => c.scope.card).sum +
    ∑ _i : Fin 3, X.n + 0 = 7 * X.n
  rw [width_pairs]; simp; ring

lemma cons_ok (T : Finset (Fin X.n)) :
    ∀ c ∈ (List.finRange X.n).map (Sep.pairCons X T), c.scope.card ≤ 2 ∧ ∀ x, ratBits (c.f x) ≤ 3 := by
  intro c hc
  rw [List.mem_map] at hc
  obtain ⟨v, -, rfl⟩ := hc
  refine ⟨?_, fun x => ?_⟩
  · simp only [Sep.pairCons, bcOf]; exact Finset.card_le_two
  · simp only [Sep.pairCons, bcOf]; exact ratBits_ite01 _

theorem corConnectedSeparatorsR : CorConnectedSeparatorsR := by
  intro C hC
  refine ⟨C + 3 + (2 * 2 + 2 ^ 2 * 3 + 16 + 0 + 0), fun X hκ => ?_⟩
  refine ⟨count1_eq X, S1 X, fun hn => ?_, fun T hT _ => ⟨count2_eq X T hT, S2 X T, fun hn => ?_⟩⟩
  · have hS := S1 X
    refine ⟨by norm_num, fun c hc => (cons_ok X ∅ c hc).1, fun a b h => ?_, fun v => ?_, ?_⟩
    · exact (Prod.ext_iff.mp (finProdFinEquiv.injective h)).2
    · exact (hκ v).trans (Nat.pow_le_pow_left (by omega) C)
    · refine absorb (by omega) (encLen_bound _ _ 2 3 C 0 0 (by omega) ?_ ?_ ?_ ?_ (cons_ok X ∅) ?_
        ?_ ?_ ?_ ?_)
      · show 2 * X.n ≤ _; omega
      · omega
      · intro i; show X.n ≤ _; omega
      · show X.n ≤ _; omega
      · show ((List.finRange X.n).map (Sep.pairCons X ∅)).length ≤ _; simp; omega
      · show ([] : List (Clause (2 * X.n))).length ≤ _; simp
      · intro v; exact (hκ v).trans (Nat.pow_le_pow_left (by omega) C)
      · simp [Sep.data1]
      · simp [Sep.data1]
  · have hS := S2 X T
    refine ⟨by norm_num, fun c hc => (cons_ok X T c hc).1, fun a b h => ?_, fun v => ?_, ?_⟩
    · exact (Prod.ext_iff.mp (finProdFinEquiv.injective h)).2
    · exact (hκ v).trans (Nat.pow_le_pow_left (by omega) C)
    · refine absorb (by omega) (encLen_bound _ _ 2 3 C 0 0 (by omega) ?_ ?_ ?_ ?_ (cons_ok X T) ?_
        ?_ ?_ ?_ ?_)
      · show 2 * X.n ≤ _; omega
      · omega
      · intro i; show X.n ≤ _; omega
      · show X.n ≤ _; omega
      · show ((List.finRange X.n).map (Sep.pairCons X T)).length ≤ _; simp; omega
      · show ([] : List (Clause (2 * X.n))).length ≤ _; simp
      · intro v; exact (hκ v).trans (Nat.pow_le_pow_left (by omega) C)
      · simp [Sep.data2]
      · simp [Sep.data2]

end PaperII.Batch3.SepProof

#print axioms PaperII.Batch3.SepProof.corConnectedSeparatorsR
