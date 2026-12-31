/-
Paper II, `thm:components-clauses`, reduction form: proof of
`PaperII.Batch2.ThmComponentsClausesR`. Does not depend on `TandonHyp`.

Informal proof (main.tex):
(a) `δ_{c,b}` is satisfied by `φ` iff `φ|_{S_c} ≠ b`; so `φ` satisfies `F` iff `f_c(φ|_{S_c}) ≠ 0`
    for every `c ∈ 𝒞_k`, which for `0/1` values is `Π_c f_c = 1`. `|δ_{c,b}| ≤ |S_c| ≤ k` and
    there are at most `2^{|S_c|} ≤ 2^k` disjunctions per constraint.
(b) In `𝓘'_l` the clauses and constraints added for the disjunctions of `F_l` multiply the weight
    by `1[φ ⊨ F_l]` (tautologies are always satisfied; `x ∨ ¬x` is always true), so
    `P(𝓘'_l) = Σ_φ w(φ) 1[φ ⊨ F_l] y^{k(φ)}`, and property (i) sums these to `P`. The total width
    grows by at most `Σ_{δ ∈ F_l} |vars δ| ≤ Σ_{δ ∈ F_l} |δ| = litOcc(F_l) ≤ Bo |X|`.
(c) Folding `𝒞_k` into the constraints keeps the weight and adds at most `k |𝒞_k|` to `L`.
-/
import PaperII.Spec.Batch2

namespace PaperII.Batch2.Proofs.Clauses

open PaperII PaperII.Batch1 PaperII.Batch2 PaperII.Batch1.Sparsification Finset

variable {nX : ℕ}

/-! ### (a) The CNF of `𝒞_k` -/

lemma mem_cnfOf (Ck : List (BoolConstraint nX ℚ)) (D : Finset (Lit nX)) :
    D ∈ cnfOf Ck ↔ ∃ c ∈ Ck, ∃ b, c.f b = 0 ∧ deltaCB c b = D := by
  induction Ck with
  | nil => simp [cnfOf]
  | cons c Ck ih =>
    have : cnfOf (c :: Ck) = (univ.filter fun b => c.f b = 0).image (deltaCB c) ∪ cnfOf Ck := rfl
    rw [this, Finset.mem_union, ih, Finset.mem_image]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_cons]
    constructor
    · rintro (⟨b, hb, rfl⟩ | ⟨c', hc', b, hb, rfl⟩)
      · exact ⟨c, Or.inl rfl, b, hb, rfl⟩
      · exact ⟨c', Or.inr hc', b, hb, rfl⟩
    · rintro ⟨c', rfl | hc', b, hb, rfl⟩
      · exact Or.inl ⟨b, hb, rfl⟩
      · exact Or.inr ⟨c', hc', b, hb, rfl⟩

lemma sat_deltaCB (c : BoolConstraint nX ℚ) (b : c.scope → Bool) (φ : Fin nX → Bool) :
    (∃ l ∈ deltaCB c b, φ l.1 = l.2) ↔ (fun x : c.scope => φ x) ≠ b := by
  unfold deltaCB
  simp only [Finset.mem_image, Finset.mem_attach, true_and]
  constructor
  · rintro ⟨l, ⟨x, rfl⟩, hl⟩ h
    have := congrFun h x
    simp only at hl this
    rw [this] at hl
    cases hb : b x <;> simp [hb] at hl
  · intro h
    obtain ⟨x, hx⟩ := Function.ne_iff.1 h
    refine ⟨_, ⟨x, rfl⟩, ?_⟩
    simp only
    cases hb : b x <;> cases hp : φ x <;> simp_all

lemma sat_cnfOf (Ck : List (BoolConstraint nX ℚ)) (φ : Fin nX → Bool) :
    Sat (cnfOf Ck) φ ↔ ∀ c ∈ Ck, c.f (fun x => φ x) ≠ 0 := by
  unfold Sat
  constructor
  · intro h c hc h0
    obtain ⟨l, hl, hφ⟩ := h _ ((mem_cnfOf Ck _).2 ⟨c, hc, _, h0, rfl⟩)
    exact (sat_deltaCB c _ φ).1 ⟨l, hl, hφ⟩ rfl
  · intro h D hD
    obtain ⟨c, hc, b, hb, rfl⟩ := (mem_cnfOf Ck D).1 hD
    refine (sat_deltaCB c b φ).2 fun he => h c hc ?_
    rw [he]; exact hb

lemma prod_zeroOne (Ck : List (BoolConstraint nX ℚ))
    (h01 : ∀ c ∈ Ck, ∀ b, c.f b = 0 ∨ c.f b = 1) (φ : Fin nX → Bool) :
    (Ck.map fun c => c.f fun x => φ x).prod = if ∀ c ∈ Ck, c.f (fun x => φ x) ≠ 0 then 1 else 0 := by
  induction Ck with
  | nil => simp
  | cons c Ck ih =>
    rw [List.map_cons, List.prod_cons, ih fun c' hc' => h01 c' (List.mem_cons_of_mem _ hc')]
    rcases h01 c (List.mem_cons_self) (fun x => φ x) with h | h
    · simp [h]
    · simp only [h, one_mul, List.mem_cons, forall_eq_or_imp, ne_eq, one_ne_zero, not_false_eq_true,
        true_and]

lemma isKCNF_cnfOf (k : ℕ) (Ck : List (BoolConstraint nX ℚ)) (hk : ∀ c ∈ Ck, c.scope.card ≤ k) :
    IsKCNF k (cnfOf Ck) := by
  intro D hD
  obtain ⟨c, hc, b, _, rfl⟩ := (mem_cnfOf Ck D).1 hD
  unfold deltaCB
  exact (Finset.card_image_le).trans ((Finset.card_attach).le.trans (hk c hc))

lemma card_cnfOf (k : ℕ) (Ck : List (BoolConstraint nX ℚ)) (hk : ∀ c ∈ Ck, c.scope.card ≤ k) :
    (cnfOf Ck).card ≤ 2 ^ k * Ck.length := by
  induction Ck with
  | nil => simp [cnfOf]
  | cons c Ck ih =>
    have : cnfOf (c :: Ck) = (univ.filter fun b => c.f b = 0).image (deltaCB c) ∪ cnfOf Ck := rfl
    rw [this]
    refine (Finset.card_union_le _ _).trans ?_
    have h1 : ((univ.filter fun b => c.f b = 0).image (deltaCB c)).card ≤ 2 ^ k := by
      refine Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans ?_)
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
      exact Nat.pow_le_pow_right (by norm_num) (hk c List.mem_cons_self)
    have h2 := ih fun c' hc' => hk c' (List.mem_cons_of_mem _ hc')
    rw [List.length_cons, Nat.mul_succ]
    omega

/-! ### (c) Folding `𝒞_k` -/

section Fold

variable {t : ℕ} (Dk : ComponentRCSPInstanceK t)

lemma fold_weight (φ : Fin Dk.D.I.nX → Bool) : Dk.fold.weight φ = Dk.weight φ := by
  unfold ComponentRCSPInstance.weight ComponentRCSPInstanceK.weight ComponentRCSPInstance.weight BoolInst.weight
  simp only [ComponentRCSPInstanceK.fold, List.map_append, List.prod_append]
  rw [mul_assoc]
  rfl

lemma fold_P : Dk.fold.P = Dk.P := by
  unfold ComponentRCSPInstance.P ComponentRCSPInstanceK.P
  refine Finset.sum_congr rfl fun φ _ => ?_
  exact congrArg (fun w => MvPolynomial.C w * ∏ i, MvPolynomial.X i ^ Dk.D.kSel φ i)
    (fold_weight Dk φ)

lemma fold_totalWidth :
    Dk.fold.I.totalWidth = Dk.D.I.totalWidth + (Dk.Ck.map fun c => c.scope.card).sum := by
  simp [BoolInst.totalWidth, ComponentRCSPInstanceK.fold, List.map_append, List.sum_append]

end Fold


/-! ### (b) The leaf data -/

lemma prod_ite {α : Type} (l : List α) (p : α → Prop) [DecidablePred p] :
    (l.map fun a => if p a then (1 : ℚ) else 0).prod = if ∀ a ∈ l, p a then 1 else 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, ih, List.mem_cons, forall_eq_or_imp]
    by_cases ha : p a <;> by_cases hl : ∀ a ∈ l, p a <;> simp [ha, hl]

lemma disjCons_f (δ : Finset (Lit nX)) (φ : Fin nX → Bool) :
    (disjCons δ).f (fun x => φ x) = if ∃ l ∈ δ, φ l.1 = l.2 then 1 else 0 := by
  unfold disjCons
  simp only
  by_cases h : ∃ l ∈ δ, φ l.1 = l.2
  · have hn : (δ.attach.filter fun l => φ l.1.1 = l.1.2).Nonempty := by
      obtain ⟨l, hl, he⟩ := h
      exact ⟨⟨l, hl⟩, by simp [he]⟩
    simp only [hn, h, ↓reduceIte]
  · have hn : ¬ (δ.attach.filter fun l => φ l.1.1 = l.1.2).Nonempty := by
      rintro ⟨⟨l, hl⟩, hm⟩
      simp only [Finset.mem_filter, Finset.mem_attach, true_and] at hm
      exact h ⟨l, hl, hm⟩
    simp only [hn, h, ↓reduceIte]

lemma toClause_holds {δ : Finset (Lit nX)} {cl : Clause nX} (h : toClause δ = some cl)
    (φ : Fin nX → Bool) : cl.holds φ ↔ ∃ l ∈ δ, φ l.1 = l.2 := by
  unfold toClause at h
  split at h
  next l hl =>
    cases h
    have hm : ∀ l', l' ∈ δ ↔ l' = l := fun l' => by rw [← Finset.mem_toList, hl]; simp
    simp only [Clause.holds]
    constructor
    · rintro (h | h) <;> exact ⟨l, (hm l).2 rfl, h⟩
    · rintro ⟨l', hl', he⟩
      rw [(hm l').1 hl'] at he
      exact Or.inl he
  next l l' hl =>
    cases h
    have hm : ∀ l'', l'' ∈ δ ↔ l'' = l ∨ l'' = l' := fun l'' => by
      rw [← Finset.mem_toList, hl]; simp
    simp only [Clause.holds]
    constructor
    · rintro (h | h)
      · exact ⟨l, (hm l).2 (Or.inl rfl), h⟩
      · exact ⟨l', (hm l').2 (Or.inr rfl), h⟩
    · rintro ⟨l'', hl'', he⟩
      rcases (hm l'').1 hl'' with rfl | rfl
      · exact Or.inl he
      · exact Or.inr he
  next => exact absurd h (by simp)

lemma toClause_isSome {δ : Finset (Lit nX)} (h : δ.card = 1 ∨ δ.card = 2) :
    ∃ cl, toClause δ = some cl := by
  unfold toClause
  split
  next => exact ⟨_, rfl⟩
  next => exact ⟨_, rfl⟩
  next h1 h2 =>
    have hl := Finset.length_toList δ
    rcases h with h | h
    · rw [h] at hl
      obtain ⟨a, ha⟩ := List.length_eq_one_iff.1 hl
      exact absurd ha (h1 a)
    · rw [h] at hl
      obtain ⟨a, b, hab⟩ := List.length_eq_two.1 hl
      exact absurd hab (h2 a b)

lemma ite_alg (A B C : Prop) [Decidable A] [Decidable B] [Decidable C] (W : ℚ) :
    (if A ∧ B then (1 : ℚ) else 0) * (W * if C then 1 else 0) =
      ((if A then 1 else 0) * W) * if B ∧ C then 1 else 0 := by
  by_cases hA : A <;> by_cases hB : B <;> by_cases hC : C <;> simp [hA, hB, hC]

section Leaf

variable {t : ℕ} (Dk : ComponentRCSPInstanceK t) (G : CNF Dk.D.I.nX)

/-- The disjunctions of `F_l` that are not tautologies. -/
noncomputable def ds : List (Finset (Lit Dk.D.I.nX)) := (G.filter fun δ => ¬ Tauto δ).toList

/-- Those with `0` or at least `3` literals. -/
noncomputable def big : List (Finset (Lit Dk.D.I.nX)) :=
  (ds Dk G).filter fun δ => δ.card = 0 ∨ 3 ≤ δ.card

lemma sat_iff (φ : Fin Dk.D.I.nX → Bool) :
    Sat G φ ↔ (∀ c ∈ (ds Dk G).filterMap toClause, c.holds φ) ∧
      ∀ δ ∈ big Dk G, ∃ l ∈ δ, φ l.1 = l.2 := by
  have hds : ∀ δ, δ ∈ ds Dk G ↔ δ ∈ G ∧ ¬ Tauto δ := fun δ => by
    simp [ds, Finset.mem_toList, Finset.mem_filter]
  constructor
  · intro h
    refine ⟨fun c hc => ?_, fun δ hδ => ?_⟩
    · obtain ⟨δ, hδ, hcl⟩ := List.mem_filterMap.1 hc
      exact (toClause_holds hcl φ).2 (h δ ((hds δ).1 hδ).1)
    · exact h δ ((hds δ).1 (List.mem_of_mem_filter hδ)).1
  · rintro ⟨h1, h2⟩ δ hδ
    by_cases ht : Tauto δ
    · obtain ⟨x, hx1, hx2⟩ := ht
      cases hφ : φ x
      · exact ⟨_, hx2, hφ⟩
      · exact ⟨_, hx1, hφ⟩
    have hδ' : δ ∈ ds Dk G := (hds δ).2 ⟨hδ, ht⟩
    by_cases hc : δ.card = 0 ∨ 3 ≤ δ.card
    · exact h2 δ (List.mem_filter.2 ⟨hδ', by simpa using hc⟩)
    · obtain ⟨cl, hcl⟩ := toClause_isSome (δ := δ) (by omega)
      exact (toClause_holds hcl φ).1 (h1 cl (List.mem_filterMap.2 ⟨δ, hδ', hcl⟩))

lemma leaf_weight (φ : Fin Dk.D.I.nX → Bool) :
    (leafData Dk G).weight φ = Dk.D.weight φ * if Sat G φ then 1 else 0 := by
  have hx : ∀ c ∈ (List.finRange Dk.D.I.nX).map (fun x => (⟨x, true, x, false⟩ : Clause Dk.D.I.nX)),
      c.holds φ := by
    intro c hc
    obtain ⟨x, _, rfl⟩ := List.mem_map.1 hc
    simp only [Clause.holds]
    cases φ x <;> simp
  show (if ∀ c ∈ Dk.D.clauses ++ (ds Dk G).filterMap toClause ++
      (List.finRange Dk.D.I.nX).map (fun x => (⟨x, true, x, false⟩ : Clause Dk.D.I.nX)),
        c.holds φ then (1 : ℚ) else 0) *
      ((Dk.D.I.cons ++ (big Dk G).map disjCons).map (fun c => c.f fun x => φ x)).prod =
    (if ∀ c ∈ Dk.D.clauses, c.holds φ then 1 else 0) *
      (Dk.D.I.cons.map fun c => c.f fun x => φ x).prod * if Sat G φ then 1 else 0
  rw [List.map_append, List.prod_append, List.map_map]
  have hd : ((fun c : BoolConstraint Dk.D.I.nX ℚ => c.f fun x => φ x) ∘ disjCons) =
      fun δ => if ∃ l ∈ δ, φ l.1 = l.2 then (1 : ℚ) else 0 := funext fun δ => disjCons_f δ φ
  rw [hd, prod_ite (big Dk G) (fun δ => ∃ l ∈ δ, φ l.1 = l.2)]
  simp only [List.forall_mem_append, eq_true hx, and_true, sat_iff Dk G φ]
  convert ite_alg (∀ c ∈ Dk.D.clauses, c.holds φ) (∀ c ∈ (ds Dk G).filterMap toClause, c.holds φ)
    (∀ δ ∈ big Dk G, ∃ l ∈ δ, φ l.1 = l.2) (Dk.D.I.cons.map fun c => c.f fun x => φ x).prod

lemma leaf_P : (leafData Dk G).P = ∑ φ : Fin Dk.D.I.nX → Bool,
    MvPolynomial.C (Dk.D.weight φ * if Sat G φ then 1 else 0) *
      ∏ i, MvPolynomial.X i ^ Dk.D.kSel φ i := by
  unfold ComponentRCSPInstance.P
  refine Finset.sum_congr rfl fun φ _ => ?_
  exact congrArg (fun w => MvPolynomial.C w * ∏ i, MvPolynomial.X i ^ Dk.D.kSel φ i)
    (leaf_weight Dk G φ)

lemma leaf_totalWidth : (leafData Dk G).I.totalWidth =
    Dk.D.I.totalWidth + ((big Dk G).map fun δ => (δ.image Prod.fst).card).sum := by
  simp [leafData, BoolInst.totalWidth, List.map_append, List.sum_append, big, ds, disjCons,
    List.map_map, Function.comp_def]

lemma sum_vars_le (Bo : ℕ) (hocc : litOcc G ≤ Bo * Dk.D.I.nX) :
    ((big Dk G).map fun δ => (δ.image Prod.fst).card).sum ≤ Bo * Dk.D.I.nX := by
  have h1 : ((big Dk G).map fun δ => (δ.image Prod.fst).card).sum ≤
      ((ds Dk G).map fun δ => (δ.image Prod.fst).card).sum :=
    List.Sublist.sum_le_sum ((List.filter_sublist).map _) (fun _ _ => Nat.zero_le _)
  have h2 : ((ds Dk G).map fun δ => (δ.image Prod.fst).card).sum ≤
      ∑ δ ∈ G, (δ.image Prod.fst).card := by
    unfold ds
    rw [Finset.sum_map_toList]
    exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have h3 : ∑ δ ∈ G, (δ.image Prod.fst).card ≤ litOcc G :=
    Finset.sum_le_sum fun δ _ => Finset.card_image_le
  omega

end Leaf

/-! ### The theorem -/

lemma sum_leaves {t : ℕ} (Dk : ComponentRCSPInstanceK t) (leaves : List (CNF Dk.D.I.nX))
    (f : (Fin Dk.D.I.nX → Bool) → ℚ) (Y : (Fin Dk.D.I.nX → Bool) → MvPolynomial (Fin t) ℚ) :
    (leaves.map fun G => ∑ φ : Fin Dk.D.I.nX → Bool,
        MvPolynomial.C (f φ * if Sat G φ then 1 else 0) * Y φ).sum =
      ∑ φ, MvPolynomial.C (f φ * (leaves.countP fun G => decide (Sat G φ) : ℕ)) * Y φ := by
  induction leaves with
  | nil => simp
  | cons G l ih =>
    rw [List.map_cons, List.sum_cons, ih, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun φ _ => ?_
    rw [List.countP_cons]
    by_cases h : Sat G φ <;> simp [h, mul_add, add_mul, add_comm]

/-- **thm:components-clauses**, reduction. -/
theorem thmComponentsClausesR : ThmComponentsClausesR := by
  intro k B hk hB t Dk hAr h01
  have hk' : ∀ c ∈ Dk.Ck, c.scope.card ≤ k := fun c hc => (h01 c hc).1
  have hP : Dk.P = ∑ φ : Fin Dk.D.I.nX → Bool,
      MvPolynomial.C (Dk.D.weight φ * if Sat (cnfOf Dk.Ck) φ then 1 else 0) *
        ∏ i, MvPolynomial.X i ^ Dk.D.kSel φ i := by
    unfold ComponentRCSPInstanceK.P ComponentRCSPInstanceK.weight
    refine Finset.sum_congr rfl fun φ _ => ?_
    rw [prod_zeroOne Dk.Ck (fun c hc => (h01 c hc).2) φ]
    congr 3
    exact if_congr (sat_cnfOf Dk.Ck φ).symm rfl rfl
  refine ⟨hP, isKCNF_cnfOf k Dk.Ck hk', card_cnfOf k Dk.Ck hk', ?_, ?_⟩
  · intro leaves Bo hcount hleaves
    refine ⟨?_, fun G hG => ?_⟩
    · rw [hP]
      simp_rw [leaf_P]
      rw [sum_leaves]
      refine Finset.sum_congr rfl fun φ _ => ?_
      rw [hcount φ]
      split_ifs <;> simp
    · obtain ⟨hkG, hoccG⟩ := hleaves G hG
      refine ⟨?_, fun x => ⟨⟨x, true, x, false⟩, ?_, rfl⟩, rfl, rfl, ?_⟩
      · show ∀ c ∈ Dk.D.I.cons ++ (big Dk G).map disjCons, c.scope.card ≤ max B k
        intro c hc
        rcases List.mem_append.1 hc with hc | hc
        swap
        obtain ⟨δ, hδ, rfl⟩ := List.mem_map.1 hc
        · have hδG : δ ∈ G := by
            have := List.mem_of_mem_filter hδ
            simp only [ds, Finset.mem_toList, Finset.mem_filter] at this
            exact this.1
          exact (Finset.card_image_le.trans (hkG δ hδG)).trans (le_max_right _ _)
        · exact (hAr c hc).trans (le_max_left _ _)
      · exact List.mem_append.2 (Or.inr (List.mem_map.2 ⟨x, List.mem_finRange x, rfl⟩))
      · rw [leaf_totalWidth]
        have := sum_vars_le Dk G Bo hoccG
        omega
  · refine ⟨fold_P Dk, ?_, rfl, rfl, ?_⟩
    · show ∀ c ∈ Dk.D.I.cons ++ Dk.Ck, c.scope.card ≤ max B k
      intro c hc
      rcases List.mem_append.1 hc with hc | hc
      · exact (hAr c hc).trans (le_max_left _ _)
      · exact (hk' c hc).trans (le_max_right _ _)
    · unfold ComponentRCSPInstance.S
      rw [fold_totalWidth]
      have : (Dk.Ck.map fun c => c.scope.card).sum ≤ k * Dk.Ck.length := by
        have := List.sum_le_length_nsmul (Dk.Ck.map fun c => c.scope.card) k (by
          intro x hx
          obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
          exact hk' c hc)
        simpa [mul_comm] using this
      have h1 : Dk.fold.I.nX = Dk.D.I.nX := rfl
      have h2 : Dk.fold.n = Dk.D.n := rfl
      rw [h1, h2]
      omega

end PaperII.Batch2.Proofs.Clauses

#print axioms PaperII.Batch2.Proofs.Clauses.thmComponentsClausesR
