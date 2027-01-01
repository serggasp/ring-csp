/-
Paper II, `cor:directed-counts` (iii), reduction form: proof of
`PaperII.Batch4.CorDirectedCountsIIIR`. Does not depend on `TandonHyp`.

Informal proof (main.tex, tab:enc-directed): `H'` the disjoint union of `k` copies of `H`, the copy
`i` of `v` with the variable `x_{v,i}`, for every `v` the constraint "exactly one `x_{v,i}` is `1`";
the assignments of nonzero weight are the maps `χ` (`x_{v,i} = 1[χ(v) = i]`), and `D_φ` is the
disjoint union of the `H[χ⁻¹(i)]`; thm:directed (i) with `t = 0`, `B = k`, `S = 3kn`.
-/
import PaperII.Proofs.DirSizeCost

namespace PaperII.Batch4.Proofs.DirectedCountsIII

open PaperII PaperII.Batch1 PaperII.Batch2 PaperII.Batch3 PaperII.Batch4 PaperII.Batch4.DirSC Finset

variable (X : DGraph) (k : ℕ)

/-- `a ↦ (i, v)`. -/
abbrev pr (a : Fin (k * X.n)) : Fin k × Fin X.n := finProdFinEquiv.symm a

lemma pr_xq (i : Fin k) (v : Fin X.n) : pr X k (xq i v) = (i, v) := by
  simp [pr, xq]

lemma copies_adj (a b : Fin (k * X.n)) :
    (copies k X.H).Adj a b ↔ (pr X k a).1 = (pr X k b).1 ∧ X.H.Adj (pr X k a).2 (pr X k b).2 := by
  show decide _ = true ↔ _
  simp

/-- The assignment of a map `χ`: `x_{v,i} = 1[χ(v) = i]`. -/
def ι (χ : Fin X.n → Fin k) : Fin (k * X.n) → Bool := fun a => decide (χ (pr X k a).2 = (pr X k a).1)

lemma ι_inj : Function.Injective (ι X k) := by
  intro χ χ' h
  funext v
  have := congrFun h (xq (χ v) v)
  simp only [ι, pr_xq, decide_true] at this
  exact (of_decide_eq_true this.symm).symm

/-- The set `U` of `D_{ι χ}` and its arcs. -/
lemma adjIn_iff (χ : Fin X.n → Fin k) (a b : Fin (k * X.n)) :
    adjIn (copies k X.H) {a | ι X k χ a = true} a b ↔ (pr X k a).1 = (pr X k b).1 ∧
      adjIn X.H {v | χ v = (pr X k a).1} (pr X k a).2 (pr X k b).2 := by
  simp only [adjIn, Set.mem_setOf_eq, ι, decide_eq_true_eq, copies_adj]
  constructor
  · rintro ⟨ha, hb, he, hadj⟩
    exact ⟨he, ha, hb.trans he.symm, hadj⟩
  · rintro ⟨he, ha, hb, hadj⟩
    exact ⟨ha, hb.trans he, he, hadj⟩

lemma acyclic_iff (χ : Fin X.n → Fin k) :
    AcyclicOn (copies k X.H) {a | ι X k χ a = true} ↔ ∀ i, AcyclicOn X.H {v | χ v = i} := by
  constructor
  · intro h i u hu
    apply h (xq i u)
    refine Relation.TransGen.lift (p := adjIn (copies k X.H) {a | ι X k χ a = true}) (xq i)
      (fun a b hab => ?_) u u hu
    show adjIn _ _ (xq i a) (xq i b)
    rw [adjIn_iff, pr_xq, pr_xq]
    exact ⟨rfl, hab⟩
  · intro h a ha
    have key : ∀ b, Relation.TransGen (adjIn (copies k X.H) {a | ι X k χ a = true}) a b →
        (pr X k a).1 = (pr X k b).1 ∧
          Relation.TransGen (adjIn X.H {v | χ v = (pr X k a).1}) (pr X k a).2 (pr X k b).2 := by
      intro b hb
      induction hb with
      | single hab =>
        obtain ⟨he, hadj⟩ := (adjIn_iff X k χ _ _).1 hab
        exact ⟨he, Relation.TransGen.single hadj⟩
      | tail _ hbc ih =>
        obtain ⟨he, hadj⟩ := (adjIn_iff X k χ _ _).1 hbc
        refine ⟨ih.1.trans he, ih.2.tail ?_⟩
        rw [ih.1]; exact hadj
    exact h _ _ (key a ha).2

lemma len_one (c : Fin k) : ((List.finRange k).filter fun i => decide (c = i)).length = 1 := by
  rw [← List.countP_eq_length_filter]
  have := List.count_eq_one_of_mem (List.nodup_finRange k) (List.mem_finRange c)
  rw [List.count_eq_countP] at this
  convert this using 2
  ext i; rw [beq_eq_decide]; simp [eq_comm]

lemma weight_eq (r : Fin (k * X.n)) (φ : Fin (k * X.n) → Bool) :
    (DCounts.baseCol X k r).D.weight φ =
      if ∀ v, ((List.finRange k).filter fun i => φ (xq i v)).length = 1 then 1 else 0 := by
  show (if ∀ c ∈ ([] : List (Clause (k * X.n))), c.holds φ then (1 : ℚ) else 0) *
    (((List.finRange X.n).map fun v => bcOf (Finset.univ.image fun i : Fin k => xq i v) fun b =>
        if ((List.finRange k).filter fun i => b (xq i v)).length = 1 then (1 : ℚ) else 0).map
      fun c => c.f fun x => φ x).prod = _
  rw [if_pos (fun c hc => (List.not_mem_nil hc).elim), one_mul, List.map_map]
  rw [ConnTools.prod_map_eq_ite _ _ (fun v => ((List.finRange k).filter fun i => φ (xq i v)).length = 1)]
  · simp
  · intro v _
    simp only [Function.comp_apply, bcOf]
    have : ∀ i : Fin k, (if h : xq i v ∈ Finset.univ.image fun i : Fin k => xq i v then φ (xq i v)
        else false) = φ (xq i v) := fun i => by
      rw [dif_pos (Finset.mem_image_of_mem _ (Finset.mem_univ i))]
    simp only [this]

lemma weight_ι (r : Fin (k * X.n)) (χ : Fin X.n → Fin k) :
    (DCounts.baseCol X k r).D.weight (ι X k χ) = 1 := by
  rw [weight_eq, if_pos]
  intro v
  simp only [ι, pr_xq]
  exact len_one k (χ v)

lemma weight_off (r : Fin (k * X.n)) (φ : Fin (k * X.n) → Bool) (hφ : ∀ χ, ι X k χ ≠ φ) :
    (DCounts.baseCol X k r).D.weight φ = 0 := by
  rw [weight_eq, if_neg]
  intro hv
  choose χ hχ using fun v => List.length_eq_one_iff.1 (hv v)
  apply hφ χ
  funext a
  obtain ⟨⟨i, v⟩, rfl⟩ := finProdFinEquiv.surjective a
  have hmem : i ∈ (List.finRange k).filter (fun i => φ (xq i v)) ↔ i = χ v := by
    rw [hχ v]; simp
  simp only [List.mem_filter, List.mem_finRange, true_and] at hmem
  show decide (χ (pr X k (xq i v)).2 = (pr X k (xq i v)).1) = φ (xq i v)
  rw [pr_xq]
  by_cases h : χ v = i
  · rw [decide_eq_true h, (hmem.2 h.symm)]
  · rw [decide_eq_false h]
    cases e : φ (xq i v)
    · rfl
    · exact absurd (hmem.1 e).symm h

lemma scope_card (v : Fin X.n) : (Finset.univ.image fun i : Fin k => xq i v).card = k := by
  rw [Finset.card_image_of_injective _ (fun i j h => by
    have := congrArg (pr X k) h; simp only [pr_xq, Prod.mk.injEq] at this; exact this.1)]
  simp

lemma S_eq (r : Fin (k * X.n)) : (DCounts.baseCol X k r).S = 3 * k * X.n := by
  show k * X.n + (((List.finRange X.n).map fun v => bcOf (Finset.univ.image fun i : Fin k => xq i v) fun b =>
      if ((List.finRange k).filter fun i => b (xq i v)).length = 1 then (1 : ℚ) else 0).map
      fun c => c.scope.card).sum + 0 + k * X.n = _
  rw [List.map_map]
  have : ((List.finRange X.n).map ((fun c : BoolConstraint (k * X.n) ℚ => c.scope.card) ∘ fun v =>
      bcOf (Finset.univ.image fun i : Fin k => xq i v) fun b =>
      if ((List.finRange k).filter fun i => b (xq i v)).length = 1 then (1 : ℚ) else 0)) =
      (List.finRange X.n).map fun _ => k := by
    refine List.map_congr_left fun v _ => ?_
    simp only [Function.comp_apply, bcOf]
    exact scope_card X k v
  rw [this]
  simp; ring

/-- **cor:directed-counts** (iii), reduction. -/
theorem corDirectedCountsIIIR : CorDirectedCountsIIIR := by
  intro k hk
  refine ⟨3 + (10 + 3 * 2 ^ k), fun X r => ⟨?_, ⟨?_, ?_⟩, S_eq X k r⟩⟩
  · classical
    unfold DirData.PPi
    rw [constantCoeff_sum0]
    unfold DCounts.colCount
    rw [Finset.card_filter]
    push_cast
    symm
    refine ConnTools.sum_eq_of_section (ι X k) (ι_inj X k) _ _ (fun φ hφ => ?_) (fun χ => ?_)
    · rw [weight_off X k r φ hφ]; simp
    · rw [weight_ι]
      have : (DCounts.baseCol X k r).holds .acyclic ((DCounts.baseCol X k r).sel (ι X k χ)) ↔
          ∀ i, AcyclicOn X.H {v | χ v = i} := acyclic_iff X k χ
      by_cases h : ∀ i, AcyclicOn X.H {v | χ v = i}
      · rw [if_pos (this.2 h), if_pos h]
      · rw [if_neg (mt this.1 h), if_neg h]
  · intro c hc
    change c ∈ (List.finRange X.n).map _ at hc
    obtain ⟨v, -, rfl⟩ := List.mem_map.1 hc
    exact (scope_card X k v).le
  · have hn : 1 ≤ X.n := by
      rcases Nat.eq_zero_or_pos X.n with h | h
      · have h1 := r.isLt
        have h2 : k * X.n = 0 := by rw [h]; ring
        omega
      · exact h
    have hS := S_eq X k r
    rw [hS]
    set S := 3 * k * X.n with hSdef
    have hS3 : 3 ≤ S := by
      have : 1 ≤ k * X.n := Nat.one_le_iff_ne_zero.2 (by positivity)
      rw [hSdef]; nlinarith
    have hkn : k * X.n ≤ S := by rw [hSdef]; nlinarith
    have hnS : X.n ≤ S := le_trans (Nat.le_mul_of_pos_left _ (by omega)) hkn
    have hkS : k ≤ S := le_trans (Nat.le_mul_of_pos_right _ (by omega)) hkn
    refine ConnTools.absorb (by omega) ?_
    have hcons : ((DCounts.baseCol X k r).D.I.cons.map boolConsLen).sum ≤
        X.n * (k * (k * X.n + 1) + 2 ^ k * 3) := by
      have := ConnTools.sum_map_le (DCounts.baseCol X k r).D.I.cons boolConsLen
        (k * (k * X.n + 1) + 2 ^ k * 3) (by
          intro c hc
          change c ∈ (List.finRange X.n).map _ at hc
          obtain ⟨v, -, rfl⟩ := List.mem_map.1 hc
          refine ConnTools.boolConsLen_le _ k 3 (scope_card X k v).le fun b => ?_
          simp only [bcOf]
          split_ifs
          · rw [ConnTools.ratBits_one]
          · rw [ConnTools.ratBits_zero]; omega)
      simpa [DCounts.baseCol, cd0] using this
    have e : (DCounts.baseCol X k r).encLen = 0 + k * X.n +
        ((DCounts.baseCol X k r).D.I.cons.map boolConsLen).sum + 0 + 0 +
        k * X.n + (k * X.n) ^ 2 + k * X.n * (Nat.size (k * X.n) + 1) + Nat.size (k * X.n) +
        2 * (k * X.n) := by
      simp [DirData.encLen, ComponentRCSPInstance.encLen, DCounts.baseCol, cd0]
    rw [e]
    have s1 := ConnTools.size_le_self (k * X.n)
    have h1 : X.n * (k * (k * X.n + 1) + 2 ^ k * 3) ≤ S * (S * (S + 1)) + 2 ^ k * 3 * S := by
      have := Nat.mul_le_mul hnS (Nat.mul_le_mul hkS (show k * X.n + 1 ≤ S + 1 by omega))
      have h5 : X.n * (2 ^ k * 3) ≤ S * (2 ^ k * 3) := Nat.mul_le_mul_right _ hnS
      have h6 : X.n * (k * (k * X.n + 1) + 2 ^ k * 3) = X.n * (k * (k * X.n + 1)) + X.n * (2 ^ k * 3) :=
        by ring
      have h7 : S * (2 ^ k * 3) = 2 ^ k * 3 * S := by ring
      omega
    have h2 : (k * X.n) ^ 2 ≤ S * S := by rw [sq]; exact Nat.mul_le_mul hkn hkn
    have h3 : k * X.n * (Nat.size (k * X.n) + 1) ≤ S * (S + 1) := Nat.mul_le_mul hkn (by omega)
    have hS1 : S ≤ S ^ 3 := by
      calc S = S ^ 1 := (pow_one S).symm
        _ ≤ S ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
    have hS2 : S * S ≤ S ^ 3 := by
      calc S * S = S ^ 2 := (sq S).symm
        _ ≤ S ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
    have hS3' : S * (S * (S + 1)) ≤ 2 * S ^ 3 := by
      have : S * (S * (S + 1)) = S ^ 3 + S * S := by ring
      omega
    have : (10 + 3 * 2 ^ k) * S ^ 3 = 10 * S ^ 3 + 2 ^ k * 3 * S ^ 3 := by ring
    have h4 : 2 ^ k * 3 * S ≤ 2 ^ k * 3 * S ^ 3 := Nat.mul_le_mul_left _ hS1
    nlinarith

end PaperII.Batch4.Proofs.DirectedCountsIII

#print axioms PaperII.Batch4.Proofs.DirectedCountsIII.corDirectedCountsIIIR
