/-
Paper II, `thm:strong-sets` and `cor:rooted-sets`, reduction forms: proofs of
`PaperII.Batch4.ThmStrongSetsR` and `PaperII.Batch4.CorRootedSetsR`. Do not depend on `TandonHyp`.

Informal proof (main.tex, tab:enc-directed): a variable `x_v` per vertex, the clause `x_v ∨ x_v`
for `v ∈ T`; thm:directed (iii), (ii), resp. (iv), with `t = 0` and lem:size-cost with
`W = {x_v}`, `θ = 1`; `D_φ = H[U]` for `U = {v : φ(x_v) = 1} ⊇ T`, `S = 3n`.
-/
import PaperII.Proofs.DirSizeCost

namespace PaperII.Batch4.Proofs.StrongSets

open PaperII PaperII.Batch1 PaperII.Batch2 PaperII.Batch3 PaperII.Batch4 PaperII.Batch4.DirSC Finset

variable (X : DGraph)

lemma clauses_iff (T : Finset (Fin X.n)) (r : Fin X.n) (φ : Fin X.n → Bool) :
    (∀ c ∈ (Strong.base X T r).D.clauses, c.holds φ) ↔ ∀ v ∈ T, φ v = true := by
  show (∀ c ∈ ((List.finRange X.n).filter (· ∈ T)).map
    (fun v => (⟨v, true, v, true⟩ : Clause X.n)), c.holds φ) ↔ _
  simp [Clause.holds]

lemma base_S (T : Finset (Fin X.n)) (r : Fin X.n) : (Strong.base X T r).S = 2 * X.n := by
  rw [S_base0 _ rfl]; simp [Strong.base, cd0]; ring

lemma clauses_length (T : Finset (Fin X.n)) (r : Fin X.n) :
    (Strong.base X T r).D.clauses.length ≤ X.n := by
  simp only [Strong.base, cd0, List.length_map]
  exact (List.length_filter_le _ _).trans (by simp)

lemma fe_apply {n : ℕ} (U : Finset (Fin n)) (v : Fin n) : ConnCommon.finsetEquiv n U v = true ↔ v ∈ U := by
  simp [ConnCommon.finsetEquiv]

/-- The common reading: `Σ_φ [Π ∧ |W_φ| = s ∧ κ(W_φ) = h] w(φ)` is the number of `U ⊇ T` with
`|U| = s`, `κ(U) = h` and `Π(H[U])`. -/
lemma count_eq (C : ℕ) (hκ : CostsBounded X.κ X.n C) (T : Finset (Fin X.n)) (r : Fin X.n)
    (pr : DirProp) (s h : ℤ) (P : Finset (Fin X.n) → Prop) [DecidablePred P]
    (hP : ∀ U : Finset (Fin X.n), (Strong.base X T r).holds pr (↑U : Set (Fin X.n)) ↔ P U) :
    (((univ.filter fun U : Finset (Fin X.n) =>
        T ⊆ U ∧ (U.card : ℤ) = s ∧ (costOf X.κ U : ℤ) = h ∧ P U).card : ℕ) : ℚ) =
      MvPolynomial.constantCoeff (scSum X.n C s h (Strong.inst X T r) pr) := by
  rw [show Strong.inst X T r = fun j j' => scDir (Strong.base X T r) id true X.κ j j' from rfl,
    scSum_scDir (Strong.base X T r) id true X.κ X.n C
      (Wset_card_le _ _ _ X.n (le_refl _)) (Wset_cost_le _ _ _ _ X.n C (le_refl _) hκ),
    constantCoeff_sum0]
  rw [ConnTools.card_filter_eq_sum]
  let e : Finset (Fin X.n) ≃ (Fin (Strong.base X T r).D.I.nX → Bool) := ConnCommon.finsetEquiv X.n
  refine Fintype.sum_equiv e _ _ fun U => ?_
  symm
  have hW : Wset (Strong.base X T r) id true (e U) = U := by
    ext v; simp only [Wset, Finset.mem_filter, Finset.mem_univ, true_and]; exact fe_apply U _
  have hsel : (Strong.base X T r).sel (e U) = (↑U : Set (Fin X.n)) := by
    ext v; simp only [DirData.sel, Set.mem_setOf_eq]; exact fe_apply U _
  have hw : (Strong.base X T r).D.weight (e U) = if T ⊆ U then 1 else 0 := by
    refine (weight_nil (Strong.base X T r).D rfl _).trans (if_congr ?_ rfl rfl)
    exact (clauses_iff X T r _).trans ⟨fun h v hv => (fe_apply U v).1 (h v hv), fun h v hv => (fe_apply U v).2 (h hv)⟩
  rw [hW, hsel, hw, hP]
  by_cases h1 : T ⊆ U
  · simp only [h1, if_true, true_and]
    exact if_congr ⟨fun ⟨a, b, c⟩ => ⟨b, c, a⟩, fun ⟨a, b, c⟩ => ⟨c, a, b⟩⟩ rfl rfl
  · simp only [h1, if_false, false_and, ite_self]

lemma inst_ok (C : ℕ) (hκ : CostsBounded X.κ X.n C) (T : Finset (Fin X.n)) (r : Fin X.n)
    (j j' : ℕ) (hj : SCRange X.n C j j') :
    DirOk 1 (2 * C + 3 + 40) (Strong.inst X T r j j') ∧ (Strong.inst X T r j j').S ≤ 3 * X.n := by
  obtain ⟨hj1, hj2, hj3, hj4⟩ := hj
  have hn : 1 ≤ X.n := Nat.one_le_iff_ne_zero.2 fun h0 => by have := r.isLt; omega
  have hS : (Strong.inst X T r j j').S = 3 * X.n := by
    have := scDir_S (Strong.base X T r) (k := X.n) id true X.κ j j'
    rw [base_S] at this
    exact this.trans (by ring)
  refine ⟨⟨scDir_arity _ _ _ _ 1 le_rfl (arity_nil _ rfl 1) j j', ?_⟩, hS.le⟩
  rw [hS]
  have hcl := clauses_length X T r
  have hsq : X.n ≤ (3 * X.n) ^ 2 := by nlinarith
  exact encLen_scDir0 (Strong.base X T r) rfl id true X.κ X.n C (3 * X.n) hn le_rfl hκ j j' hj2 hj4
    (by omega) (by omega) (by simp [Strong.base, cd0]; omega) (by simp [Strong.base]; omega)
    (hcl.trans hsq)

/-- **thm:strong-sets**, reduction. -/
theorem thmStrongSetsR : ThmStrongSetsR := by
  intro C hC
  refine ⟨2 * C + 3 + 40, fun X T r hκ => ⟨fun s h => ⟨?_, ?_⟩, fun j j' hj => inst_ok X C hκ T r j j' hj⟩⟩
  · classical
    convert count_eq X C hκ T r .strong s h (fun U => StrongOn X.H (↑U : Set (Fin X.n)))
      (fun U => Iff.rfl) using 4
    unfold Strong.count
    exact congrArg Finset.card (Finset.filter_congr fun U _ => by simp)
  · classical
    convert count_eq X C hκ T r .cyclic s h (fun U => CyclicOn X.H (↑U : Set (Fin X.n)))
      (fun U => Iff.rfl) using 4
    unfold Strong.count
    exact congrArg Finset.card (Finset.filter_congr fun U _ => by simp)

/-- **cor:rooted-sets**, reduction. -/
theorem corRootedSetsR : CorRootedSetsR := by
  intro C hC
  refine ⟨2 * C + 3 + 40, fun X T r hκ => ⟨fun s h => ?_, fun j j' hj => inst_ok X C hκ T r j j' hj⟩⟩
  classical
  convert count_eq X C hκ T r .rooted s h (fun U => r ∈ U ∧ ∀ v ∈ U, ReachIn X.H (↑U : Set (Fin X.n)) r v)
    (fun U => Iff.rfl) using 3
  unfold Strong.rootedCount
  congr 1
  exact Finset.filter_congr fun U _ =>
    ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨(Finset.insert_subset_iff.1 h1).2, h2, h3, (Finset.insert_subset_iff.1 h1).1, h4⟩,
     fun ⟨h1, h2, h3, h4, h5⟩ => ⟨Finset.insert_subset_iff.2 ⟨h4, h1⟩, h2, h3, h5⟩⟩

end PaperII.Batch4.Proofs.StrongSets

#print axioms PaperII.Batch4.Proofs.StrongSets.thmStrongSetsR
#print axioms PaperII.Batch4.Proofs.StrongSets.corRootedSetsR
