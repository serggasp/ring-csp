/-
Proof of `cor:multicuts`, reduction form (`PaperII.Batch4.CorMulticutsR`). Does not depend on
`TandonHyp`. The sum over `s ≤ m` and `c ∈ [n]` of the counts of cor:all-multicuts (with `T = ∅`)
is the number of multicuts of cost `h` (`tot_eq`); every set of edges costs at most `m n^C`
(`cost_le`); so the first `h ≤ m n^C` with a nonzero sum is the least cost of a multicut
(`postMin_eq`).
-/
import PaperII.Proofs.EdgeMultiwayCuts

namespace PaperII.Batch4.MulticutsProof

open PaperII.Batch1 PaperII.Batch2 PaperII.Batch4.EdgeMultiwayCutsProof

variable (X : EGraph)

lemma card_filter_iff {α : Type} [Fintype α] {p q : α → Prop} {_ : DecidablePred p} {_ : DecidablePred q}
    (h : ∀ x, p x ↔ q x) : (Finset.univ.filter p).card = (Finset.univ.filter q).card := by
  congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, h]

open Classical in
lemma tot_eq (D : List (Fin X.n × Fin X.n)) (hn : 1 ≤ X.n) (h : ℕ) :
    ∑ s ∈ Finset.range (X.m + 1), ∑ c ∈ Finset.Icc 1 X.n, X.toM.count D [] s h c =
      (Finset.univ.filter fun F => X.IsMulticut D F ∧ costOf X.toM.κ F = h).card := by
  have h1 : ∀ s, ∑ c ∈ Finset.Icc 1 X.n, X.toM.count D [] s h c =
      (Finset.univ.filter fun F : Finset (Fin X.toM.G.m) =>
        F.card = s ∧ X.IsMulticut D F ∧ costOf X.toM.κ F = h).card := by
    intro s
    unfold MGraph.count
    refine (Finset.sum_congr rfl fun c _ => ?_).trans
      (sum_k X.toM hn (fun F => F.card = s ∧ X.IsMulticut D F ∧ costOf X.toM.κ F = h))
    refine card_filter_iff fun F => ?_
    simp only [EGraph.IsMulticut, List.Pairwise.nil, and_true]
    tauto
  simp_rw [h1]
  rw [Finset.card_eq_sum_card_fiberwise (f := fun F : Finset (Fin X.toM.G.m) => F.card)
    (t := Finset.range (X.m + 1))]
  · refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.filter_filter]
    congr 1
    refine Finset.filter_congr fun F _ => ?_
    tauto
  · intro F _
    simp only [Finset.coe_range, Set.mem_Iio, Nat.lt_succ_iff]
    exact (Finset.card_le_univ F).trans (Fintype.card_fin _).le

lemma cost_le (C : ℕ) (hC : X.CostsOk C) (F : Finset (Fin X.toM.G.m)) :
    costOf X.toM.κ F ≤ X.m * X.n ^ C := by
  unfold costOf
  calc ∑ e ∈ F, X.toM.κ e ≤ ∑ _e ∈ F, X.n ^ C := Finset.sum_le_sum fun e _ =>
          (hC _ (List.get_mem _ _)).2
    _ = F.card * X.n ^ C := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ X.m * X.n ^ C := Nat.mul_le_mul_right _ ((Finset.card_le_univ F).trans (Fintype.card_fin _).le)

/-- The post-processing: abstractly, for a predicate `Q` and costs bounded by `H`. -/
lemma postMin_eq {α : Type} [Fintype α] (Q : α → Prop) [DecidablePred Q] (κ : α → ℕ) (H : ℕ)
    (hH : ∀ a, κ a ≤ H) :
    postMin (fun h => (Finset.univ.filter fun a => Q a ∧ κ a = h).card) H =
      if ∃ a, Q a then
        some (sInf {h | ∃ a, Q a ∧ κ a = h},
          (Finset.univ.filter fun a => Q a ∧ κ a = sInf {h | ∃ a, Q a ∧ κ a = h}).card)
      else none := by
  have hne : ∀ h, (Finset.univ.filter fun a => Q a ∧ κ a = h).card ≠ 0 ↔ ∃ a, Q a ∧ κ a = h := by
    intro h
    rw [Ne, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    simp
  unfold postMin
  split_ifs with hex
  · obtain ⟨a, ha⟩ := hex
    have hS : ({h | ∃ a, Q a ∧ κ a = h} : Set ℕ).Nonempty := ⟨κ a, a, ha, rfl⟩
    have hmem := Nat.sInf_mem hS
    rw [Option.map_eq_some_iff]
    refine ⟨_, ?_, rfl⟩
    rw [List.find?_range_eq_some]
    obtain ⟨b, hb, hbk⟩ := hmem
    refine ⟨?_, ?_, fun j hj => ?_⟩
    · simpa using (hne _).2 ⟨b, hb, hbk⟩
    · rw [List.mem_range, Nat.lt_succ_iff, ← hbk]; exact hH b
    · have : ¬ ∃ a, Q a ∧ κ a = j := fun hj' => absurd (Nat.sInf_le hj') (not_le.2 hj)
      simpa [hne] using this
  · rw [Option.map_eq_none_iff, List.find?_range_eq_none]
    intro i _
    have : ¬ ∃ a, Q a ∧ κ a = i := fun ⟨a, ha, _⟩ => hex ⟨a, ha⟩
    simpa [hne] using this

theorem corMulticutsR : CorMulticutsR := by
  intro C _ X D hn hC
  classical
  have e : (fun h => ∑ s ∈ Finset.range (X.m + 1), ∑ c ∈ Finset.Icc 1 X.n,
      X.toM.count D [] s h c) =
      fun h => (Finset.univ.filter fun F => X.IsMulticut D F ∧ costOf X.toM.κ F = h).card :=
    funext (tot_eq X D hn)
  rw [e, postMin_eq _ _ _ (cost_le X C hC)]
  unfold EGraph.result
  split_ifs <;> rfl

end PaperII.Batch4.MulticutsProof
