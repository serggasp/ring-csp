/-
Proof of `NFEmptyInstanceM` (Paper II, text of `enc:notation`, the instance `𝒬_∅`).
Does not depend on `TandonHyp`.
-/
import PaperII.Spec.Batch6

namespace PaperII.Batch6.EmptyProof

open PaperII.Batch5.Enc

theorem nfEmptyInstanceM : PaperII.Batch6.NFEmptyInstanceM := by
  intro k
  refine ⟨?_, rfl, ?_, ?_, ?_, ?_⟩
  · intro A
    unfold YInst.ZA
    apply Finset.sum_eq_zero
    intro φ _
    by_cases hk : k = 0
    · simp [NF.qEmpty, hk]
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      simp [NF.qEmpty, List.ofFn_succ]
  · refine ⟨fun a b h => h, fun z => ?_⟩
    have hk : k ≠ 0 := by rintro rfl; exact z.elim0
    have : ∃ i, (NF.qEmpty k).y i = z := ⟨z, rfl⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true this)]
    have hc : (NF.qEmpty k).cons =
        List.ofFn (fun i : Fin k => (⟨{i}, fun _ => 0⟩ : BoolConstraint k ℤ)) := by
      simp only [NF.qEmpty, hk, ite_false]
    change Fin k at z
    show (List.filter (fun c : BoolConstraint k ℤ => decide (z ∈ c.scope))
      (NF.qEmpty k).cons).length = 1
    rw [hc]
    rw [List.ofFn_eq_map, List.filter_map, List.length_map]
    have e : ((fun c : BoolConstraint k ℤ => decide (z ∈ c.scope)) ∘
        (fun i : Fin k => (⟨{i}, fun _ => 0⟩ : BoolConstraint k ℤ))) = fun i => (i == z) := by
      funext i; rw [Bool.eq_iff_iff]; simp only [Function.comp_apply, Finset.mem_singleton, decide_eq_true_eq, beq_iff_eq]; exact eq_comm
    rw [e, ← List.count_eq_length_filter]
    exact List.count_eq_one_of_mem (List.nodup_finRange k) (List.mem_finRange _)
  · simp [NF.qEmpty]
  · dsimp only [NF.qEmpty]
    intro c hc
    split_ifs at hc with hk
    · have hc' : c ∈ ([⟨∅, fun _ => 0⟩] : List (BoolConstraint k ℤ)) := hc
      rw [List.mem_singleton] at hc'; subst hc'; simp
    · have hc' : c ∈ List.ofFn (fun i : Fin k => (⟨{i}, fun _ => 0⟩ : BoolConstraint k ℤ)) := hc
      rw [List.mem_ofFn] at hc'
      obtain ⟨i, rfl⟩ := hc'; simp
  · by_cases hk : k = 0 <;> simp [NF.qEmpty, hk]

end PaperII.Batch6.EmptyProof

#print axioms PaperII.Batch6.EmptyProof.nfEmptyInstanceM
