/-
Paper II, Appendix A, Part G, `enc:parameters`: the obligations of a transcript of `P_𝔭`, level
by level. The obligations produced by the steps of level `j < h` are at most `70`, with numbers at
most `M_j = h + t_j + 2 + 2w_j + 16`; those of level `h` at most `7`, with numbers at most
`h + D + 16`.
-/
import PaperII.Proofs.Enc8ParamsG18

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false

namespace PaperII.Batch8

namespace G

namespace Enc8ParamsG

open Finset Enc8PayloadG

variable {K : KeyData} {P : GParams}

/-- The bound on the numbers of level `j`. -/
noncomputable def Ml (P : GParams) (j : ℕ) : ℕ := P.h + P.t j + 2 + 2 * wcol P j + 16

/-- The bound on the numbers of level `h`. -/
def MD (P : GParams) (K : KeyData) : ℕ := P.h + K.D + 16

set_option maxHeartbeats 4000000 in
lemma bndV_levelM {i M : ℕ} (f0 : i ≤ M) (f1 : P.t i + 2 + 2 * wcol P i ≤ M) (f2 : P.h ≤ M) (f3 : 16 ≤ M)
    (C : Prog) : BndV P (NodeOK K P M) C 10 (levelProg i C) := by
  dsimp only [levelProg]
  repeat (first
    | exact BndV.out _
    | exact BndV.cont
    | (refine BndV.read (fun _ => ?_) (fun _ => ?_))
    | (refine BndV.cmp (fun _ => ?_) (fun _ => ?_))
    | (refine BndV.search (fun _ => ?_) (fun q hq => ?_) (fun q hq => ?_))
    | (refine bndV_opt (fun _ => ?_) (fun _ => ?_))
    | (refine bndV_ite ?_ ?_)
    | (simp [NodeOK, OpOK, serOpnd, serDesc, serSD, sideN, Desc.width, SDesc.maxv, entryOp];
        omega)
    | (dsimp only))

lemma bndV_lastM {M : ℕ} (f2 : P.h ≤ M) (f3 : 16 ≤ M) (f4 : K.D ≤ M) (C : Prog) :
    BndV P (NodeOK K P M) C 1 (lastProg P.h) := by
  unfold lastProg
  refine BndV.cmp (fun c => ?_) (fun c => ?_)
  · simp [NodeOK, OpOK, serOpnd, serDesc, sideN, Desc.width]; omega
  · split
    · exact BndV.out _
    · exact BndV.out _

/-- **The obligations level by level**: for a weight `φ` bounded by `F M` on obligations with
numbers at most `M`, the total weight of the obligations of a transcript from level `i` on is at
most `Σ_{j<k} 70 F(M_{i+j}) + 7 F(M_D)`. -/
lemma replay_levels (φ : Oblig → ℕ) (F : ℕ → ℕ) (hφ : ∀ M ob, ObOK M ob → φ ob ≤ F M) :
    ∀ (k i : ℕ), i + k = P.h → ∀ t obs bits,
    replay P K (progFrom P.h i k) t = some (obs, bits) →
    (obs.map φ).sum ≤ (∑ j ∈ range k, 70 * F (Ml P (i + j))) + 7 * F (MD P K)
  | 0, i, hik => by
    intro t obs bits h
    simp only [Nat.add_zero] at hik; subst hik
    obtain ⟨pre, rest, ex, obs', bits', e1, e2, l1, l2, i1, o1, hR⟩ :=
      replay_bndV (bndV_lastM (K := K) (P := P) (M := MD P K) (by unfold MD; omega)
        (by unfold MD; omega) (by unfold MD; omega) (.out true)) (fun _ h => h) t obs bits h
    have : rest = [] ∧ obs' = [] := by
      rcases hR with h' | h'
      · exact ⟨h'.1, h'.2.1⟩
      · cases rest <;> simp [replay] at h'; exact ⟨rfl, h'.1⟩
    obtain ⟨rfl, rfl⟩ := this
    simp only [List.append_nil] at e2; rw [e2]
    simp only [range_zero, sum_empty, zero_add]
    refine (Batch7.Proofs.RedBounds.sum_map_le_length_mul ex φ (F (MD P K))
      fun ob hob => hφ _ ob (o1 ob hob)).trans ?_
    exact Nat.mul_le_mul_right _ (by omega)
  | k + 1, i, hik => by
    intro t obs bits h
    obtain ⟨pre, rest, ex, obs', bits', e1, e2, l1, l2, i1, o1, hR⟩ :=
      replay_bndV (bndV_levelM (K := K) (P := P) (i := i) (M := Ml P i) (by unfold Ml; omega) (by unfold Ml; omega)
        (by unfold Ml; omega) (by unfold Ml; omega) (progFrom P.h (i + 1) k))
        (fun _ h => h) t obs bits h
    subst e2
    have hex : (ex.map φ).sum ≤ 70 * F (Ml P i) :=
      (Batch7.Proofs.RedBounds.sum_map_le_length_mul ex φ (F (Ml P i))
        fun ob hob => hφ _ ob (o1 ob hob)).trans (Nat.mul_le_mul_right _ (by omega))
    have hsplit : ∑ j ∈ range (k + 1), 70 * F (Ml P (i + j)) =
        (∑ j ∈ range k, 70 * F (Ml P (i + 1 + j))) + 70 * F (Ml P i) := by
      rw [sum_range_succ']
      simp only [Nat.add_zero]
      congr 1
      refine sum_congr rfl fun j _ => ?_
      rw [show i + (j + 1) = i + 1 + j by omega]
    rw [hsplit, List.map_append, List.sum_append]
    rcases hR with ⟨rfl, rfl, rfl⟩ | h'
    · simp only [List.map_nil, List.sum_nil, Nat.add_zero]; omega
    · have := replay_levels φ F hφ k (i + 1) (by omega) rest obs' bits' h'
      omega

end Enc8ParamsG

end G

end PaperII.Batch8

#print axioms PaperII.Batch8.G.Enc8ParamsG.replay_levels
