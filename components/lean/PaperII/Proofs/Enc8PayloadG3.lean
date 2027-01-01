/-
Paper II, Appendix A, Part G, `enc:payload`: the transcripts of `P_𝔭` have at most `3(10h+1)`
items and `7(10h+1)` obligations, all numbers at most `Mtr`.
-/
import PaperII.Proofs.Enc8PayloadG2

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false

namespace PaperII.Batch8

namespace G

namespace Enc8PayloadG

open Finset

variable {K : KeyData} {P : GParams}

/-- The bound on the numbers of transcripts and obligations. -/
noncomputable def Mtr (P : GParams) (K : KeyData) : ℕ := P.h + K.D + ∑ i ∈ range (P.h + 1), (P.t i + 2 + 2 * wcol P i) + 16

lemma Mtr_term {i : ℕ} (hi : i ≤ P.h) : P.t i + 2 + 2 * wcol P i ≤ Mtr P K := by
  have := single_le_sum (f := fun i => P.t i + 2 + 2 * wcol P i) (fun _ _ => Nat.zero_le _)
    (mem_range.2 (show i < P.h + 1 by omega))
  unfold Mtr; omega

lemma Mtr_h : P.h ≤ Mtr P K := by unfold Mtr; omega
lemma Mtr_D : K.D ≤ Mtr P K := by unfold Mtr; omega
lemma Mtr_16 : 16 ≤ Mtr P K := by unfold Mtr; omega

set_option maxHeartbeats 4000000 in
lemma bndV_level {i : ℕ} (hi : i ≤ P.h) (C : Prog) :
    BndV P (NodeOK K P (Mtr P K)) C 10 (levelProg i C) := by
  have f1 := Mtr_term (K := K) hi
  have f2 := Mtr_h (K := K) (P := P)
  have f3 := Mtr_16 (K := K) (P := P)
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

lemma bndV_last (C : Prog) : BndV P (NodeOK K P (Mtr P K)) C 1 (lastProg P.h) := by
  have f2 := Mtr_h (K := K) (P := P)
  have f3 := Mtr_16 (K := K) (P := P)
  have f4 := Mtr_D (K := K) (P := P)
  unfold lastProg
  refine BndV.cmp (fun c => ?_) (fun c => ?_)
  · simp [NodeOK, OpOK, serOpnd, serDesc, sideN, Desc.width]; omega
  · split
    · exact BndV.out _
    · exact BndV.out _

/-- **The transcripts of `P_𝔭`**: at most `3(10k+1)` items and `7(10k+1)` obligations from level
`i` on (`i + k = h`), every number at most `Mtr`. -/
lemma replay_progFrom_numbers : ∀ (k i : ℕ), i + k = P.h → ∀ t obs bits,
    replay P K (progFrom P.h i k) t = some (obs, bits) →
    t.length ≤ 3 * (10 * k + 1) ∧ obs.length ≤ 7 * (10 * k + 1) ∧
    (∀ it ∈ t, ItOK (Mtr P K) it) ∧ (∀ ob ∈ obs, ObOK (Mtr P K) ob)
  | 0, i, hik => by
    intro t obs bits h
    simp only [Nat.add_zero] at hik; subst hik
    obtain ⟨pre, rest, ex, obs', bits', e1, e2, l1, l2, i1, o1, hR⟩ :=
      replay_bndV (bndV_last (K := K) (P := P) (.out true)) (fun _ h => h) t obs bits h
    have : rest = [] ∧ obs' = [] := by
      rcases hR with h' | h'
      · exact ⟨h'.1, h'.2.1⟩
      · cases rest <;> simp [replay] at h'; exact ⟨rfl, h'.1⟩
    obtain ⟨rfl, rfl⟩ := this
    simp only [List.append_nil] at e1 e2; subst e1; subst e2
    exact ⟨by omega, by omega, i1, o1⟩
  | k + 1, i, hik => by
    intro t obs bits h
    obtain ⟨pre, rest, ex, obs', bits', e1, e2, l1, l2, i1, o1, hR⟩ :=
      replay_bndV (bndV_level (K := K) (P := P) (i := i) (by omega) (progFrom P.h (i + 1) k))
        (fun _ h => h) t obs bits h
    subst e1; subst e2
    rcases hR with ⟨rfl, rfl, rfl⟩ | h'
    · simp only [List.append_nil]; exact ⟨by omega, by omega, i1, o1⟩
    · obtain ⟨f1, f2, f3, f4⟩ := replay_progFrom_numbers k (i + 1) (by omega) rest obs' bits' h'
      refine ⟨by simp; omega, by simp; omega, ?_, ?_⟩
      · intro a ha; simp only [List.mem_append] at ha; rcases ha with ha | ha
        · exact i1 a ha
        · exact f3 a ha
      · intro ob hob; simp only [List.mem_append] at hob; rcases hob with hob | hob
        · exact o1 ob hob
        · exact f4 ob hob

lemma replay_checkProg_numbers {t : List TItem} {obs : List Oblig} {bits : ℕ}
    (h : replay P K (checkProg P) t = some (obs, bits)) :
    t.length ≤ 3 * (10 * P.h + 1) ∧ obs.length ≤ 7 * (10 * P.h + 1) ∧
    (∀ it ∈ t, ItOK (Mtr P K) it) ∧ (∀ ob ∈ obs, ObOK (Mtr P K) ob) :=
  replay_progFrom_numbers P.h 0 (by omega) t obs bits h

end Enc8PayloadG

end G

end PaperII.Batch8
