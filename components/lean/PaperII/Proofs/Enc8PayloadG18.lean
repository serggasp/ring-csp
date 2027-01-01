/-
Paper II, Appendix A, Part G, `enc:payload`, part (c): the raw links (other than *assembly* and
*edge* from a hosted port) that a cell can receive, for every sort of cell.
-/
import PaperII.Proofs.Enc8PayloadG17

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.style.multiGoal false
set_option linter.deprecated false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

namespace PaperII.Batch8

namespace G

namespace Enc8PayloadG

open Finset PaperII.Batch5.Enc PaperII.Batch6

open Classical

variable {B C : ℕ} {x : RedInput} {b : ExtBranch (keyData x C)}

variable (b) in
/-- The raw links other than *assembly* and hosted *edge* links that can reach a cell. -/
noncomputable def restSet (S : List (Row (keyData x C))) : GCell x C b S.length → Finset (RL x C b S.length)
  | .inl v => recRecv b S.length v ∪ dummyRecv b S.length v ∪ baseRecv b S.length v
  | .inr (.inl q) => portRecv b S.length q
  | .inr (.inr (.inl c)) =>
    (univ.filter fun t : Fin (keyData x C).r' => testDest (x := x) (t : ℕ) = some (.inl c)).image RL.outcome
  | .inr (.inr (.inr (.inl u))) =>
    (univ.filter fun t : Fin (keyData x C).r' => testDest (x := x) (t : ℕ) = some (.inr u)).image RL.outcome
  | .inr (.inr (.inr (.inr (.inl _)))) => ∅
  | .inr (.inr (.inr (.inr (.inr q)))) =>
    (univ.filter fun ς : Fin S.length => posOf b q ∈ S.get ς).image fun ς => RL.request ς q

lemma rest_mem {S : List (Row (keyData x C))} (δ : GCell x C b S.length) (l : RL x C b S.length)
    (hl : OKm S l) (hr : rcvR l = δ) (ha : isAsm l = false) (he : isEdgeH l = false) :
    l ∈ restSet b S δ := by
  rcases δ with v | q | c | u | ς | q
  · exact recv_task_mem v l hl hr ha he
  · exact recv_port_mem q l hl hr ha
  · exact recv_outcome_mem (d := .inl c) l hl hr
  · exact recv_outcome_mem (d := .inr u) l hl hr
  · exfalso
    revert hr
    cases l <;> simp only [rcvR, vcell, destCellG] <;> (try split) <;> (try split_ifs) <;> simp
  · have hk := hl.1
    cases l
    case request ς' q' =>
      simp only [rcvR, Sum.inr.injEq] at hr
      subst hr
      exact mem_image.2 ⟨ς', mem_filter.2 ⟨mem_univ _, hk⟩, rfl⟩
    all_goals (exfalso; revert hr; simp only [rcvR, vcell, destCellG] <;> (try split) <;>
      (try split_ifs) <;> simp)

lemma beta_le_Q : (max B 2) ^ 2 ≤ Q B C x := by
  have h1 : (max B 2) ^ 2 ≤ KB B C := by unfold KB; omega
  have h2 : KB B C ≤ KB B C * (params x).lam ^ 3 := Nat.le_mul_of_pos_right _ one_le_cube
  exact (h1.trans h2).trans (Nat.lt_two_pow_self).le

lemma card_restSet (hx : x.Hyp B C) (hb : b ∈ extBranches (keyData x C) (params x))
    {S : List (Row (keyData x C))} {Lm : ℕ} (hS : ∀ p, load S p ≤ Lm) (δ : GCell x C b S.length) :
    (restSet b S δ).card ≤ 8 * Q B C x ^ 5 + Lm := by
  have hQ := Q_facts5 (B := B) (C := C) (x := x)
  rcases δ with v | q | c | u | ς | q
  · have h1 := card_recRecv hb v (m := S.length) (B := B)
    have h2 := card_dummyRecv v (b := b) (m := S.length)
    have h3 := card_baseRecv hb v (m := S.length) (B := B)
    have h4 : 4096 ≤ Q B C x := Q_ge B C x 4096 le_rfl
    have : 2 * Q B C x + 1 ≤ Q B C x * Q B C x := by nlinarith
    refine (card_union_le _ _).trans ((Nat.add_le_add_right (card_union_le _ _) _).trans ?_)
    omega
  · show (portRecv b S.length q).card ≤ _
    have := card_portRecv q (b := b) (m := S.length)
    have : 1 ≤ Q B C x ^ 5 := Nat.one_le_pow _ _ (Q_pos B C x)
    omega
  · refine card_image_le.trans ((card_tests_dest (.inl c)).trans ?_)
    have : (testsD x).countP (fun q => decide (q.2.2 = Sum.inl c)) ≤ max B 2 ^ 2 :=
      Batch7.Proofs.tests_countP_inl hx c
    have := beta_le_Q (B := B) (C := C) (x := x)
    have : Q B C x ≤ Q B C x ^ 5 := Nat.le_self_pow (by norm_num) _
    exact le_add_right (by omega)
  · refine card_image_le.trans ((card_tests_dest (.inr u)).trans ?_)
    have : (testsD x).countP (fun q => decide (q.2.2 = Sum.inr u)) ≤ 1 :=
      Batch7.Proofs.tests_countP_inr u
    have : 1 ≤ Q B C x ^ 5 := Nat.one_le_pow _ _ (Q_pos B C x)
    exact le_add_right (by omega)
  · simp [restSet]
  · refine card_image_le.trans ?_
    rw [card_rows_with]
    exact (hS _).trans (Nat.le_add_left _ _)

end Enc8PayloadG

end G

end PaperII.Batch8
