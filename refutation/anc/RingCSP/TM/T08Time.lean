module

public import RingCSP.TM.SimDefs

@[expose] public section

namespace RingCSP.TM

open Algolean.Algorithms TMQuery

theorem loop_time_mono {n t D R : ℕ} (h : n ≤ t) :
    n * (D * (2 * (R + n * D) + 2)) ≤ t * (D * (2 * (R + t * D) + 2)) := by
  have h1 : n * D ≤ t * D := Nat.mul_le_mul_right D h
  have h2 : R + n * D ≤ R + t * D := Nat.add_le_add_left h1 R
  have h3 : 2 * (R + n * D) + 2 ≤ 2 * (R + t * D) + 2 := by omega
  have h4 : D * (2 * (R + n * D) + 2) ≤ D * (2 * (R + t * D) + 2) := Nat.mul_le_mul_left D h3
  exact Nat.mul_le_mul h h4

theorem sim_time_arith (n t D : ℕ) :
    (4 * n + 4) + t * (D * (2 * (n + t * D) + 2)) + (2 * (n + t * D) + 2) ≤
      6 * (D + 1) ^ 2 * (t + n + 1) ^ 2 := by
  set X := t + n + 1 with hXdef
  have hXt : t ≤ X := by omega
  have hXn : n ≤ X := by omega
  have hX1 : 1 ≤ X := by omega
  have hXn1 : n + 1 ≤ X := by omega
  have hXX : X ≤ X ^ 2 := by nlinarith
  have hA : 6 * n + 6 ≤ 6 * X ^ 2 := by nlinarith
  have hB : t * t ≤ X * X := Nat.mul_le_mul hXt hXt
  have hC : t * n ≤ X * X := Nat.mul_le_mul hXt hXn
  have hD2 : 2 * (t * t) * (D * D) ≤ 6 * X ^ 2 * (D * D) := by
    have := Nat.mul_le_mul_right (D * D) (show 2 * (t * t) ≤ 6 * X ^ 2 by nlinarith)
    exact this
  have hE : t * n * D ≤ X ^ 2 * D := by
    have := Nat.mul_le_mul_right D (show t * n ≤ X ^ 2 by nlinarith)
    exact this
  have hF : t * D ≤ X ^ 2 * D := by
    have := Nat.mul_le_mul_right D (show t ≤ X ^ 2 by nlinarith)
    exact this
  have hG : (D + 1) ^ 2 = D * D + 2 * D + 1 := by ring
  rw [hG]
  nlinarith [hA, hD2, hE, hF]

variable {tm : Turing.FinTM2} [∀ k, Fintype (tm.Γ k)]

/-- From a query-level time bound to the compiled machine and the constant `simConst`. -/
theorem simMachine_outputsWithinTime (code : BlockCode tm) {w out : List (Sym tm)} {T X : ℕ}
    (h : OutputsWithinTime (simProg tm code) w out T)
    (hT : T ≤ 6 * (maxOps tm + 1) ^ 2 * X ^ 2) (hX : 1 ≤ X) :
    (simMachine tm code).OutputsWithinTime w out (simConst tm code * X ^ 2) := by
  have key := Algolean.Algorithms.TMQuery.Compiler.time_bound (simProg tm code) h
  have hle : Compiler.transitionFactor (simProg tm code) * T + Compiler.transitionFactor (simProg tm code)
      ≤ simConst tm code * X ^ 2 := by
    unfold simConst
    have hX2 : 1 ≤ X ^ 2 := Nat.one_le_pow _ _ hX
    have hT' : Compiler.transitionFactor (simProg tm code) * T ≤
        Compiler.transitionFactor (simProg tm code) * (6 * (maxOps tm + 1) ^ 2 * X ^ 2) :=
      Nat.mul_le_mul_left _ hT
    have hC : Compiler.transitionFactor (simProg tm code) ≤
        Compiler.transitionFactor (simProg tm code) * X ^ 2 :=
      Nat.le_mul_of_pos_right _ (by omega)
    nlinarith [hT', hC]
  exact Relation.RelatesWithinSteps.mono hle key

end RingCSP.TM
