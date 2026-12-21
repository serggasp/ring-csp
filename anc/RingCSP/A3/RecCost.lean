module

public import RingCSP.A3.A3Defs
public import RingCSP.A3.MapQ
public import RingCSP.A3.RecCoeff
public import RingCSP.Prog.CompileRun
public import RingCSP.Prog.CompileCost

@[expose] public section

namespace RingCSP.A3

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecA3 Algolean.Algorithms
open RingCSP.Prog RingCSP.Prog.Bit

private theorem recCost_run {T : Type} [CommRing T] (g : Fns opShape T) (op : ROp) :
    (runSLP opShape T g (opSrc op)).getD 2 0 =
      op.eval (g ⟨0, by decide⟩ (opY _)) (g ⟨1, by decide⟩ (opY _)) := by
  cases op <;> rfl

private theorem recCost_arith (K : ℕ) (hK : 1 ≤ K) : 1 + 3 * (K * (2 * K + 1)) ≤ 10 * K ^ 2 := by
  nlinarith

theorem lem_recovery_cost : LemRecoveryCost := by
  intro s N D op
  refine ⟨mapQ opIdxOf (compile (S := opShape) s D (opSrc op)), fun e => loc s D 3 2 e,
    fun x y => ⟨fun e => ?_, ?_⟩⟩
  · let g : Fns opShape (TruncRing s N D) := fun c _ => if (show Fin 2 from c) = 0 then x else y
    rw [toProg_eval, runO_mapQ]
    have := compile_run g (opSrc op) (opOracle x y ∘ opIdxOf) (fun c y e => rfl) 2
      (by simp [opSrc]) e
    rw [recCost_run] at this
    exact this
  · rw [toProg_time_mapQ]
    have h := compile_time (opOracle x y ∘ opIdxOf) (opSrc op) (N := N)
    have hlen : (opSrc op).length = 3 := rfl
    rw [hlen] at h
    have hK : KK s D = (D + 1) ^ s := by simp [KK, Exps]
    have hK1 : 1 ≤ KK s D := by rw [hK]; exact Nat.one_le_pow _ _ (by omega)
    have harith := recCost_arith (KK s D) hK1
    have hbl : bl s D = KK s D * (2 * KK s D + 1) := rfl
    have hpow : (D + 1) ^ (2 * s) = KK s D ^ 2 := by rw [hK, ← pow_mul, mul_comm]
    rw [hpow]
    have : ((1 + 3 * bl s D : ℕ) : ℝ) * (N + 1 : ℝ) ^ 2 ≤ ((10 * (N + 1) ^ 2 * KK s D ^ 2 : ℕ) : ℝ) := by
      rw [hbl]
      push_cast
      have h' : ((1 + 3 * (KK s D * (2 * KK s D + 1)) : ℕ) : ℝ) ≤ ((10 * KK s D ^ 2 : ℕ) : ℝ) :=
        by exact_mod_cast harith
      push_cast at h'
      nlinarith [sq_nonneg ((N : ℝ) + 1)]
    have h2 : ((_ : ℕ) : ℝ) ≤ ((10 * (N + 1) ^ 2 * KK s D ^ 2 : ℕ) : ℝ) :=
      le_trans h (by push_cast at this ⊢; linarith)
    exact_mod_cast h2

end RingCSP.A3
