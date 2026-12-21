module

public import RingCSP.Space2.SimSp
public import RingCSP.TM.T10EncodingOver

@[expose] public section

namespace RingCSP.Space2

open RingCSPSpecSpace2 RingCSP.TM
open Cslib.Turing (SingleTapeTM)
open Algolean.Problems.SAT Algolean.Algorithms.Alphabet
/-- **S07a.** `tm2_single_tape` with space: one machine, time `C (t + |w| + 1)^2` and space
`C (s + |w| + 1)` for a TM2 run in space `s`. -/
theorem tm2_single_tape_space (tm : Turing.FinTM2) (hfin : ∀ k, Finite (tm.Γ k)) :
    ∃ (Γ : Type) (_ : Inhabited Γ) (_ : Fintype Γ) (_ : DecidableEq Γ) (_ : Nontrivial Γ)
      (outΓ : tm.Γ tm.k₁ → Γ), Function.Injective outΓ ∧
      ∀ (A : Type) (blk : A → List Γ) (tr : A → List (tm.Γ tm.k₀)) (b : ℕ),
        (∀ a, (blk a).length = b) → (∀ a, (tr a).length = b) → Function.Injective blk →
        ∃ (M : SingleTapeTM Γ) (C : ℕ),
          ∀ (u : List A) (l : List (tm.Γ tm.k₁)) (t s : ℕ),
            Nonempty (Turing.TM2OutputsInTime tm (u.flatMap tr) (some l) t) →
            TM2RunsInSpace tm (u.flatMap tr) s →
            OutputsWithinTimeSpace M (u.flatMap blk) (l.map outΓ)
              (C * (t + (u.flatMap blk).length + 1) ^ 2)
              (C * (s + (u.flatMap blk).length + 1)) := by
  let _ : ∀ k, Fintype (tm.Γ k) := fun k => @Fintype.ofFinite _ (hfin k)
  refine ⟨Sym tm, inferInstance, inferInstance, inferInstance, inferInstance, Sym.out,
    fun _ _ h => Sym.out.inj h, ?_⟩
  intro A blk tr b hblk htr hinj
  let code : BlockCode tm := ⟨A, blk, tr, b, hblk, htr, hinj⟩
  refine ⟨simMachine tm code, max (simConst tm code) (20 * (maxOps tm + 1) ^ 2), ?_⟩
  intro u l t s h hs
  exact OutputsWithinTimeSpace.mono (simMachine_outputs_space code u l t s h hs)
    (Nat.mul_le_mul_right _ (le_max_left _ _))
    (Nat.mul_le_mul_right _ (le_max_right _ _))

/-- **S07b.** `tm2_single_tape_encodingOver` with space. -/
theorem tm2_single_tape_encodingOver_space (tm : Turing.FinTM2) (hfin : ∀ k, Finite (tm.Γ k))
    (code : CodeSymbol → List (tm.Γ tm.k₀)) (hcode : ∀ s, (code s).length = 8) :
    ∃ (Γ : Type) (_ : Inhabited Γ) (_ : Fintype Γ) (_ : DecidableEq Γ) (_ : Nontrivial Γ)
      (M : SingleTapeTM Γ) (outΓ : tm.Γ tm.k₁ → Γ) (C : ℕ), Function.Injective outΓ ∧
      ∀ (F : CNF Variable) (l : List (tm.Γ tm.k₁)) (t s : ℕ),
        Nonempty (Turing.TM2OutputsInTime tm ((encoding.encode F).flatMap code) (some l) t) →
        TM2RunsInSpace tm ((encoding.encode F).flatMap code) s →
        OutputsWithinTimeSpace M ((encodingOver (Γ := Γ)).encode F) (l.map outΓ)
          (C * (t + ((encodingOver (Γ := Γ)).encode F).length + 1) ^ 2)
          (C * (s + ((encodingOver (Γ := Γ)).encode F).length + 1)) := by
  obtain ⟨Γ, i₁, i₂, i₃, i₄, outΓ, hout, H⟩ := tm2_single_tape_space tm hfin
  obtain ⟨M, C, hM⟩ := H CodeSymbol (overBlk Γ) code 8 (length_overBlk Γ) hcode
    (overBlk_injective Γ)
  refine ⟨Γ, i₁, i₂, i₃, i₄, M, outΓ, C, hout, fun F l t s h hs => ?_⟩
  rw [encodingOver_encode_eq_flatMap]
  exact hM _ l t s h hs

end RingCSP.Space2
