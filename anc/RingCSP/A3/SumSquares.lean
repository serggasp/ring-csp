module

public import RingCSP.A3.A3Defs
public import RingCSP.A3.SqPiece
public import RingCSP.A3.SqSum
public import RingCSP.A3.SqConcat
public import RingCSP.A3.SqBoundH
public import RingCSP.A3.SqBoundRate
public import RingCSP.A3.SqComplex

@[expose] public section

namespace RingCSP.A3

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecA3 Algolean.Algorithms
open RingCSP.Rcsp RingCSP.Rcsp.Pc

/-- The integer identity with `r = Σ_{θ ≤ 4h} kPc λ θ` products. -/
theorem sumSq_identity (lam : ℕ) :
    ∃ F F' : Fin (∑ θ ∈ Finset.range (4 * hch lam + 1), kPc lam θ) →
        Fin (2 ^ lam) → Fin (2 ^ lam) → ℤ,
      SosIdentity (2 ^ lam) _ F F' := by
  choose Fs Fs' hF using fun θ => piece_forms lam θ
  apply sos_concat (fun θ => kPc lam θ) Fs Fs'
  rw [← sum_quadForm lam]
  exact Finset.sum_congr rfl fun θ _ => hF θ

theorem thm_sum_squares : ThmSumSquares := by
  obtain ⟨D, hD, hb⟩ := sum_kPc_le_rate
  refine ⟨D, hD, fun lam hlam => ?_⟩
  obtain ⟨F, F', hF⟩ := sumSq_identity lam
  exact ⟨_, F, F', hF, sum_kPc_le_bound lam hlam, hb lam hlam⟩

theorem rem_pieces_count : RemPiecesCount :=
  ⟨thm_sum_squares, sos_all_rings, sos_complex⟩

end RingCSP.A3
