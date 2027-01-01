/-
Paper II, Appendix A, Part G: why the decoders `decIns`, `decArr` and `dec1` of the local system
`ℒ_{𝔟,F,𝔛}` (Batch 8g) decode only among *valid* values (`InsValid`, `InBall`). Before that
restriction they chose by `Classical.choose` among all preimages, which are not unique, so
`G.EncBijectionGM` depended on the unspecified choice. The witnesses below concern the words
themselves and remain true; they now only involve invalid values, which the decoders exclude.

1. *Instruction words with arbitrary codes are not uniquely decodable.* The code part of `insWord`
   is `codeWord L κ = natBits ⌈log₂(L+1)⌉ ρ ++ plus :: summand`: the summand is not
   self-delimiting (its length is fixed only for a valid code), and `ρ` is written modulo
   `2^⌈log₂(L+1)⌉`. So `insListWord (ins :: rest) = insListWord [ins']` with `ins'` the first
   instruction whose summand absorbs the words of `rest` (`insListWord_merge`), and the grade can be
   shifted by `2^⌈log₂(L+1)⌉` (`insWord_shift`). Both `ins'` and the shifted code lie outside
   `codeSet L` (wrong summand length, grade above `L`), so they fail `InsValid`.
2. *Null collides with tasks outside the ball.* `tCode R u (some v)` for `v ∉ Ball_R(u)` is
   `natBits (bW R u) (|Ball_R(u)| + 1)`, which is the null code when `|Ball_R(u)| + 1` is a power of
   two (`tCode_collide`). Such `some v` fails `InBall`.
-/
import PaperII.Spec.Batch8h

namespace PaperII.Batch8.G.Enc8BijGDecode

open PaperII.Batch8.G Finset PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6

/-- A code whose summand is extended by a word. -/
def extend (κ : Codes.Code) (w : List Bool) : Codes.Code := ⟨κ.ρ, κ.plus, κ.summand ++ w⟩

/-- **Merging**: an instruction with a code absorbs the words of the following instructions into
its summand. -/
theorem insListWord_merge (i : Instr) (κ : Codes.Code) (rest : List InsC) :
    insListWord ((i, some κ) :: rest) = insListWord [(i, some (extend κ (insListWord rest)))] := by
  simp [insListWord, insWord, Batch7.PF.codeWord, extend]

/-- The two lists of `insListWord_merge` differ as soon as `rest` is not empty. -/
theorem merge_ne (i : Instr) (κ : Codes.Code) (rest : List InsC) (h : rest ≠ []) :
    ((i, some κ) :: rest) ≠ [(i, some (extend κ (insListWord rest)))] := by
  intro he
  have := congrArg List.length he
  simp at this
  exact h this

/-- `natBits m` sees `k` only modulo `2^m`. -/
lemma natBits_add_pow (m k : ℕ) : natBits m (k + 2 ^ m) = natBits m k := by
  unfold natBits
  congr 1
  funext j
  have hj : m - 1 - (j : ℕ) < m := by omega
  rw [Nat.add_comm, Nat.testBit_two_pow_add_gt hj]

/-- **Shifting the grade**: `ρ` and `ρ + 2^⌈log₂(L+1)⌉` give the same instruction word. -/
theorem insWord_shift (i : Instr) (κ : Codes.Code) :
    insWord (i, some ⟨κ.ρ + 2 ^ Nat.clog 2 (obWidth i.ob + 1), κ.plus, κ.summand⟩) =
      insWord (i, some κ) := by
  simp only [insWord, Batch7.PF.codeWord]
  rw [show Batch7.PF.natBits (Nat.clog 2 (obWidth i.ob + 1))
      (κ.ρ + 2 ^ Nat.clog 2 (obWidth i.ob + 1)) = Batch7.PF.natBits (Nat.clog 2 (obWidth i.ob + 1)) κ.ρ
      from by
        unfold Batch7.PF.natBits
        congr 1
        funext j
        have hj : Nat.clog 2 (obWidth i.ob + 1) - 1 - (j : ℕ) < Nat.clog 2 (obWidth i.ob + 1) := by
          omega
        rw [Nat.add_comm, Nat.testBit_two_pow_add_gt hj]]

/-- **Collision of null with a task outside the ball** when `|Ball_R(u)| + 1` is a power of two. -/
theorem tCode_collide {x : RedInput} {C : ℕ} (b : ExtBranch (keyData x C)) (R : ℕ)
    (u v : Fin (keyData x C).n) (hv : v ∉ ball (params x) b R u)
    (hpow : (ball (params x) b R u).card + 1 = 2 ^ bW b R u) :
    tCode b R u (some v) = tCode b R u none := by
  unfold tCode
  have hidx : bIdx b R u v = (ball (params x) b R u).card := by
    unfold bIdx
    rw [List.idxOf_eq_length (by simpa using hv), Finset.length_sort]
  simp only [Option.elim, hidx, hpow]
  simpa using natBits_add_pow (bW b R u) 0

end PaperII.Batch8.G.Enc8BijGDecode

