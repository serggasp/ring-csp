module

public import RingCSP.Rcsp.CrossDefs

@[expose] public section

namespace RingCSP.Alg

open RingCSP.Rcsp.Cross

/-! ### Mixed radix -/

/-- Little-endian mixed-radix encoding: `x₀ + d₀ (x₁ + d₁ (x₂ + ⋯))`. -/
def mrEncode : List ℕ → List ℕ → ℕ
  | d :: ds, x :: xs => x + d * mrEncode ds xs
  | _, _ => 0

/-- Digit `i` of `code` in the mixed radix `ds` (`0` for `i ≥ ds.length`). -/
def mrDigit (ds : List ℕ) (code i : ℕ) : ℕ := code / (ds.take i).prod % ds.getD i 1

/-! ### Subset dynamic programme -/

/-- `subsetDP a b i = [E i 0, …, E i i]`, where `E i h` sums, over the subsets `S` of
`{0,…,i-1}` with `h` elements, `Π_{j∈S} a j · Π_{j<i, j∉S} b j`. -/
def subsetDP (a b : ℕ → ℤ) : ℕ → List ℤ
  | 0 => [1]
  | i + 1 =>
    let E := subsetDP a b i
    (List.range (i + 2)).map fun h =>
      E.getD h 0 * b i + (if h = 0 then 0 else E.getD (h - 1) 0 * a i)

/-- `Σ_{h ≤ lam, P h} E lam h`. -/
def cardSum (lam : ℕ) (a b : ℕ → ℤ) (P : ℕ → Bool) : ℤ :=
  ((List.range (lam + 1)).map fun h => if P h then (subsetDP a b lam).getD h 0 else 0).sum

/-- `T_row` on the bits of `x, y, u, v`, by the DP. -/
def TrowN (lam x y u v : ℕ) : ℤ :=
  cardSum lam (fun i => D1 (x.testBit i) (y.testBit i) (u.testBit i) (v.testBit i))
    (fun i => D0 (x.testBit i) (y.testBit i) (u.testBit i) (v.testBit i))
    (fun h => decide (lam ≤ 2 * h))

/-- `T_col` on the bits of `x, y, u, v`, by the DP. -/
def TcolN (lam x y u v : ℕ) : ℤ :=
  cardSum lam (fun i => D1 (x.testBit i) (y.testBit i) (u.testBit i) (v.testBit i))
    (fun i => D0 (x.testBit i) (y.testBit i) (u.testBit i) (v.testBit i))
    (fun h => decide (2 * h < lam))

/-- `τ_ω(x, y)` on the bits of `x, y`; the word `ω` is given on positions `< lam`. -/
def tauRowN (lam : ℕ) (ω : ℕ → RL) (x y : ℕ) : ℤ :=
  ((List.range lam).map fun i => (ω i).val (x.testBit i) (y.testBit i)).prod

/-- `τ'_ω(x, u)` on the bits of `x, u`. -/
def tauColN (lam : ℕ) (ω : ℕ → CL) (x u : ℕ) : ℤ :=
  ((List.range lam).map fun i => (ω i).val (x.testBit i) (u.testBit i)).prod

/-- `β_ω(u, v)` on the bits of `u, v`, by the DP: positions with a letter other than `s` cannot
be in `S`. -/
def betaRowN (lam : ℕ) (ω : ℕ → RL) (u v : ℕ) : ℤ :=
  cardSum lam (fun i => if ω i = RL.s then -(sgn (u.testBit i) (v.testBit i)) else 0)
    (fun i => (ω i).partner (u.testBit i) (v.testBit i))
    (fun h => decide (lam ≤ 2 * h))

/-- `β'_ω(y, v)` on the bits of `y, v`, by the DP: positions with a letter other than `η` must
be in `S`. -/
def betaColN (lam : ℕ) (ω : ℕ → CL) (y v : ℕ) : ℤ :=
  cardSum lam (fun i => (ω i).partner (y.testBit i) (v.testBit i))
    (fun i => if ω i = CL.e then eta (y.testBit i) (v.testBit i) else 0)
    (fun h => decide (2 * h < lam))

/-! ### Unranking the label words -/

/-- `cntW i h = Σ_{t ≤ h} C(i,t) 3^t`: words of length `i` over the letters `0,1,2,3` with at
most `h` letters other than `0`. -/
def cntW : ℕ → ℕ → ℕ
  | 0, _ => 1
  | _ + 1, 0 => 1
  | i + 1, h + 1 => cntW i (h + 1) + 3 * cntW i h

/-- The `ℓ`-th word (as a list of letters `0..3`) of length `i` with at most `h` letters other
than `0`, in lexicographic order. Meaningful for `ℓ < cntW i h`. -/
def unrankL : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | i + 1, 0, _ => List.replicate (i + 1) 0
  | i + 1, h + 1, ℓ =>
    if ℓ < cntW i (h + 1) then 0 :: unrankL i (h + 1) ℓ
    else (1 + (ℓ - cntW i (h + 1)) / cntW i h) ::
      unrankL i h ((ℓ - cntW i (h + 1)) % cntW i h)

/-- Row letters: `0 ↦ s`, `1 ↦ χ₀₀`, `2 ↦ χ₁₁`, `3 ↦ χ₁₀` (anything else `↦ s`). -/
def letterRow : ℕ → RL
  | 1 => RL.c00
  | 2 => RL.c11
  | 3 => RL.c10
  | _ => RL.s

/-- Column letters: `0 ↦ η`, `1 ↦ χ₁₁`, `2 ↦ χ₀₁`, `3 ↦ χ₁₀` (anything else `↦ η`). -/
def letterCol : ℕ → CL
  | 1 => CL.c11
  | 2 => CL.c01
  | 3 => CL.c10
  | _ => CL.e

/-- `|Λ_row| = cntW lam ⌊lam/2⌋`. -/
def cntRow (lam : ℕ) : ℕ := cntW lam (lam / 2)

/-- `|Λ_col| = cntW lam ⌊(lam-1)/2⌋` for `lam ≥ 1`, and `0` for `lam = 0`. -/
def cntCol (lam : ℕ) : ℕ := if lam = 0 then 0 else cntW lam ((lam - 1) / 2)

/-- The `ℓ`-th word of `Λ_row`, as a function of the position. -/
def unrankRow (lam ℓ : ℕ) : ℕ → RL := fun i => letterRow ((unrankL lam (lam / 2) ℓ).getD i 0)

/-- The `ℓ`-th word of `Λ_col`, as a function of the position. -/
def unrankCol (lam ℓ : ℕ) : ℕ → CL :=
  fun i => letterCol ((unrankL lam ((lam - 1) / 2) ℓ).getD i 0)

end RingCSP.Alg
