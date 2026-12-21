module

public import Mathlib

/-!
# Definitions for the crossing lemma (paper `sec:crossing`)

Bits are `Bool`; words of length `λ` are `Fin λ → Bool`. All functions are `ℤ`-valued.

* `eta`, `sgn`, `chi`, `D0`, `D1`: the one-bit functions `η`, `s`, `χ_{ab}`, `Δ₀`, `Δ₁`.
* `T`, `Trow`, `Tcol`: the test `𝟙[x=v]𝟙[y=u]` and its two pieces.
* `RL`, `Lrow`, `tauRow`, `betaRow`: the decomposition of `Trow` across the row cut
  `(x,y | u,v)` (proof of `lem:crossing`, item `it:R`).
* `CL`, `Lcol`, `tauCol`, `betaCol`: the decomposition of `Tcol` across the column cut
  `(x,u | y,v)` (item `it:C`).
* `bitsOf λ k`: the binary digits of `k`, used to embed `Fin d` (for `d ≤ 2^λ`) into words.
-/

@[expose] public section

namespace RingCSP.Rcsp.Cross

open Finset

/-- `η(z,z') = 𝟙[z = z']`. -/
def eta (z z' : Bool) : ℤ := if z = z' then 1 else 0
/-- `s(z,z') = z' - z`. -/
def sgn (z z' : Bool) : ℤ := (z'.toNat : ℤ) - z.toNat
/-- `χ_{ab}(z,z') = 𝟙[(z,z') = (a,b)]`. -/
def chi (a b : Bool) (z z' : Bool) : ℤ := if z = a ∧ z' = b then 1 else 0

/-- `Δ₀ = η(x,u) η(y,v)`. -/
def D0 (x y u v : Bool) : ℤ := eta x u * eta y v
/-- `Δ₁ = -s(x,y) s(u,v)`. -/
def D1 (x y u v : Bool) : ℤ := -(sgn x y * sgn u v)

/-- Words of length `λ`. -/
abbrev Word (lam : ℕ) : Type := Fin lam → Bool

variable {lam : ℕ}

/-- The test `T = 𝟙[x = v] 𝟙[y = u]`. -/
def T (x y u v : Word lam) : ℤ := if x = v ∧ y = u then 1 else 0

/-- The term of the expansion indexed by `S`: `Π_{i∈S} Δ_{1,i} Π_{i∉S} Δ_{0,i}`. -/
def term (S : Finset (Fin lam)) (x y u v : Word lam) : ℤ :=
  (∏ i ∈ S, D1 (x i) (y i) (u i) (v i)) * ∏ i ∈ Sᶜ, D0 (x i) (y i) (u i) (v i)

/-- `T_row`: the terms with `|S| ≥ λ/2`. -/
def Trow (x y u v : Word lam) : ℤ :=
  ∑ S ∈ (univ : Finset (Finset (Fin lam))).filter (fun S => lam ≤ 2 * S.card), term S x y u v

/-- `T_col`: the terms with `|S| < λ/2`. -/
def Tcol (x y u v : Word lam) : ℤ :=
  ∑ S ∈ (univ : Finset (Finset (Fin lam))).filter (fun S => 2 * S.card < lam), term S x y u v

/-! ### Row cut -/

/-- The letters `Γ = {s, χ₀₀, χ₁₁, χ₁₀}` of `eq:D0row`. -/
inductive RL
  | s
  | c00
  | c11
  | c10
  deriving DecidableEq, Inhabited

instance : Fintype RL := ⟨{.s, .c00, .c11, .c10}, by intro x; cases x <;> simp⟩

/-- The function `ψ` of a letter. -/
def RL.val : RL → Bool → Bool → ℤ
  | .s => sgn
  | .c00 => chi false false
  | .c11 => chi true true
  | .c10 => chi true false

/-- The partner `ψ̃` of a letter in `eq:D0row`. -/
def RL.partner : RL → Bool → Bool → ℤ
  | .s => chi false true
  | .c00 => chi false false
  | .c11 => chi true true
  | .c10 => fun z z' => chi true false z z' + chi false true z z'

/-- `Λ_row`: words with at most `λ/2` letters other than `s`. -/
def Lrow (lam : ℕ) : Finset (Fin lam → RL) :=
  univ.filter fun ω => 2 * (univ.filter fun i => ω i ≠ RL.s).card ≤ lam

/-- `τ_ω(x,y) = Π_i ω_i(x_i, y_i)`. -/
def tauRow (ω : Fin lam → RL) (x y : Word lam) : ℤ := ∏ i, (ω i).val (x i) (y i)

/-- `β_ω(u,v) = Σ_{S ⊆ S(ω), |S| ≥ λ/2} Π_{i∈S} (-s(u_i,v_i)) Π_{i∉S} ω̃_i(u_i,v_i)`. -/
def betaRow (ω : Fin lam → RL) (u v : Word lam) : ℤ :=
  ∑ S ∈ (univ : Finset (Finset (Fin lam))).filter
      (fun S => (∀ i ∈ S, ω i = RL.s) ∧ lam ≤ 2 * S.card),
    (∏ i ∈ S, -(sgn (u i) (v i))) * ∏ i ∈ Sᶜ, (ω i).partner (u i) (v i)

/-! ### Column cut -/

/-- The letters `Γ' = {η, χ₁₁, χ₀₁, χ₁₀}` of `eq:D1col`. -/
inductive CL
  | e
  | c11
  | c01
  | c10
  deriving DecidableEq, Inhabited

instance : Fintype CL := ⟨{.e, .c11, .c01, .c10}, by intro x; cases x <;> simp⟩

/-- The function of a letter. -/
def CL.val : CL → Bool → Bool → ℤ
  | .e => eta
  | .c11 => chi true true
  | .c01 => chi false true
  | .c10 => chi true false

/-- The partner `ψ̂` of a letter in `eq:D1col`. -/
def CL.partner : CL → Bool → Bool → ℤ
  | .e => fun z z' => -chi true true z z'
  | .c11 => fun z z' => chi true true z z' - chi false false z z'
  | .c01 => chi true false
  | .c10 => chi false true

/-- `Λ_col`: words with fewer than `λ/2` letters other than `η`. -/
def Lcol (lam : ℕ) : Finset (Fin lam → CL) :=
  univ.filter fun ω => 2 * (univ.filter fun i => ω i ≠ CL.e).card < lam

/-- `τ'_ω(x,u) = Π_i ω_i(x_i, u_i)`. -/
def tauCol (ω : Fin lam → CL) (x u : Word lam) : ℤ := ∏ i, (ω i).val (x i) (u i)

/-- `β'_ω(y,v) = Σ_{S ⊇ N(ω), |S| < λ/2} Π_{i∈S} ω̂_i(y_i,v_i) Π_{i∉S} η(y_i,v_i)`. -/
def betaCol (ω : Fin lam → CL) (y v : Word lam) : ℤ :=
  ∑ S ∈ (univ : Finset (Finset (Fin lam))).filter
      (fun S => (∀ i, ω i ≠ CL.e → i ∈ S) ∧ 2 * S.card < lam),
    (∏ i ∈ S, (ω i).partner (y i) (v i)) * ∏ i ∈ Sᶜ, eta (y i) (v i)

/-- The binary digits of `k` (least significant first). -/
def bitsOf (lam : ℕ) (k : ℕ) : Word lam := fun i => k.testBit i

end RingCSP.Rcsp.Cross
