module

public import RingCSP.SpecLastB

@[expose] public section

namespace RingCSP.LastB

open RingCSPSpecLastB

/-- `y` extended by `0`. -/
def extendY {r : ℕ} (y : Fin r → Fin 2) : ℕ → Fin 2 :=
  fun k => if h : k < r then y ⟨k, h⟩ else 0

/-- The run of a partial automaton with states `Fin χ`. -/
def dfaRun {χ : ℕ} (δ : ℕ → Fin χ → Fin 2 → Option (Fin χ)) (q0 : Fin χ) (y : ℕ → Fin 2) :
    ℕ → Option (Fin χ)
  | 0 => some q0
  | k + 1 => (dfaRun δ q0 y k).bind fun q => δ k q (y k)

/-- The value of the automaton on `y : Fin r → Fin 2`. -/
def dfaVal {R : Type} [CommRing R] {r χ : ℕ} (δ : ℕ → Fin χ → Fin 2 → Option (Fin χ))
    (q0 : Fin χ) (out : Fin χ → R) (y : Fin r → Fin 2) : R :=
  ((dfaRun δ q0 (extendY y) r).map out).getD 0

theorem dfaRun_zero {χ : ℕ} (δ : ℕ → Fin χ → Fin 2 → Option (Fin χ)) (q0 : Fin χ)
    (y : ℕ → Fin 2) : dfaRun δ q0 y 0 = some q0 := rfl

theorem dfaRun_succ {χ : ℕ} (δ : ℕ → Fin χ → Fin 2 → Option (Fin χ)) (q0 : Fin χ)
    (y : ℕ → Fin 2) (k : ℕ) :
    dfaRun δ q0 y (k + 1) = (dfaRun δ q0 y k).bind fun q => δ k q (y k) := rfl

theorem extendY_lt {r : ℕ} (y : Fin r → Fin 2) (i : Fin r) : extendY y i = y i := by
  simp [extendY]

/-- The number of ones as a sum over `range r`. -/
theorem numOnes_eq_sum_range {r : ℕ} (y : Fin r → Fin 2) :
    numOnes y = ∑ k ∈ Finset.range r, ((extendY y k : Fin 2) : ℕ) := by
  unfold numOnes
  rw [Finset.sum_range (fun k => ((extendY y k : Fin 2) : ℕ))]
  simp [extendY_lt]

end RingCSP.LastB
