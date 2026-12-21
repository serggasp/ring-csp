module

public import RingCSP.Circ.Split

@[expose] public section

namespace RingCSP.Circ

open RingCSPSpec RingCSPSpecUniform RingCSPSpecCircuits Groundwork
theorem gateMat_apply (R : Type) [CommRing R] (n : ℕ) (g : Gate R) (y x : Fin n → Bool) :
    gateMat R n g y x = (if ∀ i : Fin n, (i : ℕ) ∉ g.qubits → y i = x i then (1 : R) else 0) *
      g.entry (localIdx g.qubits y) (localIdx g.qubits x) := by
  unfold gateMat
  split_ifs <;> simp

theorem gateMat_arity0 (R : Type) [CommRing R] (n : ℕ) (g : Gate R) (hg : g.qubits = [])
    (y x : Fin n → Bool) :
    gateMat R n g y x = (if y = x then (1 : R) else 0) * g.entry 0 0 := by
  unfold gateMat
  rw [hg]
  by_cases h : y = x
  · subst h
    simp [localIdx]
  · have hn : ¬ (∀ i : Fin n, (i : ℕ) ∉ ([] : List ℕ) → y i = x i) :=
      fun H => h (funext fun i => H i (by simp))
    rw [if_neg hn, if_neg h, zero_mul]

end RingCSP.Circ
