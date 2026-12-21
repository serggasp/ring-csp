module

public import RingCSP.SpecSteps

@[expose] public section

namespace RingCSP.Steps

open Finset RingCSPSpecCont RingCSP.Cont

/-- `G` with arc weights `w`. -/
def reweight (G : Digraph) (w : ℕ → ℕ) : Digraph :=
  ⟨G.n, G.W + ∑ i ∈ range G.arcs.length, w i,
    (List.range G.arcs.length).map fun i => ((arcAt G i).1, (arcAt G i).2, w i)⟩

/-- `ω + Σ_{i<m} |ω i|` as a natural number. -/
def shiftW (G : Digraph) (ω : ℕ → ℤ) (i : ℕ) : ℕ :=
  (ω i + ∑ j ∈ range G.arcs.length, |ω j|).toNat

end RingCSP.Steps
