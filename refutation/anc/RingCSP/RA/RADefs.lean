module

public import RingCSP.Main.Basics
public import RingCSP.Front.PolyTDefs
public import Wrap.FrontEnd
public import ClauseBoundStatement

@[expose] public section

namespace RingCSP.RA

open RingCSP.Front

/-- The width at which the code is written: the length of the longest clause, at least `1`. -/
def kOf (G : RCNF) : ℕ := G.foldr (fun cl a => max cl.length a) 1

/-- The two unit clauses `(x_n)`, `(x_{n+1})` behind the clauses of `G`. -/
def pad2 (n : ℕ) (G : RCNF) : RCNF := G ++ [[(n, true)], [(n + 1, true)]]

/-- `SatM.enc k φ` with natural numbers as variables, for `N` names: `1ᵏ 0 1ᴺ 0`, then `k` slots
per clause, `⌊log₂ (2N)⌋ + 1` bits per slot, low bit first (`Wrap.slotNat` as `Sat3.slot`). -/
def encK (k N : ℕ) (G : RCNF) : List Bool :=
  List.replicate k true ++ false :: (List.replicate N true ++ false ::
    G.flatMap fun C => (List.range k).flatMap fun j =>
      (List.range (Nat.log2 (2 * N) + 1)).map (Wrap.slotNat C[j]?).testBit)

/-- The preprocessing on bit strings: decode, rename, pad, write the code at width `kOf`. -/
def preRA (w : List Bool) : List Bool :=
  (frontW w).elim [] fun t => encK (kOf t.2.2) (t.2.1.length + 2) (pad2 t.2.1.length t.2.2)

/-- The postprocessing: drop the trailing `false`s. -/
def postRA (y : List Bool) : List Bool := (y.reverse.dropWhile fun b => !b).reverse

/-- The renamed, padded formula on `x₀ … x_{n+1}`, `n = nVars F` (indices are `< n + 2` by
`Front.ren_WF`, so `Fin.ofNat` does not wrap). -/
def phiOf (F : RingCSPSpec.Formula) : Sat3.CNF (nVars F + 2) :=
  (pad2 (nVars F) (ren F)).map fun C => C.map fun l => (Fin.ofNat (nVars F + 2) l.1, l.2)

end RingCSP.RA
