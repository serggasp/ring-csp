module

public import RingCSP.SpecOaiSparsify
public import RingCSP.Group3.G3Defs
public import StepMachines.Math.SparsifyProg

@[expose] public section

namespace RingCSP.OS

open RingCSPSpecOaiSparsify RingCSPSpecUniform Groundwork.Sparsify

/-! ## Literals and clauses -/

/-- The negated literal. -/
def negL (l : Lit) : Lit := (l.1, !l.2)

/-- The clause contains a literal and its negation. -/
def tautB (C : Clause) : Bool := C.any fun l => C.elem (negL l)

/-! ## Normalisation -/

/-- Normalisation: drop tautological clauses, then `rootP` (canonical literal order, no repeated
literals, no repeated clauses, inclusion-minimal clauses only). -/
def normF (F : CNF) : CNF := rootP (F.filter fun C => !tautB C)

/-- No clause is contained (as a set) in a clause at another position: every clause contains
exactly one entry of the list (itself). -/
def antiB (G : CNF) : Bool := G.all fun C => (G.filter fun D => subP D C).length == 1

/-- The formula is normalised: clauses without repeated literals, not tautological, an
antichain (which excludes two clauses with the same set of literals). -/
def normalB (G : CNF) : Bool :=
  G.all (fun C => C.dedup.length == C.length && !tautB C) && antiB G

/-- `br` works only on normalised `k`-CNFs and `M ≥ 2`. -/
def guardB (k M : ℕ) (G : CNF) : Bool :=
  decide (2 ≤ M) && G.all (fun C => decide (C.length ≤ k)) && normalB G

/-! ## The branching step -/

/-- The sublists of the first `k` literals of `C`, one for each bitmask `s < 2^k` (with
repetitions when `|C| < k`). -/
def subsK (k : ℕ) (C : Clause) : List Clause :=
  (List.range (2 ^ k)).map fun s =>
    (((C.take k).zip (List.range k)).filter fun p => s.testBit p.2).map Prod.fst

/-- The pairs `(c, h)` with `1 ≤ h < c ≤ k` in the priority order: `c` increasing, then `h`
decreasing. -/
def chList (k : ℕ) : List (ℕ × ℕ) :=
  (List.range (k + 1)).flatMap fun c =>
    (((List.range (k + 1)).reverse).filter fun h => decide (1 ≤ h) && decide (h < c)).map
      fun h => (c, h)

/-- All candidates `(c, H)` in the priority order: `H` a sublist of length `h` of a clause of
length `c`. -/
def cands (k : ℕ) (G : CNF) : List (ℕ × Clause) :=
  (chList k).flatMap fun ch =>
    (G.filter fun C => C.length == ch.1).flatMap fun C =>
      ((subsK k C).filter fun H => H.length == ch.2).map fun H => (ch.1, H)

/-- The violation test `deg_c(H) ≥ M^{c − |H|}`, as `1 ≤ deg / M^{c − |H|}`. -/
def violB (M : ℕ) (G : CNF) (c : ℕ) (H : Clause) : Bool :=
  decide (1 ≤ (overP G c H).length / M ^ (c - H.length))

/-- The chosen `(c, H)`: the first candidate in the priority order that violates. -/
def pick (k M : ℕ) (G : CNF) : Option (ℕ × Clause) :=
  (cands k G).find? fun cH => violB M G cH.1 cH.2

/-- The clauses other than the selected width-`c` clauses containing `H`. -/
def restL (G : CNF) (c : ℕ) (H : Clause) : CNF :=
  G.filter fun C => !(decide (C.length = c) && subP H C)

/-- Child `A`: `G ∧ H`, normalised. -/
def kidAL (G : CNF) (c : ℕ) (H : Clause) : CNF := normF (restL G c H ++ [H])

/-- Child `B`: `G ∧ ⋀ P_a ∧ ⋀_{ℓ ∈ H} ¬ℓ`, normalised (`P_a = C_a \ H`). -/
def kidBL (G : CNF) (c : ℕ) (H : Clause) : CNF :=
  normF (restL G c H ++ (overP G c H).map (minusP H) ++ H.map fun l => [negL l])

/-- One branching step with thresholds `M^j` for `k`-CNFs: `none` at a leaf (and on junk). -/
def br (k M : ℕ) (G : CNF) : Option (CNF × CNF) :=
  bif guardB k M G then (pick k M G).map fun cH => (kidAL G cH.1 cH.2, kidBL G cH.1 cH.2)
  else none

/-! ## Numerical parameters -/

/-- `geo j x = Σ_{i<j} x^i`. -/
def geo : ℕ → ℕ → ℕ
  | 0, _ => 0
  | j + 1, x => geo j x + x ^ j

/-- `C = 4 Σ_{j ≤ k−2} (3M)^j`: the path length is at most `C n`. -/
def Cc (k M : ℕ) : ℕ := 4 * geo (k - 1) (3 * M)

/-- `Γ = 4 Σ_{j ≤ k−2} 3^j = 2 (3^{k−1} − 1)`: a path chooses `B` at most `Γ n / M` times. -/
def Gam (k : ℕ) : ℕ := 4 * geo (k - 1) 3

/-- The stopping test of the search: `q (Γ · size(C M) + 2) ≤ p M`. -/
def okT (k p q M : ℕ) : Bool := decide (q * (Gam k * Nat.size (Cc k M * M) + 2) ≤ p * M)

/-- A list of length `tB = 2 · size q + 8k + 8`, the range of the exponents searched. -/
def tBL (k q : ℕ) : List Bool := Nat.bits q ++ Nat.bits q ++ List.replicate (8 * k + 8) false

/-- The candidate `2^t` (the exponent clamped by `tB`, inactive in the search). -/
def candM (k q t : ℕ) : ℕ := 2 ^ min t (tBL k q).length

/-- `M`: the first `2^t`, `1 ≤ t < tB`, passing `okT`; `2` if there is none. -/
def parM (k p q : ℕ) : ℕ :=
  (((List.range (tBL k q).length).find? fun t => decide (1 ≤ t) && okT k p q (candM k q t)).map
    (candM k q)).getD 2

/-- The parameters `(M, B)` with `B = 2 Σ_{j<k} M^j`. -/
def par (k p q : ℕ) : ℕ × ℕ := (parM k p q, 2 * geo k (parM k p q))

/-! ## Words -/

/-- The literal of a number (inverse of `litNat`). -/
def natLit (x : ℕ) : Lit := (x / 2, x % 2 == 1)

/-- One clause `|C| :: C` from the front of `r`, and the rest. -/
def parseCl (r : List ℕ) : Clause × List ℕ :=
  (((r.drop 1).take (r.headD 0)).map natLit, (r.drop 1).drop (r.headD 0))

/-- `m` clauses from the front of `r` (at most `|r|` rounds, so the loop is polynomial on junk). -/
def parseCls (m : ℕ) (r : List ℕ) : CNF :=
  ((List.replicate (min m r.length) ()).foldl
    (fun (st : CNF × List ℕ) (_ : Unit) => (st.1 ++ [(parseCl st.2).1], (parseCl st.2).2))
    ([], r)).1

/-- The parser of `cnfNats n G`. -/
def parseCNF (l : List ℕ) : ℕ × CNF := (l.headD 0, parseCls ((l.drop 1).headD 0) (l.drop 2))

/-- The word function of `norm`. -/
def normW (w : List Bool) : List Bool :=
  encNats (cnfNats (parseCNF (RingCSP.Group3.decNats w)).1 (normF (parseCNF (RingCSP.Group3.decNats w)).2))

/-- The word function of `par`. -/
def parW (k : ℕ) (w : List Bool) : List Bool :=
  encNats [(par k ((RingCSP.Group3.decNats w).headD 0) (((RingCSP.Group3.decNats w).drop 1).headD 0)).1,
    (par k ((RingCSP.Group3.decNats w).headD 0) (((RingCSP.Group3.decNats w).drop 1).headD 0)).2]

/-- The word function of `br`. -/
def brW (k : ℕ) (w : List Bool) : List Bool :=
  brWord (parseCNF ((RingCSP.Group3.decNats w).drop 1)).1
    (br k ((RingCSP.Group3.decNats w).headD 0) (parseCNF ((RingCSP.Group3.decNats w).drop 1)).2)

end RingCSP.OS
