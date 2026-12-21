module

public import RingCSP.Spec
public import RingCSP.Alg.CGDefs

@[expose] public section

namespace RingCSP.Front

open Algolean.Problems.SAT RingCSP.Alg

/-! ### The width-8 Bool code of the code symbols -/

/-- The number of a code symbol: `inl false ↦ 0`, `inl true ↦ 1`, `inr k ↦ k + 2`. -/
def symIdx : CodeSymbol → ℕ
  | .inl false => 0
  | .inl true => 1
  | .inr k => k.val + 2

/-- The code symbols in the order of `symIdx`. -/
def allSyms : List CodeSymbol :=
  [.inl false, .inl true, .inr 0, .inr 1, .inr 2, .inr 3, .inr 4, .inr 5]

/-- One-hot code of width 8: bit `i` is set iff `i = symIdx s`. -/
def code8 (s : CodeSymbol) : List Bool := (List.range 8).map fun i => i == symIdx s

/-- The symbol with code `bl` (if any). -/
def symOfBlock (bl : List Bool) : Option CodeSymbol := allSyms.find? fun s => code8 s == bl

/-- Blocks of 8 bits to code symbols (`none` if the length is not a multiple of 8 or a block is
not a code word). -/
def decodeBlocks : List Bool → Option (List CodeSymbol)
  | [] => some []
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: rest =>
    match symOfBlock [b0, b1, b2, b3, b4, b5, b6, b7], decodeBlocks rest with
    | some s, some ss => some (s :: ss)
    | _, _ => none
  | _ => none

/-! ### Parsing the code symbols -/

/-- Parser state `(mode, completed clauses, completed literals, sign, name)` (see the header). -/
abbrev PSt : Type := ℕ × RingCSPSpec.Formula × Clause Variable × Bool × Variable

/-- The initial parser state. -/
def pInit : PSt := (0, [], [], false, [])

/-- The literal with sign `ng` (`true` = negated) and name `nm`. -/
def mkLit (ng : Bool) (nm : Variable) : Literal Variable := if ng then .neg nm else .pos nm

/-- One parser step. -/
def pStep (st : PSt) (s : CodeSymbol) : Option PSt :=
  match st, s with
  | (0, F, cl, _, _), .inr k =>
    if k.val = 0 then some (2, F, cl, false, [])
    else if k.val = 1 then some (2, F, cl, true, [])
    else if k.val = 3 then some (3, F, cl, false, [])
    else if k.val = 5 ∧ cl = [] then some (4, F, [], false, [])
    else none
  | (2, F, cl, ng, nm), .inl b => some (2, F, cl, ng, nm ++ [b])
  | (2, F, cl, ng, nm), .inr k =>
    if k.val = 2 then some (0, F, cl ++ [mkLit ng nm], false, []) else none
  | (3, F, cl, _, _), .inr k =>
    if k.val = 4 then some (0, F ++ [cl], [], false, []) else none
  | _, _ => none

/-- Run the parser; succeed iff the run ends in mode 4. -/
def parseSyms (w : List CodeSymbol) : Option RingCSPSpec.Formula :=
  match w.foldl (fun o s => o.bind fun st => pStep st s) (some pInit) with
  | some (4, F, _, _, _) => some F
  | _ => none

/-- The decoder of the TM2 input word. -/
def decodeWord (w : List Bool) : Option RingCSPSpec.Formula := (decodeBlocks w).bind parseSyms

/-! ### The internal format -/

/-- Renamed CNF: clauses of `(variable index, polarity)`; polarity `true` = positive literal. -/
abbrev RCNF : Type := List (List (ℕ × Bool))

namespace RCNF

/-- The value of a renamed clause under `a`. -/
def clauseEval (cl : List (ℕ × Bool)) (a : ℕ → Bool) : Bool := cl.any fun l => a l.1 == l.2

/-- The value of a renamed formula under `a`. -/
def eval (G : RCNF) (a : ℕ → Bool) : Bool := G.all fun cl => clauseEval cl a

/-- Every index is `< n`. -/
def WF (n : ℕ) (G : RCNF) : Prop := ∀ cl ∈ G, ∀ l ∈ cl, l.1 < n

/-- Every index `< n` occurs. -/
def Covers (n : ℕ) (G : RCNF) : Prop := ∀ v < n, ∃ cl ∈ G, ∃ l ∈ cl, l.1 = v

/-- The assignments `a : Fin n → Bool` satisfying `G` (indices `≥ n` read `false`). -/
def numSat (n : ℕ) (G : RCNF) : ℕ :=
  ((Finset.univ : Finset (Fin n → Bool)).filter fun a =>
    G.eval fun v => if h : v < n then a ⟨v, h⟩ else false).card

/-- The scope list for `CG_rt`/`shapeOf`: the variable indices of each clause, deduplicated. -/
def scopes (G : RCNF) : List (List ℕ) := G.map fun cl => (cl.map Prod.fst).dedup

/-- Clause `cl` on the scope `s`, at the scope assignment `y` (bit `i` = the value of `s[i]`). -/
def clauseVal (cl : List (ℕ × Bool)) (s : List ℕ) (y : ℕ) : Bool :=
  cl.any fun l => y.testBit (s.idxOf l.1) == l.2

/-- The constraint functions for `CG_rt G.scopes`/`rtEnvOf n G.scopes`: clause indicators. -/
def fn {R : Type} [CommRing R] (G : RCNF) (c y : ℕ) : R :=
  if clauseVal (G.getD c []) (scopeL G.scopes c) y then 1 else 0

/-- The occurring indices (deduplicated). -/
def occ (G : RCNF) : List ℕ := (G.flatMap fun cl => cl.map Prod.fst).dedup

/-- `G` renamed to the indices of its occurring variables in `occ G`. -/
def compress (G : RCNF) : RCNF := G.map fun cl => cl.map fun l => ((occ G).idxOf l.1, l.2)

end RCNF

/-! ### The front-end reduction `Formula → RCNF` -/

/-- The occurring variable names, without repetition. -/
def occ (F : RingCSPSpec.Formula) : List Variable := (F.flatMap fun cl => cl.map Literal.name).dedup

/-- The polarity of a literal (`true` = positive). -/
def Literal.pol : Literal Variable → Bool
  | .pos _ => true
  | .neg _ => false

/-- A literal renamed by its index in `o`. -/
def renLit (o : List Variable) (l : Literal Variable) : ℕ × Bool := (o.idxOf l.name, Literal.pol l)

/-- The renamed formula with repeated clauses removed. -/
def ren (F : RingCSPSpec.Formula) : RCNF := (F.map fun cl => cl.map (renLit (occ F))).dedup

/-- Some clause is empty. -/
def hasEmpty (F : RingCSPSpec.Formula) : Bool := F.any List.isEmpty

/-- The number of variables of the internal instance. -/
def nVars (F : RingCSPSpec.Formula) : ℕ := (occ F).length

end RingCSP.Front
