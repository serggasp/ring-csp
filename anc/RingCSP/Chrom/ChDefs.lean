module

public import RingCSP.SpecChrom
public import RingCSP.Value.VDefs
public import StepMachines.Prog.Range

@[expose] public section

namespace RingCSP.Chrom

open RingCSPSpec RingCSPSpecUniform RingCSPSpecValue RingCSPSpecChrom RingCSP.Value RingCSP.Unif Groundwork

/-! ### Parsing -/

/-- One edge from the front of `r`, and the rest. -/
def parsePair (r : List ℕ) : (ℕ × ℕ) × List ℕ := ((r.headD 0, (r.drop 1).headD 0), r.drop 2)

/-- The parser of `G.nats`: `(n, E)`. -/
def parseG (l : List ℕ) : ℕ × List (ℕ × ℕ) :=
  (l.headD 0, (loopV parsePair ((l.drop 1).headD 0) (l.drop 2)).1)

/-! ### Compact graphs -/

/-- A graph as `(n₀, E₀)` (vertices `0, …, n₀ − 1`). -/
abbrev CG : Type := ℕ × List (ℕ × ℕ)

/-- The graph of a pair `(n, E)`. -/
def toGraph (g : CG) : Graph := ⟨g.1, g.2⟩

/-- The endpoints of the edges, without repetition. -/
def endpts (E : List (ℕ × ℕ)) : List ℕ := (E.flatMap fun e => [e.1, e.2]).dedup

/-- The position of `x` in `vs` (`|vs|` if absent). -/
def idxIn (vs : List ℕ) (x : ℕ) : ℕ := (vs.takeWhile fun y => y != x).length

/-- The edges renumbered by the position of their endpoints in `endpts E`. -/
def renum (E : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  E.map fun e => (idxIn (endpts E) e.1, idxIn (endpts E) e.2)

/-- The graph without isolated vertices, renumbered. -/
def compact (E : List (ℕ × ℕ)) : CG := ((endpts E).length, renum E)

/-- The selector of the machine: an immediate answer (`E = []`) or the compact graph. -/
def chSel (w : List Bool) : List Bool ⊕ CG :=
  let p := parseG (RingCSP.Group3.decNats w)
  if p.2.isEmpty then .inl (natWord (min p.1 1)) else .inr (compact p.2)

/-! ### The body: small `q` (the machine of `cor:value`) -/

/-- The threshold `q₀ m = ⌊√⌊log₂ (4 + m)⌋⌋ + 1 ≥ 2`. -/
def q0 (m : ℕ) : ℕ := Nat.sqrt (Nat.log 2 (4 + m)) + 1

/-- The table of `[a ≠ b]` at the index `a + q b`. -/
def neqTab (q : ℕ) : List ℕ := (List.range (q * q)).map fun i => if i % q = i / q then 0 else 1

/-- The colouring instance: one variable of domain `q` per vertex, one constraint per edge. -/
def colInst (g : CG) (q : ℕ) : VInst :=
  ⟨g.1, List.replicate g.1 q, g.2.map fun e => ⟨[e.1, e.2], neqTab q⟩⟩

/-- The arguments clamped to `n₀ ≤ 2m` and `q ≤ q₀ m` (so that `colWord` is polynomial-time on
all inputs; on the inputs of the small branch nothing changes, `colArg_eq`). -/
def colArg (a : CG × ℕ) : CG × ℕ :=
  ((min a.1.1 (2 * a.1.2.length), a.1.2), min a.2 (q0 a.1.2.length))

/-- The input word of `cor:value`'s machine: `h = m`, then the colouring instance. -/
def colWord (a : CG × ℕ) : List Bool :=
  vInput (colArg a).1.2.length (colInst (colArg a).1 (colArg a).2)

/-- The small branch. -/
def smallM (c1 cp x0 : ℕ) : Stepped (CG × ℕ) Bool :=
  Stepped.mapOut (Stepped.mapIn colWord (vM c1 cp x0)) fun w => w.headD false

/-! ### The body: large `q` (core, then all colourings) -/

/-- The core's state: `(q, vertices left, edges left)`. -/
abbrev CoreSt : Type := ℕ × List ℕ × List (ℕ × ℕ)

/-- The number of edges at `v`. -/
def degIn (E : List (ℕ × ℕ)) (v : ℕ) : ℕ := (E.filter fun e => e.1 == v || e.2 == v).length

/-- The first vertex of degree `< q`, if any. -/
def lowV (s : CoreSt) : Option ℕ := s.2.1.find? fun v => decide (degIn s.2.2 v < s.1)

/-- One deletion. -/
def coreStep (s : CoreSt) : CoreSt :=
  match lowV s with
  | some v => (s.1, s.2.1.filter (fun x => x != v), s.2.2.filter fun e => !(e.1 == v || e.2 == v))
  | none => s

/-- Halted when every vertex left has degree `≥ q`. -/
def coreOut (s : CoreSt) : Option CoreSt :=
  match lowV s with
  | some _ => none
  | none => some s

/-- The `q`-core, one deletion per step. -/
def coreM : Stepped (CG × ℕ) CoreSt where
  σ := CoreSt
  init a := (a.2, endpts a.1.2, a.1.2)
  step := coreStep
  out := coreOut

/-- The colourability of a core state: `q = s.1` colours for the vertices `s.2.1`, edges
`s.2.2`. -/
def StCol (s : CoreSt) : Prop :=
  ∃ φ : ℕ → ℕ, (∀ x ∈ s.2.1, φ x < s.1) ∧ ∀ e ∈ s.2.2, φ e.1 ≠ φ e.2

/-- The invariant of the core: distinct vertices, edges between distinct vertices of the list. -/
def StInv (s : CoreSt) : Prop :=
  s.2.1.Nodup ∧ ∀ e ∈ s.2.2, e.1 ∈ s.2.1 ∧ e.2 ∈ s.2.1 ∧ e.1 ≠ e.2

/-- The colour of `x` under the number `y`: digit `idxIn V x` of `y` in base `q`. -/
def colOf (s : CoreSt) (y x : ℕ) : ℕ := y / s.1 ^ idxIn s.2.1 x % s.1

/-- `y` is a proper colouring of the core. -/
def bruteOK (s : CoreSt) (y : ℕ) : Bool := s.2.2.all fun e => colOf s y e.1 != colOf s y e.2

/-- All `q^{|V|}` colourings of the core. -/
def bruteM : Stepped CoreSt Bool :=
  Stepped.mapOut
    (Stepped.firstRange (fun s : CoreSt => s.1 ^ s.2.1.length)
      (Stepped.ofFun fun p : CoreSt × ℕ => bruteOK p.1 p.2) id)
    Option.isSome

/-- The large branch: the core, then all colourings of it. -/
def largeM : Stepped (CG × ℕ) Bool := Stepped.bind coreM (Stepped.mapIn Prod.snd bruteM)

/-! ### The body and the machine -/

/-- The body's selector. -/
def bodySel (a : CG × ℕ) : Bool ⊕ ((CG × ℕ) ⊕ (CG × ℕ)) :=
  if a.2 = 0 then .inl (a.1.1 == 0)
  else if a.1.2.isEmpty then .inl true
  else if a.2 = 1 then .inl false
  else if a.2 ≤ q0 a.1.2.length then .inr (.inl a)
  else .inr (.inr a)

/-- The body: is `a.1` `a.2`-colourable? -/
def bodyM (c1 cp x0 : ℕ) : Stepped (CG × ℕ) Bool :=
  Stepped.branch bodySel (Stepped.ofFun (id : Bool → Bool))
    (Stepped.branch id (smallM c1 cp x0) largeM)

/-- The loop over `q = 0, …, n₀`. -/
def loopM (c1 cp x0 : ℕ) : Stepped CG (List Bool) :=
  Stepped.mapOut (Stepped.firstRange (fun g : CG => g.1 + 1) (bodyM c1 cp x0) id)
    fun o => natWord (o.getD 0)

/-- The machine of `cor:chromatic`. -/
def chM (c1 cp x0 : ℕ) : Stepped (List Bool) (List Bool) :=
  Stepped.branch chSel (Stepped.ofFun (id : List Bool → List Bool)) (loopM c1 cp x0)

/-! ### Semantics and measures -/

/-- A compact graph is well formed: edges between distinct vertices below `n₀`. -/
def CGOK (g : CG) : Prop := ∀ e ∈ g.2, e.1 < g.1 ∧ e.2 < g.1 ∧ e.1 ≠ e.2

/-- The answer of the body: `toGraph g` is `q`-colourable. -/
noncomputable def colAns (g : CG) (q : ℕ) : Bool :=
  @decide ((toGraph g).Colourable q) (Classical.propDecidable _)

/-- The bound of the body at `q` (see the header). -/
noncomputable def bodyLam (c : ℝ) (m q : ℕ) : ℕ :=
  if q ≤ q0 m then
    ⌈(2 : ℝ) ^ (c * m * (2 * Real.logb 2 q) / Real.sqrt (Real.logb 2 (2 + (m : ℝ))))⌉₊
  else q ^ (2 * m / q)

/-- The largest `bodyLam c m q` over `q < 2m + 2` (at least `1`). -/
noncomputable def bodyMax (c : ℝ) (m : ℕ) : ℕ :=
  ((List.range (2 * m + 2)).map (bodyLam c m)).foldr max 1

/-! ### Small facts (proved here) -/

theorem colArg_eq (a : CG × ℕ) (hn : a.1.1 ≤ 2 * a.1.2.length) (hq : a.2 ≤ q0 a.1.2.length) :
    colArg a = a := by
  obtain ⟨⟨n, E⟩, q⟩ := a
  simp only at hn hq
  simp only [colArg, min_eq_left hn, min_eq_left hq]

theorem colAns_eq_true (g : CG) (q : ℕ) : colAns g q = true ↔ (toGraph g).Colourable q := by
  unfold colAns
  exact @decide_eq_true_iff _ (Classical.propDecidable _)

theorem bodyLam_le_bodyMax (c : ℝ) (m q : ℕ) (hq : q < 2 * m + 2) :
    bodyLam c m q ≤ bodyMax c m := by
  unfold bodyMax
  have hmem : bodyLam c m q ∈ (List.range (2 * m + 2)).map (bodyLam c m) :=
    List.mem_map.2 ⟨q, List.mem_range.2 hq, rfl⟩
  generalize (List.range (2 * m + 2)).map (bodyLam c m) = l at hmem
  induction l with
  | nil => simp at hmem
  | cons a t ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.1 hmem with h | h
    · exact h ▸ le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem one_le_bodyMax (c : ℝ) (m : ℕ) : 1 ≤ bodyMax c m := by
  unfold bodyMax
  generalize (List.range (2 * m + 2)).map (bodyLam c m) = l
  induction l with
  | nil => simp
  | cons a t ih => simp only [List.foldr_cons]; exact ih.trans (le_max_right _ _)

end RingCSP.Chrom
