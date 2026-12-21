module

public import RingCSP.WFree.WAppDefs
public import RingCSP.HSM.Defs

@[expose] public section

namespace RingCSP.TSPA

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecCont RingCSPSpecHamSparse RingCSP.Cont RingCSP.Cont.TM
  RingCSP.WFree RingCSP.HSM

/-! ## The parameter `r` -/

/-- `s = max 1 ⌊(⌊log₂ n⌋ + 1)² / 6⌋`. -/
def aS (n : ℕ) : ℕ := max 1 ((Nat.log 2 n + 1) ^ 2 / 6)

/-- `r = ⌈n / s⌉`. -/
def rA (n : ℕ) : ℕ := (n + aS n - 1) / aS n

/-! ## Digraphs -/

/-- The digraph with integer costs (`ZDigraph`) of a weighted digraph. -/
def toZ (G : Digraph) : ZDigraph := ⟨G.n, G.arcs.map fun a => (a.1, a.2.1, (a.2.2 : ℤ))⟩

/-- The spanning subgraph of the arcs whose mask bit is `true` (as `ZDigraph.sub`). -/
def subDig (G : Digraph) (mask : List Bool) : Digraph :=
  ⟨G.n, G.W, ((G.arcs.zip mask).filter fun p => p.2).map Prod.fst⟩

/-- The ALSX instance tuple of a decoded digraph: `(rA n, n, arcs with integer costs)`. -/
def hsIA (t : DigT) : HI := (rA t.1, t.1, t.2.2.map fun a => (a.1, a.2.1, (a.2.2 : ℤ)))

theorem hsIA_eq (t : DigT) : hsIA t = hsI (toZ (toDig t)) (rA t.1) := rfl

theorem toZ_n (G : Digraph) : (toZ G).n = G.n := rfl

theorem subDig_n (G : Digraph) (mask : List Bool) : (subDig G mask).n = G.n := rfl

theorem subDig_W (G : Digraph) (mask : List Bool) : (subDig G mask).W = G.W := rfl

/-! ## The machine -/

/-- The number of list indices `(n²)^{min (rA n) |pad|}` (`= (n²)^{rA n}` on real runs). -/
def aIdx (x : TC) : ℕ := (x.1.1 * x.1.1) ^ min (rA x.1.1) x.2.length

/-- The ALSX preparation of index `i`. -/
def aPrep (p : TC × ℕ) : Option (HI × List ℕ) := hsPrep (hsIA p.1.1, p.2)

/-- Run the ALSX core (left) or give `none` (right). -/
def aSel (p : TC × ℕ) : (TC × (HI × List ℕ)) ⊕ Unit :=
  match aPrep p with
  | some q => .inl (p.1, q)
  | none => .inr ()

/-- The context of the subgraph of a mask (same pad). -/
def aSub (x : TC) (mask : List Bool) : TC := (ofDig (subDig (toDig x.1) mask), x.2)

/-- Count on the subgraph (left) or give `none` (right). -/
def aMSel (z : (TC × (HI × List ℕ)) × Option (List Bool)) : TC ⊕ Unit :=
  match z.2 with
  | some mask => .inl (aSub z.1.1 mask)
  | none => .inr ()

/-- The body on index `i`: ALSX entry, then the least weight on the subgraph. -/
def bodyA (c1 cp x0 : ℕ) : Stepped (TC × ℕ) (Option ℕ) :=
  Stepped.branch aSel
    (Stepped.bind (Stepped.mapIn (fun z : TC × (HI × List ℕ) => z.2) coreM)
      (Stepped.branch aMSel (firstNZW c1 cp x0) (Stepped.const (none : Option ℕ))))
    (Stepped.const (none : Option ℕ))

/-- The minimisation core: all indices, `optMin`. -/
def minCoreA (c1 cp x0 : ℕ) : Stepped TC (Option ℕ) :=
  Stepped.foldRange aIdx (bodyA c1 cp x0) (fun acc _ v => optMin acc v) (fun _ => none)

/-- **The machine of `thm:tsp`, first statement, through the ALSX sparsification.** -/
def minTopA (c1 cp x0 : ℕ) : Stepped (List Bool) (List Bool) :=
  Stepped.mapOut (Stepped.mapIn decDig (Stepped.bind wPadLoop (minCoreA c1 cp x0))) optWord

/-! ## Reference values and measures -/

/-- The ALSX entry of index `i` for `G` (`= hsRef (alsxInput (toZ G) (rA G.n) i)`). -/
def alsxMask (G : Digraph) (i : ℕ) : Option (List Bool) :=
  match hsPrep (hsI (toZ G) (rA G.n), i) with
  | some p => maskOf p.1 p.2
  | none => none

/-- The value of index `i`: the least weight of a Hamiltonian cycle of the listed subgraph. -/
noncomputable def aVal (G : Digraph) (i : ℕ) : Option ℕ :=
  (alsxMask G i).bind fun mask => firstNZ (subDig G mask).hamCounts

/-- The value of the machine: the least of the values of all indices. -/
noncomputable def minRefA (G : Digraph) : Option ℕ :=
  ((List.range ((G.n * G.n) ^ rA G.n)).map (aVal G)).foldl optMin none

/-- The counting measure of index `i` (0 without a mask). -/
noncomputable def aCnt (c : ℝ) (G : Digraph) (i : ℕ) : ℕ :=
  (alsxMask G i).elim 0 fun mask => tCountLam c (padG (subDig G mask))

/-- The measure of the run: per index, the ALSX core bound `16 (n+1)^{8r}`, the count, and 1. -/
noncomputable def aLam (c : ℝ) (G : Digraph) : ℕ :=
  ((List.range ((G.n * G.n) ^ rA G.n)).map fun i =>
    16 * (G.n + 1) ^ (8 * rA G.n) + aCnt c G i + 1).sum

end RingCSP.TSPA
