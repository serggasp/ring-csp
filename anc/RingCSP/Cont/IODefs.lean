module

public import RingCSP.SpecCont
public import RingCSP.Group3.G3Defs

@[expose] public section

namespace RingCSP.Cont

open RingCSPSpec RingCSPSpecUniform RingCSPSpecCont

/-! ## Generic parsing -/

/-- `m` items from the front of `r` with the one-item parser `p` (at most `|r|` rounds; a copy of
Value's `loopV`). -/
def loopIO {α : Type} (p : List ℕ → α × List ℕ) (m : ℕ) (r : List ℕ) : List α × List ℕ :=
  (List.replicate (min m r.length) ()).foldl
    (fun (st : List α × List ℕ) (_ : Unit) => (st.1 ++ [(p st.2).1], (p st.2).2)) ([], r)

/-- One length-prefixed group `len :: items`. -/
def parseGroup (r : List ℕ) : List ℕ × List ℕ :=
  ((r.drop 1).take (r.headD 0), (r.drop 1).drop (r.headD 0))

/-- One arc `u, v, w`. -/
def parseArc (r : List ℕ) : (ℕ × ℕ × ℕ) × List ℕ :=
  ((r.headD 0, (r.drop 1).headD 0, (r.drop 2).headD 0), r.drop 3)

/-! ## Set systems -/

/-- `(n or k, W, sets, weights)`. -/
abbrev SCT : Type := ℕ × ℕ × List (List ℕ) × List ℕ

/-- The parser of `[a, W, m] ++ groups ++ wt` (`SCInst.nats`, `PackInst.nats`). -/
def parseSC (l : List ℕ) : SCT :=
  let p := loopIO parseGroup ((l.drop 2).headD 0) (l.drop 3)
  (l.headD 0, (l.drop 1).headD 0, p.1, p.2)

/-- The set cover instance of a tuple. -/
def toSC (t : SCT) : SCInst := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩

/-- The packing instance of a tuple. -/
def toPack (t : SCT) : PackInst := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩

/-- `(k, W, element weights, sets)`. -/
abbrev CovT : Type := ℕ × ℕ × List ℕ × List (List ℕ)

/-- The parser of `[k, W, n] ++ u ++ [m] ++ groups` (`CovInst.nats`). -/
def parseCov (l : List ℕ) : CovT :=
  let nu := (l.drop 2).headD 0
  let r := (l.drop 3).drop nu
  (l.headD 0, (l.drop 1).headD 0, (l.drop 3).take nu, (loopIO parseGroup (r.headD 0) (r.drop 1)).1)

/-- The coverage instance of a tuple. -/
def toCov (t : CovT) : CovInst := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩

/-! ## Digraphs -/

/-- `(n, W, arcs)`. -/
abbrev DigT : Type := ℕ × ℕ × List (ℕ × ℕ × ℕ)

/-- The arcs and the rest after them. -/
def parseDigRest (l : List ℕ) : DigT × List ℕ :=
  let p := loopIO parseArc ((l.drop 2).headD 0) (l.drop 3)
  ((l.headD 0, (l.drop 1).headD 0, p.1), p.2)

/-- The parser of `Digraph.nats`. -/
def parseDig (l : List ℕ) : DigT := (parseDigRest l).1

/-- The digraph of a tuple. -/
def toDig (t : DigT) : Digraph := ⟨t.1, t.2.1, t.2.2⟩

/-- `(digraph, vertex weights, depot code)`. -/
abbrev VDigT : Type := DigT × List ℕ × ℕ

/-- The parser of `VDigraph.nats = G.nats ++ vw ++ [dep]`. -/
def parseVDig (l : List ℕ) : VDigT :=
  let p := parseDigRest l
  (p.1, p.2.dropLast, p.2.getLastD 0)

/-- The vertex-weighted digraph of a tuple. -/
def toVDig (t : VDigT) : VDigraph := ⟨toDig t.1, t.2.1, t.2.2⟩

/-- The parser of `b :: VDigraph.nats` (Orienteering). -/
def parseOri (l : List ℕ) : ℕ × VDigT := (l.headD 0, parseVDig (l.drop 1))

/-! ## Decoders (bits → tuples) -/

/-- Decoder of set cover / packing inputs. -/
def decSC (w : List Bool) : SCT := parseSC (RingCSP.Group3.decNats w)

/-- Decoder of coverage inputs. -/
def decCov (w : List Bool) : CovT := parseCov (RingCSP.Group3.decNats w)

/-- Decoder of digraph inputs. -/
def decDig (w : List Bool) : DigT := parseDig (RingCSP.Group3.decNats w)

/-- Decoder of vertex-weighted digraph inputs. -/
def decVDig (w : List Bool) : VDigT := parseVDig (RingCSP.Group3.decNats w)

/-- Decoder of Orienteering inputs. -/
def decOri (w : List Bool) : ℕ × VDigT := parseOri (RingCSP.Group3.decNats w)

end RingCSP.Cont
