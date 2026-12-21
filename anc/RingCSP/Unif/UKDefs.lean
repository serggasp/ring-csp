module

public import RingCSP.Unif.UPDefs
public import RingCSP.Group2.G2MpsDefs
public import RingCSP.Group3.G3Defs

@[expose] public section

namespace RingCSP.Unif

open RingCSPSpec RingCSPSpecUniform RingCSPSpecGroup2 RingCSP.Rcsp Groundwork

/-- The orders of the scopes as numbers. -/
def ordsOf (M : MPSShape) : List (List ℕ) := List.ofFn fun c => (M.ord c).map Fin.val

/-- Split `l` into consecutive pieces of the given lengths. -/
def splitLens : List ℕ → List ℕ → List (List ℕ)
  | [], _ => []
  | k :: ks, l => l.take k :: splitLens ks (l.drop k)

/-- Parse the description of a matrix-product shape. -/
def mpsParse (l : List ℕ) : SData × ℕ × List (List ℕ) :=
  let sd := parseShape l
  let k0 := 2 + sd.n + ((List.range sd.m).map fun c => (sd.scope c).length + 1).sum
  (sd, l.getD k0 0, splitLens ((List.range sd.m).map fun c => (sd.scope c).length) (l.drop (k0 + 1)))

/-- The arity of constraint `c`. -/
def arOf (ords : List (List ℕ)) (c : ℕ) : ℕ := (ords.getD c []).length

/-- The first constraint number of `⟨c, 0⟩` in `S⁺`. -/
def conBase (ords : List (List ℕ)) (c : ℕ) : ℕ := ((List.range c).map (arOf ords)).sum

/-- The variable number of bond `1` of `c` in `S⁺` (bond `j` is `bondBase + j − 1`). -/
def bondBase (n : ℕ) (ords : List (List ℕ)) (c : ℕ) : ℕ :=
  n + ((List.range c).map fun c' => arOf ords c' - 1).sum

/-- The shape data of `S⁺`. -/
def plusSData (sd : SData) (p : ℕ) (ords : List (List ℕ)) : SData :=
  let nb := ((List.range sd.m).map fun c => arOf ords c - 1).sum
  ⟨sd.n + nb, ((List.range sd.m).map (arOf ords)).sum, sd.dom ++ List.replicate nb p,
    (List.range sd.m).flatMap fun c => (List.range (arOf ords c)).map fun i =>
      [(ords.getD c []).getD i 0] ++
        (if 1 ≤ i ∧ i < arOf ords c then [bondBase sd.n ords c + i - 1] else []) ++
        (if i + 1 < arOf ords c then [bondBase sd.n ords c + i] else [])⟩

/-- The pair `(c, i)` of constraint `k` of `S⁺`. -/
def conOf (ords : List (List ℕ)) (k : ℕ) : ℕ × ℕ :=
  let c := ((List.range ords.length).filter fun c => conBase ords c ≤ k).length - 1
  (c, k - conBase ords c)

/-- The factor query numbers of an `S⁺` query. -/
def translQ (ords : List (List ℕ)) (q : UO) : List ℕ :=
  let ci := conOf ords q.1
  let r := arOf ords ci.1
  let hasA := decide (1 ≤ ci.2 ∧ ci.2 < r)
  [5, ci.1, ci.2, if hasA then q.2.getD 1 0 else 0, q.2.getD 0 0,
    if ci.2 + 1 < r then q.2.getD (if hasA then 2 else 1) 0 else 0]

/-- Write an instruction of `S⁺` as numbers of the factor-query program. -/
def translWr (ords : List (List ℕ)) : RingCSP.Rcsp.OInstr UO → List ℕ
  | .eval q => translQ ords q
  | i => onats i

/-- Read back the instructions from their numbers (fuel `f`). -/
def parseInstrs (sd : SData) : ℕ → List ℕ → List (RingCSP.Rcsp.OInstr UO)
  | 0, _ => []
  | _ + 1, [] => []
  | f + 1, 0 :: l => .zero :: parseInstrs sd f l
  | f + 1, 1 :: l => .one :: parseInstrs sd f l
  | f + 1, 2 :: i :: l => .neg i :: parseInstrs sd f l
  | f + 1, 3 :: i :: j :: l => .add i j :: parseInstrs sd f l
  | f + 1, 4 :: i :: j :: l => .mul i j :: parseInstrs sd f l
  | f + 1, 5 :: k :: l =>
    .eval (k, l.take (sd.scope k).length) :: parseInstrs sd f (l.drop (sd.scope k).length)
  | f + 1, _ :: l => parseInstrs sd f l

/-- The `S⁺` data of a description word. -/
def plusOfWord (w : List Bool) : SData × List (List ℕ) :=
  let t := mpsParse (RingCSP.Group3.decNats w)
  (plusSData t.1 t.2.1 t.2.2, t.2.2)

/-- The translation of the core output `out` for the description `w`. -/
def translOut (p : List Bool × List Bool) : List Bool :=
  encNats ((parseInstrs (plusOfWord p.1).1 (RingCSP.Group3.decNats p.2).length
    (RingCSP.Group3.decNats p.2)).flatMap (translWr (plusOfWord p.1).2))

/-- The structured machine. -/
def UMs (c1 cp x0 : ℕ) : Stepped (List Bool) (List Bool) :=
  Stepped.bind
    (Stepped.mapIn (fun w => top x0 (plusOfWord w).1) ((uTree c1).emitM (needU cp) onats))
    (Stepped.ofFun translOut)

/-- The matrix-product algorithm. -/
noncomputable def algS (c1 x0 : ℕ) : MPSAlg := fun M =>
  if hp : 0 < M.p then
    ((progU c1 x0 (sdata (RingCSP.Group2.Mps.plusShape M hp))).map
      (toInstr (RingCSP.Group2.Mps.plusShape M hp))).map (RingCSP.Group2.Mps.transl M hp)
  else []

end RingCSP.Unif
