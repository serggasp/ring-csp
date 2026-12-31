/-
Sanity checks for the batch-4 statements (`PaperII/Spec/Batch4.lean`): satisfiable hypotheses (no
statement is vacuous for that reason), parameters of the constructions on tiny inputs, and
brute-force evaluations of the gadgets by kernel computation (`decide +kernel`). Counts defined by
classical filters, polynomials in `ℚ[z]` and numbers of components are not evaluated by the kernel;
the checks below evaluate the constructions and their `ℚ`-valued parts. Nothing here proves a
statement of the paper.
-/
import PaperII.Spec.Batch4

namespace PaperII.Batch4.Sanity

open RingCSPSpec PaperII.Batch1 PaperII.Batch2 PaperII.Batch3

/-- The directed 2-cycle on `Fin 2`. -/
def cyc2 : Digraph (Fin 2) := Digraph.mk' fun u v => decide (u ≠ v)

instance : DecidableRel cyc2.Adj := inferInstanceAs (DecidableRel (Digraph.mk' _).Adj)

/-! ### cor:fas -/

/-- The 2-cycle with arc costs `1` and the pair `(0, 1)`. -/
def fasEx : FasData := ⟨2, cyc2, inferInstance, fun _ _ => 1, [(0, 1)]⟩

instance : NeZero fasEx.n := ⟨by decide⟩

/-- The hypotheses of `CorFasR` hold (`C = 1`); `m = 2 ≤ n²`; one comparison, two constraints. -/
example : fasEx.CostsOk 1 ∧ fasEx.P.Nodup := by unfold FasData.CostsOk; decide
example : fasEx.m = 2 ∧ fasEx.data.C.length = 2 ∧ fasEx.data.H.length = 1 := by decide

/-- The backward cost of the identity order is `1` (the arc `1 → 0`), of the swap `1` too. -/
example : fasEx.backCost id = 1 ∧ fasEx.backCost ![1, 0] = 1 := by decide

/-! ### cor:successive-orderings -/

/-- The path `0 - 1 - 2`. -/
def p3 : SGraph := ⟨3, SimpleGraph.pathGraph 3, inferInstance⟩

instance : NeZero p3.n := ⟨by decide⟩

/-- (i): `2n + 1 = 7` variables, `r = n = 3` constraints, comparisons `⊥ < a_v` (3) and
`c_v < a_u` (4 for the path), plus `a_f < a_w` (2) for a first vertex. -/
example : (Succ.data1 p3 none).n = 7 ∧ (Succ.data1 p3 none).C.length = 3 ∧
    (Succ.data1 p3 none).H.length = 7 ∧ (Succ.data1 p3 (some 0)).H.length = 9 := by decide

/-- (ii) for `s = 0`, `t = 2`: `3n - 2 = 7` variables, `2n - 4 = 2` constraints. -/
example : (Succ.data2 p3 0 2).n = 7 ∧ (Succ.data2 p3 0 2).C.length = 2 := by decide +kernel

/-- In the order `0, 1, 2` (`π = id`) vertex `1` is not bad (its neighbour `0` comes before it).
With `π = (1, 0, 2)` (order `1, 0, 2`) vertex `0` is not bad (its only neighbour `1` is first).
With `π = (1, 2, 0)` (order `2, 0, 1`) vertex `0`, at position `1`, comes before its only neighbour
`1`, at position `2`: it is bad. -/
example : ¬ p3.Bad id 1 ∧ ¬ p3.Bad ![1, 0, 2] 0 ∧ p3.Bad ![1, 2, 0] 0 := by
  unfold SGraph.Bad; decide

/-! ### cor:partitions -/

/-- The path `0 - 1 - 2` with `κ^≠ = 1`, `κ^= = 0`. -/
def p3c : PGraph := ⟨3, SimpleGraph.pathGraph 3, inferInstance, fun _ _ => 1, fun _ _ => 0⟩

instance : NeZero p3c.n := ⟨by decide⟩

example : p3c.CostsOk 1 ∧ p3c.m = 2 := by unfold PGraph.CostsOk; decide

/-- (ii) with terminals `[0, 2]`: one comparison, two constraints, domains `{0, 1, 2}`. (iii) with
`D = [(0, 2)]`: `r = m + p = 3`. (iv): `n0 = 2n`, `r = 3`, labels in `{0, …, q-1}`, colours
`{1, …, s}`. -/
example : (p3c.inst2 [0, 2]).m0 = 1 ∧ (p3c.inst2 [0, 2]).r = 2 ∧
    (p3c.inst2 [0, 2]).hi ⟨0, by decide⟩ = 2 ∧
    (p3c.inst3 [(0, 2)]).r = 3 ∧ (p3c.inst4 [(0, 2)] 4 2).n0 = 6 ∧
    (p3c.inst4 [(0, 2)] 4 2).r = 3 ∧ (p3c.inst4 [(0, 2)] 4 2).hi ⟨0, by decide⟩ = 1 ∧
    (p3c.inst4 [(0, 2)] 4 2).lo ⟨4, by decide⟩ = 1 ∧ (p3c.inst4 [(0, 2)] 4 2).hi ⟨4, by decide⟩ = 4 ∧
    (p3c.inst4 [(0, 2)] 4 0).lo ⟨0, by decide⟩ = 1 := by decide

/-! ### cor:all-multicuts, cor:multicuts, cor:edge-multiway-cuts -/

/-- A triangle with a loop and a parallel edge (`5` edges), unit costs. -/
def mgEx : MGraph := ⟨3, ⟨[(0, 1), (1, 2), (2, 0), (1, 1), (0, 1)]⟩, fun _ => 1⟩

instance : NeZero mgEx.n := ⟨by decide⟩

/-- `𝓘_{q,y,w}` has `n0 = 2n + m + 1 = 12` variables, `p' - 1` comparisons, `m + p` constraints;
`x_e ∈ {0, 1}`, `⊥ ∈ {0}`. -/
example : (mgEx.inst [(0, 2)] [0, 1, 2] 2 3 4).n0 = 12 ∧
    (mgEx.inst [(0, 2)] [0, 1, 2] 2 3 4).m0 = 2 ∧ (mgEx.inst [(0, 2)] [0, 1, 2] 2 3 4).r = 6 ∧
    (mgEx.inst [(0, 2)] [0, 1, 2] 2 3 4).hi ⟨6, by decide⟩ = 1 ∧
    (mgEx.inst [(0, 2)] [0, 1, 2] 2 3 4).hi ⟨11, by decide⟩ = 0 ∧
    (mgEx.inst [(0, 2)] [0, 1, 2] 2 3 4).hi ⟨3, by decide⟩ = 3 := by decide

/-- `postMin` returns the least `h ≤ H` with a nonzero total and its total, or `none`. -/
example : postMin (fun h => if h = 3 then 7 else if h = 5 then 1 else 0) 10 = some (3, 7) ∧
    postMin (fun h => if h = 12 then 1 else 0) 10 = none := by decide

/-! ### Directed statements -/

/-- The 2-cycle with unit vertex costs. -/
def dEx : DGraph := ⟨2, cyc2, inferInstance, fun _ => 1⟩

instance : NeZero dEx.n := ⟨by decide⟩
instance : NeZero (2 * dEx.n) := ⟨by decide⟩

example : CostsBounded dEx.κ dEx.n 1 := by unfold CostsBounded; decide
example : SCRange dEx.n 1 3 5 := by unfold SCRange; decide

/-- cor:dfvs: `S = 3n` (variables `n`, size-cost width `n`, `n_H = n`). -/
example : (Dfvs.inst dEx 0 2 3).S = 6 ∧ (Dfvs.inst dEx 0 2 3).D.I.cons.length = 2 := by decide

/-- The size-cost constraint has value `j j'^{κ}` at `θ` (here `θ = 0`) and `1` otherwise. -/
example : ((Dfvs.inst dEx 0 2 3).D.I.cons.map fun c => c.f fun _ => false) = [6, 6] ∧
    ((Dfvs.inst dEx 0 2 3).D.I.cons.map fun c => c.f fun _ => true) = [1, 1] := by decide +kernel

/-- The weights of the size-cost instance summed over all assignments: `(1 + 6)^2 = 49`. -/
example : (Dfvs.inst dEx 0 2 3).D.I.Z = 49 := by decide +kernel

/-- thm:strong-sets: the clause `x_v ∨ x_v` for `v ∈ T`. -/
example : (Strong.base dEx {1} 0).D.clauses.length = 1 ∧ (Strong.inst dEx {1} 0 1 1).S = 6 := by
  decide

/-- cor:directed-counts (i): `2n` variables, `2n` pair clauses and `|W ∪ T|` keep clauses; `S = 4n`.
The pair clauses force `x'_v = 1 - x_v`: of the `16` assignments, `4` satisfy them. -/
example : (DCounts.base1 dEx {0} {1} 0).D.clauses.length = 6 ∧
    (DCounts.withSC dEx (DCounts.base1 dEx {0} {1} 0) rfl 1 1).S = 8 ∧
    (Finset.univ.filter fun φ : Fin (dEx.n + dEx.n) → Bool =>
      ∀ c ∈ DCounts.pairClauses dEx, c.holds φ).card = 4 := by decide

/-- cor:directed-counts (ii): `S = 5n` with the graph `G`; `G` is the edge `01`. -/
example : (DCounts.withSC dEx (DCounts.base2c dEx 0) rfl 1 1).S = 10 ∧
    edgeList dEx.und = [(0, 1)] := by decide

/-- cor:directed-counts (iii), `k = 2`: `S = 3kn = 12`; the "exactly one" constraint of a vertex,
summed over all assignments of `4` variables, is `2 · 2 · 4 = 16`? No: the product of the two
constraints (one per vertex) is `1` exactly at the `2 · 2 = 4` colourings. -/
example : (DCounts.baseCol dEx 2 0).S = 12 ∧ (DCounts.baseCol dEx 2 0).D.I.Z = 4 := by
  decide +kernel

/-- The copies: `H'` for `k = 2` has the `2 · 2 = 4` arcs of two 2-cycles. -/
example : (arcList (copies 2 cyc2)).length = 4 := by decide

/-! ### cor:directed-colourings -/

/-- One vertex with a loop, and two vertices with arcs `0 → 1` twice (parallel). -/
def loop1 : DiMultigraph 1 := ⟨[(0, 0)]⟩
def par2 : DiMultigraph 2 := ⟨[(0, 1), (0, 1)]⟩

/-- `H°` merges parallel arcs: one constraint; `n0 = 3n`. -/
example : (DCol.inst par2 false 2 3 1).r = 1 ∧ (DCol.inst par2 true 2 3 2).n0 = 6 ∧
    DCol.m par2 = 2 := by decide

/-- The weight of `𝓘_{k,q}` at an assignment `(χ_0, a_0, γ_0)` of one vertex: `0` with a loop (the
loop forbids `a_0 < a_0`), `1` without arcs. For two vertices with the arc `0 → 1`
(variables `χ_0, χ_1, a_0, a_1, γ_0, γ_1`): equal colours and `a_0 ≥ a_1` give `0`, `a_0 < a_1`
gives `1`, different colours give `1`; in the weak kind `a_0 = a_1` is allowed only with
`γ_0 = γ_1`. -/
example : (DCol.inst loop1 false 2 3 1).weight ![0, 1, 1] = 0 ∧
    (DCol.inst (⟨[]⟩ : DiMultigraph 1) false 2 3 1).weight ![0, 1, 1] = 1 ∧
    (DCol.inst par2 false 2 3 1).weight ![0, 0, 2, 2, 1, 1] = 0 ∧
    (DCol.inst par2 false 2 3 1).weight ![0, 0, 1, 2, 1, 1] = 1 ∧
    (DCol.inst par2 false 2 3 1).weight ![0, 1, 2, 2, 1, 1] = 1 ∧
    (DCol.inst par2 true 2 3 2).weight ![0, 0, 2, 2, 1, 1] = 1 ∧
    (DCol.inst par2 true 2 3 2).weight ![0, 0, 2, 2, 1, 2] = 0 ∧
    (DCol.inst par2 true 2 3 2).weight ![0, 0, 2, 1, 1, 1] = 0 := by
  decide +kernel

/-! ### cor:directed-multiway-cuts -/

/-- Three terminals of the path... on `Fin 3` with arcs `u → u+1`: `d = ⌈log₂ 3⌉ = 2`, `2d = 4`
copies, `|W'| = |T'| = 2 · 3 = 6` (each terminal is in `W'` in two of the four copies). -/
def path3 : DGraph :=
  ⟨3, Digraph.mk' fun u v => decide (u.val + 1 = v.val), inferInstance, fun _ => 1⟩

instance : NeZero path3.n := ⟨by decide⟩
instance : NeZero (2 * DMW.d [(0 : Fin path3.n), 1, 2].length * path3.n) := ⟨by decide⟩

example : DMW.d 3 = 2 ∧ (DMW.termSet path3 [0, 1, 2] true).card = 6 ∧
    (DMW.termSet path3 [0, 1, 2] false).card = 6 := by decide

example : (DMW.inst path3 [0, 1, 2] 0 1 1).S = 21 := by decide

/-! ### cor:modes -/

/-- One event with two modes, no bits, precedences, restrictions or clauses; costs `0` and `1`. -/
def mdEx : ModeData := ⟨1, fun _ => 2, 0, [], [], [], fun p => p.2⟩

instance : NeZero mdEx.N := ⟨by decide⟩

/-- `N = 2`; `2N + b = 4` variables; the clauses: `¬x_1 ∨ ¬x_2`, `¬x_j ∨ y_j` (2), `¬y_1 ∨ y_2`,
`¬y_1 ∨ x_1`, `y_2 ∨ y_2`; one constraint on `y_1, y_2, x_2`. -/
example : mdEx.N = 2 ∧ mdEx.clauses.length = 6 ∧ mdEx.cons.length = 1 ∧
    (mdEx.base 0).D.I.nX = 4 := by decide

/-- The gadget: the assignments of `x_{e,μ}, y_{e,j}` with nonzero product are the two selections. -/
example : (Finset.univ.filter fun φ : Fin (mdEx.base 0).D.I.nX → Bool =>
    (mdEx.base 0).D.weight φ ≠ 0).card = 2 := by
  decide +kernel

/-- `S ≤ 7N + b + Br`. -/
example : (mdEx.inst 0 1 1).S ≤ 7 * mdEx.N := by decide

/-- `mdEx` with one restriction of empty scope (the case of review B): one padding variable `z_1` and
the clause `z_1 ∨ z_1`, so `S` counts the restriction. -/
def mdEx1 : ModeData := ⟨1, fun _ => 2, 0, [], [⟨∅, fun _ => 1⟩], [], fun p => p.2⟩

instance : NeZero mdEx1.N := ⟨by decide⟩

example : (mdEx1.base 0).D.I.nX = 5 ∧ mdEx1.clauses.length = 7 ∧
    (mdEx1.inst 0 1 1).S = (mdEx.inst 0 1 1).S + 1 ∧
    (mdEx1.inst 0 1 1).S ≤ 7 * mdEx1.N + 2 := by decide

/-! ### thm:arc-sets -/

/-- Two vertices, arcs `0 → 1`, `0 → 1` (parallel) and a loop at `1`; root `0`. -/
def arcEx : ArcData := ⟨2, [(0, 1), (0, 1), (1, 1)], fun _ => 1, 0, {0}, {1}⟩

/-- `H'` has `n + m = 5` vertices, `2m = 6` arcs, `n = 2` clauses; `S = 2n + 3m = 13`. -/
example : (arcEx.inst 1 1).mH = 6 ∧ (arcEx.inst 1 1).D.clauses.length = 2 ∧
    (arcEx.inst 1 1).S = 13 := by decide

end PaperII.Batch4.Sanity
