/-
Sanity checks for the batch-3 statements (`PaperII/Spec/Batch3.lean`, `VertexEncodingWide.lean`):
satisfiable hypotheses (no statement is vacuous for that reason), parameters of the constructions on
a tiny graph, and brute-force evaluations of the gadgets (sums of constraint products over the
auxiliary or gate variables, computed by `decide +kernel`). `Φ` itself involves numbers of components
(`Nat.card`), which the kernel does not evaluate; the checks below evaluate everything else. Nothing
here proves a statement of the paper.
-/
import PaperII.Spec.Batch3

namespace PaperII.Batch3.Sanity

open RingCSPSpec PaperII.Batch1 PaperII.Batch2 PaperII.VEWide

/-- The path `0 - 1 - 2`. -/
def p3G : SimpleGraph (Fin 3) where
  Adj a b := a.val + 1 = b.val ∨ b.val + 1 = a.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun a h => by rcases h with h | h <;> omega⟩

instance : DecidableRel p3G.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

/-- The path `0 - 1 - 2` with unit costs. -/
def P3 : VGraph := ⟨3, p3G, inferInstance, fun _ => 1⟩

instance : NeZero P3.n := ⟨by decide⟩

/-- Unit costs are bounded by `n^C`. -/
example (C : ℕ) : CostsBounded P3.κ P3.n C := fun _ => Nat.one_le_pow _ _ (by decide)

/-! ### Common definitions -/

example : edgeList P3.G = [(0, 1), (1, 2)] := by decide
example : P3.m = 2 := by decide
/-- `e({0,1}) = 1`, `∂({0,1}) = 1`, `∂({1}) = 2`. -/
example : P3.eIn {0, 1} = 1 ∧ P3.bdry {0, 1} = 1 ∧ P3.bdry {1} = 2 := by decide
example : P3.closedNbhd 1 = {0, 1, 2} := by decide

/-! ### cor:connected-sets -/

/-- `S = 2n + |𝓕|` for the plain mode, `3n + |𝓕|` for dominating sets. -/
example : (ConnSets.data P3 [{0}] .plain).S = 7 ∧ (ConnSets.data P3 [{0}] .dom).S = 10 := by decide

/-- The vertex-cover clauses. -/
example : (ConnSets.data P3 [] .cover).Dk.D.clauses.length = 2 := by decide

/-- (ii): the edge constraints multiply the term of `U` by `j₂^{e(U)} j₃^{∂(U)}`: summed over all
`U` with `j₂ = 2`, `j₃ = 3`, `Σ_U 2^{e(U)} 3^{∂(U)} = 1 + (3 + 9 + 3) + (6 + 6 + 9) + 4 = 41`. -/
example : (ConnSets.data2 P3 ∅ .plain 2 3).Dk.D.I.Z = 41 := by decide +kernel

/-- (ii): `S ≤ 4(n+m)`, and read as data of (iii): `L = 2m`, `S = 2n`. -/
example : (ConnSets.data2 P3 ∅ .plain 2 3).S ≤ 4 * (P3.n + P3.m) ∧
    (ofVE (ConnSets.data2 P3 ∅ .plain 2 3)).S = 6 ∧
    (ofVE (ConnSets.data2 P3 ∅ .plain 2 3)).wide.length = 2 := by decide

/-! ### cor:sigma-rho -/

/-- `k = 1`: `k_v = 1`, `β_v = 2`, one block and one counter per vertex. -/
example : SigmaRho.beta P3 1 1 = 2 ∧ SigmaRho.tv P3 1 0 = 1 ∧ SigmaRho.tv P3 1 1 = 1 ∧
    SigmaRho.na P3 1 = 3 ∧ SigmaRho.block P3 1 1 0 = [0, 2] := by decide

/-- `k = 0`, vertex `1` of degree `2`: `k_v = 0`, `β_v = 1`, two blocks of one neighbour. -/
example : SigmaRho.tv P3 0 1 = 2 ∧ SigmaRho.block P3 0 1 1 = [2] := by decide

/-- The instance has `S = 2n` and `S' = 2n + m`. -/
example : (SigmaRho.data P3 1 (fun _ => {1}) (fun _ => Finset.range 3) 5).S = 6 := by decide

/-- The counters compute `d_U(v)`: for `U = {0, 1}` (so `d_U = (1, 1, 1)`), `σ_v = {1}` and all `ρ_v`,
the sum over the counters of the product of the wide constraints is `j₂^{e(U)} = 5`. -/
example : ∑ b : (y : Fin (SigmaRho.na P3 1)) → Fin (SigmaRho.adom P3 1 y),
    (SigmaRho.data P3 1 (fun _ => {1}) (fun _ => Finset.range 3) 5).weight ![true, true, false] b =
      5 := by decide +kernel

/-- For `U = {0, 1, 2}`, `d_U(1) = 2 ∉ σ_1 = {1}`: the sum is `0`. -/
example : ∑ b : (y : Fin (SigmaRho.na P3 1)) → Fin (SigmaRho.adom P3 1 y),
    (SigmaRho.data P3 1 (fun _ => {1}) (fun _ => Finset.range 3) 5).weight ![true, true, true] b =
      0 := by decide +kernel

/-- With `σ_v = {1, 2}` (`k = 1`, so `2` means "at least two neighbours"), `U = {0,1,2}` meets the
conditions (`d_U = (1, 2, 1)`): the sum is `j₂^{e(U)} = 25`. -/
example : ∑ b : (y : Fin (SigmaRho.na P3 1)) → Fin (SigmaRho.adom P3 1 y),
    (SigmaRho.data P3 1 (fun _ => {1, 2}) (fun _ => Finset.range 3) 5).weight ![true, true, true] b =
      25 := by decide +kernel

/-! ### cor:class-counts -/

/-- Three bits: one full adder, output bits `b_0 = 3`, `b_1 = 4`. -/
example : (ClassCounts.adderTree 4 [0, 1, 2] 3).2 = ([3, 4], 5) := by decide +kernel

/-- Five bits: two full adders at weight `0`, one half adder at weight `1`; three output bits. -/
example : (ClassCounts.adderTree 6 [0, 1, 2, 3, 4] 5).2.1.length = 3 ∧
    (ClassCounts.adderTree 6 [0, 1, 2, 3, 4] 5).1.length = 3 := by decide +kernel

/-- One class `{0,1,2}`, `k = 2`, `𝒜 = {2}`: the gadget accepts exactly the sets with two vertices,
so the sum over all assignments of the product of the constraints is `3`. -/
example : (ClassCounts.data P3 1 (fun _ => 0) 2 (fun _ => {2})).Dk.D.I.Z = 3 := by decide +kernel

/-- Two classes `{0, 2}`, `{1}` with `𝒜 = ({1}, {0})`: the sets with one of `0, 2` and without `1`. -/
example : (ClassCounts.data P3 2 ![0, 1, 0] 1 ![{1}, {0}]).Dk.D.I.Z = 2 := by decide +kernel

/-- An empty class with `0 ∉ 𝒜`: everything is `0`. -/
example : (ClassCounts.data P3 2 (fun _ => 0) 2 ![Finset.range 4, {1}]).Dk.D.I.Z = 0 := by
  decide +kernel

/-- Parameters: at most `5n` variables, `S ≤ 19n`, arity `≤ 5`. -/
example : (ClassCounts.data P3 1 (fun _ => 0) 2 (fun _ => {2})).Dk.D.I.nX ≤ 15 ∧
    (ClassCounts.data P3 1 (fun _ => 0) 2 (fun _ => {2})).S ≤ 57 := by decide +kernel

/-! ### cor:connected-partitions -/

/-- `S = 3rn` (`r = 2`). -/
example : (ConnPart.data1 P3 2).S = 18 := by decide

/-- The vertex constraints admit exactly the `r^n = 8` maps `π`. -/
example : (ConnPart.data1 P3 2).Dk.D.I.Z = 8 := by decide +kernel

/-- With the crossing-edge constraints and `j₀ = 2`: `Σ_π 2^{cut(π)} = 2 + 4·2 + 2·4 = 18`. -/
example : (ConnPart.data2 P3 2 2).Dk.D.I.Z = 18 := by decide +kernel

/-- The code `Σ_i (n+1)^{i-1} s_i` of `(s_1, s_2) = (1, 2)` is `1 + 4·2 = 9`. -/
example : ConnPart.code P3 2 ![1, 2] = 9 := by decide

/-! ### thm:steiner-forest -/

/-- The greedy spanning forest drops repeated, reversed, closing and loop pairs. -/
example : Steiner.forestOf P3 [(0, 1), (1, 0), (1, 2), (0, 2), (2, 2)] = [(0, 1), (1, 2)] := by
  decide

example : Steiner.terminals P3 [(0, 2)] = {0, 2} := by decide

/-- `S ≤ 4n`. -/
example : (Steiner.data P3 [(0, 2)] [(0, 2)]).S = 11 := by decide

/-! ### cor:steiner-cost-values -/

/-- Edge `01` in class `0`, edge `12` in class `2` (class `1` empty, `r = 3`): kept classes `0, 2`. -/
def ecl3 : Sym2 (Fin 3) → Fin 3 := fun e => if e = s(1, 2) then 2 else 0

example : SteinerCost.kept P3 3 ecl3 = [0, 2] := by decide

/-- With all edges in class `0` and `r = 2`, the empty last class is kept. -/
example : SteinerCost.kept P3 2 (fun _ => 0) = [0, 1] := by decide

/-- `a_0 = s`. -/
example : SteinerCost.aPrev 3 (5 : ℤ) ![1, 2, 3] 0 = 5 ∧ SteinerCost.aPrev 3 (5 : ℤ) ![1, 2, 3] 2 = 2 := by
  decide

/-! ### cor:oct -/

/-- `S = 7n`, `S = 11n`. -/
example : (Oct.data1 P3 false).S = 21 ∧ (Oct.data3 P3).S = 33 := by decide

/-- The constraints and colour clauses count `Σ_U 2^{k(G-U)} = 2 + (2+4+2) + 3·2 + 1 = 17` on the path
(every `G - U` is bipartite). -/
example : ∑ φ, (Oct.data1 P3 false).Dk.D.weight φ = 17 := by decide +kernel

/-- With the independence clauses (`U` independent: `∅`, singletons, `{0, 2}`): `2 + 8 + 2 = 12`. -/
example : ∑ φ, (Oct.data1 P3 true).Dk.D.weight φ = 12 := by decide +kernel

/-! ### cor:connected-separators -/

/-- `S = 6n`, `7n`; the path on `T = {0, 2}` joins `0` and `2`. -/
example : (Sep.data1 P3).S = 18 ∧ (Sep.data2 P3 {0, 2}).S = 21 := by decide
example : (Sep.pathT P3 {0, 2}).Adj 0 2 := by
  rw [Sep.pathT, SimpleGraph.fromRel_adj]; decide +kernel

/-- The constraints `1[x_v ≠ x'_v]` (and `x_v = 0` on `T`) admit `2^n = 8`, resp. `2^{n-|T|} = 2`
assignments. -/
example : (Sep.data1 P3).Dk.D.I.Z = 8 ∧ (Sep.data2 P3 {0, 2}).Dk.D.I.Z = 2 := by decide +kernel

/-! ### cor:connected-local, cor:connected-H-free -/

/-- A pair `({0, 1}, {∅, {0,1}})` (both or neither). -/
def R1 : List (Finset (Fin 3) × Finset (Finset (Fin 3))) := [({0, 1}, {∅, {0, 1}})]

example : Local.LocalOk P3 2 R1 := by
  refine ⟨List.nodup_singleton _, ?_⟩
  intro p hp
  obtain rfl := List.mem_singleton.mp hp
  exact ⟨by decide, by decide⟩

/-- `𝒞_2` counts the `4` sets respecting the pair; `S = 2n`. -/
example : (Local.data P3 R1).Dk.weight ![true, true, false] = 1 ∧
    (Local.data P3 R1).Dk.weight ![true, false, false] = 0 ∧ (Local.data P3 R1).S = 6 := by
  decide +kernel

/-- With no forbidden graph there is no pair. -/
example (induced : Bool) : HFree.pairs P3 [] induced = [] := by simp [HFree.pairs]

/-! ### cor:sigma-rho-dense -/

/-- `D = 2`, all `σ_v, ρ_v`, `j₂ = 2`: the disjunctions and `g_v` give
`Σ_U 2^{Σ_{v ∈ U} d^2_U(v)} = Σ_U 4^{e(U)} = 1 + 3 + 4 + 4 + 1 + 16 = 29` on the path. -/
example : ∑ φ, (SRDense.data P3 2 (fun _ => Finset.range 3) (fun _ => Finset.range 3) 2).Dk.weight φ =
    29 := by decide +kernel

/-- With `σ_v = {1}` (induced matchings-like condition) and `j₂ = 1`: the sets `U` all of whose
vertices have exactly one neighbour in `U` (`{0,1}`, `{1,2}`) and `∅`: `3`. -/
example : ∑ φ, (SRDense.data P3 2 (fun _ => {1}) (fun _ => Finset.range 3) 1).Dk.weight φ = 3 := by
  decide +kernel

/-- `S = (2D+3)n`; `𝒞_{D+1}` has `Σ_v Σ_{j ≤ D} C(d_v, j) = (1) + (2 + 1) + (1) = 5` disjunctions. -/
example : (SRDense.data P3 2 (fun _ => {1}) (fun _ => {0}) 1).S = 21 ∧
    (SRDense.data P3 2 (fun _ => {1}) (fun _ => {0}) 1).Dk.Ck.length = 5 := by decide

/-! ### Non-vacuity of the T families -/

/-- `P3` with `s = 2`, `h = 2` is in the family of `CorConnectedSetsI` (`C = 1`). -/
example : (⟨P3, [], .plain, 2, 2⟩ : connSetsProblem.Inp) ∈
    {x : connSetsProblem.Inp | CostsBounded x.1.κ x.1.n 1 ∧ 1 ≤ x.2.2.2.1 ∧ x.2.2.2.1 ≤ x.1.n ∧
      0 ≤ x.2.2.2.2 ∧ x.2.2.2.2 ≤ (x.1.n : ℤ) ^ (1 + 1)} :=
  ⟨fun _ => by show 1 ≤ 3 ^ 1; decide, by decide, by decide, by decide, by decide⟩

end PaperII.Batch3.Sanity
