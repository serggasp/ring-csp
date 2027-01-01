/-
Sanity checks for the batch-5 statements (`PaperII/Spec/Batch5.lean`): satisfiable hypotheses,
evaluations of the constructions on tiny inputs (by `decide`/`decide +kernel` where the definitions
are computable). Nothing here proves a statement of the paper.
-/
import PaperII.Spec.Batch5

namespace PaperII.Batch5.Sanity

open RingCSPSpec PaperII.Batch1 PaperII.Batch2 PaperII.VEWide

/-! ### Appendix A interface -/

/-- `⌊x⌉ = ⌊x + 1/2⌋` rounds halves up. -/
example : Enc.rnd (1 / 2) = 1 ∧ Enc.rnd (-1 / 2) = 0 ∧ Enc.rnd (7 / 4) = 2 := by decide +kernel

/-- One variable `y_0`, no constraint, `A(0) = 1`, `A(1) = 3`: `Z(𝒬^A) = 4`. -/
def q0 : Enc.YInst := ⟨1, 1, id, []⟩

example : q0.ZA (fun a : Fin 1 → Bool => if a 0 then 3 else 1) = 4 := by decide

/-- One variable `y_0` in one unary constraint: the last sentence of `(F2)` holds. -/
def q1 : Enc.YInst := ⟨1, 1, id, [⟨{0}, fun b => if b ⟨0, by decide⟩ then 2 else 1⟩]⟩

example : q1.TwoScopes := by
  refine ⟨Function.injective_id, fun z => ?_⟩
  fin_cases z
  decide

/-- `y_0` and a variable `z` in two scopes: `Z(𝒬^A) = Σ_{y,z} A(y) f(y,z) g(z)`. -/
def q2 : Enc.YInst :=
  ⟨2, 1, fun _ => 0, [⟨{0, 1}, fun b => if b ⟨0, by decide⟩ = b ⟨1, by decide⟩ then 1 else 0⟩,
    ⟨{1}, fun b => if b ⟨1, by decide⟩ then 5 else 1⟩]⟩

example : q2.TwoScopes := by
  refine ⟨fun a b _ => Subsingleton.elim (α := Fin 1) a b, fun z => ?_⟩
  fin_cases z <;> decide

/-- With `A(0) = 1`, `A(1) = 3`: `Z = 1·1 + 3·5 = 16`. -/
example : q2.ZA (fun a : Fin 1 → Bool => if a 0 then 3 else 1) = 16 := by decide

/-- The identity `enc:eq-fixed` for a one-class, one-pair output with coefficient `1`, `F = 0`. -/
example : Enc.fixedRHS ⟨5, [(0, [([], 1)])]⟩ (fun _ => 16) = 16 := by decide +kernel

/-- `enc:eq-reduction` reduces every rounded class sum modulo `2^{H+1}`: `16 mod 2^3 = 0`,
`16 mod 2^5 = 16`. -/
example : Enc.genRHS ⟨5, [(2, [(0, [([], 1)])])]⟩ (fun _ => 16) = 0 ∧
    Enc.genRHS ⟨5, [(4, [(0, [([], 1)])])]⟩ (fun _ => 16) = 16 := by decide +kernel

/-- The empty instance meets the hypotheses of the reductions (for every `B`, `C ≥ 1`). -/
example (B C : ℕ) (hC : 1 ≤ C) : (⟨⟨0, Fin.elim0, Fin.elim0, [], []⟩, ∅, 0⟩ : Enc.RedInput).Hyp B C := by
  refine ⟨⟨fun x => x.elim0, ?_⟩, ?_, ?_, ?_⟩
  · intro c hc; simp at hc
  · simp [OrderInst.encLen, OrderInst.m0, Nat.zero_pow (by omega : 0 < C)]
  · intro c hc; simp at hc
  · intro u hu; simp at hu

/-! ### thm:tandon-width -/

/-- An instance of thm:tandon as a wide instance: no wide constraint, `Z` unchanged (checked on the
empty instance, `Z = 1`). -/
example : (toWide ⟨0, Fin.elim0, Fin.elim0, [], []⟩).Z = 1 := by decide +kernel

/-- The greedy cut: widths `1, 1, 1, 2` with cap `2` give the blocks `0, 0, 1, 2`. -/
example : TW.greedy 2 [1, 1, 1, 2] 0 0 = [0, 0, 1, 2] := by
  simp only [TW.greedy]
  norm_num

/-! ### cor:components-width -/

/-- One Boolean variable `x` (the vertex variable of a one-vertex graph), one auxiliary variable
`y` with two values, and one wide constraint on `{x, y}` with value `3` at `x = y = 1` and `1`
otherwise: `P = 2 + 4 y`. -/
def wc1 : CW.WComponentRCSPInstance 1 where
  nX := 1
  na := 1
  adom := fun _ => 2
  wide := [⟨{0}, {0}, fun b c => if b ⟨0, by decide⟩ && (c ⟨0, by decide⟩ = 1) then 3 else 1⟩]
  clauses := []
  nv := fun _ => 1
  G := fun _ => ⊥
  dec := fun _ => fun _ _ => instDecidableFalse
  var := fun _ _ => 0

/-- Shape of `𝓘_q`: `n0 = 3S + t + 1 = 8`, `r = S + 1 = 3`, no comparisons, one wide constraint. -/
example : (wc1.inst fun _ => 1).ord.n0 = 8 ∧ (wc1.inst fun _ => 1).ord.r = 3 ∧
    (wc1.inst fun _ => 1).ord.m0 = 0 ∧ (wc1.inst fun _ => 1).wide.length = 1 := by decide

/-- `Z(𝓘_q) = P(q) = 2 + 4q` at `q = 1, 2`. -/
example : (wc1.inst fun _ => 1).Z = 6 := by decide +kernel
example : (wc1.inst fun _ => 2).Z = 10 := by decide +kernel

/-- The wide constraint of `𝓘_q` has one integer variable (`x`) and one auxiliary variable (`y`). -/
example : ((wc1.inst fun _ => 1).wide.map fun c => (c.iscope.card, c.ascope.card)) = [(1, 1)] := by
  decide

/-! ### lem:vertex-encoding (iii) -/

/-- Data of (iii): `wc1` with `V = {v}`, `x_v = x`, `θ = 1`, `𝓕 = {{v}}`, `κ_v = 0`. -/
def wv1 : WVEData 1 where
  nX := 1
  na := 1
  adom := fun _ => 2
  wide := [⟨{0}, {0}, fun b c => if b ⟨0, by decide⟩ && (c ⟨0, by decide⟩ = 1) then 3 else 1⟩]
  clauses := []
  nv := fun _ => 1
  G := fun _ => ⊥
  dec := fun _ => fun _ _ => instDecidableFalse
  var := fun _ _ => 0
  nV := 1
  xV := fun _ => 0
  θ := true
  F := [{0}]
  κ := fun _ => 0

/-- `𝓘'[j, j']` has `|X_∨| + |𝓕| = 2` Boolean variables, the clause `¬x'_F ∨ ¬x_v` and three wide
constraints (the old one, the one on `x'_F`, the one of lem:size-cost on `x_v`). -/
example : (VE3.scW wv1 1 1).nX = 2 ∧ (VE3.scW wv1 1 1).clauses.length = 1 ∧
    (VE3.scW wv1 1 1).wide.length = 3 := by decide

/-- The normal form of an instance without wide constraints: no wide constraint, factor `1`. -/
example (I : OrderInst ℚ) : (TW.normal (toWide I)).wide = [] := by simp [TW.normal, toWide]

example (I : OrderInst ℚ) : TW.nfFactor (toWide I) = 1 := by
  simp only [TW.nfFactor, toWide, List.filter_nil, List.map_nil, List.prod_nil, mul_one]
  exact Finset.prod_of_isEmpty _

end PaperII.Batch5.Sanity
