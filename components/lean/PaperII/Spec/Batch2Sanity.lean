/-
Sanity checks for the batch-2 statements (`PaperII/Spec/Batch2.lean`): satisfiable hypotheses (no
statement is vacuous for that reason), boundary cases, and evaluations of the constructions on tiny
inputs (partition functions computed by `decide +kernel`, which checks the identities of the R
statements at single points). Nothing here proves a statement of the paper.
-/
import PaperII.Spec.Batch2

namespace PaperII.Batch2.Sanity

open RingCSPSpec PaperII.Batch1

/-! ### Helpers -/

/-- `radixExp`: `5 = 1 + 2·2` in radix `(2, 3)`. -/
example : radixExp ![2, 3] 5 0 = 1 ∧ radixExp ![2, 3] 5 1 = 2 := by
  decide

/-- With no graph (`t = 0`) the interpolation step is the constant `val ()`. -/
example (val : (Fin 0 → ℕ) → ℚ) : mvInterp Fin.elim0 val = MvPolynomial.C (val Fin.elim0) := by
  simp [mvInterp, Fintype.piFinset, Subsingleton.elim _ (Fin.elim0 : Fin 0 → ℕ)]

/-! ### thm:components -/

/-- One variable `x₀` and one graph with one vertex `v` (`x_v = x₀`), no constraints:
`P = 1 + y`. -/
def cd1 : ComponentRCSPInstance 1 where
  I := ⟨1, []⟩
  clauses := []
  nv _ := 1
  G _ := ⊥
  dec _ := fun _ _ => instDecidableFalse
  var _ _ := 0

/-- The hypotheses of `ThmComponentsR`/`ThmComponents` are satisfiable (`c = 3`, any `B`). -/
example (B : ℕ) : cd1.Arity B ∧ ComponentRCSPInstance.encLen cd1 ≤ cd1.S ^ 3 :=
  ⟨(fun _ hc => nomatch hc), by decide⟩

/-- Shape of `𝓘_q`: `n0 = 2·1 + 1 + 1 + 2·1 + S = 8`, no comparisons, three further constraints
(the folded constant, `1[x ≠ x̄]`, the vertex constraint). -/
example : (Comp.inst cd1 (fun _ => 1)).n0 = 8 ∧ (Comp.inst cd1 (fun _ => 1)).m0 = 0 ∧
    (Comp.inst cd1 (fun _ => 1)).r = 3 := by decide

/-- The domain of `σ^{1+}_v` for `q = 2` is `{1, …, 3}`. -/
example : (Comp.inst cd1 (fun _ => 2)).lo ⟨5, by decide⟩ = 1 ∧
    (Comp.inst cd1 (fun _ => 2)).hi ⟨5, by decide⟩ = 3 := by decide

/-- `Z(𝓘_q) = P(q) = 1 + q` at `q = 1, 2`. -/
example : (Comp.inst cd1 (fun _ => 1)).Z = 2 := by decide +kernel
example : (Comp.inst cd1 (fun _ => 2)).Z = 3 := by decide +kernel

/-- Two variables, a graph with two vertices: `x_0`, `x_1`. -/
def cd2 (adj : Bool) : ComponentRCSPInstance 1 where
  I := ⟨2, []⟩
  clauses := []
  nv _ := 2
  G _ := if adj then SimpleGraph.completeGraph (Fin 2) else ⊥
  dec _ := by cases adj <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> infer_instance
  var _ v := v

/-- An edge: `P = 1 + 3y` (both selected: one component), so `Z(𝓘_2) = 7`; two comparisons. -/
example : (Comp.inst (cd2 true) (fun _ => 2)).Z = 7 := by decide +kernel
example : (Comp.inst (cd2 true) (fun _ => 2)).m0 = 2 := by decide

/-- No edge: `P = 1 + 2y + y²`, so `Z(𝓘_2) = 9`. -/
example : (Comp.inst (cd2 false) (fun _ => 2)).Z = 9 := by decide +kernel

/-- A constraint with value `2` at `x₀ = 1` (`cd1` otherwise): `P = 1 + 2y`, `Z(𝓘_1) = 3`. -/
def cd4 : ComponentRCSPInstance 1 := ⟨⟨1, [unaryC 0 2 1]⟩, [], fun _ => 1, fun _ => ⊥,
  fun _ _ _ => instDecidableFalse, fun _ _ => 0⟩

example : (Comp.inst cd4 (fun _ => 1)).Z = 3 := by decide +kernel

/-- The clause `x₀ ∨ x₀` (forces `x₀ = 1`; `cd1` otherwise): `P = y`, `Z(𝓘_2) = 2`. -/
def cd5 : ComponentRCSPInstance 1 := ⟨⟨1, []⟩, [⟨0, true, 0, true⟩], fun _ => 1, fun _ => ⊥,
  fun _ _ _ => instDecidableFalse, fun _ _ => 0⟩

example : (Comp.inst cd5 (fun _ => 2)).Z = 2 := by decide +kernel

/-! ### cor:components-csp and cor:tutte -/

/-- One vertex with a loop, weight `5`. -/
def loopG : Multigraph 1 := ⟨[(0, 0)]⟩

/-- The instance of the proof of cor:tutte satisfies the hypotheses of `CorComponentsCspR`. -/
example : (weightData loopG (fun _ => 5)).Used ∧ (weightData loopG (fun _ => 5)).Arity 1 ∧
    (weightData loopG (fun _ => 5)).S = 1 + 2 * 1 :=
  ⟨fun x => Or.inr ⟨x, rfl⟩, by unfold SelEdgeData.Arity; decide, by decide⟩

/-- The subdivision has `|V| + |E| = 2` vertices and `S' ≤ 3S`. -/
example : (weightData loopG (fun _ => 5)).subdivData.nv 0 = 2 ∧
    (weightData loopG (fun _ => 5)).subdivData.S ≤ 3 * (weightData loopG (fun _ => 5)).S := by
  decide

/-! ### thm:components-clauses -/

/-- `𝒞_k = {1[x₀ = 1]}` gives the `k`-CNF `{{x₀}}`. -/
example : cnfOf [unaryC (0 : Fin 1) 1 0] = {{((0 : Fin 1), true)}} := by decide

/-- `{x₀, ¬x₀}` is tautological. -/
example : Tauto ({((0 : Fin 1), true), (0, false)} : Finset (Sparsification.Lit 1)) :=
  ⟨0, by decide, by decide⟩

/-- At `S = 0`, `ℓ = λ = 1` and `s = 1`. -/
example : sParam 3 0 = 1 := by decide

/-- The hypotheses of `ThmComponentsClausesR` are satisfiable. -/
example : (⟨cd1, [unaryC ⟨0, by decide⟩ 1 0]⟩ : ComponentRCSPInstanceK 1).ZeroOne 3 := by
  intro c hc
  simp only [List.mem_singleton] at hc
  subst hc
  refine ⟨by decide, fun b => ?_⟩
  simp only [unaryC]
  split <;> simp

/-! ### thm:order-csp -/

/-- Two variables, comparison `a(x₀) < a(x₁)`, no constraint. -/
def oc : OrderCspData := ⟨2, [⟨0, 1, true⟩], []⟩

/-- `𝓘^{(0)}` has empty domains (`lo = 1 > hi = 0`), `𝓘^{(2)}` the domains `{0, 1}`. -/
example : (oc.boxInst 0).lo ⟨0, by decide⟩ = 1 ∧ (oc.boxInst 0).hi ⟨0, by decide⟩ = 0 ∧
    (oc.boxInst 2).lo ⟨0, by decide⟩ = 0 ∧ (oc.boxInst 2).hi ⟨1, by decide⟩ = 1 := by decide

/-- The class of lem:polynomial-values for `B = C = 1`. -/
example : (oc.boxInst 2).InClass 1 1 := ⟨by decide, fun _ hc => nomatch hc⟩

/-! ### thm:directed -/

/-- One variable, no graphs (`t = 0`). -/
def cd0 : ComponentRCSPInstance 0 :=
  ⟨⟨1, []⟩, [], Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩

/-- One vertex (variable `x₀`), with a loop or not; root `0`; sets `W`, `T`. -/
def dd (loop : Bool) (W T : Finset (Fin 1)) : DirData 0 where
  D := cd0
  nH := 1
  H := if loop then ⊤ else ⊥
  decH := by cases loop <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> infer_instance
  xv _ := ⟨0, by decide⟩
  r := 0
  W := W
  T := T

/-- The hypotheses of `ThmDirectedR` are satisfiable (`c = 3`). -/
example (B : ℕ) : (dd false ∅ ∅).D.Arity B ∧ (dd false ∅ ∅).encLen ≤ (dd false ∅ ∅).S ^ 3 :=
  ⟨(fun _ hc => nomatch hc), by decide⟩

/-- (i), no loop: `F(qq) = 1 - qq` (`U = ∅`: `1`; `U = {v}`: `-Ω̄(qq)`), so `F(-1) = 2 = P_acyclic`. -/
example : (Dir.inst (dd false ∅ ∅) .acyclic Fin.elim0 0 0).Z = 1 := by decide +kernel
example : (Dir.inst (dd false ∅ ∅) .acyclic Fin.elim0 0 1).Z = 0 := by decide +kernel

/-- (i), with a loop: `F ≡ 1` (a loop admits no strictly increasing map). -/
example : (Dir.inst (dd true ∅ ∅) .acyclic Fin.elim0 0 1).Z = 1 := by decide +kernel

/-- (ii), (iii), no loop: `Φ(p, qq) = 1 + p·qq`. -/
example : (Dir.inst (dd false ∅ ∅) .cyclic Fin.elim0 2 1).Z = 3 := by decide +kernel
example : (Dir.inst (dd false ∅ ∅) .strong Fin.elim0 1 2).Z = 3 := by decide +kernel

/-- (iv): `Ξ ≡ 1` (`x_r = 1`, nothing outside `R`). -/
example : (Dir.inst (dd false ∅ ∅) .rooted Fin.elim0 0 1).Z = 1 := by decide +kernel

/-- (v) with `W = {v}`, `T = ∅`: `Υ ≡ 2`; with `W = T = {v}`: `v` is forced out, `Υ ≡ 1`. -/
example : (Dir.inst (dd false {0} ∅) .separated Fin.elim0 0 2).Z = 2 := by decide +kernel
example : (Dir.inst (dd false {0} {0}) .separated Fin.elim0 0 2).Z = 1 := by decide +kernel

/-- Shape: `n0 = base + 4n_H + 3 + S = 3 + 7 + 2`, one comparison per arc. -/
example : (Dir.inst (dd true ∅ ∅) .acyclic Fin.elim0 0 1).n0 = 12 ∧
    (Dir.inst (dd true ∅ ∅) .acyclic Fin.elim0 0 1).m0 = 1 ∧
    (Dir.inst (dd true ∅ ∅) .cyclic Fin.elim0 0 1).m0 = 3 := by decide

/-! ### prop:dense -/

/-- A single edge: `∂` is `1` for `U = {0}`, `{1}`, so two maximum-cut sets (one maximum cut). -/
example : Dense.maxCut (SimpleGraph.completeGraph (Fin 2)) = 1 ∧
    Dense.numMaxCutSets (SimpleGraph.completeGraph (Fin 2)) = 2 := by decide

/-- `G_3` of a single edge has three parallel edges. -/
example : (Dense.rep (SimpleGraph.completeGraph (Fin 2)) 3).m = 3 := by decide

/-- The hypothesis of prop:dense is satisfiable: `(x, y) = (3, 2)`. -/
example : ((3 : ℚ) - 1) * (2 - 1) = 2 ∧ (2 : ℚ) ≠ -1 ∧ (2 : ℚ) ≠ 0 := by norm_num

/-- `0 = o(n)`. -/
example : LittleOId (fun _ => 0) := fun ε hε => ⟨0, fun n _ => by positivity⟩

/-! ### lem:vertex-encoding -/

/-- `V = {v}` with `x_v = x₀` on `cd1`, `θ = 1`, `𝓕 = {{v}}`, cost `1`. -/
def ve1 : VEData 1 := ⟨⟨cd1, []⟩, 1, fun _ => ⟨0, by decide⟩, true, [{0}], fun _ => 1⟩

/-- `S = 3`; the construction adds `x'_F` and one clause, and `S(scData) ≤ 3S`. -/
example : ve1.S = 3 ∧ (ve1.scData 2 3).D.I.nX = 2 ∧ (ve1.scData 2 3).D.clauses.length = 1 ∧
    (ve1.scData 2 3).D.S ≤ 3 * ve1.S := by decide

/-- The hypotheses of `LemVertexEncodingR` are satisfiable (`B = C = 1`). -/
example : ve1.Dk.D.Arity 1 ∧ Function.Injective ve1.xV ∧ ∀ v, ve1.κ v ≤ ve1.S ^ 1 :=
  ⟨(fun _ hc => nomatch hc), fun a b _ => Subsingleton.elim (α := Fin 1) a b, by decide⟩

/-! ### thm:tandon-width (`ThmTandonWidthT`): the hypothesis `WideDescs.Valid` -/

/-- Order part: two integer variables with domain `{0,1}`, the comparison `x₀ ≤ x₁`. -/
def ordV : OrderInst ℚ := ⟨2, fun _ => 0, fun _ => 1, [⟨0, 1, false⟩], []⟩

/-- One wide constraint on `x₀` and an auxiliary variable `y ∈ {0,1,2}`, value `(x₀ + y)/2`. -/
def wcV : WideConstraint 2 1 (fun _ => 3) :=
  ⟨{0}, {0}, fun a b => ((a ⟨0, by simp⟩ : ℚ) + ((b ⟨0, by simp⟩ : Fin 3) : ℕ)) / 2⟩

def instV : WideInst := ⟨ordV, 1, fun _ => 3, [wcV]⟩

/-- A one-input family (the empty word) with `q = 2`. -/
def DV : WideDescs := ⟨{[]}, fun _ => instV, fun _ _ => 2⟩

lemma par_ge (x : Word) : (3 : ℝ) ≤ DV.par x := by
  have hL : 0 ≤ DV.L x := by
    have hw : ∀ w ∈ instV.wide, 0 ≤ instV.cwidth w := by
      intro w _
      unfold WideInst.cwidth
      refine add_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun y _ => ?_)
      exact Real.logb_nonneg (by norm_num) (by show (1 : ℝ) ≤ ((3 : ℕ) : ℝ); norm_num)
    show 0 ≤ (instV.wide.map instV.cwidth).sum
    exact List.sum_nonneg fun z hz => by
      obtain ⟨w, hw', rfl⟩ := List.mem_map.mp hz
      exact hw w hw'
  show (3 : ℝ) ≤ ((2 : ℕ) : ℝ) + DV.L x + 1
  push_cast; linarith

/-- The fixed `Valid` is satisfiable by an instance with an auxiliary variable, a wide constraint
with a non-integral value and `q_c = 2`. -/
example : DV.Valid 1 1 3 := by
  intro x hx
  obtain rfl : x = [] := hx
  have hp := par_ge []
  have h9 : (9 : ℝ) ≤ DV.par [] ^ 3 := by nlinarith [sq_nonneg (DV.par [])]
  change instV.WellFormed ∧ instV.Determined ∧ ordV.InClass 1 1 ∧ ordV.encLen ≤ ordV.n0 ^ 3 ∧
    (([] : Word).length : ℝ) ≤ DV.par [] ^ 3 ∧ (([wcV].length : ℕ) : ℝ) ≤ DV.par [] ^ 3 ∧
    (∀ y : Fin 1, ∃ w ∈ [wcV], y ∈ w.ascope) ∧
    ∀ i : Fin 1, 1 ≤ 2 ∧ ((Nat.size 2 : ℕ) : ℝ) ≤ DV.par [] ^ 3 ∧
      ∀ (a : ↥(([wcV].get i).iscope) → Fin 2) b,
        ∃ z : ℤ, ((2 : ℕ) : ℚ) * ([wcV].get i).f (WideDescs.bitsToInt a) b = z
  refine ⟨?_, ?_, ⟨by decide, fun c hc => by cases hc⟩, by decide, ?_, ?_, ?_, ?_⟩
  · intro c hc z hz
    obtain rfl := List.mem_singleton.mp hc
    obtain rfl : z = (0 : Fin 2) := Finset.mem_singleton.mp hz
    exact ⟨rfl, rfl⟩
  · intro a _ b b' _ _ y hy
    have : (instV.wide.filter fun c => decide (y ∈ c.ascope)).length ≤ 1 :=
      (List.length_filter_le _ _).trans (le_of_eq rfl)
    omega
  · simp only [List.length_nil, Nat.cast_zero]; linarith
  · simp only [List.length_singleton, Nat.cast_one]; linarith
  · intro y; exact ⟨wcV, List.mem_singleton_self _, by
      rw [Subsingleton.elim y 0]; exact Finset.mem_singleton_self _⟩
  · intro i
    rw [Subsingleton.elim i 0]
    refine ⟨by norm_num, ?_, fun a b => ⟨(a ⟨0, Finset.mem_singleton_self _⟩ : ℕ) +
      ((b ⟨0, Finset.mem_singleton_self _⟩ : Fin 3) : ℕ), ?_⟩⟩
    · have : Nat.size 2 = 2 := by decide
      rw [this]; push_cast; linarith
    · simp only [List.get, wcV, WideDescs.bitsToInt]
      push_cast; ring

/-! ### thm:tandon-width: the counterexample of review B is excluded (finite inputs)

Review B (`tw-review-B.md`) built a family with input type `ℕ` whose structure (`k x` copies of an
empty-scope wide constraint of value `2`, `k x ∈ {0,1}` arbitrary, e.g. the halting predicate)
satisfied the old `Valid`, with a constant evaluator and `Z = 1 + k x`. Now the input type is fixed
to `Word`, so the old constructor no longer typechecks, and the skeleton of the adapted family
lists the `k x` wide constraints: the new hypothesis "`skelProblem` within `K' (n0+L+1)^c`"
(constant time here, as `n0 + L + 1 = 2`) asks for an algorithm computing `k`. -/

-- The old form of a description family (abstract input type `ℕ`) is not a `WideDescs`.
#check_failure (⟨ℕ, fun _ => 0, fun _ => instV, fun _ _ => 2⟩ : WideDescs)

/-- Order part of review B's family: one integer variable with domain `{0}`. -/
def ordB : OrderInst ℚ := ⟨1, fun _ => 0, fun _ => 0, [], []⟩

/-- The empty-scope wide constraint with value `2`. -/
def wcB : WideConstraint 1 0 Fin.elim0 := ⟨∅, ∅, fun _ _ => 2⟩

/-- `N` copies of it. -/
def wB (N : ℕ) : WideInst := ⟨ordB, 0, Fin.elim0, List.replicate N wcB⟩

/-- Review B's family on words: the structure is `k x` for an arbitrary `k : Word → ℕ`. -/
def DkB (k : Word → ℕ) : WideDescs := ⟨Set.univ, fun x => wB (k x), fun _ _ => 1⟩

/-- The skeleton (the output of `skelProblem`) determines `k`: an algorithm for `skelProblem`
computes `k`, so the hypothesis of `ThmTandonWidthT` fails unless `k` is computable within the
bound; the statement no longer asserts that an uncomputable `Z = 1 + k x` is computable. -/
example (k : Word → ℕ) (x : Word) : ((DkB k).skelProblem.spec x).wide.length = k x := by
  show (List.ofFn _).length = k x
  simp only [List.length_ofFn]
  exact List.length_replicate

end PaperII.Batch2.Sanity
