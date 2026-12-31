/-
Sanity checks for the batch-1 statements (`PaperII/Spec/Batch1.lean`): small instances of the
hypotheses (to show that hypothesis sets are satisfiable, so no statement is vacuous for that
reason), boundary cases and evaluations of the constructions. Nothing here proves a statement of
the paper.
-/
import PaperII.Spec.Batch1

namespace PaperII.Batch1.Sanity

open RingCSPSpec RingCSPSpecGroup2 Polynomial

/-! ### thm:engine -/

/-- One Boolean variable and one unary constraint. -/
abbrev shape1 : Shape := ⟨1, 1, fun _ => 2, fun _ => by norm_num, fun _ => {0}⟩

/-- The hypothesis of `ThmEngine` is satisfiable (and so is G1's `Reduced`). -/
example : PaperReduced shape1 ∧ shape1.Reduced := by
  refine ⟨⟨fun _ => ⟨0, by simp [shape1]⟩, fun _ => le_rfl, fun x => ⟨0, ?_⟩⟩,
    ⟨by simp, fun _ => ⟨0, by simp [shape1]⟩, fun _ => le_rfl, fun x => ⟨0, ?_⟩⟩⟩ <;>
  · fin_cases x; simp [shape1]

/-- The empty shape: allowed by `PaperReduced`, excluded by G1's `Reduced` (this is the case that
`EngineBridge` must handle separately). -/
def shape0 : Shape := ⟨0, 0, Fin.elim0, fun x => x.elim0, Fin.elim0⟩

example : PaperReduced shape0 ∧ ¬ shape0.Reduced :=
  ⟨⟨fun c => c.elim0, fun x => x.elim0, fun x => x.elim0⟩, fun h => absurd h.1 (lt_irrefl 0)⟩

/-- At `L = B_w = 0` the bound of `thm:engine` is `1` (one instruction, `[one]`). -/
example (c : ℝ) : engineBound c 0 0 = 1 := by simp [engineBound]

/-! ### thm:tandon -/

/-- One integer variable with domain `{0}`, no constraint. -/
def tI : OrderInst ℚ := ⟨1, fun _ => 0, fun _ => 0, [], []⟩

/-- The class of `TandonHyp` is nonempty for every `B, C, c`. -/
example (B C c : ℕ) : tI.Canonical ∧ tI.InClass B C ∧ tI.encLen ≤ tI.n0 ^ c := by
  refine ⟨fun c hc => absurd hc List.not_mem_nil, ⟨fun _ => by simp [tI], fun c hc => by cases hc⟩, ?_⟩
  simp [tI, OrderInst.encLen, OrderInst.m0]

/-! ### lem:size-cost -/

/-- One Boolean variable, one constraint with value `1`. -/
abbrev scI : Inst ℚ := ⟨shape1, fun _ _ => 1⟩

/-- The hypotheses of `LemSizeCostI`/`LemSizeCostII` are satisfiable: `N = C = 1`, `W = {x₀}`,
`θ = 1`, `κ = 1`. -/
example : 1 ≤ (1 : ℕ) ∧ Function.Injective (fun _ : Fin 1 => (0 : Fin scI.S.n)) ∧
    (∀ i : Fin 1, scI.S.dom ((fun _ : Fin 1 => (0 : Fin scI.S.n)) i) = 2) ∧
    (∀ i : Fin 1, (fun _ : Fin 1 => 1) i ≤ 1 ^ 1) :=
  ⟨le_rfl, fun a b _ => Subsingleton.elim a b, fun _ => rfl, fun _ => le_rfl⟩

/-- `𝓘[j, j']` has one more constraint, on the variable of `W`. -/
example : (SizeCost.inst scI (fun _ : Fin 1 => 0) (fun _ => 1) (fun _ => 1) 2 3).S.m = 2 := rfl

example : (SizeCost.inst scI (fun _ : Fin 1 => 0) (fun _ => 1) (fun _ => 1) 2 3).S.scope
    ⟨1, by show 1 < 1 + 1; omega⟩ = {⟨0, by show 0 < 1; omega⟩} := rfl

/-- The new constraint has value `j j'^κ = 2 · 3 = 6` at `θ = 1` and `1` at `0`. -/
example : (SizeCost.inst scI (fun _ : Fin 1 => 0) (fun _ => 1) (fun _ => 1) 2 3).f
    ⟨1, by show 1 < 1 + 1; omega⟩ (fun _ => (1 : Fin 2)) = 6 := by
  simp [SizeCost.inst, SizeCost.shape, scI, shape1, SizeCost.idx]; norm_num

example : (SizeCost.inst scI (fun _ : Fin 1 => 0) (fun _ => 1) (fun _ => 1) 2 3).f
    ⟨1, by show 1 < 1 + 1; omega⟩ (fun _ => (0 : Fin 2)) = 1 := by
  simp [SizeCost.inst, SizeCost.shape, scI, shape1, SizeCost.idx]

/-- The `1 × 1` interpolation matrix is `(1)`, so `ν_{0,1} = 1`. -/
example : nu 0 0 1 = 1 := by
  simp only [nu]; simp

/-- Outside the ranges `γ = 0`. -/
example (N C : ℕ) (h : ℤ) (j j' : ℕ) : gamma N C (-1) h j j' = 0 := by simp [gamma]

/-! ### lem:surjections -/

/-- With one variable and no constraint: `Z(𝓘^{(3)}) = 3`, `Z_0 = 0`, `Z_1 = 1`, and indeed
`3 = C(3,0)·0 + C(3,1)·1`. -/
example : boxZ ([] : List (OrderConstraint 1 ℤ)) 3 = 3 := by simp [boxZ]

example : surjZ ([] : List (OrderConstraint 1 ℤ)) 0 = 0 := by decide

example : surjZ ([] : List (OrderConstraint 1 ℤ)) 1 = 1 := by decide

/-! ### lem:reciprocity -/

/-- The empty digraph on one vertex has no directed cycle, and every arc (none) lies on a cycle. -/
example : AcyclicOn (⊥ : Digraph (Fin 1)) Set.univ ∧ CyclicOn (⊥ : Digraph (Fin 1)) Set.univ := by
  refine ⟨fun u h => ?_, fun u v h => ?_⟩
  · obtain ⟨b, -, hb⟩ := Relation.TransGen.tail'_iff.mp h
    exact hb.2.2
  · exact h.2.2.elim

/-- A loop is a directed cycle. -/
example : ¬ AcyclicOn (⊤ : Digraph (Fin 1)) Set.univ :=
  fun h => h 0 (Relation.TransGen.single ⟨trivial, trivial, trivial⟩)

/-- The generalised binomial coefficient used in the extension: `C(-1, 1) = -1`. -/
example : Ring.choose (-1 : ℤ) 1 = -1 := by simp

/-! ### lem:wide-exponents -/

/-- The hypotheses are satisfiable (`ε = 1/2`, `c = 1`, `S = S' = 1`, `L = B_w = 0`). -/
example : ((0 : ℕ) : ℝ) ≤ (((1 : ℕ) : ℝ) + ((0 : ℕ) : ℝ)) ^ (1 - (1 / 2 : ℝ)) ∧
    (((1 : ℕ) : ℝ)) ≤ 1 * (((1 : ℕ) : ℝ) + ((0 : ℕ) : ℝ)) ^ (1 : ℝ) := by
  norm_num

/-! ### lem:truncation -/

/-- A sum without tests is its own truncation. -/
example (R : ℕ) : Truncation.trunc [⟨5, []⟩] R = Truncation.value [⟨5, []⟩] := by
  simp [Truncation.trunc, Truncation.value, Truncation.EqTerm.trunc]

/-- The hypotheses are satisfiable: `‖𝒮‖₁ = 5 ≤ 2^3`, one term with one test. -/
example : Truncation.norm1 [⟨5, [⟨1, le_rfl, fun _ => true, fun _ => false⟩]⟩] ≤ 2 ^ 3 := by
  norm_num [Truncation.norm1]

/-- `η_0 = 0` and `η_b = 1[x = x']`. -/
example (x : Fin 1 → Bool) : Truncation.eta 1 x x 0 = 0 ∧ Truncation.eta 1 x x 1 = 1 := by
  simp [Truncation.eta]

/-! ### lem:network -/

/-- One variable in one unary scope is an instance for `s = d = p = 1`. -/
example : (⟨1, [{0}]⟩ : BoolShape) ∈ NetFamily 1 1 1 := by
  refine ⟨le_rfl, fun x => ?_, le_rfl, by simp⟩
  fin_cases x; decide

/-! ### lem:sparsification -/

open Sparsification in
/-- The trivial list `[F]` satisfies (i): the statement's partition property is not vacuous, and
the content of the lemma lies in combining it with the count of (ii) and with (iii). -/
example {N : ℕ} (F : CNF N) (φ : Fin N → Bool) :
    [F].countP (fun G => decide (Sat G φ)) = if Sat F φ then 1 else 0 := by
  by_cases h : Sat F φ <;> simp [h]

open Sparsification in
/-- Literal occurrences: `{{x, ¬x}, {x}}` has three. -/
example : litOcc ({{((0 : Fin 1), true), (0, false)}, {(0, true)}} : CNF 1) = 3 := by decide

open Sparsification in
/-- A CNF with an empty disjunction is unsatisfiable. -/
example (φ : Fin 1 → Bool) : ¬ Sat ({∅} : CNF 1) φ := by simp [Sat]

/-! ### lem:polynomial-values -/

/-- `encLenBy ratBits` is the encoding of `thm:tandon`. -/
example (I : OrderInst ℚ) : OrderInst.encLenBy ratBits I = I.encLen := rfl

/-- `polyBits 0 = 2` (numerator `0` with one bit, denominator `1`). -/
example : polyBits 0 = 2 := by simp [polyBits, ratBits, intBits]

/-- One variable with domain `{0, 1}` and one further unary constraint with value `z`:
in the class of the lemma, with degree bound `1 = n0^C`. -/
noncomputable def pI : OrderInst ℚ[X] :=
  ⟨1, fun _ => 0, fun _ => 1, [], [⟨{0}, fun _ => X, fun _ _ _ => rfl⟩]⟩

example : pI.InClass 1 1 ∧ OrderInst.DegBound (pI.n0 ^ 1) pI := by
  refine ⟨⟨fun _ => by simp [pI], fun c hc => ?_⟩, ?_⟩
  · obtain rfl := List.mem_singleton.mp hc; exact (Finset.card_singleton _).le
  · intro c hc a _
    obtain rfl := List.mem_singleton.mp hc; simp [pI]

/-- Substituting `t` keeps the variables, comparisons and number of further constraints. -/
example (t : ℕ) : (PolyValues.point pI t).n0 = 1 ∧ (PolyValues.point pI t).r = 1 := by
  simp [PolyValues.point, OrderInst.map, pI, OrderInst.r]

/-! ### Sanity obligation `SlpIntWithinTrivial` -/

/-- Five ring operations produce `256` by repeated squaring: the straight-line reading of running
time charges nothing for the size of the numbers (DESIGN.md §2.3). -/
example : SlpIntWithin (fun _ : Unit => (256 : ℤ)) Set.univ (fun _ => 5) :=
  ⟨fun _ => [.one, .add 0 0, .mul 1 1, .mul 2 2, .mul 3 3], fun _ _ => ⟨by norm_num, by rfl⟩⟩

/-! ### Finite inputs (DESIGN.md §2.3)

`lem:network`: a description is a word, and the skeleton (`K` and the scopes) must be computable.
In the family below the number of (empty) scopes is an arbitrary function `k` of the word; the
skeleton lists them, so the hypothesis "`skelProblem` within the bound" asks for an algorithm
computing `k` (review B's counterexample pattern for `thm:tandon-width`, transferred). -/

/-- Descriptions whose structure is `k x` empty scopes on one variable, all values `1`. -/
def netB (k : Word → ℕ) : NetDescs :=
  ⟨Set.univ, fun _ => 1, fun _ => 1, fun _ => 0, fun _ => 1, fun _ => 0,
    fun x => ⟨1, List.replicate (k x) ∅⟩, fun _ _ => 1⟩

example (k : Word → ℕ) (x : Word) : ((netB k).skelProblem.spec x).2.scopes.length = k x :=
  List.length_replicate

/-- Canonical instances: the canonical version of an instance is canonical and has the same
partition function, encoding length and class (so `TandonHyp`'s restriction loses nothing). -/
example (I : OrderInst ℚ) (B C : ℕ) (h : I.InClass B C) :
    I.canon.Canonical ∧ I.canon.Z = I.Z ∧ I.canon.encLen = I.encLen ∧ I.canon.InClass B C :=
  ⟨I.canon_canonical, I.Z_canon, I.encLen_canon, I.InClass_canon h⟩

end PaperII.Batch1.Sanity
