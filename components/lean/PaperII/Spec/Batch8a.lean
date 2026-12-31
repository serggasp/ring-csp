/-
Paper II (`../paper/main.tex`, Appendix A, Part G "the general route", lines 7043-8036
of the working tree of 2026-12-29): draft statements of batch 8, part a (G.1: records).

Statements only (`def … : Prop`) and the constructions they mention; no proofs of the paper's
results. Tiers as in `../../DESIGN.md` §2.4: **M** mathematics, **R** reduction correctness. Nothing
in Part G depends on `TandonHyp` (Appendix A proves Tandon's theorem).

Environments of this file.

| Label | Statements | Tier |
|---|---|---|
| enc:def-strip | `G.stripRun`, `G.ExtBranch`, `G.extBranches`, `G.finalI`, `G.G0` (definitions) | – |
| enc:strip | `G.StripM` | M |
| enc:def-scan | `G.ball`, `G.col`, `G.scanLevel`, `G.scanRec` (definitions) | – |
| enc:def-order-record | `G.Slot`, `G.ORec`, `G.genStep`, `G.genPath`, `G.retained`, `G.Direct`, `G.recs` | – |
| enc:def-paths | `G.hd`, `G.tl` | – |
| enc:def-error | `G.zbit`, `G.zcount` | – |
| enc:scan-exact | `G.ScanExactM` | M |

`enc:checkprog` is in `Batch8b.lean`; `enc:def-copy`, `enc:record-identity` and `enc:locality` are in
`Batch8c.lean` (`G.keyData` there reads a `KeyData` off a reduction input).

How the objects are represented (modelling choices; each also in the docstring where it is used).
1. *Normal-form data.* G.1 reads only the following data of the normal form `𝓘_1` of
   `enc:def-normal`: the tasks `Fin n`, the digit numbers `D_val`, `D_ι`, the tie rank `ι`, the
   domains `{lo_v..hi_v}` and the arc set `E'` (comparisons read as arcs, one arc per ordered
   pair). They are bundled in `G.KeyData`; `G.KeyData.Good` lists the properties of `𝓘_1` that the
   exactness statements use (injective tie rank below `2^{D_ι}`, values below `2^{D_val}`, no loops).
   The exactness statements are stated for every `KeyData` with `Good` (a statement about more data
   than the paper's, which uses exactly these properties; the paragraph *Parameters* of Part G says
   the same for the parameters). `Batch8b.lean` instantiates `KeyData` with the normal form.
2. *Parameters.* `G.GParams` bundles `Δ_s`, `h`, `t_i`, `k_*`, `B_e`; `G.GParams.std` gives the
   values of the paragraph *Parameters*. Exactness statements hold for all parameter values with
   `Δ_s, t_i, k_*, B_e ≥ 1` (paper, paragraph *Parameters*); bounds use `std`.
3. *Keys* are integers `κ_v(a) = a(v) 2^{D_ι} + ι(v)`; intervals are pairs of integers (empty when
   the lower end exceeds the upper end).
4. *Records.* A pointer is stored as the task it names (`Option (Fin n)`), not as its index in a
   ball; the domain condition "an index in `Ball_R(u)`" becomes the condition "a task of
   `Ball_R(u)`", checked where the paper checks the validity of indices ((D1)-(D5): "an index
   beyond the size of its ball fails"); this is a bijection of slot values onto the paper's. A list
   (strictly increasing in `≺_i`) is stored as its set of entries; the copy `cp_i(u,k)` and the
   certificate slot `ct_i(u,k)` of the `k`-th entry are stored at that entry (`none` at tasks that
   are not entries, as (D4), (D5) require of the paper's slots beyond the end of the list).
   Certificates are stored forwards, `(x_0,y_0), …, (x_{i-1},y_{i-1})` (the paper writes them
   backwards from the claimed pair; same information).
-/
import PaperII.Defs

namespace PaperII.Batch8

namespace G

open Finset

/-! ## Parameters (paragraph *Parameters* of Part G) -/

/-- The parameters of Part G: the degree cap `Δ_s` of the strip, the number of levels `h`, the
thresholds `t_i`, `k_*`, the exposure parameter `B_e`, and `ℓ`. -/
structure GParams where
  /-- The degree cap `Δ_s` of the strip. -/
  Δs : ℕ
  /-- The number of levels `h`. -/
  h : ℕ
  /-- The selection thresholds `t_i`. -/
  t : ℕ → ℕ
  /-- `k_*`. -/
  kstar : ℕ
  /-- The exposure parameter `B_e`. -/
  Be : ℕ
  /-- `ℓ` (for the numbers of G.2 and G.3, which use `λ = ⌈log₂(2ℓ)⌉`). -/
  ell : ℕ

namespace GParams

variable (P : GParams)

/-- `P_i = Π_{j<i} t_j`. -/
def Pp (i : ℕ) : ℕ := ∏ j ∈ range i, P.t j

/-- `h̄ = ⌊h/2⌋`. -/
def hbar : ℕ := P.h / 2

/-- `λ = ⌈log₂(2ℓ)⌉`. -/
def lam : ℕ := Nat.clog 2 (2 * P.ell)

/-- The hypotheses of the exactness statements: `Δ_s, t_i, k_*, B_e ≥ 1`. -/
def Pos : Prop := 1 ≤ P.Δs ∧ (∀ i, 1 ≤ P.t i) ∧ 1 ≤ P.kstar ∧ 1 ≤ P.Be

end GParams

/-- `t_i = 2^{2^i + i + 1}`. -/
def tStd (i : ℕ) : ℕ := 2 ^ (2 ^ i + i + 1)

/-- `P_i = Π_{j<i} t_j` for the standard thresholds. -/
def PStd (i : ℕ) : ℕ := ∏ j ∈ range i, tStd j

/-- `h = min{i : P_i ≥ ℓ²}`, found among `0, …, ℓ²` (the minimum lies there, as `P_i ≥ 2^i > i`;
the default `ℓ²` is never used). -/
def hStd (ℓ : ℕ) : ℕ := ((List.range (ℓ ^ 2 + 1)).find? fun i => decide (ℓ ^ 2 ≤ PStd i)).getD (ℓ ^ 2)

/-- The parameters of the paper for `ℓ = ℓ(n_0 + r)` and `N = n_0 + r`: `Δ_s = ℓ²`,
`t_i = 2^{2^i+i+1}`, `h = min{i : P_i ≥ ℓ²}`, `k_* = ⌈N/ℓ⌉`, `B_e = ℓ²`. -/
def GParams.std (ℓ N : ℕ) : GParams := ⟨ℓ ^ 2, hStd ℓ, tStd, (N + ℓ - 1) / ℓ, ℓ ^ 2, ℓ⟩

/-! ## Normal-form data -/

/-- The data of the normal form `𝓘_1` that G.1 reads (`enc:def-normal`): tasks `Fin n`, the digit
numbers `D_val`, `D_ι` (`D = D_val + D_ι`), the tie rank `ι`, the domain `{lo_v, …, hi_v}` of every
task, the arc set `E'` (ordered pairs `(x,x')` such that some comparison is read as the arc
`x → x'`), and the test pairs (used from the copy graph on). -/
structure KeyData where
  /-- Number of tasks. -/
  n : ℕ
  /-- `D_val`. -/
  Dval : ℕ
  /-- `D_ι`. -/
  Dι : ℕ
  /-- The tie rank. -/
  ι : Fin n → ℕ
  /-- Lower ends of the domains. -/
  lo : Fin n → ℕ
  /-- Upper ends of the domains. -/
  hi : Fin n → ℕ
  /-- The arcs `E'`. -/
  arcs : Finset (Fin n × Fin n)
  /-- The test pairs (a list: a pair in several constraints is a separate test pair of each). -/
  tests : List (Fin n × Fin n)

namespace KeyData

variable (K : KeyData)

/-- `D = D_val + D_ι`. -/
def D : ℕ := K.Dval + K.Dι

/-- `r'`, the number of test pairs. -/
def r' : ℕ := K.tests.length

/-- The properties of `𝓘_1` used by the exactness statements: the tie rank is injective and below
`2^{D_ι}`, domain values are below `2^{D_val}`, and no arc is a loop. -/
def Good : Prop :=
  Function.Injective K.ι ∧ (∀ v, K.ι v < 2 ^ K.Dι) ∧ (∀ v, K.hi v < 2 ^ K.Dval) ∧
    ∀ e ∈ K.arcs, e.1 ≠ e.2

/-- The key `κ_v(a) = a(v) 2^{D_ι} + ι(v)` of a task at an integer assignment. -/
def key (a : Fin K.n → ℤ) (v : Fin K.n) : ℤ := a v * 2 ^ K.Dι + K.ι v

/-- `α_v = lo_v 2^{D_ι} + ι(v)`. -/
def α (v : Fin K.n) : ℤ := (K.lo v : ℤ) * 2 ^ K.Dι + K.ι v

/-- `ω_v = hi_v 2^{D_ι} + ι(v)`. -/
def ω (v : Fin K.n) : ℤ := (K.hi v : ℤ) * 2 ^ K.Dι + K.ι v

/-- `a` satisfies the arc `x → x'`: `κ_x(a) < κ_{x'}(a)`. -/
def SatArc (a : Fin K.n → ℤ) (e : Fin K.n × Fin K.n) : Prop := K.key a e.1 < K.key a e.2

/-- An assignment of `𝓘_1`: every task takes a value of its domain. -/
def IsAssign (a : Fin K.n → ℤ) : Prop := ∀ v, (K.lo v : ℤ) ≤ a v ∧ a v ≤ K.hi v

end KeyData

/-! ## enc:def-strip -/

/-- A choice `(v^*, κ^*)` of a round: a task and a key below `2^D`. -/
abbrev Choice (K : KeyData) := Fin K.n × Fin (2 ^ K.D)

/-- The state of the strip rounds: the key interval `I_v = [I_v.1, I_v.2]` of every task and the
current arc set `E'`. -/
structure StripState (K : KeyData) where
  /-- Key intervals (empty if the lower end exceeds the upper end). -/
  I : Fin K.n → ℤ × ℤ
  /-- The current arc set. -/
  E : Finset (Fin K.n × Fin K.n)

namespace StripState

variable {K : KeyData} (st : StripState K)

/-- The initial state: `I_v = [α_v, ω_v]`, `E'` the arcs of `𝓘_1`. -/
def init (K : KeyData) : StripState K := ⟨fun v => (K.α v, K.ω v), K.arcs⟩

/-- A key is allowed at `v`: it lies in `I_v` and has the tie digits `ι(v)`. -/
def Allowed (v : Fin K.n) (κ : ℤ) : Prop :=
  (st.I v).1 ≤ κ ∧ κ ≤ (st.I v).2 ∧ κ % 2 ^ K.Dι = K.ι v

instance (v : Fin K.n) (κ : ℤ) : Decidable (st.Allowed v κ) := by
  unfold Allowed; infer_instance

/-- Every task has an allowed key (keys are below `2^D`). -/
def AllHaveAllowed : Prop := ∀ v, ∃ κ : Fin (2 ^ K.D), st.Allowed v κ

instance : Decidable st.AllHaveAllowed := by unfold AllHaveAllowed; infer_instance

/-- Out-neighbours in the current arc set. -/
def outN (v : Fin K.n) : Finset (Fin K.n) := (st.E.filter fun e => e.1 = v).image Prod.snd

/-- In-neighbours in the current arc set. -/
def inN (v : Fin K.n) : Finset (Fin K.n) := (st.E.filter fun e => e.2 = v).image Prod.fst

/-- `V_hi` of a forward round: tasks of out-degree more than `Δ_s`. -/
def hiF (Δs : ℕ) : Finset (Fin K.n) := univ.filter fun v => Δs < (st.outN v).card

/-- `V_hi` of a backward round: tasks of in-degree more than `Δ_s`. -/
def hiB (Δs : ℕ) : Finset (Fin K.n) := univ.filter fun v => Δs < (st.inN v).card

/-- Intersection of an interval with `[lo', ∞)` and `(-∞, hi']`. -/
def cut (J : ℤ × ℤ) (lo' hi' : ℤ) : ℤ × ℤ := (max J.1 lo', min J.2 hi')

/-- A forward round with choice `(v^*, κ^*)`: `I_{v^*} ← {κ^*}`, `I_u ← I_u ∩ [0, κ^*-1]` for
`u ∈ V_hi \ {v^*}`, `I_t ← I_t ∩ [κ^*+1, 2^D-1]` for the out-neighbours `t` of `v^*`; the arcs from
`V_hi` to these out-neighbours are deleted. -/
def fwd (Δs : ℕ) (c : Choice K) : StripState K :=
  let Vh := st.hiF Δs
  let O := st.outN c.1
  let κ : ℤ := (c.2 : ℕ)
  ⟨fun v =>
    if v = c.1 then (κ, κ)
    else
      let J1 := if v ∈ Vh then cut (st.I v) 0 (κ - 1) else st.I v
      if v ∈ O then cut J1 (κ + 1) (2 ^ K.D - 1) else J1,
   st.E.filter fun e => ¬ (e.1 ∈ Vh ∧ e.2 ∈ O)⟩

/-- A backward round with choice `(v^*, κ^*)`: in-degrees, in-neighbours, `I_u ← I_u ∩
[κ^*+1, 2^D-1]` for `u ∈ V_hi \ {v^*}`, `I_t ← I_t ∩ [0, κ^*-1]` for the in-neighbours `t` of
`v^*`, and the arcs from these in-neighbours to `V_hi` are deleted. -/
def bwd (Δs : ℕ) (c : Choice K) : StripState K :=
  let Vh := st.hiB Δs
  let O := st.inN c.1
  let κ : ℤ := (c.2 : ℕ)
  ⟨fun v =>
    if v = c.1 then (κ, κ)
    else
      let J1 := if v ∈ Vh then cut (st.I v) (κ + 1) (2 ^ K.D - 1) else st.I v
      if v ∈ O then cut J1 0 (κ - 1) else J1,
   st.E.filter fun e => ¬ (e.1 ∈ O ∧ e.2 ∈ Vh)⟩

end StripState

open StripState in
/-- The backward rounds, consuming one choice per round: a round must exist while `V_hi ≠ ∅`, its
task lies in `V_hi`, its key is allowed at that task, and afterwards every task has an allowed key.
The run succeeds (with the final state) when the choices are used up exactly as `V_hi = ∅`. -/
def runB {K : KeyData} (Δs : ℕ) : StripState K → List (Choice K) → Option (StripState K)
  | st, [] => if (st.hiB Δs).Nonempty then none else some st
  | st, c :: cs =>
    if c.1 ∈ st.hiB Δs ∧ st.Allowed c.1 (c.2 : ℕ) ∧ (st.bwd Δs c).AllHaveAllowed then
      runB Δs (st.bwd Δs c) cs
    else none

open StripState in
/-- The forward rounds, then the backward rounds (`runB`). -/
def runF {K : KeyData} (Δs : ℕ) : StripState K → List (Choice K) → Option (StripState K)
  | st, [] => if (st.hiF Δs).Nonempty then none else runB Δs st []
  | st, c :: cs =>
    if (st.hiF Δs).Nonempty then
      if c.1 ∈ st.hiF Δs ∧ st.Allowed c.1 (c.2 : ℕ) ∧ (st.fwd Δs c).AllHaveAllowed then
        runF Δs (st.fwd Δs c) cs
      else none
    else runB Δs st (c :: cs)

open StripState in
/-- The number of forward rounds of a run of `runF` (choices consumed while `V_hi ≠ ∅` in the
forward sense). -/
def fwdRounds {K : KeyData} (Δs : ℕ) : StripState K → List (Choice K) → ℕ
  | _, [] => 0
  | st, c :: cs => if (st.hiF Δs).Nonempty then fwdRounds Δs (st.fwd Δs c) cs + 1 else 0

/-- The final state of a strip branch, if the list of choices is a strip branch (paper: "a sequence
of choices `(v^*, κ^*)`, one per round, after each of which every task has an allowed key"; forward
rounds run until `V_hi = ∅`, then backward rounds). The initial state is required to give every
task an allowed key (always the case for `𝓘_1`, whose domains are nonempty when it is defined). -/
def stripRun (K : KeyData) (Δs : ℕ) (cs : List (Choice K)) : Option (StripState K) :=
  if (StripState.init K).AllHaveAllowed then runF Δs (StripState.init K) cs else none

/-- An exterior branch `𝔟`: a strip branch (list of choices) and the set `V_h^𝔟` with its keys,
given as a map `Fin n → Option key` (`some κ` exactly at the tasks of `V_h^𝔟`). -/
abbrev ExtBranch (K : KeyData) := List (Choice K) × (Fin K.n → Option (Fin (2 ^ K.D)))

/-- The set `V_h^𝔟`. -/
def Vh {K : KeyData} (b : ExtBranch K) : Finset (Fin K.n) := univ.filter fun v => (b.2 v).isSome

/-- The state at the end of an exterior branch: the strip branch, then `I_v ← {κ_v^𝔟}` for
`v ∈ V_h^𝔟`. -/
def endState {K : KeyData} (Δs : ℕ) (b : ExtBranch K) : Option (StripState K) :=
  (stripRun K Δs b.1).map fun st =>
    ⟨fun v => match b.2 v with
      | some κ => ((κ : ℕ), (κ : ℕ))
      | none => st.I v, st.E⟩

/-- `b` is an exterior branch: its list is a strip branch, `|V_h^𝔟| ≤ n / P_h`, and every
`κ_v^𝔟` is allowed at `v` at the end of the strip branch. -/
def IsExtBranch {K : KeyData} (P : GParams) (b : ExtBranch K) : Prop :=
  ∃ st, stripRun K P.Δs b.1 = some st ∧ (Vh b).card * P.Pp P.h ≤ K.n ∧
    ∀ v κ, b.2 v = some κ → st.Allowed v (κ : ℕ)

/-- The lists of at most `L` choices. -/
noncomputable def listsUpTo (α : Type) [Fintype α] [DecidableEq α] (L : ℕ) : Finset (List α) :=
  (range (L + 1)).biUnion fun l => (univ : Finset (Fin l → α)).image List.ofFn

/-- The finite set of exterior branches. A strip branch has fewer than `n/Δ_s` forward and fewer
than `n/Δ_s` backward rounds (`enc:strip` (iii)), so at most `2n` choices; the set below contains
every exterior branch (that this bound holds is part of `StripM`). -/
noncomputable def extBranches (K : KeyData) (P : GParams) : Finset (ExtBranch K) := by
  classical
  exact ((listsUpTo (Choice K) (2 * K.n)) ×ˢ (univ : Finset (Fin K.n → Option (Fin (2 ^ K.D))))).filter
    fun b => IsExtBranch P b

/-- The final arc set `G_0^𝔟` (empty if `b` is not an exterior branch). -/
def G0 {K : KeyData} (P : GParams) (b : ExtBranch K) : Finset (Fin K.n × Fin K.n) :=
  match endState P.Δs b with
  | some st => st.E
  | none => ∅

/-- `M_0 = |G_0^𝔟|`. -/
def M0 {K : KeyData} (P : GParams) (b : ExtBranch K) : ℕ := (G0 P b).card

/-- The allowed keys at `v` at the end of `𝔟`. -/
def endAllowed {K : KeyData} (P : GParams) (b : ExtBranch K) (v : Fin K.n) : Finset ℤ :=
  match endState P.Δs b with
  | some st => ((range (2 ^ K.D)).image (fun k : ℕ => (k : ℤ))).filter fun κ => st.Allowed v κ
  | none => ∅

/-- `α_v^𝔟` (least allowed key at the end; `0` if none). -/
def αb {K : KeyData} (P : GParams) (b : ExtBranch K) (v : Fin K.n) : ℤ :=
  if h : (endAllowed P b v).Nonempty then (endAllowed P b v).min' h else 0

/-- `ω_v^𝔟` (greatest allowed key at the end; `-1` if none). -/
def ωb {K : KeyData} (P : GParams) (b : ExtBranch K) (v : Fin K.n) : ℤ :=
  if h : (endAllowed P b v).Nonempty then (endAllowed P b v).max' h else -1

/-- The key `κ_v^𝔟` of `v ∈ V_h^𝔟` (`0` outside `V_h^𝔟`). -/
def κb {K : KeyData} (b : ExtBranch K) (v : Fin K.n) : ℤ :=
  match b.2 v with
  | some κ => (κ : ℕ)
  | none => 0

/-- The keys of `a` lie in the final intervals: `κ_v(a) ∈ I_v^𝔟 = [α_v^𝔟, ω_v^𝔟]` for every `v`. -/
def InFinal {K : KeyData} (P : GParams) (b : ExtBranch K) (a : Fin K.n → ℤ) : Prop :=
  ∀ v, αb P b v ≤ K.key a v ∧ K.key a v ≤ ωb P b v

/-! ## enc:strip -/

/-- `H_ext = 3 log₂(n+1) + (2n/Δ_s + n/P_h)(log₂ n + D)` (real). -/
noncomputable def Hext (K : KeyData) (P : GParams) : ℝ :=
  3 * Real.logb 2 (K.n + 1) + (2 * K.n / P.Δs + K.n / P.Pp P.h) * (Real.logb 2 K.n + K.D)

/-- **enc:strip.** Tier **M**.

Paper: "(i) For every assignment `a` of `𝓘_1` that satisfies every arc there is exactly one strip
branch whose final intervals contain the keys `κ_v(a)` of all tasks, and `a` satisfies every arc of
its final arc set. (ii) Every assignment whose keys lie in the final intervals of a strip branch and
that satisfies the arcs of its final arc set satisfies every arc of `𝓘_1`. (iii) The final arc set
has in- and out-degrees at most `Δ_s`, so `M_0 ≤ nΔ_s`; there are fewer than `n/Δ_s` forward and
fewer than `n/Δ_s` backward rounds. (iv) There are at most `2^{H_ext}` exterior branches, with
`H_ext = 3log₂(n+1) + (2n/Δ_s + n/P_h)(log₂ n + D)`; for `Δ_s = ℓ²` and the `h` above,
`H_ext = O(n/ℓ)`, and an exterior branch is written in `O(n/ℓ)` bits."

Formal: (i)-(iii) for every `KeyData` with `Good` and every `Δ_s ≥ 1`, with "the keys lie in the
final intervals" as membership in the intervals `I_v` of the final state; (iii) counts the rounds
as the forward (resp. backward) choices of the list (`runF` uses a choice per round). (iv): the
count of exterior branches (all `GParams` with `Pos`), and, for the standard parameters and for
every constant `c_D`, a constant `c` with `H_ext ≤ c n / ℓ` and an injective binary code of
exterior branches of length at most `c n / ℓ`, for every `KeyData` with `Good`, `D ≤ c_D ℓ`,
`n ≤ 2^{c_D ℓ}`, `n ≥ ℓ²`, `ℓ ≥ 1` (the paper's conditions `D = O(ℓ)`, `n ≥ ℓ²` once `N_*` is
large). The `O` of `H_ext = O(n/ℓ)` depends on the `O` of `D = O(ℓ)`, as in
`CheckProgM`, `RowsM`, `LocalityM` (`∀ cD, ∃ c`).

Change (2026-12-29, needs two new reviews): the hypothesis `ℓ ≤ n` became `ℓ² ≤ n`. The earlier
statement is false (`H_ext ≥ 3 log₂(n+1)` beats `c n/ℓ` at `n = ℓ`); it is kept verbatim as
`StripOld` in `Proofs/Enc8StripFalse.lean` with the refutation `not_stripOld`. Downstream (Part G,
`Δ_s = ℓ²`, `n = 2n_0+1`, `N = n_0 + r ≤ n_0 + n_0^C`, `ℓ = ⌈log₂(N+2)⌉ = O(log n_0)`) supplies
`ℓ² ≤ n` once `N ≥ N_*`.

Change (2026-12-29, second, needs two new reviews): the constant `c` of the conclusion now depends
on the constant `cD` of the hypotheses `D ≤ cD ℓ`, `n ≤ 2^{cD ℓ}` (`∀ cD, ∃ c`). With one `c` for
both the statement is false (`D = ⌊cℓ⌋`, `n = ℓ²` give `H_ext ≥ 2D > c n/ℓ`); that version is kept
verbatim as `StripSameConst` in `Proofs/Enc8StripConst.lean` with the refutation
`not_stripSameConst`.

Deviations. The phrase "`log₂ n = O(ℓ)`" of the proof is the hypothesis `n ≤ 2^{c ℓ}` (true for
`𝓘_1`, `n = 2n_0+1 ≤ 2N+1`, `ℓ = ⌈log₂(N+2)⌉`). -/
def StripM : Prop :=
  (∀ (K : KeyData) (Δs : ℕ), K.Good → 1 ≤ Δs →
    -- (i)
    (∀ a : Fin K.n → ℤ, K.IsAssign a → (∀ e ∈ K.arcs, K.SatArc a e) →
      ∃! cs : List (Choice K), ∃ st, stripRun K Δs cs = some st ∧
        (∀ v, (st.I v).1 ≤ K.key a v ∧ K.key a v ≤ (st.I v).2)) ∧
    (∀ a : Fin K.n → ℤ, ∀ cs st, stripRun K Δs cs = some st →
        (∀ v, (st.I v).1 ≤ K.key a v ∧ K.key a v ≤ (st.I v).2) →
        (∀ e ∈ K.arcs, K.SatArc a e) → ∀ e ∈ st.E, K.SatArc a e) ∧
    -- (ii)
    (∀ a : Fin K.n → ℤ, ∀ cs st, stripRun K Δs cs = some st →
        (∀ v, (st.I v).1 ≤ K.key a v ∧ K.key a v ≤ (st.I v).2) →
        (∀ e ∈ st.E, K.SatArc a e) → ∀ e ∈ K.arcs, K.SatArc a e) ∧
    -- (iii)
    (∀ cs st, stripRun K Δs cs = some st →
        (∀ v, (st.outN v).card ≤ Δs ∧ (st.inN v).card ≤ Δs) ∧ st.E.card ≤ K.n * Δs ∧
        (let k := fwdRounds Δs (StripState.init K) cs
         ((k : ℝ) < K.n / Δs ∨ k = 0) ∧ (((cs.length - k : ℕ) : ℝ) < K.n / Δs ∨ cs.length = k)))) ∧
  -- (iv)
  (∀ (K : KeyData) (P : GParams), K.Good → P.Pos →
    (((extBranches K P).card : ℝ) ≤ 2 ^ Hext K P) ∧
    ∀ b : ExtBranch K, IsExtBranch P b → b ∈ extBranches K P) ∧
  ∀ cD : ℝ, ∃ c : ℝ, 0 < c ∧ ∀ (K : KeyData) (ℓ N : ℕ), K.Good → 1 ≤ ℓ → ℓ ^ 2 ≤ K.n →
    (K.D : ℝ) ≤ cD * ℓ → (K.n : ℝ) ≤ 2 ^ (cD * ℓ) →
    Hext K (GParams.std ℓ N) ≤ c * K.n / ℓ ∧
    ∃ code : ExtBranch K → List Bool, Function.Injective code ∧
      ∀ b, IsExtBranch (GParams.std ℓ N) b → ((code b).length : ℝ) ≤ c * K.n / ℓ


/-! ## enc:def-scan: balls, colours, orders, the scan -/

section Scan

variable {K : KeyData}

/-- The undirected graph underlying an arc set. -/
def undir (E : Finset (Fin K.n × Fin K.n)) : SimpleGraph (Fin K.n) :=
  SimpleGraph.fromRel fun x y => (x, y) ∈ E

/-- `Ball_R(u)` in the undirected graph underlying `G_0^𝔟`: the tasks at distance at most `R`
(extended distance, so unreachable tasks are not in any ball). -/
noncomputable def ball (P : GParams) (b : ExtBranch K) (R : ℕ) (u : Fin K.n) : Finset (Fin K.n) := by
  classical
  exact univ.filter fun v => (undir (G0 P b)).edist u v ≤ R

/-- The greedy colouring, in the order of `Fin n`, of the graph `adj` (each task in turn gets the
least integer `≥ 0` not received by a neighbour coloured before it). -/
def greedyCols (n : ℕ) (adj : Fin n → Fin n → Bool) : List ℕ :=
  (List.finRange n).foldl (fun acc v =>
    let forb : List ℕ := (List.finRange n).filterMap fun (w : Fin n) =>
      if (w : ℕ) < acc.length ∧ adj v w = true then acc[(w : ℕ)]? else none
    acc ++ [((List.range (acc.length + 1)).find? fun c => decide (c ∉ forb)).getD 0]) []

/-- `col_i`: the greedy colouring of the graph on `V` joining distinct tasks at distance at most
`32·4^i` in the undirected graph underlying `G_0^𝔟`. -/
noncomputable def col (P : GParams) (b : ExtBranch K) (i : ℕ) (v : Fin K.n) : ℕ := by
  classical
  exact (greedyCols K.n fun x y => decide (x ≠ y ∧ (undir (G0 P b)).edist x y ≤ 32 * 4 ^ i))[(v : ℕ)]?.getD 0

/-- The width `w_i = ⌈32·4^i log₂(2Δ_s+1)⌉ + 1` of `col_i`. -/
noncomputable def wcol (P : GParams) (i : ℕ) : ℕ := ⌈32 * 4 ^ i * Real.logb 2 (2 * P.Δs + 1)⌉₊ + 1

/-- The order `≺_i` on tasks: colour `col_i`, then index; as a key in `ℕ` (`col_i < n`, as a
task has fewer than `n` neighbours). -/
noncomputable def ordT (P : GParams) (b : ExtBranch K) (i : ℕ) (v : Fin K.n) : ℕ :=
  col P b i v * K.n + v

/-- The order `≺_i` on positions `(x,y)`: colours of tails, then of heads, then indices of tails,
then of heads; as a key in `ℕ`. -/
noncomputable def ordP (P : GParams) (b : ExtBranch K) (i : ℕ) (p : Fin K.n × Fin K.n) : ℕ :=
  ((col P b i p.1 * K.n + col P b i p.2) * K.n + p.1) * K.n + p.2

/-- Out-neighbours in an arc set. -/
def outOf (G : Finset (Fin K.n × Fin K.n)) (u : Fin K.n) : Finset (Fin K.n) :=
  (G.filter fun e => e.1 = u).image Prod.snd

/-- The state of a scan of one level: claimed tasks, and the slots written so far. -/
structure ScanSt (n : ℕ) where
  /-- The claimed tasks `Cl`. -/
  Cl : Finset (Fin n)
  /-- Selection bits. -/
  sel : Fin n → Bool
  /-- Owners. -/
  own : Fin n → Option (Fin n)
  /-- Lists (as sets). -/
  lst : Fin n → Finset (Fin n)
  /-- Thresholds. -/
  thr : Fin n → Option (Fin n)
  /-- Witnesses. -/
  wit : Fin n → Option (Fin n)

/-- The empty scan state. -/
def ScanSt.empty (n : ℕ) : ScanSt n := ⟨∅, fun _ => false, fun _ => none, fun _ => ∅, fun _ => none,
  fun _ => none⟩

/-- The visit of `u` in a scan of level `i` with digraph `G_i`, threshold `t = t_i`, keys `κ` and
order key `ord` (`≺_i`): if `|new(u)| > t_i`, `u` is selected, owns `new(u)`, and `new(u)` is
claimed; otherwise `u` lists `new(u)` and, if `skip(u) ≠ ∅`, gets the threshold (the owner of least
key among the owners of `skip(u)`) and the witness (the `≺_i`-least element of `skip(u)` owned by
the threshold). -/
noncomputable def scanVisit (G : Finset (Fin K.n × Fin K.n)) (t : ℕ) (κ : Fin K.n → ℤ)
    (ord : Fin K.n → ℕ) (st : ScanSt K.n) (u : Fin K.n) : ScanSt K.n := by
  classical
  exact
    let Out := outOf G u
    let new := Out \ st.Cl
    if t < new.card then
      { st with Cl := st.Cl ∪ new, sel := Function.update st.sel u true,
                own := fun v => if v ∈ new then some u else st.own v }
    else
      let skip := Out ∩ st.Cl
      let owners := skip.biUnion fun v => (st.own v).toFinset
      let th := owners.toList.argmin κ
      let wt := match th with
        | some x => (skip.filter fun v => st.own v = some x).toList.argmin ord
        | none => none
      { st with lst := Function.update st.lst u new, thr := Function.update st.thr u th,
                wit := Function.update st.wit u wt }

/-- The scan of level `i` on `(V_i, G_i)`: visit `V_i` in decreasing key order. -/
noncomputable def scanLevel (P : GParams) (b : ExtBranch K) (i : ℕ) (κ : Fin K.n → ℤ)
    (V : Finset (Fin K.n)) (G : Finset (Fin K.n × Fin K.n)) : ScanSt K.n :=
  ((V.toList.mergeSort fun u v => decide (κ v ≤ κ u))).foldl
    (scanVisit G (P.t i) κ (ordT P b i)) (ScanSt.empty K.n)

/-- The next level `(V_{i+1}, G_{i+1})` of a scan: the selected tasks, and the arcs
`u → own_i(v)` (`u` selected, `v ∈ Out_i(u)`, `own_i(v) ≠ u`) and `thr_i(u) → own_i(v)` (`u` not
selected, `v ∈ skip(u) = Out_i(u) \ list_i(u)`, `own_i(v) ≠ thr_i(u)`). -/
noncomputable def scanNext (V : Finset (Fin K.n)) (G : Finset (Fin K.n × Fin K.n)) (o : ScanSt K.n) :
    Finset (Fin K.n) × Finset (Fin K.n × Fin K.n) := by
  classical
  exact (V.filter fun u => o.sel u = true,
    V.biUnion fun u => (outOf G u).biUnion fun v =>
      if o.sel u = true then
        match o.own v with
        | some w => if w ≠ u then {(u, w)} else ∅
        | none => ∅
      else if v ∈ o.lst u then ∅
      else match o.thr u, o.own v with
        | some x, some w => if w ≠ x then {(x, w)} else ∅
        | _, _ => ∅)

/-- `(V_i, G_i)` of the scan of `a` (keys `κ`), starting from `(V, G_0^𝔟)`. -/
noncomputable def scanVG (P : GParams) (b : ExtBranch K) (κ : Fin K.n → ℤ) :
    ℕ → Finset (Fin K.n) × Finset (Fin K.n × Fin K.n)
  | 0 => (univ, G0 P b)
  | i + 1 =>
    let VG := scanVG P b κ i
    scanNext VG.1 VG.2 (scanLevel P b i κ VG.1 VG.2)

/-- The slots written by the scan of level `i`. -/
noncomputable def scanOut (P : GParams) (b : ExtBranch K) (κ : Fin K.n → ℤ) (i : ℕ) : ScanSt K.n :=
  scanLevel P b i κ (scanVG P b κ i).1 (scanVG P b κ i).2

end Scan

/-! ## enc:def-order-record -/

/-- A certificate of a claim of level `i`: the pairs `(x_j, y_j)`, `j < i`, of a generation path,
stored forwards. -/
abbrev Cert (n i : ℕ) := Fin i → Fin n × Fin n

/-- The slots of one task at one level `i` (`tab:enc-record`), with the representation of the file
header (pointers as tasks, lists as sets, copies and certificate slots of list entries stored at
the entry). -/
structure Slot (n i : ℕ) where
  /-- Selection bit. -/
  sel : Bool
  /-- Owner. -/
  own : Option (Fin n)
  /-- List (set of entries). -/
  lst : Finset (Fin n)
  /-- Threshold. -/
  thr : Option (Fin n)
  /-- Witness. -/
  wit : Option (Fin n)
  /-- Copy `cp_i(u,k)` of the owner of the entry `v` (stored at `v`). -/
  cpL : Fin n → Option (Fin n)
  /-- Copy `cp_i(u,w)`. -/
  cpW : Option (Fin n)
  /-- Certificate slot `ct_i(u,o)` of the owner claim issued at `u`. -/
  ctO : Option (Cert n i)
  /-- Certificate slot `ct_i(u,k)` of the listed claim of the entry `v` (stored at `v`). -/
  ctL : Fin n → Option (Cert n i)
  /-- Certificate slot `ct_i(u,w)` of the witness claim. -/
  ctW : Option (Cert n i)
  deriving DecidableEq

/-- `Slot n i` as a product (for its `Fintype` instance). -/
def Slot.equiv (n i : ℕ) : Slot n i ≃ Bool × Option (Fin n) × Finset (Fin n) × Option (Fin n) ×
    Option (Fin n) × (Fin n → Option (Fin n)) × Option (Fin n) × Option (Cert n i) ×
    (Fin n → Option (Cert n i)) × Option (Cert n i) where
  toFun s := (s.sel, s.own, s.lst, s.thr, s.wit, s.cpL, s.cpW, s.ctO, s.ctL, s.ctW)
  invFun x := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2.1,
    x.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (n i : ℕ) : Fintype (Slot n i) := Fintype.ofEquiv _ (Slot.equiv n i).symm

/-- The fixed values of all slots: bit `0`, empty list, `none`. -/
def Slot.fixed (n i : ℕ) : Slot n i :=
  ⟨false, none, ∅, none, none, fun _ => none, none, none, fun _ => none, none⟩

/-- An order record: slots for every level `i < h` and every task. -/
abbrev ORec (K : KeyData) (P : GParams) := (i : Fin P.h) → Fin K.n → Slot K.n i

section Records

variable {K : KeyData} {P : GParams}

/-- `V_i(𝔯)`: `V_0 = V`, `V_{i+1}` the tasks of `V_i` with selection bit `1`. -/
def Vr (r : ORec K P) : ℕ → Finset (Fin K.n)
  | 0 => univ
  | i + 1 => if h : i < P.h then (Vr r i).filter fun u => (r ⟨i, h⟩ u).sel = true else ∅

/-- The generation step of a pair `(u,v)` at level `i < h` (`none` = stop): if `sel_i(u) = 1`, the
pair `(u, own_i(v))` if `own_i(v)` is a task other than `u`; if `sel_i(u) = 0` and `v ∈ list_i(u)`,
stop; otherwise `(thr_i(u), own_i(v))` if both are tasks and differ. At `i ≥ h`: stop. -/
def genStep (r : ORec K P) (i : ℕ) (q : Fin K.n × Fin K.n) : Option (Fin K.n × Fin K.n) :=
  if h : i < P.h then
    if (r ⟨i, h⟩ q.1).sel = true then
      match (r ⟨i, h⟩ q.2).own with
      | some w => if w ≠ q.1 then some (q.1, w) else none
      | none => none
    else if q.2 ∈ (r ⟨i, h⟩ q.1).lst then none
    else match (r ⟨i, h⟩ q.1).thr, (r ⟨i, h⟩ q.2).own with
      | some x, some w => if x ≠ w then some (x, w) else none
      | _, _ => none
  else none

/-- The pairs visited from level `i` on, with `k` levels left. -/
def pathAux (r : ORec K P) : Fin K.n × Fin K.n → ℕ → ℕ → List (Fin K.n × Fin K.n)
  | q, 0, _ => [q]
  | q, k + 1, i => q :: match genStep r i q with
    | some q' => pathAux r q' k (i + 1)
    | none => []

/-- The generation path of a position `𝔭`: entry `j` is the pair visited at level `j`. -/
def genPath (r : ORec K P) (p : Fin K.n × Fin K.n) : List (Fin K.n × Fin K.n) := pathAux r p P.h 0

/-- `G_i(𝔯)`: the pairs that generation paths of positions visit at level `i`. -/
def Gr (r : ORec K P) (b : ExtBranch K) (i : ℕ) : Finset (Fin K.n × Fin K.n) := by
  classical
  exact (G0 P b).biUnion fun p => ((genPath r p)[i]?).toFinset

/-- The kinds of positive claims. -/
inductive ClaimKind where
  | own
  | list
  | wit
  deriving DecidableEq

instance : Fintype ClaimKind := ⟨{.own, .list, .wit}, fun x => by cases x <;> simp⟩

/-- The positive claims of level `i`, each as (kind, issuer, claimed pair): owner claims
`(own_i(v), v)` issued at `v`, listed claims `(u,v)`, `v ∈ list_i(u)`, issued at `u`, witness
claims `(u, wit_i(u))` issued at `u`. -/
def claims (r : ORec K P) (i : Fin P.h) : Finset (ClaimKind × Fin K.n × (Fin K.n × Fin K.n)) := by
  classical
  exact (univ.biUnion fun v => match (r i v).own with
      | some w => {(ClaimKind.own, v, (w, v))}
      | none => ∅) ∪
    (univ.biUnion fun u => (r i u).lst.image fun v => (ClaimKind.list, u, (u, v))) ∪
    (univ.biUnion fun u => match (r i u).wit with
      | some y => {(ClaimKind.wit, u, (u, y))}
      | none => ∅)

/-- The certificate slot of a claim (kind, issuer, pair). -/
def certSlot (r : ORec K P) (i : Fin P.h) (c : ClaimKind × Fin K.n × (Fin K.n × Fin K.n)) :
    Option (Cert K.n i) :=
  match c.1 with
  | .own => (r i c.2.1).ctO
  | .list => (r i c.2.1).ctL c.2.2.2
  | .wit => (r i c.2.1).ctW

/-- The pair of level `j ≤ i` of a certificate for the claimed pair `q` (`q` itself at `j = i`). -/
def certAt {n i : ℕ} (c : Cert n i) (q : Fin n × Fin n) (j : ℕ) : Fin n × Fin n :=
  if h : j < i then c ⟨j, h⟩ else q

/-- The named origin `(x_0, y_0)` of a certificate for the claimed pair `q`. -/
def namedOrigin {n i : ℕ} (c : Cert n i) (q : Fin n × Fin n) : Fin n × Fin n := certAt c q 0

/-- The certificate of an origin `p` of a claim of level `i`: the first `i` pairs of its path. -/
def certOf (r : ORec K P) (i : ℕ) (p : Fin K.n × Fin K.n) : Cert K.n i :=
  fun j => ((genPath r p)[(j : ℕ)]?).getD p

/-- The domains of the slots (the pointer domains of `tab:enc-record`): `own_i(v) ∈ Ball_{4^i}(v)`;
at most `t_i` entries, in `Ball_{4^i}(u)`; `thr_i(u) ∈ Ball_{2·4^i}(u)`; `wit_i(u) ∈ Ball_{4^i}(u)`;
copies in `Ball_{2·4^i}(u)`. -/
def InDom (b : ExtBranch K) (r : ORec K P) : Prop :=
  ∀ (i : Fin P.h) (u : Fin K.n),
    (∀ w, (r i u).own = some w → w ∈ ball P b (4 ^ (i : ℕ)) u) ∧
    (r i u).lst ⊆ ball P b (4 ^ (i : ℕ)) u ∧ (r i u).lst.card ≤ P.t i ∧
    (∀ x, (r i u).thr = some x → x ∈ ball P b (2 * 4 ^ (i : ℕ)) u) ∧
    (∀ y, (r i u).wit = some y → y ∈ ball P b (4 ^ (i : ℕ)) u) ∧
    (∀ v x, (r i u).cpL v = some x → x ∈ ball P b (2 * 4 ^ (i : ℕ)) u) ∧
    (∀ x, (r i u).cpW = some x → x ∈ ball P b (2 * 4 ^ (i : ℕ)) u)

/-- A certificate for the claimed pair `q` of level `i` is valid ((D5)): its indices are valid
(`x_j ∈ Ball_{2·4^j}(x_{j+1})`, `y_j ∈ Ball_{4^j}(y_{j+1})`), its named origin is a position of
`G_0^𝔟`, and each pair, read with the next, is a generation step. -/
def CertOK (b : ExtBranch K) (r : ORec K P) (i : ℕ) (c : Cert K.n i) (q : Fin K.n × Fin K.n) :
    Prop :=
  (∀ j < i, (certAt c q j).1 ∈ ball P b (2 * 4 ^ j) (certAt c q (j + 1)).1 ∧
      (certAt c q j).2 ∈ ball P b (4 ^ j) (certAt c q (j + 1)).2) ∧
    namedOrigin c q ∈ G0 P b ∧
    ∀ j < i, genStep r j (certAt c q j) = some (certAt c q (j + 1))

/-- The direct checks (D1)-(D7) of `tab:enc-record`. -/
def Direct (b : ExtBranch K) (r : ORec K P) : Prop :=
  ∀ (i : Fin P.h) (u : Fin K.n),
    -- (D1)
    ((r i u).sel = true → P.t i < (univ.filter fun v => (r i v).own = some u).card) ∧
    (∀ w, (r i u).own = some w → (r i w).sel = true) ∧
    -- (D2)
    ((r i u).sel = true → (r i u).lst = ∅) ∧
    -- (D3)
    ((r i u).thr.isSome = (r i u).wit.isSome) ∧ ((r i u).sel = true → (r i u).thr = none) ∧
    (∀ y, (r i u).wit = some y → y ∉ (r i u).lst) ∧ ((r i u).wit.isSome → (r i u).cpW = (r i u).thr) ∧
    -- (D4)
    (∀ v, (r i u).cpL v = if v ∈ (r i u).lst then (r i v).own else none) ∧
    ((r i u).cpW = (r i u).wit.bind fun y => (r i y).own) ∧
    -- (D5)
    (∀ c ∈ claims r i, c.2.1 = u →
      ∃ ce, certSlot r i c = some ce ∧ CertOK b r i ce c.2.2) ∧
    ((r i u).ctO.isSome → ∃ c ∈ claims r i, c.1 = .own ∧ c.2.1 = u) ∧
    (∀ v, ((r i u).ctL v).isSome → v ∈ (r i u).lst) ∧
    ((r i u).ctW.isSome → (r i u).wit.isSome) ∧
    -- (D7)
    (u ∉ Vr r i → r i u = Slot.fixed K.n i)

/-- `𝓡_𝔟`: the order records in the domains passing (D1)-(D7), with (D6) `V_h(𝔯) = V_h^𝔟`. -/
noncomputable def recs (b : ExtBranch K) : Finset (ORec K P) := by
  classical
  exact univ.filter fun r => InDom b r ∧ Direct b r ∧ Vr r P.h = Vh b

/-! ### Retained arcs -/

/-- The rules of retained arcs. -/
inductive Rule where
  | own
  | list
  | guard
  | thr
  deriving DecidableEq

instance : Fintype Rule := ⟨{.own, .list, .guard, .thr}, fun x => by cases x <;> simp⟩

/-- A retained arc `x → y` with its identifier (level, rule, issuer, local position). -/
structure RArc (n : ℕ) where
  /-- Level. -/
  lvl : ℕ
  /-- Rule. -/
  rule : Rule
  /-- Issuer. -/
  issuer : Fin n
  /-- Local position (`1` for the rules `own` and `thr`). -/
  k : ℕ
  /-- Tail. -/
  tail : Fin n
  /-- Head. -/
  head : Fin n
  deriving DecidableEq

/-- The local position `k` (from `1`) of the entry `v` of a list, in increasing `≺_i` order. -/
noncomputable def entryPos (b : ExtBranch K) (i : ℕ) (L : Finset (Fin K.n)) (v : Fin K.n) : ℕ :=
  (L.filter fun w => ordT P b i w < ordT P b i v).card + 1

/-- The retained arcs of level `i`: owner arcs `own_i(v) → v` with identifier `(i, own, v, 1)`;
for the `k`-th entry `v` of `list_i(u)`, the listed arc `u → v` (`(i, list, u, k)`) and the guard
`own_i(v) → u` (`(i, guard, u, k)`, if `own_i(v)` is a task); threshold arcs `u → thr_i(u)`
(`(i, thr, u, 1)`). -/
noncomputable def retainedAt (b : ExtBranch K) (r : ORec K P) (i : Fin P.h) : Finset (RArc K.n) := by
  classical
  exact (univ.biUnion fun v => match (r i v).own with
      | some w => {⟨i, .own, v, 1, w, v⟩}
      | none => ∅) ∪
    (univ.biUnion fun u => (r i u).lst.image fun v =>
      (⟨i, .list, u, entryPos (P := P) b i (r i u).lst v, u, v⟩ : RArc K.n)) ∪
    (univ.biUnion fun u => (r i u).lst.biUnion fun v => match (r i v).own with
      | some w => {⟨i, .guard, u, entryPos (P := P) b i (r i u).lst v, w, u⟩}
      | none => ∅) ∪
    (univ.biUnion fun u => match (r i u).thr with
      | some x => {⟨i, .thr, u, 1, u, x⟩}
      | none => ∅)

/-- All retained arcs. -/
noncomputable def retained (b : ExtBranch K) (r : ORec K P) : Finset (RArc K.n) := by
  classical
  exact univ.biUnion fun i => retainedAt b r i

/-! ## enc:def-paths -/

/-- The head path `hd_{j0+k}(v)` started at level `j0` from `v` (`none` = null): `hd_{j+1} =
own_j(hd_j)`, null if `hd_j` is null or not in `V_j(𝔯)`, or if `own_j` is none. -/
def hdFrom (r : ORec K P) (j0 : ℕ) (v : Fin K.n) : ℕ → Option (Fin K.n)
  | 0 => some v
  | k + 1 => match hdFrom r j0 v k with
    | some x => if h : j0 + k < P.h then
        (if x ∈ Vr r (j0 + k) then (r ⟨j0 + k, h⟩ x).own else none) else none
    | none => none

/-- The tail path `tl_{j0+k}(u)` started at level `j0` from `u`: `tl_{j+1} = tl_j` if
`sel_j(tl_j) = 1` and `thr_j(tl_j)` otherwise; null persists, and a task outside `V_j(𝔯)` gives
null. -/
def tlFrom (r : ORec K P) (j0 : ℕ) (u : Fin K.n) : ℕ → Option (Fin K.n)
  | 0 => some u
  | k + 1 => match tlFrom r j0 u k with
    | some x => if h : j0 + k < P.h then
        (if x ∈ Vr r (j0 + k) then
          (if (r ⟨j0 + k, h⟩ x).sel = true then some x else (r ⟨j0 + k, h⟩ x).thr) else none)
        else none
    | none => none

/-- `hd_j(v)` (started at level `0`). -/
def hd (r : ORec K P) (v : Fin K.n) (j : ℕ) : Option (Fin K.n) := hdFrom r 0 v j

/-- `tl_j(u)` (started at level `0`). -/
def tl (r : ORec K P) (u : Fin K.n) (j : ℕ) : Option (Fin K.n) := tlFrom r 0 u j

/-! ## enc:def-error -/

/-- The named origin of a claim in `𝔯` (from its certificate slot). -/
def claimOrigin (r : ORec K P) (i : Fin P.h) (c : ClaimKind × Fin K.n × (Fin K.n × Fin K.n)) :
    Option (Fin K.n × Fin K.n) :=
  (certSlot r i c).map fun ce => namedOrigin ce c.2.2

/-- The conditions (Z1)-(Z3) at a pair `(u,v)` visited at level `i < h` by the path of the
position `𝔭`. -/
def ZOK (b : ExtBranch K) (r : ORec K P) (p : Fin K.n × Fin K.n) (i : Fin P.h)
    (q : Fin K.n × Fin K.n) : Prop :=
  let u := q.1
  let v := q.2
  -- (Z1)
  ((r i u).sel = true → (r i v).own ≠ none) ∧
  -- (Z2)
  ((r i u).sel = false → v ∉ (r i u).lst →
    (r i u).thr ≠ none ∧ (r i v).own ≠ none ∧
    ((r i v).own = (r i u).thr → ∃ y, (r i u).wit = some y ∧ ordT P b i y ≤ ordT P b i v)) ∧
  -- (Z3)
  (∀ c ∈ claims r i, c.2.2 = q → ∀ o, claimOrigin r i c = some o → ordP P b i o ≤ ordP P b i p)

/-- The error bit `z_𝔭(𝔯)`: `1` exactly if (Z1)-(Z3) fail at some pair visited at a level `i < h`
by the generation path of `𝔭`, or the path visits a pair `(u,v)` at level `h` with
`κ_u^𝔟 ≥ κ_v^𝔟` (Z4). -/
def ZFail (b : ExtBranch K) (r : ORec K P) (p : Fin K.n × Fin K.n) : Prop :=
  (∃ (i : Fin P.h) (q : Fin K.n × Fin K.n), (genPath r p)[(i : ℕ)]? = some q ∧ ¬ ZOK b r p i q) ∨
  ∃ q : Fin K.n × Fin K.n, (genPath r p)[P.h]? = some q ∧ ¬ κb b q.1 < κb b q.2

open Classical in
/-- The error bit as a number in `{0,1}`. -/
noncomputable def zbit (b : ExtBranch K) (r : ORec K P) (p : Fin K.n × Fin K.n) : ℕ :=
  if ZFail b r p then 1 else 0

open Classical in
/-- `|z(𝔯)|`: the number of positions with error bit `1`. -/
noncomputable def zcount (b : ExtBranch K) (r : ORec K P) : ℕ :=
  ((G0 P b).filter fun p => ZFail b r p).card

/-- `a` satisfies every retained arc of `𝔯`. -/
def SatRetained (b : ExtBranch K) (r : ORec K P) (a : Fin K.n → ℤ) : Prop :=
  ∀ e ∈ retained b r, K.key a e.tail < K.key a e.head

/-! ## The scan record `sc(a)` -/

/-- The record of the scan of `a` without certificates: the slots of the scan at the tasks of the
scan's `V_i`, the copies as (D4) requires, the fixed values elsewhere. -/
noncomputable def scanRec0 (b : ExtBranch K) (a : Fin K.n → ℤ) : ORec K P := by
  classical
  exact fun i u =>
    let o := scanOut P b (K.key a) i
    if u ∈ (scanVG P b (K.key a) i).1 then
      ⟨o.sel u, o.own u, o.lst u, o.thr u, o.wit u,
        fun v => if v ∈ o.lst u then o.own v else none, (o.wit u).bind o.own, none,
        fun _ => none, none⟩
    else Slot.fixed K.n i

/-- The `≺_i`-least origin of a claimed pair `q` of level `i` in `𝔯` (positions whose generation
path visits `q` at level `i`). -/
noncomputable def leastOrigin (b : ExtBranch K) (r : ORec K P) (i : ℕ) (q : Fin K.n × Fin K.n) :
    Option (Fin K.n × Fin K.n) := by
  classical
  exact ((G0 P b).filter fun p => (genPath r p)[i]? = some q).toList.argmin (ordP P b i)

/-- The scan record `sc(a)`: `scanRec0` with, in every certificate slot of a positive claim, the
certificate of its `≺_i`-least origin (origins read only selection bits, owners, lists and
thresholds, which `scanRec0` fixes). -/
noncomputable def scanRec (b : ExtBranch K) (a : Fin K.n → ℤ) : ORec K P := by
  classical
  exact fun i u =>
    let r0 : ORec K P := scanRec0 b a
    let s := r0 i u
    let cert (q : Fin K.n × Fin K.n) : Option (Cert K.n i) :=
      (leastOrigin b r0 i q).map fun p => certOf r0 i p
    { s with
      ctO := s.own.bind fun w => cert (w, u),
      ctL := fun v => if v ∈ s.lst then cert (u, v) else none,
      ctW := s.wit.bind fun y => cert (u, y) }

end Records

/-! ## enc:scan-exact -/

/-- **enc:scan-exact.** Tier **M**.

Paper: "Fix `𝔟`. (i) Let `a` be an assignment of `𝓘_1` with `κ_v(a) ∈ I_v^𝔟` for every `v` that
satisfies every arc of `G_0^𝔟` and whose scan has `V_h = V_h^𝔟`. Then `sc(a) ∈ 𝓡_𝔟`,
`z(sc(a)) = 0`, and `a` satisfies every retained arc of `sc(a)`. (ii) Let `𝔯 ∈ 𝓡_𝔟` with
`z(𝔯) = 0`, and let `a` have `κ_v(a) ∈ I_v^𝔟` for every `v` and satisfy every retained arc of `𝔯`.
Then `a` satisfies every arc of `G_0^𝔟`, its scan has `V_h = V_h^𝔟`, and `𝔯 = sc(a)`. (iii) For
every `𝔯 ∈ 𝓡_𝔟`, `|V_{i+1}(𝔯)| ≤ |V_i(𝔯)|/(t_i+1)`, so `|V_i(𝔯)| ≤ n/P_i`; there are at most
`(2t_i+2)|V_i(𝔯)|` retained arcs of level `i`; every pair of `G_i(𝔯)` and every owner and listed arc
of level `i` spans at most `4^i`, and every guard and threshold arc at most `2·4^i`; and non-null
entries of levels `j ≤ j'` of a head path, respectively a tail path, also when started at a level
`j_0` instead of `0`, are at distance at most `(4^{j'}-4^j)/3`, respectively `2(4^{j'}-4^j)/3`."

Formal: for every `KeyData` with `Good`, all parameters with `Pos`, and every exterior branch.
Distances are extended distances in the graph underlying `G_0^𝔟`; "spans at most `R`" is distance
at most `R` between the two ends. Deviations: none beyond the representation of the header. -/
def ScanExactM : Prop :=
  ∀ (K : KeyData) (P : GParams), K.Good → P.Pos → ∀ b ∈ extBranches K P,
    -- (i)
    (∀ a : Fin K.n → ℤ, InFinal P b a → (∀ e ∈ G0 P b, K.SatArc a e) →
      (scanVG P b (K.key a) P.h).1 = Vh b →
      scanRec (P := P) b a ∈ recs b ∧ zcount b (scanRec (P := P) b a) = 0 ∧
        SatRetained b (scanRec (P := P) b a) a) ∧
    -- (ii)
    (∀ r ∈ recs (P := P) b, zcount b r = 0 → ∀ a : Fin K.n → ℤ, InFinal P b a →
      SatRetained b r a →
      (∀ e ∈ G0 P b, K.SatArc a e) ∧ (scanVG P b (K.key a) P.h).1 = Vh b ∧ r = scanRec b a) ∧
    -- (iii)
    (∀ r ∈ recs (P := P) b,
      (∀ i < P.h, (P.t i + 1) * (Vr r (i + 1)).card ≤ (Vr r i).card) ∧
      (∀ i ≤ P.h, (Vr r i).card * P.Pp i ≤ K.n) ∧
      (∀ i : Fin P.h, (retainedAt b r i).card ≤ (2 * P.t i + 2) * (Vr r i).card) ∧
      (∀ i ≤ P.h, ∀ q ∈ Gr r b i, (undir (G0 P b)).edist q.1 q.2 ≤ 4 ^ i) ∧
      (∀ e ∈ retained b r, (e.rule = .own ∨ e.rule = .list) →
        (undir (G0 P b)).edist e.tail e.head ≤ 4 ^ e.lvl) ∧
      (∀ e ∈ retained b r, (e.rule = .guard ∨ e.rule = .thr) →
        (undir (G0 P b)).edist e.tail e.head ≤ 2 * 4 ^ e.lvl) ∧
      (∀ (j0 j j' : ℕ) (v x y : Fin K.n), j ≤ j' → hdFrom r j0 v j = some x →
        hdFrom r j0 v j' = some y →
        3 * (undir (G0 P b)).edist x y ≤ (4 ^ (j0 + j') - 4 ^ (j0 + j) : ℕ)) ∧
      (∀ (j0 j j' : ℕ) (u x y : Fin K.n), j ≤ j' → tlFrom r j0 u j = some x →
        tlFrom r j0 u j' = some y →
        3 * (undir (G0 P b)).edist x y ≤ (2 * (4 ^ (j0 + j') - 4 ^ (j0 + j)) : ℕ)))

end G

end PaperII.Batch8
