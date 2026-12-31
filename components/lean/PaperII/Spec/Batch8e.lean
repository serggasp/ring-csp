/-
Paper II (`../paper/main.tex`, Appendix A, Part G, lines 8742-8880 of the working tree
of 2026-12-29): draft statements of batch 8, part e: the cells and blocks of G.3
(`enc:def-blocks`), the instructions and their routing (paragraph *Routing*), and `enc:paths` (iii)
without the bit count.

Statements only. Tier **M**. Nothing here depends on `TandonHyp`.

| Label | Statements | Tier |
|---|---|---|
| enc:def-blocks | `G.JG`, `G.GCell`, `G.blkG` (definitions); `G.BlocksM` | M |
| Routing | `G.Instr`, `G.instrs`, `G.baseTask`, `G.route` (definitions) | – |
| enc:paths (iii) | `G.RoutingM` | M |

Modelling choices.
1. *Cells.* `GCell` is the sum of the six sorts in the order of the paper (task cells, port cells
   of the `2r'` permanent ports, constraint cells, test cells, row cells, position cells); the
   position cells are indexed by `Fin M_0` (positions of `G_0^𝔟` in the order of `posList`).
   The blocks use `Batch7.PF.part` (the `i`-th of `s` elements goes to part `⌊iJ/s⌋`).
2. *Instructions* are the obligations of a transcript (`G.Oblig`) whose operand has a home, one per
   operand with a home (a prefix test on two operands with homes gives two evaluation-check
   instructions); the content (claimed value, claimed bit, code) is carried by the obligation and
   the transcript's codes.
3. *Routes* are the lists of tasks that an instruction visits: the base task, then the array target
   (`1 ≤ j ≤ h̄`), or the junction and the target in the second segment (`j > h̄`), with no link
   where the next task is the current one.
-/
import PaperII.Spec.Batch8d

namespace PaperII.Batch8

namespace G

open Finset RingCSPSpec PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6

open Classical

noncomputable section

/-! ## enc:def-blocks -/

/-- `J = ⌈N^{1/4}⌉` with `N = n0 + r` (at least `1`). -/
def JG (x : RedInput) : ℕ := max 1 ⌈(x.Ngen : ℝ) ^ ((1 : ℝ) / 4)⌉₊

lemma JG_pos (x : RedInput) : 0 < JG x := lt_max_of_lt_left Nat.one_pos

section Blocks

variable (x : RedInput) (C : ℕ)

/-- The cells of `𝔟` with `nrows` row cells: task cells, port cells, constraint cells, test
cells, row cells, position cells. -/
abbrev GCell (b : ExtBranch (keyData x C)) (nrows : ℕ) :=
  Fin (keyData x C).n ⊕ Fin (2 * (keyData x C).r') ⊕ Fin (NF.I1 x).further.length ⊕
    Fin x.U.card ⊕ Fin nrows ⊕ Fin (M0 (params x) b)

/-- The block of a cell: each sort is split in its index order into `J` parts whose sizes differ by
at most one, and block `g` is the union of the `g`-th parts. -/
def blkG (b : ExtBranch (keyData x C)) (nrows : ℕ) : GCell x C b nrows → Fin (JG x)
  | .inl v => Batch7.PF.part (JG x) _ v (JG_pos x) v.2
  | .inr (.inl p) => Batch7.PF.part (JG x) _ p (JG_pos x) p.2
  | .inr (.inr (.inl c)) => Batch7.PF.part (JG x) _ c (JG_pos x) c.2
  | .inr (.inr (.inr (.inl u))) => Batch7.PF.part (JG x) _ u (JG_pos x) u.2
  | .inr (.inr (.inr (.inr (.inl ς)))) => Batch7.PF.part (JG x) _ ς (JG_pos x) ς.2
  | .inr (.inr (.inr (.inr (.inr p)))) => Batch7.PF.part (JG x) _ p (JG_pos x) p.2

end Blocks

/-- **enc:def-blocks** (the counts). Tier **M**.

Paper: "As `M_0 ≤ nΔ_s` (enc:strip (iii)), `r' = O(N)` and `n_rw = 3(H_𝔟+2) = O(Nλ)`, there are
`O(Nℓ²+Nλ)` cells. [...] Each of the six cell sorts above is split, in a fixed order, into
`J = ⌈N^{1/4}⌉` parts whose sizes differ by at most one, and the block `Ξ_g` is the union of the
`g`-th parts, of `O(N^{3/4}ℓ²)` cells."

Formal: (a) the parts of `Batch7.PF.part` have sizes differing by at most one; (b) for every
`B, C ≥ 1` a constant `c` such that for reduction inputs with `Hyp B C`, `NF.Defined x` and
`N ≥ 1`, every exterior branch, and `nrows = n_rw` (the rows of `𝔟`) or any `nrows ≤ n_rw` (the
trial systems), the number of cells is at most `c(Nℓ²+Nλ)` and every block has at most
`cN^{3/4}ℓ²` cells. Deviations: none. -/
def BlocksM : Prop :=
  (∀ (J s : ℕ) (hJ : 0 < J) (g g' : Fin J),
    (univ.filter fun i : Fin s => Batch7.PF.part J s i hJ i.2 = g).card ≤
      (univ.filter fun i : Fin s => Batch7.PF.part J s i hJ i.2 = g').card + 1) ∧
  ∀ B C : ℕ, 1 ≤ B → 1 ≤ C → ∃ c : ℝ, 0 < c ∧ ∀ x : RedInput, x.Hyp B C → NF.Defined x →
    1 ≤ x.Ngen → ∀ b ∈ extBranches (keyData x C) (params x), ∀ nrows ≤ nrw (P := params x) b,
      (Fintype.card (GCell x C b nrows) : ℝ) ≤
        c * (x.Ngen * ell x.Ngen ^ 2 + x.Ngen * lam x.Ngen) ∧
      ∀ g : Fin (JG x), ((univ.filter fun δ => blkG x C b nrows δ = g).card : ℝ) ≤
        c * (x.Ngen : ℝ) ^ ((3 : ℝ) / 4) * ell x.Ngen ^ 2

/-! ## Routing -/

section Routing

variable {K : KeyData} {P : GParams}

/-- An instruction: a side and level (the home), and the obligation it checks there. -/
structure Instr where
  /-- The side of the home. -/
  side : Side
  /-- The level of the home. -/
  lvl : ℕ
  /-- The obligation. -/
  ob : Oblig
  deriving DecidableEq

/-- The instructions of one obligation: a scalar read gives one; a half on an operand with a home
gives one; a prefix test gives one evaluation check per operand with a home. -/
def obInstrs : Oblig → List Instr
  | .sread hm d v => [⟨hm.1, hm.2, .sread hm d v⟩]
  | .half o j bit => match o.home with
    | some hm => [⟨hm.1, hm.2, .half o j bit⟩]
    | none => []
  | .pref o1 o2 L =>
    (match o1.home with | some hm => [⟨hm.1, hm.2, .pref o1 o2 L⟩] | none => []) ++
    (match o2.home with | some hm => [⟨hm.1, hm.2, .pref o1 o2 L⟩] | none => [])

/-- The instructions of a list of obligations, in their order. -/
def instrs (obs : List Oblig) : List Instr := obs.flatMap obInstrs

/-- The base task of a side at the position `𝔭 = (u_0, v_0)`: `u_0` for `tl`, `v_0` for `hd`. -/
def baseTask (p : Fin K.n × Fin K.n) : Side → Fin K.n
  | .tl => p.1
  | .hd => p.2

/-- **The route** of an instruction of side `s` and level `j` from the position `𝔭` at `𝔯`,
computed from the array fields of `enc:paths` (i): the base task `x`; then, for `1 ≤ j ≤ h̄`, the
array target `a^s_j(x)`; for `j > h̄`, the junction `w = a^s_h̄(x)` and the target `b^s_j(w)`. A
repeated task (no link) is dropped; a null target ends the route with `none`. -/
def route (r : ORec K P) (p : Fin K.n × Fin K.n) (s : Side) (j : ℕ) : Option (List (Fin K.n)) :=
  let x := baseTask p s
  let dedup : List (Fin K.n) → List (Fin K.n) := fun l => l.destutter (· ≠ ·)
  if j = 0 then some [x]
  else if j ≤ P.hbar then (pathFrom r s 0 x j).map fun a => dedup [x, a]
  else (pathFrom r s 0 x P.hbar).bind fun w =>
    (pathFrom r s P.hbar w (j - P.hbar)).map fun b' => dedup [x, w, b']

end Routing

/-- **enc:paths (iii)** (without the bit count). Tier **M**.

Paper: "Let the array fields be as in (i), and let `𝔮` be a transcript of `P_𝔭`, `𝔭 = (u_0, v_0)`,
whose scalar reads at homes are correct. Then every instruction of `𝔮` of side `tl` and level `j`
has a non-null home `tl_j(u_0)`, and the routing delivers it there over at most three links [...];
likewise for side `hd` and `hd_j(v_0)`. Given the array fields and the transcripts, exactly one
value of the instruction lists passes (L5)."

Formal: for every `KeyData` with `Good`, parameters with `Pos`, exterior branch, `𝔯 ∈ 𝓡_𝔟`,
position `𝔭 ∈ G_0^𝔟` and transcript `t` of `P_𝔭` (replay defined) whose scalar reads are correct
(`evalS` gives the claimed value): every instruction of side `s` and level `j` has a non-null home
`homeTask r 𝔭 (s, j) = some y`, and its route is defined, ends at `y` and visits at most three
tasks (the base link from the position cell, then at most two links). A transcript gives at most `9 c_0 (h+1)` instructions (`c_0 = 10`).
Deviations: the uniqueness of the instruction lists under (L5) (a statement about the local
system) is not stated. -/
def RoutingM : Prop :=
  ∀ (K : KeyData) (P : GParams), K.Good → P.Pos → ∀ b ∈ extBranches K P, ∀ r ∈ recs (P := P) b,
    ∀ p ∈ G0 P b, ∀ t obs bits, replay P K (checkProg P) t = some (obs, bits) →
      (∀ hm d v, Oblig.sread hm d v ∈ obs → evalS r p hm d = some v) →
      (∀ ins ∈ instrs obs, ∃ y, homeTask r p (ins.side, ins.lvl) = some y ∧
        ∃ l, route r p ins.side ins.lvl = some l ∧ l.getLast? = some y ∧ l.length ≤ 3) ∧
      (instrs obs).length ≤ 9 * 10 * (P.h + 1)

end

end G

end PaperII.Batch8
