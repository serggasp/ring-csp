/-
Paper II (`../paper/main.tex`, Appendix A, Part G, lines 9072-9125, 9226-9646 of the
working tree of 2026-12-29): draft statements of batch 8, part h: outer data, candidates of bounded
format and kept outer indices of `ℒ_{𝔟,F,𝔛}` and of the trial systems, `enc:payload`,
`enc:bijection`, `enc:parameters`, and **the explicit reduction of Part G** with
`enc:reduction` against the frozen interface `Batch5.Enc.GenSpec`.

Statements only. Tier **M** unless marked **R**. Nothing here depends on `TandonHyp`.

| Label | Statements | Tier |
|---|---|---|
| outer indices (paragraph before `tab:enc-G`) | `G.AdmG`, `G.admSetM`, `G.admSetT`, `G.candSetG`, `G.KeptG`, `G.KeptTr`, `G.Qo`, `G.Qtr` (definitions) | – |
| enc:payload | `G.EncPayloadGM` | M |
| enc:bijection | `G.EncBijectionGM` | M |
| enc:parameters | `G.EncParametersGM` | M |
| proof of enc:reduction (classes) | `G.ProofClassesGM` | M |
| enc:reduction (explicit reduction) | `G.decG`, `G.redG` (definitions); `G.EncReductionExplicit` | R |

Modelling choices and deviations.
1. *Caps per block.* `W_G` of the admissibility conditions is `WGof ℒ`, the largest number of links
   sent or received, and of payload bits sent or received, by one cell in a locally valid term (an
   explicit number); `enc:payload` says that it is at most `2^{cλ³}`. Every locally valid term meets
   the caps by definition; the paper fixes `W_G = 2^{c_W λ³}` instead.
2. *Bits of a local value* are read as `⌈log₂ m_δ⌉`, with `m_δ` the number of values of `X_δ` that
   pass the checks of `δ` for some received payloads (the width of a fixed code of the domain).
   The types `X_δ` themselves are larger than the paper's domains (a row cell holds any set of
   positions, a slot any list, copies and certificates), and the domains are imposed by the checks:
   the pointer, list, copy, certificate and entry domains by `CoreChk`, `Y_ς ⊆ ς` by `rowChk`; the
   vertex values (`VValG`), transcripts and instruction lists are bounded by their types.
3. *Totals of `tab:enc-G-links`* are written with the explicit widths of Batch 8g: the record
   payload of level `i` is at most four tasks in balls of radius `3·4^i`; the constant `c_id` is
   `cidG`, the least constant with `|name| ≤ c_id λ m` for every relative name of a vertex of mass
   `m`; `r_0^G = 3(⌈log₂(D+1)⌉ + 4) + 2⌈log₂(D+1)⌉` (records without names and codes); the names
   in records count three times (`3c_id λ m_tot`, modelling choice 4 of Batch 8f); `I_max =
   q_max I_0 + 2b_pf` with `I_0` the largest instruction header of one transcript and `w_max` the
   largest prefix width of a transcript; `B_arr` with the entry bound `2λ4^j + 1`. The counts per
   type of the table (`record_{i,ρ}`, `edge_i`, `edge_perm`, `array_{s,j}`, `junction_s`) are caps
   per type (`tcG`), as in the proof of `enc:parameters` ("a type `(i,ρ)` has at most `C_i`
   links"); the record total of the kind is `Σ_i C_i`, as in the proof of `enc:bijection` (at most
   `2(i+1)(t_i+2)` record links per task of `V_i(𝔯)`, over all `ρ`).
4. *Subtotals* lie in `[0, |cells| · max add]` (the paper: absolute value `(N+μ')^{O(1)}`).
5. *Outer indices* do not depend on the class and the case; the class and the case enter through
   `KeptG`. The case is a pair `(σ, E)` of integers with `σ = ±1`.
6. *Reduction.* As in Batch 7: on the canonical version of the input; `n_0 = 0 ∧ μ' = 0` gives
   `K = 1` and no branch; `N < N_*` one branch with `H^out = K = μ' + ⌈N_* log₂(N_*^C+2)⌉` and the
   one pair of *Small `N`*; an undefined normal form or an empty domain gives no branch. The rows
   `𝒮_𝔟` are `rowsOf 𝔟` (Batch 8b, defined by the trial counts); the trial systems serve the time
   bound only and are not part of `GenSpec`. `K` is the largest `K_G` over the branches (at least
   `1`). The cases are `σ = ±1`, `-Y_max ≤ E ≤ E_G`; the classes `F = 0, …, D V_max`.
7. *Naming.* The bijection is stated with `NfinNu nuPot` (Batch 8f), the naming that the checks
   compute.
8. No bridge to `Batch7.PF.Lsys` is stated: on the fixed graph the two systems differ in cells
   (task cells hold several vertices), which the bijections of both batches make irrelevant.
-/
import PaperII.Spec.Batch8g

namespace PaperII.Batch8

namespace G

open Finset RingCSPSpec PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6

open Classical

noncomputable section

/-! ## Generic: loads, payload maxima, admissible outer data -/

section Generic

variable {nU : ℕ} (L : Loc.LocalSystem nU)

/-- The length of the payload of `ψ` in the term `t` (`0` if none). -/
def plen (t : L.Term) (ψ : L.Link) : ℕ := ((L.pay ψ (t (L.snd ψ))).map List.length).getD 0

/-- The links sent by `δ` in `t`. -/
def sentSet (t : L.Term) (δ : L.Cell) : Finset L.Link :=
  univ.filter fun ψ => L.snd ψ = δ ∧ (L.pay ψ (t (L.snd ψ))).isSome

/-- The links received by `δ` in `t`. -/
def recvSet (t : L.Term) (δ : L.Cell) : Finset L.Link :=
  univ.filter fun ψ => L.rcv ψ = δ ∧ (L.pay ψ (t (L.snd ψ))).isSome

/-- The load of a cell: the largest of the numbers of links it sends and receives and of the
payload bits it sends and receives. -/
def cellLoad (t : L.Term) (δ : L.Cell) : ℕ :=
  max (max (sentSet L t δ).card (recvSet L t δ).card)
    (max (∑ ψ ∈ sentSet L t δ, plen L t ψ) (∑ ψ ∈ recvSet L t δ, plen L t ψ))

/-- `W_G` of a local system: the largest load of a cell in a locally valid term. -/
def WGof : ℕ := ((univ : Finset L.Term).filter L.Valid).sup fun t => univ.sup (cellLoad L t)

/-- The largest payload of a type. -/
def maxPayOf (ϑ : L.Ty) : ℕ :=
  (univ : Finset (Σ ψ : L.Link, L.X (L.snd ψ))).sup fun q =>
    if L.ty q.1 = ϑ then ((L.pay q.1 q.2).map List.length).getD 0 else 0

/-- The number of cells of a block. -/
def blkSizeOf (g : Fin L.J) : ℕ := (univ.filter fun δ => L.blk δ = g).card

/-- The bound on subtotals: the number of cells times the largest additive quantity. -/
def subBOf : ℕ :=
  Fintype.card L.Cell * (univ : Finset (Σ δ : L.Cell, L.X δ)).sup fun q =>
    univ.sup fun i => (L.add q.1 q.2 i).toNat

/-- **Admissible outer data** (paragraph before `tab:enc-G`), for a kind map `kd` with totals
`cT`, `lT`, assembly weights `aw` (`2^k` on *assembly*`_k`) and the bound `aB`: subtotals in
`[0, subBOf]`; per channel, the count at most the number of its potential links and the length at
most the count times the largest payload of its type; the caps per block (`W_G |Ξ_g|` on the
counts and on the lengths from, and into, every block); the totals per kind; the counts of every
type `ϑ` at most `tc ϑ` (the counts per type of `tab:enc-G-links`); and `Σ_k 2^k cnt_k ≤ aB`. -/
def AdmG (kd : L.Ty → Fin 8) (cT lT : Fin 8 → ℕ) (tc : L.Ty → ℕ) (aw : L.Ty → ℕ) (aB : ℕ)
    (o : L.OuterData) : Prop :=
  (∀ g i, 0 ≤ o.sub g i ∧ o.sub g i ≤ subBOf L) ∧
  (∀ γ : L.Chan, o.cnt γ ≤ (L.potLinks γ).card ∧ o.len γ ≤ o.cnt γ * maxPayOf L γ.1.2.2) ∧
  (∀ g : Fin L.J,
    ∑ γ ∈ univ.filter (fun γ : L.Chan => γ.1.1 = g), o.cnt γ ≤ WGof L * blkSizeOf L g ∧
    ∑ γ ∈ univ.filter (fun γ : L.Chan => γ.1.1 = g), o.len γ ≤ WGof L * blkSizeOf L g ∧
    ∑ γ ∈ univ.filter (fun γ : L.Chan => γ.1.2.1 = g), o.cnt γ ≤ WGof L * blkSizeOf L g ∧
    ∑ γ ∈ univ.filter (fun γ : L.Chan => γ.1.2.1 = g), o.len γ ≤ WGof L * blkSizeOf L g) ∧
  (∀ κ : Fin 8, ∑ γ ∈ univ.filter (fun γ : L.Chan => kd γ.1.2.2 = κ), o.cnt γ ≤ cT κ ∧
    ∑ γ ∈ univ.filter (fun γ : L.Chan => kd γ.1.2.2 = κ), o.len γ ≤ lT κ) ∧
  (∀ ϑ : L.Ty, ∑ γ ∈ univ.filter (fun γ : L.Chan => γ.1.2.2 = ϑ), o.cnt γ ≤ tc ϑ) ∧
  ∑ γ : L.Chan, aw γ.1.2.2 * o.cnt γ ≤ aB

/-- The admissible outer data, a finite set. -/
def admSetOf (kd : L.Ty → Fin 8) (cT lT : Fin 8 → ℕ) (tc : L.Ty → ℕ) (aw : L.Ty → ℕ) (aB : ℕ) :
    Finset L.OuterData :=
  ((univ : Finset ((Fin L.J → Fin L.k → Fin (subBOf L + 1)) ×
      (L.Chan → Fin (∑ κ, cT κ + 1)) × (L.Chan → Fin (∑ κ, lT κ + 1)))).image
    fun t => (⟨fun g i => ((t.1 g i : ℕ) : ℤ), fun γ => t.2.1 γ, fun γ => t.2.2 γ⟩ : L.OuterData)).filter
    (AdmG L kd cT lT tc aw aB)

end Generic

/-! ## The totals of `tab:enc-G-links` -/

section Totals

variable (x : RedInput) (C : ℕ) (b : ExtBranch (keyData x C))

/-- `𝔡 = ⌊log₂ B_e⌋ + 1` (`ℓ_0 = 1`). -/
def ddG : ℕ := Asm.dd 1 (params x).Be

/-- `c_id`: the least constant with `|relName z w| ≤ c_id λ m(w)` for all potential vertices. -/
def cidG : ℕ :=
  (univ : Finset (PV x C b × PV x C b)).sup fun zw =>
    let d := max 1 ((params x).lam * pMass zw.2)
    ((relName zw.1 zw.2).length + d - 1) / d

/-- `r_0^G`: a record without names and codes. -/
def r0G : ℕ := 3 * (dBG x C + 4) + 2 * dBG x C

/-- The largest record payload of level `i`: four tasks in balls of radius `3·4^i`. -/
def recPayMax (i : ℕ) : ℕ := 4 * (univ : Finset (Fin (keyData x C).n)).sup fun u => bW b (3 * 4 ^ i) u

/-- `I_0`: the largest total of instruction headers (instruction words without codes) of one
transcript. -/
def I0G : ℕ :=
  (trCodeSet x C).sup fun pc => ((insOf (x := x) (C := C) pc).map fun ins =>
    (Batch7.RedF.listCode ([sideN ins.1.side, ins.1.lvl] ++ serOb ins.1.ob)).length + 1).sum

/-- `w_max`: the largest width of a prefix test of a transcript. -/
def wmaxG : ℕ := (trSet x C).sup fun t => ((prefLs x C t).max?).getD 0


/-- `b_tr = 2R_tr + M_tr(3λ_ν^G + 1)`. -/
def btrG (nm : Nums) : ℕ := 2 * nm.Rtr + Mtr (keyData x C) (params x) * (3 * lamNu (keyData x C) (params x) + 1)

/-- `b_pf = 2R_pf + 3q_max c_tr λ + M_pf` (`enc:eq-bpf`), with `c_tr = ctrG`: the bound of
`FinalSumM` (ii) on the prefix codes of one term. -/
def bpfG (nm : Nums) : ℕ := 2 * nm.Rpf + 3 * nm.qmax * ctrG x C * (params x).lam + nm.Mpf

/-- `I_max = q_max I_0 + 2b_pf`. -/
def ImaxG (nm : Nums) : ℕ := nm.qmax * I0G x C + 2 * bpfG x C nm

/-- `B_arr = 2n Σ_{1≤j≤h̄}(2λ4^j + 1) + 2⌊n/P_h̄⌋ Σ_{1≤j≤h}(2λ4^j + 1)`. -/
def BarrG : ℕ :=
  2 * (keyData x C).n * ∑ j ∈ Icc 1 (params x).hbar, (2 * (params x).lam * 4 ^ j + 1) +
    2 * nP (keyData x C) (params x) (params x).hbar * ∑ j ∈ Icc 1 (params x).h, (2 * (params x).lam * 4 ^ j + 1)

/-- The total counts per kind of `ℒ_{𝔟,F,𝔛}` (`tab:enc-G-links`, numbers `nm`). -/
def cTm (nm : Nums) : Fin 8 → ℕ
  | 0 => ∑ i ∈ range (params x).h, 2 * (i + 1) * ((params x).t i + 2) * nP (keyData x C) (params x) i
  | 1 => mRet (keyData x C) (params x) + (keyData x C).r' + (keyData x C).n - 1
  | 2 => (keyData x C).n
  | 3 => (keyData x C).r'
  | 4 => Vmax (keyData x C) (params x)
  | 5 => nm.Ymax
  | 6 => 2 * nm.qmax
  | 7 => 2 * ((params x).hbar * (keyData x C).n +
      ((params x).h - (params x).hbar) * nP (keyData x C) (params x) (params x).hbar + (keyData x C).n)

/-- The total lengths per kind of `ℒ_{𝔟,F,𝔛}`. -/
def lTm (nm : Nums) : Fin 8 → ℕ
  | 0 => ∑ i ∈ range (params x).h,
      2 * (i + 1) * ((params x).t i + 2) * nP (keyData x C) (params x) i * recPayMax x C b i
  | 1 => (mRet (keyData x C) (params x) + (keyData x C).r' + (keyData x C).n) * (dBG x C + 2) + btrG x C nm
  | 2 => cidG x C b * (params x).lam * mHost (keyData x C) (params x)
  | 3 => 2 * (keyData x C).r'
  | 4 => (ddG x + 1) * (Vmax (keyData x C) (params x) * (r0G x C + 3) +
      3 * cidG x C b * (params x).lam * mTot (keyData x C) (params x) + 2 * btrG x C nm)
  | 5 => 0
  | 6 => ImaxG x C nm
  | 7 => 2 * ImaxG x C nm + BarrG x C

/-- The counts per type of `tab:enc-G-links` (numbers `nm`): `2(i+1)(t_i+2)⌊n/P_i⌋` on
*record*`_{i,ρ}` (tags `0`-`3`, `i < h`), `(2t_i+2)⌊n/P_i⌋` on *edge*`_i` (`i < h`), `r' + n - 1`
on *edge*`_perm`, `n` on *array*`_{s,j}` with `j ≤ h̄` and on *junction*`_s`, `⌊n/P_h̄⌋` on
*array*`_{s,j}` with `j > h̄`; on the other types (whose kinds have one type per side, or whose
count the table gives for all types together) the total of the kind. -/
def tcG (nm : Nums) (ϑ : TyG x) : ℕ :=
  let i := (ϑ.2 : ℕ)
  if (ϑ.1 : ℕ) < 4 ∧ i < (params x).h then
    2 * (i + 1) * ((params x).t i + 2) * nP (keyData x C) (params x) i
  else if (ϑ.1 : ℕ) = 4 ∧ i < (params x).h then
    (2 * (params x).t i + 2) * nP (keyData x C) (params x) i
  else if (ϑ.1 : ℕ) = 5 then (keyData x C).r' + (keyData x C).n - 1
  else if (ϑ.1 : ℕ) = 11 then
    (if i / 2 ≤ (params x).hbar then (keyData x C).n else nP (keyData x C) (params x) (params x).hbar)
  else if (ϑ.1 : ℕ) = 12 then (keyData x C).n
  else cTm x C nm (kindT ϑ)

/-- The total counts per kind of the trial system (numbers `nm` at `μ' = 0`). -/
def cTt (nm : Nums) : Fin 8 → ℕ := fun κ =>
  if (κ : ℕ) = 0 ∨ 5 ≤ (κ : ℕ) then cTm x C nm κ else 0

/-- The total lengths per kind of the trial system. -/
def lTt (nm : Nums) : Fin 8 → ℕ := fun κ =>
  if (κ : ℕ) = 0 ∨ 5 ≤ (κ : ℕ) then lTm x C b nm κ else 0

/-- The assembly weights: `2^k` on *assembly*`_k`, `0` on other types. -/
def awG (ϑ : TyG x) : ℕ := if (ϑ.1 : ℕ) = 8 then 2 ^ (ϑ.2 : ℕ) else 0

end Totals

/-! ## Candidates of bounded format, outer indices, kept outer indices -/

section Outer

variable {x : RedInput} {C : ℕ}

variable (x) in
/-- The bound `max{B_e, 4^h}` on host masses. -/
def massB : ℕ := max (params x).Be (4 ^ (params x).h)

variable (x C) in
/-- Raw candidates over `V^pot(𝔟)`: hosts, masses, flags, cut edges (weight, rank, endpoints,
endpoint hosts), compressed edges (host, ends, weight, rank), statuses per vertex and digit. -/
abbrev RawCandG (b : ExtBranch (keyData x C)) :=
  Finset (PV x C b) × (PV x C b → Fin (massB x + 1)) × (PV x C b → Bool) ×
  Finset (Fin (DG x C + 2) × Fin (nPV x C b) × PV x C b × PV x C b × PV x C b × PV x C b) ×
  Finset (PV x C b × PV x C b × PV x C b × Fin (DG x C + 2) × Fin (nPV x C b)) ×
  (PV x C b → Fin (DG x C) → Fin 4)

/-- The candidate of a raw candidate, normalised as in `Batch7.PF.toCand`. -/
def toCandG {b : ExtBranch (keyData x C)} (r : RawCandG x C b) : Expo.Cand (nPV x C b) :=
  let cuts : Finset (Expo.CutRec (nPV x C b)) := r.2.2.2.1.image fun c =>
    ⟨toLex ((c.1 : ℕ), (c.2.1 : ℕ)), c.2.2.1, c.2.2.2.1, c.2.2.2.2.1, c.2.2.2.2.2⟩
  let terms := cuts.image Expo.CutRec.u ∪ cuts.image Expo.CutRec.v
  { hosts := r.1
    hmass := fun h => if h ∈ r.1 then r.2.1 h else 0
    exposed := fun h => decide (h ∈ r.1) && r.2.2.1 h
    cuts := cuts
    comps := r.2.2.2.2.1.image fun c =>
      ⟨c.1, c.2.1, c.2.2.1, toLex ((c.2.2.2.1 : ℕ), (c.2.2.2.2 : ℕ))⟩
    status := fun t j => if h : t ∈ terms ∧ 1 ≤ j ∧ j ≤ DG x C then
      Batch7.PF.st4 (r.2.2.2.2.2 t ⟨j - 1, by omega⟩) else .none }

/-- A candidate over `V^pot(𝔟)` is **of bounded format**: at most `8m_tot/B_e + 1` hosts, one cut
edge fewer than hosts, cut and compressed edges listed once each as `u < v`, every compressed edge
hosted by a host with one label per (host, ends), and the compressed tree of every host a tree with
at most `2t - 1` vertices on its `t ≥ 1` terminals (empty for `t = 0`); host masses at most
`max{B_e, 4^h}` and potential hosts and terminals hold by the format. -/
def BoundedFmtG {b : ExtBranch (keyData x C)} (X : Expo.Cand (nPV x C b)) : Prop :=
  X.hosts.card * (params x).Be ≤ 8 * mTot (keyData x C) (params x) + (params x).Be ∧
  X.cuts.card + 1 = X.hosts.card ∧
  (∀ cr ∈ X.cuts, cr.u < cr.v) ∧
  (∀ cr ∈ X.comps, cr.host ∈ X.hosts ∧ cr.u < cr.v) ∧
  (∀ cr ∈ X.comps, ∀ cr' ∈ X.comps, cr.host = cr'.host → cr.u = cr'.u → cr.v = cr'.v → cr = cr') ∧
  ∀ h ∈ X.hosts,
    let Tm := termsAtN X h
    let E := X.comps.filter fun cr => cr.host = h
    let V := Tm ∪ E.image Expo.CompRec.u ∪ E.image Expo.CompRec.v
    (Tm = ∅ → E = ∅) ∧
    (Tm.Nonempty → Asm.IsTreeOn (SimpleGraph.fromRel fun a c => ∃ cr ∈ E, cr.u = a ∧ cr.v = c) V ∧
      V.card ≤ 2 * Tm.card - 1)

variable (x C) in
/-- The candidates of bounded format over `V^pot(𝔟)`, a finite set. -/
def candSetG (b : ExtBranch (keyData x C)) : Finset (Expo.Cand (nPV x C b)) :=
  ((univ : Finset (RawCandG x C b)).image toCandG).filter BoundedFmtG

variable (x C) in
/-- The numbers of `𝔟` for `μ'` (with `c_tr = ctrG`). -/
def numsG (b : ExtBranch (keyData x C)) (μ' : ℕ) : Nums := nums (P := params x) (ctrG x C) b μ'

variable (x C) in
/-- The admissible outer data of `ℒ_{𝔟,F,𝔛}` (rows `𝒮_𝔟`, numbers of `μ'`). -/
def admSetM (b : ExtBranch (keyData x C)) (X : Expo.Cand (nPV x C b)) :
    Finset (Lsys b (rowsOf (P := params x) b) X).OuterData :=
  admSetOf (Lsys b (rowsOf (P := params x) b) X) kindT (cTm x C (numsG x C b x.μ'))
    (lTm x C b (numsG x C b x.μ')) (tcG x C (numsG x C b x.μ')) (awG x)
    (4 * ddG x * mTot (keyData x C) (params x))

variable (x C) in
/-- The admissible outer data of the trial system for the rows `S` (numbers at `μ' = 0`). -/
def admSetT (b : ExtBranch (keyData x C)) (S : List (Row (keyData x C))) : Finset (Ltr b S).OuterData :=
  admSetOf (Ltr b S) kindT (cTt x C (numsG x C b 0)) (lTt x C b (numsG x C b 0))
    (tcG x C (numsG x C b 0)) (awG x) 0

variable (x C) in
/-- Outer indices `o = (𝔛, o')` of `ℒ_{𝔟,F,𝔛}`. -/
abbrev OuterIdxG (b : ExtBranch (keyData x C)) :=
  Σ X : Expo.Cand (nPV x C b), (Lsys b (rowsOf (P := params x) b) X).OuterData

variable (x C) in
/-- **The outer indices of `𝔟`** (of every class and case): a candidate of bounded format and
admissible outer data. -/
def outerSetG (b : ExtBranch (keyData x C)) : Finset (OuterIdxG x C b) :=
  (candSetG x C b).sigma (admSetM x C b)

/-- The total over the blocks of coordinate `i` of the subtotals. -/
def subTotG {b : ExtBranch (keyData x C)} (o : OuterIdxG x C b) (i : Fin 11) : ℤ :=
  ∑ g : Fin (JG x), o.2.sub g i

/-- The sign of a parity. -/
def sgnPar (z : ℤ) : ℤ := if z % 2 = 0 then 1 else -1

variable (x C) in
/-- **A kept outer index** for the class `(𝔟, F)` and the case `(σ, E)`: `𝔛` passes (E); (K1)
total tree grade at most `R_tr`; (K2) `Σ|Y_ς| ≤ Y_max`; (K3) total prefix grade at most `R_pf`;
fewer than `k_*` marks; `E` the total tree and prefix exponents minus `Σ(|Y_ς| - 1)_+`; `σ = (-1)^e`
with `e` the number of marks plus `Σ|Y_ς|` plus the numbers of negative tree and prefix codes;
total local free count `F - F_ext(𝔛)`. -/
def KeptG (b : ExtBranch (keyData x C)) (F : ℕ) (σE : ℤ × ℤ) (o : OuterIdxG x C b) : Prop :=
  let nm := numsG x C b x.μ'
  o.1.E (params x).Be (DG x C) ∧ subTotG o 0 ≤ nm.Rtr ∧ subTotG o 8 ≤ nm.Ymax ∧
  subTotG o 5 ≤ nm.Rpf ∧ subTotG o 4 < (params x).kstar ∧
  σE.2 = subTotG o 1 + subTotG o 6 - subTotG o 9 ∧
  σE.1 = sgnPar (subTotG o 4 + subTotG o 8 + subTotG o 2 + subTotG o 7) ∧
  subTotG o 3 = (F : ℤ) - o.1.Fext (DG x C)

variable (x C) in
/-- **A kept trial outer index** for the rows `S` and the case `(σ, E)`: the trial caps
(`Σ|Y_ς| ≤ H_𝔟 + |S|`, total prefix grade at most `R^0_pf`), exactly `k_*` marks, `E` the total
prefix exponent minus `Σ(|Y_ς| - 1)_+`, `σ = (-1)^e` with `e = Σ|Y_ς|` plus the number of negative
prefix codes. -/
def KeptTr (b : ExtBranch (keyData x C)) (S : List (Row (keyData x C))) (σE : ℤ × ℤ)
    (o : (Ltr b S).OuterData) : Prop :=
  let t : Fin 11 → ℤ := fun i => ∑ g : Fin (JG x), o.sub g i
  t 8 ≤ Hb (P := params x) b + S.length ∧ t 5 ≤ (numsG x C b 0).Rpf ∧ t 4 = (params x).kstar ∧
  σE.2 = t 6 - t 9 ∧ σE.1 = sgnPar (t 8 + t 7)

/-- `𝒬_o = 𝒬_{o'}(ℒ_{𝔟,F,𝔛})`. -/
def Qo {b : ExtBranch (keyData x C)} (o : OuterIdxG x C b) : YInst :=
  (Lsys b (rowsOf (P := params x) b) o.1).inst o.2

/-- `𝒬^tr_o`. -/
def Qtr {b : ExtBranch (keyData x C)} {S : List (Row (keyData x C))} (o : (Ltr b S).OuterData) :
    YInst := (Ltr b S).inst o

/-- `Z(𝒬)` of an instance without variables `y_u`. -/
def Z0 (Q : YInst) : ℤ := Q.ZA (k := 0) fun _ => 1

end Outer

/-! ## enc:payload, enc:bijection, enc:parameters -/

/-- **enc:payload** (payload cap). Tier **M**.

Paper: "There is a constant `c_W` such that, with `W_G = 2^{c_W λ³} = N^{o(1)}`, for every outer
index every local value of every cell has at most `W_G` bits, and in every locally valid term every
cell sends and receives at most `W_G` links, each with a payload of at most `W_G` bits, and the
payloads that a cell sends, and those that it receives, have at most `W_G` bits in all. The same
holds for the trial systems."

Formal: for every `B, C ≥ 1` a constant `c` such that for reduction inputs with `Hyp B C` and
`NF.Defined x`, every exterior branch, every candidate of bounded format and every list of rows with
`RowHyp` (for the trial system): `⌈log₂ m_δ⌉ ≤ W` with `m_δ` the number of values of `X_δ` that pass the
check of `δ` for some received payloads, every payload of every link at every value of
its sender has at most `W` bits, and `WGof ℒ ≤ W` (loads of locally valid terms), for
`W = 2^{cλ³}`, `λ = λ(N)` of `params x`. Deviations: modelling choices 1 and 2 of the header. -/
def EncPayloadGM : Prop :=
  ∀ B C : ℕ, 1 ≤ B → 1 ≤ C → ∃ c : ℝ, 0 < c ∧ ∀ x : RedInput, x.Hyp B C → NF.Defined x →
    let W : ℝ := (2 : ℝ) ^ (c * ((params x).lam : ℝ) ^ 3)
    ∀ b ∈ extBranches (keyData x C) (params x),
      (∀ X ∈ candSetG x C b,
        let L := Lsys b (rowsOf (P := params x) b) X
        (∀ δ, (Nat.clog 2 ((univ : Finset (L.X δ)).filter fun z => ∃ rc, L.chk δ z rc = true).card : ℝ)
          ≤ W) ∧
        (∀ (ψ : L.Link) (z : L.X (L.snd ψ)), (((L.pay ψ z).map List.length).getD 0 : ℝ) ≤ W) ∧
        (WGof L : ℝ) ≤ W) ∧
      ∀ S : List (Row (keyData x C)), RowHyp (P := params x) b S →
        let L := Ltr b S
        (∀ δ, (Nat.clog 2 ((univ : Finset (L.X δ)).filter fun z => ∃ rc, L.chk δ z rc = true).card : ℝ)
          ≤ W) ∧
        (∀ (ψ : L.Link) (z : L.X (L.snd ψ)), (((L.pay ψ z).map List.length).getD 0 : ℝ) ≤ W) ∧
        (WGof L : ℝ) ≤ W

/-- **enc:bijection** (bijection). Tier **M**.

Paper: "For every class `(𝔟,F)`, case `(σ,E)` and `A : {0,1}^U → ℤ_{≥0}`, `N_{σ,E}(A) = Σ_o Z(𝒬_o^A)`
over the kept outer indices `o` of that class and case, where `𝒬_o = 𝒬_{o'}(ℒ_{𝔟,F,𝔛})`; each
summand is a nonnegative integer. Likewise, for every set `𝒮` of rows as in enc:trial-sum,
`N^tr_{σ,E} = Σ_o Z(𝒬^tr_o)` over the kept outer indices of the trial system."

Formal: for reduction inputs with `Hyp B C` and `NF.Defined x`, every exterior branch, the numbers
`numsG x C 𝔟 μ'` (resp. `μ' = 0`), every `F`, case `(σ, E)` and `A` with values in `ℕ`: the count
`NfinNu 𝔟 nuPot` of valid final terms (Batch 8f, the naming that the checks compute) is the sum
over the kept outer indices, every summand is nonnegative; and for every list of rows with
`RowHyp`, `Ntr` (with `R^0_pf`) is the sum of `Z(𝒬^tr_o)` over the kept trial outer indices.
Deviations: modelling choice 7 of the header. -/
def EncBijectionGM : Prop :=
  ∀ (B C : ℕ) (x : RedInput), x.Hyp B C → NF.Defined x →
    ∀ b ∈ extBranches (keyData x C) (params x),
      (∀ (F : ℕ) (σE : ℤ × ℤ) (A : (Fin x.U.card → Bool) → ℕ),
        (NfinNu b (nuPot x C b) (numsG x C b x.μ') F A σE : ℤ) =
          ∑ o ∈ (outerSetG x C b).filter (KeptG x C b F σE), (Qo o).ZA A ∧
        ∀ o ∈ outerSetG x C b, 0 ≤ (Qo o).ZA A) ∧
      ∀ S : List (Row (keyData x C)), RowHyp (P := params x) b S → ∀ σE : ℤ × ℤ,
        (Ntr (P := params x) b S (numsG x C b 0).Rpf σE : ℤ) =
          ∑ o ∈ (admSetT x C b S).filter (KeptTr x C b S σE), Z0 (Qtr o)

/-- **enc:parameters** (parameters). Tier **M**.

Paper: "Every `𝒬_o` of enc:bijection, read over `ℤ/2^Kℤ` with `K = K_G` (`K = K^0_G` for trial
instances), is an instance as in lem:network with `s = O(Nλ²+λμ')` (`s = O(Nλ²)` for trial
instances), maximum scope size `d` and entry exponent `β` at most `N^{3/4}W_Gℓ^{O(1)} =
N^{3/4+o(1)}`, `p = (n_0+μ')^{O(1)}`, and the scopes as in (R2). The outer indices of a class and
case take `O(N/ℓ + N^{1/2}λ log(N+μ'))` bits."

Formal: for every `B, C ≥ 1` a constant `c` such that for reduction inputs with `Hyp B C`,
`NF.Defined x`, every exterior branch: every kept `𝒬_o` has its `y_u`, the scopes of (R2), at most
`c(Nλ²+λμ'+1)` variables, scopes of at most `c(N+1)^{3/4}2^{cλ³}(ℓ+1)^c` variables and at most
`c(n_0+μ'+1)^c` constraints; the same for the kept trial instances of every list of rows with
`RowHyp` (no `y_u`, `c(Nλ²+1)` variables); and the outer indices of `𝔟` (and the trial outer
indices) number at most `2^{c(N/ℓ + N^{1/2}λ log₂(N+μ'+2) + 1)}`. The entry exponent `β` (time)
is part of the T statement `EncReductionT` (batch 5). -/
def EncParametersGM : Prop :=
  ∀ B C : ℕ, 1 ≤ B → 1 ≤ C → ∃ c : ℝ, 0 < c ∧ ∀ x : RedInput, x.Hyp B C → NF.Defined x →
    let N : ℝ := x.Ngen
    let lm : ℝ := x.lamR
    let scB : ℝ := c * (N + 1) ^ ((3 : ℝ) / 4) * (2 : ℝ) ^ (c * lm ^ 3) * ((ell x.Ngen : ℝ) + 1) ^ c
    ∀ b ∈ extBranches (keyData x C) (params x),
      (∀ (F : ℕ) (σE : ℤ × ℤ), ∀ o ∈ outerSetG x C b, KeptG x C b F σE o →
        (Qo o).nY = x.U.card ∧ (Qo o).TwoScopes ∧
        ((Qo o).nX : ℝ) ≤ c * (N * lm ^ 2 + lm * x.μ' + 1) ∧
        (∀ cc ∈ (Qo o).cons, (cc.scope.card : ℝ) ≤ scB) ∧
        ((Qo o).cons.length : ℝ) ≤ c * ((x.I0.n0 : ℝ) + x.μ' + 1) ^ c) ∧
      ((outerSetG x C b).card : ℝ) ≤
        (2 : ℝ) ^ (c * (N / ell x.Ngen + Real.sqrt N * lm * Real.logb 2 (N + x.μ' + 2) + 1)) ∧
      ∀ S : List (Row (keyData x C)), RowHyp (P := params x) b S →
        (∀ σE : ℤ × ℤ, ∀ o ∈ admSetT x C b S, KeptTr x C b S σE o →
          (Qtr o).nY = 0 ∧ (Qtr o).TwoScopes ∧ ((Qtr o).nX : ℝ) ≤ c * (N * lm ^ 2 + 1) ∧
          (∀ cc ∈ (Qtr o).cons, (cc.scope.card : ℝ) ≤ scB) ∧
          ((Qtr o).cons.length : ℝ) ≤ c * ((x.I0.n0 : ℝ) + 1) ^ c) ∧
        ((admSetT x C b S).card : ℝ) ≤
          (2 : ℝ) ^ (c * (N / ell x.Ngen + Real.sqrt N * lm * Real.logb 2 (N + 2) + 1))

/-- **The classes of the proof of `enc:reduction`**: `F(𝔣,T) ≤ D V_max`. Tier **M**. -/
def ProofClassesGM : Prop :=
  ∀ (B C : ℕ) (x : RedInput), x.Hyp B C → NF.Defined x →
    ∀ b ∈ extBranches (keyData x C) (params x), ∀ r ∈ recs (P := params x) b,
      ∀ (𝔣 : (copyData x C b r).Fields) (T : Finset (Fin (copyData x C b r).M1)),
        CopyData.Fcount 𝔣 T ≤ (keyData x C).D * Vmax (keyData x C) (params x)

/-! ## The explicit reduction of Part G -/

namespace RedG

open Batch7.RedF

/-- An exterior branch as numbers: the number of choices, the choices `(v, κ)`, then for every
task `0` or `κ + 1`. -/
def serBranch {K : KeyData} (b : ExtBranch K) : List ℕ :=
  [b.1.length] ++ b.1.flatMap (fun c => [(c.1 : ℕ), (c.2 : ℕ)]) ++
    (List.finRange K.n).map fun v => (b.2 v).elim 0 fun κ => (κ : ℕ) + 1

/-- Outer data of `ℒ_{𝔟,F,𝔛}` as numbers: the subtotals per block and coordinate, then count and
length per channel (in a fixed order of the channels). -/
def serOuterG {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)} (o : OuterIdxG x C b) : List ℕ :=
  (List.finRange (JG x)).flatMap (fun g => (List.finRange 11).map fun i : Fin 11 => zig (o.2.sub g i)) ++
    (univ : Finset (Lsys b (rowsOf (P := params x) b) o.1).Chan).toList.flatMap fun γ =>
      [o.2.cnt γ, o.2.len γ]

/-- The descriptions output by the reduction of Part G: the instance of *Small `N`*, `𝒬_∅` (with
`k` variables `y_u`), and `𝒬_o` (by the input, the branch and the outer index). -/
inductive DescG (C : ℕ) where
  | small (x : RedInput)
  | empty (k : ℕ)
  | inst (x : RedInput) (b : ExtBranch (keyData x C)) (o : OuterIdxG x C b)

/-- **The description word** of a description. -/
def codeDG {C : ℕ} : DescG C → Word
  | .small x => Batch7.RedF.gamma 0 ++ listCode (serX x)
  | .empty k => Batch7.RedF.gamma 1 ++ Batch7.RedF.gamma k
  | .inst x b o => Batch7.RedF.gamma 2 ++ listCode (serX x) ++ listCode (serBranch b) ++
      listCode (serCand (DG x C) o.1) ++ listCode (serOuterG o)

/-- The descriptions that the reduction outputs: canonical inputs with a defined normal form,
exterior branches, outer indices of the branch. -/
def DescOKG (C : ℕ) : DescG C → Prop
  | .small x => x.I0.Canonical
  | .empty _ => True
  | .inst x b o => x.I0.Canonical ∧ NF.Defined x ∧ b ∈ extBranches (keyData x C) (params x) ∧
      o ∈ outerSetG x C b

/-- The instance of a description. -/
def buildG {C : ℕ} : DescG C → YInst
  | .small x => smallInst x
  | .empty k => NF.qEmpty k
  | .inst _ _ o => Qo o

/-- **The decoder** of the reduction of Part G: the instance of the description (among those the
reduction outputs) with the given word; `𝒬_∅` with no variable for other words. -/
def decG (_B C : ℕ) (w : Word) : YInst :=
  if h : ∃ d : DescG C, DescOKG C d ∧ codeDG d = w then buildG h.choose else NF.qEmpty 0

/-- `K = max(1, max_𝔟 K_G)` over the exterior branches. -/
def KGmax (x : RedInput) (C : ℕ) : ℕ :=
  max 1 ((extBranches (keyData x C) (params x)).sup fun b => (numsG x C b x.μ').KG)

/-- The pairs of the class `(𝔟, F)`: for every case `σ = ±1` (`s = true`: `σ = -1`),
`-Y_max ≤ E ≤ E_G`, and every outer index `o` of `𝔟` (in a fixed order), `(𝒬_o, σ2^{-E})` if `o` is
kept and `(𝒬_∅, 0)` otherwise. -/
def pairsG (x : RedInput) (C : ℕ) (b : ExtBranch (keyData x C)) (F : ℕ) : List (Word × ℚ) :=
  let nm := numsG x C b x.μ'
  [false, true].flatMap fun s => (List.range (nm.EG + nm.Ymax + 1)).flatMap fun e =>
    let E : ℤ := (e : ℤ) - nm.Ymax
    let σ : ℤ := if s then -1 else 1
    (outerSetG x C b).toList.map fun o =>
      if KeptG x C b F (σ, E) o then (codeDG (DescG.inst x b o), (σ : ℚ) * (2 : ℚ) ^ (-E))
      else (codeDG (C := C) (DescG.empty x.U.card), 0)

/-- **The explicit reduction of Part G** (proof of `enc:reduction`), for `B`, `C` and the constant
`N_*`, on the canonical version `x'` of the input: `K = 1` and no branch if `n_0 = 0` and `μ' = 0`;
if `N < N_*`, one branch with `H^out = K = μ' + ⌈N_* log₂(N_*^C+2)⌉` and the one pair of *Small
`N`*; otherwise, if the normal form is not defined or a domain is empty, `K = max_𝔟 K_G` and no
branch; otherwise `K = max_𝔟 K_G` and, for every exterior branch `𝔟` (in a fixed order),
`H^out_𝔟 = H'_𝔟` and the classes `F = 0, …, D V_max` with the pairs `pairsG`. -/
def redG (_B C Nstar : ℕ) (x : RedInput) : GenOut :=
  let x' := canonX x
  if x.I0.n0 = 0 ∧ x.μ' = 0 then ⟨1, []⟩
  else if x.Ngen < Nstar then
    ⟨Ksmall C Nstar x, [(Ksmall C Nstar x, [(0, [(codeDG (C := C) (DescG.small x'), 1)])])]⟩
  else if ¬ NF.Defined x' ∨ ∃ v, x'.I0.hi v < x'.I0.lo v then ⟨KGmax x' C, []⟩
  else ⟨KGmax x' C, (extBranches (keyData x' C) (params x')).toList.map fun b =>
    ((numsG x' C b x'.μ').H', (List.range ((keyData x' C).D * Vmax (keyData x' C) (params x') + 1)).map
      fun F => (F, pairsG x' C b F))⟩

/-- **`enc:reduction` for the explicit reduction of Part G** (proof of `enc:reduction`). Tier
**R**. For fixed `B, C ≥ 1` there is `N_0` such that for every `N_* ≥ N_0` the reduction
`redG B C N_*` with the decoder `decG B C` has the properties of `enc:reduction`
(`Batch5.Enc.GenSpec`): the identity `enc:eq-reduction`, `0 ≤ Z(𝒬^A) < 2^K`, dyadic coefficients,
(R1), (R2). The paper's `N_*` is "a constant depending only on `B` and `C`"; the statement says
that every large enough choice works. -/
def EncReductionExplicit : Prop :=
  ∀ B C : ℕ, 1 ≤ B → 1 ≤ C → ∃ N0 : ℕ, ∀ Nstar : ℕ, N0 ≤ Nstar →
    GenSpec B C (decG B C) (redG B C Nstar)

end RedG

end

end G

end PaperII.Batch8
