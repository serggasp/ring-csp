/-
Paper II (`../paper/main.tex`, Appendix A, Part G, lines 8742-8880 and 9046-9225 of
the working tree of 2026-12-29): draft statements of batch 8, part g: **the local system
`ℒ_{𝔟,F,𝔛}` of the general route and the trial system `ℒ^tr_{𝔟,𝒮}`** (paragraph *The local system
of the general route*, `tab:enc-G`, `tab:enc-G-links`, *Routing*, `enc:paths` (L1)-(L5), the
direct checks (D1)-(D7) of `tab:enc-record` read locally).

Definitions only (no statements). Nothing here depends on `TandonHyp`.

Both systems are `Batch6.Loc.LocalSystem`s over the cells `GCell x C 𝔟 |𝒮|` of `enc:def-blocks`
(Batch 8e), for a list `𝒮` of rows (the rows `𝒮_𝔟 = rowsOf 𝔟` for `ℒ_{𝔟,F,𝔛}`). The vertex part
(records, node words, views, (C1), (C2), (C5)-(C7)) is that of Batch 8f, over the potential vertices
`V^pot(𝔟)`, so that the graph `Γ(𝔟,𝔯)` is read from the records of the term.

Modelling choices and deviations (all checked against `tab:enc-G`, `tab:enc-G-links`).
1. *Pointers.* Order-record slots store tasks (`Batch8a.Slot`); a pointer is admissible only if it
   lies in its ball (`InDom` read locally), and every payload writes tasks relative to the sender
   (`tCode`: `0` for null, `1 +` the index in the sender's ball), as the paper's indices in balls;
   such payloads are decoded among null and the tasks of the ball (`InBall`).
   Record links use the ball of radius `3·4^i` of the issuer (the paper's `c'4^i`); array links
   the ball of radius `4^j` of the level of the entry they carry.
2. *Certificates* travel on one *record* link per step `j < i` and per role (`x_j` or `y_j`), from
   the issuer to the home of that task, carrying the four tasks of the step; the home of `x_j`
   checks the part of the generation step read on its slots (selection bit, list, threshold), the
   home of `y_j` the owner. A home equal to the issuer checks its part itself.
3. *Owner notices* `v → own_i(v)` have empty payloads; the receiver counts them ((D1), with the
   notice of `own_i(v) = v` counted directly) and checks `sel_i = 1` on each.
4. *Instructions* are the obligations of `Batch8e.instrs` with the code of the prefix test
   attached (`instrsC`), written self-delimiting (`insWord`: Elias gamma numbers, then the code
   in `Code.bits` bits; for a valid code of the test's width, `InsValid`, this is self-delimiting,
   and lists are decoded among lists of valid instructions only). Lists are concatenations of instruction words, in the order of the
   sending cells; an instruction list is a word of at most `W_L` bits, `W_L = 2Δ_s I_1(1 +
   2(2Δ_s+1)^{4^h̄})` with `I_1` the largest instruction word of one transcript (the count of the
   proof of `enc:payload`). A task keeps `2h + 2` lists (first segment, junction, second segment
   per side) instead of `4h + 2`; the content is the same.
5. *Transcripts* range over the claimed-outcome lists along which `P_𝔭` outputs `1` with at most
   `c_tr λ` bits, `c_tr = ctrG` the least constant of `enc:transcript` (`TrBound`), with one valid
   code of the test's width per prefix test (`trCodeSet`).
6. *Vertices at a task cell*: one slot per potential vertex at `v` that is an anchor or a hosted
   port (`Option` of the local value of Batch 8f); the permanent ports are the port cells. The copy
   path of `v` is anchor, permanent ports (increasing), present hosted ports (increasing).
   Assembly pointers between two vertices of one cell are read directly (no link).
7. *Additive quantities* (`k = 11`): tree grade, tree exponent, negative tree codes, `F_x`, marks,
   prefix grade, prefix exponent, negative prefix codes, `|Y_ς|`, `(|Y_ς|-1)_+`, `|Y_ς| mod 2`.
8. *Link types*: pairs (kind tag, index); record types `(i, ρ)` are split by the four sub-kinds.
-/
import PaperII.Spec.Batch8f

namespace PaperII.Batch8

namespace G

open Finset RingCSPSpec PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6

open Classical

noncomputable section

instance : Fintype Side := ⟨{.tl, .hd}, fun s => by cases s <;> simp⟩

/-! ## Transcripts, instructions and their words -/

section Instr

variable (x : RedInput) (C : ℕ)

/-- `c_tr`: the least constant of `enc:transcript` at `keyData x C`, `params x`. -/
def ctrG : ℕ := sInf {c | TrBound (keyData x C) (params x) c}

/-- The transcripts of the check programs: claimed-outcome lists along which `P_𝔭` outputs `1`,
of at most `c_tr λ` bits (empty if this set were infinite). -/
def trSet : Finset (List TItem) :=
  if h : {t : List TItem | ∃ obs bits, replay (params x) (keyData x C) (checkProg (params x)) t =
      some (obs, bits) ∧ bits ≤ ctrG x C * (params x).lam}.Finite then h.toFinset else ∅

/-- The widths of the prefix tests of a transcript (in order). -/
def prefLs (t : List TItem) : List ℕ :=
  match replay (params x) (keyData x C) (checkProg (params x)) t with
  | some (obs, _) => (prefTests obs).map fun e => e.2.2
  | none => []

/-- The lists of valid codes for tests of the given widths. -/
def codeLists : List ℕ → Finset (List Codes.Code)
  | [] => {[]}
  | L :: Ls => ((Batch7.PF.codeSet L) ×ˢ codeLists Ls).image fun p => p.1 :: p.2

/-- The data at a requested position: a transcript and one valid code of the test's width per
prefix test. -/
def trCodeSet : Finset (List TItem × List Codes.Code) :=
  (trSet x C).biUnion fun t => (codeLists (prefLs x C t)).image fun cs => (t, cs)

/-- An instruction with the code of its prefix test (for an evaluation check). -/
abbrev InsC := Instr × Option Codes.Code

variable {x C}

/-- The instructions of a list of obligations with their codes: the `j`-th prefix test gets the
`j`-th code. -/
def instrsC : List Oblig → List Codes.Code → List InsC
  | [], _ => []
  | .pref o1 o2 L :: obs, cs => (obInstrs (.pref o1 o2 L)).map (fun i => (i, cs.head?)) ++
      instrsC obs cs.tail
  | ob :: obs, cs => (obInstrs ob).map (fun i => (i, none)) ++ instrsC obs cs

/-- A side as a number. -/
def sideN : Side → ℕ
  | .tl => 0
  | .hd => 1

/-- A word descriptor as numbers. -/
def serDesc : Desc → List ℕ
  | .self i => [0, i]
  | .own i => [1, i]
  | .wit i => [2, i]
  | .thr i => [3, i]
  | .entry i k => [4, i, k]
  | .origO i => [5, i]
  | .origL i k => [6, i, k]
  | .origW i => [7, i]
  | .keyB => [8]
  | .pos i => [9, i]

/-- A scalar descriptor as numbers. -/
def serSD : SDesc → List ℕ
  | .sel i => [0, i]
  | .ownNone i => [1, i]
  | .thrNone i => [2, i]
  | .len i => [3, i]

/-- An operand as numbers. -/
def serOpnd (o : Opnd) : List ℕ :=
  (match o.home with
    | none => [0]
    | some hm => [1, sideN hm.1, hm.2]) ++ serDesc o.desc

/-- An obligation as numbers. -/
def serOb : Oblig → List ℕ
  | .sread hm d v => [0, sideN hm.1, hm.2] ++ serSD d ++ [v]
  | .half o j bit => [1] ++ serOpnd o ++ [j, if bit then 1 else 0]
  | .pref o1 o2 L => [2] ++ serOpnd o1 ++ serOpnd o2 ++ [L]

/-- The width of the code of an obligation (that of a prefix test). -/
def obWidth : Oblig → ℕ
  | .pref _ _ L => L
  | _ => 0

/-- **The word of an instruction** (self-delimiting): side, level and obligation as an Elias
gamma list, then `0`, or `1` and the code in `Code.bits` bits. -/
def insWord (ins : InsC) : List Bool :=
  Batch7.RedF.listCode ([sideN ins.1.side, ins.1.lvl] ++ serOb ins.1.ob) ++
    match ins.2 with
    | none => [false]
    | some κ => true :: Batch7.PF.codeWord (obWidth ins.1.ob) κ

/-- The word of a list of instructions (concatenation). -/
def insListWord (l : List InsC) : List Bool := l.flatMap insWord

/-- An instruction is *valid* if its code, if any, is a valid code of the width of its test
(`codeSet (obWidth ob)`: grade in `[1, L]`, summand of the length fixed by grade and branch), as
the prefix codes of the paper are. Valid instruction words are self-delimiting. -/
def InsValid (ins : InsC) : Prop := ∀ κ, ins.2 = some κ → κ ∈ Batch7.PF.codeSet (obWidth ins.1.ob)

/-- The instructions written by a word, if it is the word of a list of valid instructions
(decoded among valid lists only, where the decoding is unique). -/
def decIns (w : List Bool) : Option (List InsC) :=
  if h : ∃ l, (∀ ins ∈ l, InsValid ins) ∧ insListWord l = w then some h.choose else none

/-- The instructions of the data at a position. -/
def insOf (pc : List TItem × List Codes.Code) : List InsC :=
  match replay (params x) (keyData x C) (checkProg (params x)) pc.1 with
  | some (obs, _) => instrsC obs pc.2
  | none => []

variable (x C)

/-- `I_1`: the largest instruction word of one transcript. -/
def I1G : ℕ := (trCodeSet x C).sup fun pc => (insListWord (insOf (x := x) (C := C) pc)).length

/-- `W_L = 2Δ_s I_1 (1 + 2(2Δ_s+1)^{4^h̄})`: the bound on an instruction list (base links from at
most `2Δ_s` positions; junction links from at most `2(2Δ_s+1)^{4^h̄}` tasks). -/
@[irreducible] def WLG : ℕ :=
  2 * (params x).Δs * I1G x C * (1 + 2 * (2 * (params x).Δs + 1) ^ (4 ^ (params x).hbar))

end Instr

/-! ## Local values -/

section Values

variable (x : RedInput) (C : ℕ)

/-- The fields of a task cell besides its vertices: the order-record slots of the task at every
level, the array fields (first segments `a^s_{k+1}`, `k < h̄`; second segments `b^s_{h̄+1+k}`,
`k < h - h̄`, or absent) and the instruction lists (`L^s_{k+1}`, `L^s_jn`, `L'^s_{h̄+1+k}`). -/
structure TaskCore where
  /-- The slots of the task. -/
  sl : (i : Fin (params x).h) → Slot (keyData x C).n i
  /-- First segments. -/
  af : Side → Fin (params x).hbar → Option (Fin (keyData x C).n)
  /-- Second segments. -/
  as : Option (Side → Fin ((params x).h - (params x).hbar) → Option (Fin (keyData x C).n))
  /-- First-segment lists. -/
  lf : Side → Fin (params x).hbar → Batch7.PF.BW (WLG x C)
  /-- Junction lists. -/
  ljn : Side → Batch7.PF.BW (WLG x C)
  /-- Second-segment lists. -/
  ls : Side → Fin ((params x).h - (params x).hbar) → Batch7.PF.BW (WLG x C)

instance : Fintype (TaskCore x C) :=
  Fintype.ofEquiv (((i : Fin (params x).h) → Slot (keyData x C).n i) ×
      (Side → Fin (params x).hbar → Option (Fin (keyData x C).n)) ×
      Option (Side → Fin ((params x).h - (params x).hbar) → Option (Fin (keyData x C).n)) ×
      (Side → Fin (params x).hbar → Batch7.PF.BW (WLG x C)) × (Side → Batch7.PF.BW (WLG x C)) ×
      (Side → Fin ((params x).h - (params x).hbar) → Batch7.PF.BW (WLG x C)))
    { toFun := fun p => ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2⟩
      invFun := fun c => (c.sl, c.af, c.as, c.lf, c.ljn, c.ls)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- The local value of a position cell: the mark bit and, if requested, a transcript with its
prefix codes. -/
abbrev PosV := Bool × Option {pc // pc ∈ trCodeSet x C}

variable {x C}

/-- The vertices of a task cell `δ_v`: the anchor and the potential hosted ports at `v`. -/
abbrev AtTask (b : ExtBranch (keyData x C)) (v : Fin (keyData x C).n) :=
  {z : PV x C b // pTask z = v ∧ pKind z ≠ 1}

/-- The vertex slots of `δ_v`: absent, or the local value of a present vertex. -/
abbrev VS (b : ExtBranch (keyData x C)) (v : Fin (keyData x C).n) :=
  (z : AtTask b v) → Option (VValG b z.1)

/-- The vertex of a port cell `δ'_p` (the potential vertex `[1, p, …]`). -/
abbrev AtPort (b : ExtBranch (keyData x C)) (p : ℕ) := {z : PV x C b // pKind z = 1 ∧ pA z = p}

/-- The local value of a port cell. -/
abbrev PX (b : ExtBranch (keyData x C)) (p : ℕ) := (z : AtPort b p) → VValG b z.1

end Values

/-! ## Cells and potential links -/

section Links

variable {x : RedInput} {C : ℕ}

/-- The position of a position cell (index into `posList`). -/
def posOf (b : ExtBranch (keyData x C)) (q : Fin (M0 (params x) b)) :
    Fin (keyData x C).n × Fin (keyData x C).n :=
  ((posList (P := params x) b)[(q : ℕ)]?).getD (⟨0, nT_pos x C⟩, ⟨0, nT_pos x C⟩)

/-- The destination of the test pair `t`. -/
def testDest (t : ℕ) : Option (DestG x) := ((testsD x)[t]?).map fun e => e.2.2

/-- A task cell. -/
abbrev cT {b : ExtBranch (keyData x C)} {m : ℕ} (v : Fin (keyData x C).n) : GCell x C b m := .inl v

/-- The cell of a potential vertex: the port cell of a permanent port, the task cell otherwise. -/
def vcell {b : ExtBranch (keyData x C)} {m : ℕ} (z : PV x C b) : GCell x C b m :=
  if h : pKind z = 1 ∧ pA z < 2 * (keyData x C).r' then .inr (.inl ⟨pA z, h.2⟩) else .inl (pTask z)

/-- The permanent ports of a task, increasing. -/
def permOf (b : ExtBranch (keyData x C)) (v : Fin (keyData x C).n) : List (PV x C b) :=
  (univ.filter fun z : PV x C b => pKind z = 1 ∧ pTask z = v).sort (· ≤ ·)

/-- The port index of the last permanent port of `v` (`0` if none). -/
def lastPerm (b : ExtBranch (keyData x C)) (v : Fin (keyData x C).n) : Fin (2 * (keyData x C).r') ⊕ Unit :=
  match (permOf b v).getLast? with
  | some z => if h : pA z < 2 * (keyData x C).r' then .inl ⟨pA z, h⟩ else .inr ()
  | none => .inr ()

/-- The cell of a destination (constraint cell or test cell; the task cell `0` if none). -/
def destCellG {b : ExtBranch (keyData x C)} {m : ℕ} (t : ℕ) : GCell x C b m :=
  match testDest (x := x) t with
  | some (.inl c) => .inr (.inr (.inl c))
  | some (.inr u) => .inr (.inr (.inr (.inl u)))
  | none => .inl ⟨0, nT_pos x C⟩

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
variable (x C) in
/-- **The raw potential links** of `tab:enc-G-links` (for `m` rows): owner notices, copies to list
entries and witnesses, certificate steps (level `i`, claim: owner (`none`), witness
(`some none`) or listed entry `v` (`some (some v)`), issuer, step `j`, role `x`/`y`, home); *edge*
links of retained arcs (issuer's port, other port), of test pairs and dummy edges; *copy*,
*outcome*; *assembly*`_k` from a vertex of a task cell or from a port cell; *request*, *base*,
*array* (first and second segment) and *junction* links. -/
inductive RL (b : ExtBranch (keyData x C)) (m : ℕ) where
  | notice (i : Fin (params x).h) (v w : Fin (keyData x C).n)
  | copyL (i : Fin (params x).h) (u v : Fin (keyData x C).n)
  | copyW (i : Fin (params x).h) (u y : Fin (keyData x C).n)
  | cert (i : Fin (params x).h) (kd : Option (Option (Fin (keyData x C).n))) (u : Fin (keyData x C).n)
      (j : Fin (params x).h) (role : Bool) (y : Fin (keyData x C).n)
  | edgeH (z z' : PV x C b)
  | edgeP (t : Fin (keyData x C).r')
  | dummy (v : Fin (keyData x C).n)
  | copy (v : Fin (keyData x C).n)
  | outcome (t : Fin (keyData x C).r')
  | asmT (kk : Fin (KmaxG x + 1)) (z p : PV x C b)
  | asmP (kk : Fin (KmaxG x + 1)) (q : Fin (2 * (keyData x C).r')) (p : PV x C b)
  | request (ς : Fin m) (q : Fin (M0 (params x) b))
  | base (s : Side) (q : Fin (M0 (params x) b))
  | arrF (s : Side) (j : Fin (params x).hbar) (v y : Fin (keyData x C).n)
  | arrS (s : Side) (j : Fin ((params x).h - (params x).hbar)) (v y : Fin (keyData x C).n)
  | junc (s : Side) (v w : Fin (keyData x C).n)
  deriving Fintype

end Links

/-! ## Senders, receivers, potential links, types -/

section Wiring

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)}

/-- The sender of a raw link. -/
def sndR {m : ℕ} : RL x C b m → GCell x C b m
  | .notice _ v _ => .inl v
  | .copyL _ u _ => .inl u
  | .copyW _ u _ => .inl u
  | .cert _ _ u _ _ _ => .inl u
  | .edgeH z _ => .inl (pTask z)
  | .edgeP t => .inr (.inl ⟨2 * t, by omega⟩)
  | .dummy v => .inl v
  | .copy v => .inl v
  | .outcome t => .inr (.inl ⟨2 * t, by omega⟩)
  | .asmT _ z _ => .inl (pTask z)
  | .asmP _ q _ => .inr (.inl q)
  | .request ς _ => .inr (.inr (.inr (.inr (.inl ς))))
  | .base _ q => .inr (.inr (.inr (.inr (.inr q))))
  | .arrF _ _ v _ => .inl v
  | .arrS _ _ v _ => .inl v
  | .junc _ v _ => .inl v

/-- The receiver of a raw link. -/
def rcvR {m : ℕ} : RL x C b m → GCell x C b m
  | .notice _ _ w => .inl w
  | .copyL _ _ v => .inl v
  | .copyW _ _ y => .inl y
  | .cert _ _ _ _ _ y => .inl y
  | .edgeH _ z' => .inl (pTask z')
  | .edgeP t => .inr (.inl ⟨2 * t + 1, by omega⟩)
  | .dummy v => .inl (if h : (v : ℕ) + 1 < (keyData x C).n then ⟨v + 1, h⟩ else v)
  | .copy v => match lastPerm b v with
    | .inl q => .inr (.inl q)
    | .inr _ => .inl v
  | .outcome t => destCellG t
  | .asmT _ _ p => vcell p
  | .asmP _ _ p => vcell p
  | .request _ q => .inr (.inr (.inr (.inr (.inr q))))
  | .base s q => .inl (baseTask (posOf b q) s)
  | .arrF _ _ _ y => .inl y
  | .arrS _ _ _ y => .inl y
  | .junc _ _ w => .inl w

/-- The potential links among the raw links (for the rows `S`): pointers within their balls
(radius `4^i` for notices and copies, `3·4^i` around the issuer for certificate steps, `4^j` for
array links of level `j`, `4^h̄` for junction links), *edge* links from the issuer's port to the
port of the same arc at the other end, dummy edges `{v, v+1}`, *copy* links of tasks with a
permanent port, *outcome* links of test pairs with a destination, *assembly*`_k` links of the
pairs of `pot_k` (`potPairs`), *request* links to the positions of the row. -/
def OKpot (S : List (Row (keyData x C))) : RL x C b S.length → Prop
  | .notice i v w => w ∈ ball (params x) b (4 ^ (i : ℕ)) v
  | .copyL i u v => v ∈ ball (params x) b (4 ^ (i : ℕ)) u
  | .copyW i u y => y ∈ ball (params x) b (4 ^ (i : ℕ)) u
  | .cert i kd u j _ y => (j : ℕ) < i ∧ y ∈ ball (params x) b (3 * 4 ^ (i : ℕ)) u ∧
      ∀ v, kd = some (some v) → v ∈ ball (params x) b (4 ^ (i : ℕ)) u
  | .edgeH z z' => IsIssuerPort z ∧ pKind z' = 2 ∧ (pkey z).take 5 = (pkey z').take 5 ∧
      headSide z ≠ headSide z'
  | .edgeP _ => True
  | .dummy v => (v : ℕ) + 1 < (keyData x C).n
  | .copy v => permOf b v ≠ []
  | .outcome t => (testDest (x := x) t).isSome
  | .asmT kk z p => pKind z ≠ 1 ∧ 1 ≤ (kk : ℕ) ∧ (pcode z, pcode p) ∈ potPairs x C b kk
  | .asmP kk q p => 1 ≤ (kk : ℕ) ∧ ∃ z : PV x C b, pKind z = 1 ∧ pA z = q ∧
      (pcode z, pcode p) ∈ potPairs x C b kk
  | .request ς q => posOf b q ∈ S.get ς
  | .base _ _ => True
  | .arrF _ j v y => y ∈ ball (params x) b (4 ^ ((j : ℕ) + 1)) v
  | .arrS _ j v y => y ∈ ball (params x) b (4 ^ ((params x).hbar + 1 + j)) v
  | .junc _ v w => 1 ≤ (params x).hbar ∧ w ∈ ball (params x) b (4 ^ (params x).hbar) v

/-- The kinds that the trial system keeps: record, request, base, array, junction. -/
def TrialKind {m : ℕ} : RL x C b m → Prop
  | .notice .. | .copyL .. | .copyW .. | .cert .. | .request .. | .base .. | .arrF .. | .arrS ..
  | .junc .. => True
  | _ => False

/-- The potential links of `ℒ_{𝔟,F,𝔛}`: potential raw links joining two distinct cells. -/
def OKm (S : List (Row (keyData x C))) (l : RL x C b S.length) : Prop :=
  OKpot S l ∧ rcvR l ≠ sndR l

/-- The potential links of the trial system. -/
def OKt (S : List (Row (keyData x C))) (l : RL x C b S.length) : Prop := OKm S l ∧ TrialKind l

variable (x) in
/-- The bound on the second entry of a type. -/
def tyB : ℕ := 2 * ((params x).h + KmaxG x + 2)

variable (x) in
/-- Link types: a kind tag and an index. -/
abbrev TyG := Fin 16 × Fin (tyB x)

/-- A type from two numbers. -/
def tyMk (a c : ℕ) : TyG x :=
  (⟨a % 16, Nat.mod_lt _ (by norm_num)⟩, ⟨c % tyB x, Nat.mod_lt _ (by unfold tyB; omega)⟩)

/-- The type of a raw link: `record_{i,ρ}` (tags `0`-`3`, level `i`), `edge_i` (tag `4`, the level),
`edge_perm` (tag `5`), *copy* (`6`), *outcome* (`7`), *assembly*`_k` (`8`, `k`), *request* (`9`),
*base*`_s` (`10`), *array*`_{s,j}` (`11`, `2j + s`), *junction*`_s` (`12`). -/
def tyR {m : ℕ} : RL x C b m → TyG x
  | .notice i _ _ => tyMk 0 i
  | .copyL i _ _ => tyMk 1 i
  | .copyW i _ _ => tyMk 2 i
  | .cert i _ _ _ _ _ => tyMk 3 i
  | .edgeH z _ => tyMk 4 (pCls z)
  | .edgeP _ => tyMk 5 0
  | .dummy _ => tyMk 5 0
  | .copy _ => tyMk 6 0
  | .outcome _ => tyMk 7 0
  | .asmT kk _ _ => tyMk 8 kk
  | .asmP kk _ _ => tyMk 8 kk
  | .request _ _ => tyMk 9 0
  | .base s _ => tyMk 10 (sideN s)
  | .arrF s j _ _ => tyMk 11 (2 * ((j : ℕ) + 1) + sideN s)
  | .arrS s j _ _ => tyMk 11 (2 * ((params x).hbar + 1 + j) + sideN s)
  | .junc s _ _ => tyMk 12 (sideN s)

/-- The kind of a type (`tab:enc-G-links`): `0` record, `1` edge, `2` copy, `3` outcome,
`4` assembly, `5` request, `6` base, `7` array and junction. -/
def kindT (ϑ : TyG x) : Fin 8 :=
  match (ϑ.1 : ℕ) with
  | 0 | 1 | 2 | 3 => 0
  | 4 | 5 => 1
  | 6 => 2
  | 7 => 3
  | 8 => 4
  | 9 => 5
  | 10 => 6
  | _ => 7

end Wiring

/-! ## Local evaluation at a home, local record computations -/

section LocalEval

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)}

/-- The slots of one task at all levels. -/
abbrev Slots (x : RedInput) (C : ℕ) := (i : Fin (params x).h) → Slot (keyData x C).n i

/-- The value of a word descriptor at the home task `t` with slots `sl` (`evalOp` after the home is
fixed; `none` for an operand that does not exist there, and for `pos`). -/
def evalOpL (b : ExtBranch (keyData x C)) (sl : Slots x C) (t : Fin (keyData x C).n) (d : Desc) :
    Option (List Bool) :=
  match d with
  | .self i => some (wd (P := params x) b i t)
  | .keyB => some (natBits (keyData x C).D (κb b t).toNat)
  | .pos _ => none
  | d =>
    let i := match d with
      | .own i | .wit i | .thr i | .entry i _ | .origO i | .origL i _ | .origW i => i
      | _ => 0
    if h : i < (params x).h then
      let s := sl ⟨i, h⟩
      match d with
      | .own _ => s.own.map (wd (P := params x) b i)
      | .wit _ => s.wit.map (wd (P := params x) b i)
      | .thr _ => s.thr.map (wd (P := params x) b i)
      | .entry _ k => ((sortedEntries (P := params x) b i s.lst)[k - 1]?).map (wd (P := params x) b i)
      | .origO _ => s.own.bind fun w => s.ctO.map fun c => wdP (P := params x) b i (namedOrigin c (w, t))
      | .origL _ k => ((sortedEntries (P := params x) b i s.lst)[k - 1]?).bind fun v =>
          (s.ctL v).map fun c => wdP (P := params x) b i (namedOrigin c (t, v))
      | .origW _ => s.wit.bind fun y => s.ctW.map fun c => wdP (P := params x) b i (namedOrigin c (t, y))
      | _ => none
    else none

/-- The value of a scalar read at a home with slots `sl` (`evalS` after the home is fixed). -/
def evalSL (sl : Slots x C) (d : SDesc) : Option ℕ :=
  let i := match d with
    | .sel i | .ownNone i | .thrNone i | .len i => i
  if h : i < (params x).h then
    let s := sl ⟨i, h⟩
    some (match d with
      | .sel _ => if s.sel then 1 else 0
      | .ownNone _ => if s.own = none then 1 else 0
      | .thrNone _ => if s.thr = none then 1 else 0
      | .len _ => s.lst.card)
  else none

/-- The value of a word descriptor without home at the position `𝔭`. -/
def evalNH (b : ExtBranch (keyData x C)) (p : Fin (keyData x C).n × Fin (keyData x C).n) :
    Desc → Option (List Bool)
  | .pos i => some (wdP (P := params x) b i p)
  | _ => none

/-- **(H)** for one instruction at the home task `t` with slots `sl`: the claimed scalar; the
claimed bit at the index; the evaluation check of the code on the prefix of every operand of
this home (an operand that does not exist fails). -/
def HomeOK (b : ExtBranch (keyData x C)) (sl : Slots x C) (t : Fin (keyData x C).n) (ins : InsC) :
    Prop :=
  match ins.1.ob with
  | .sread _ d v => evalSL sl d = some v
  | .half o j bit => ∃ w, evalOpL b sl t o.desc = some w ∧ w[j - 1]? = some bit
  | .pref o1 o2 L => ∃ κ, ins.2 = some κ ∧ ∀ o ∈ [o1, o2], o.home = some (ins.1.side, ins.1.lvl) →
      ∃ w, evalOpL b sl t o.desc = some w ∧ L ≤ w.length ∧ κ.check L (wordFin L w)

/-- The task lies in `V_j(𝔯)`, read on its own selection bits. -/
def InV (sl : Slots x C) (j : ℕ) : Prop := ∀ j' (h : j' < (params x).h), j' < j → (sl ⟨j', h⟩).sel = true

/-- The step of side `s` at level `j` from the task `t` read on its slots (`pstep`). -/
def pstepL (sl : Slots x C) (s : Side) (j : ℕ) (t : Fin (keyData x C).n) : Option (Fin (keyData x C).n) :=
  if h : j < (params x).h then
    if InV sl j then
      match s with
      | .hd => (sl ⟨j, h⟩).own
      | .tl => if (sl ⟨j, h⟩).sel = true then some t else (sl ⟨j, h⟩).thr
    else none
  else none

/-- The claim of kind `kd` issued at `u` at level `i`, with its certificate: owner (`(own_i(u), u)`),
witness (`(u, wit_i(u))`), listed entry `v` (`(u, v)`). -/
def claimOf (sl : Slots x C) (u : Fin (keyData x C).n) (i : Fin (params x).h)
    (kd : Option (Option (Fin (keyData x C).n))) :
    Option (Cert (keyData x C).n i × (Fin (keyData x C).n × Fin (keyData x C).n)) :=
  match kd with
  | none => match (sl i).own, (sl i).ctO with
    | some w, some ce => some (ce, (w, u))
    | _, _ => none
  | some none => match (sl i).wit, (sl i).ctW with
    | some y, some ce => some (ce, (u, y))
    | _, _ => none
  | some (some v) => if v ∈ (sl i).lst then ((sl i).ctL v).map fun ce => (ce, (u, v)) else none

/-- The part of a generation step `(x_j, y_j) → (x', y')` read at the home of `x_j`. -/
def xPart {j : ℕ} (sx : Slot (keyData x C).n j) (xj yj x' y' : Fin (keyData x C).n) : Prop :=
  if sx.sel = true then x' = xj ∧ y' ≠ xj else yj ∉ sx.lst ∧ sx.thr = some x' ∧ x' ≠ y'

/-- The part read at the home of `y_j`: `own_j(y_j) = y'`. -/
def yPart {j : ℕ} (sy : Slot (keyData x C).n j) (y' : Fin (keyData x C).n) : Prop := sy.own = some y'

variable (b) in
/-- Four tasks written relative to `u` in the ball of radius `R`. -/
def t4Code (R : ℕ) (u : Fin (keyData x C).n)
    (q : Fin (keyData x C).n × Fin (keyData x C).n × Fin (keyData x C).n × Fin (keyData x C).n) :
    List Bool :=
  tCode b R u (some q.1) ++ tCode b R u (some q.2.1) ++ tCode b R u (some q.2.2.1) ++
    tCode b R u (some q.2.2.2)

variable (b) in
/-- Four tasks decoded. -/
def dec4 (R : ℕ) (u : Fin (keyData x C).n) (w : List Bool) :
    Option (Fin (keyData x C).n × Fin (keyData x C).n × Fin (keyData x C).n × Fin (keyData x C).n) :=
  if h : ∃ q, t4Code b R u q = w then some h.choose else none

variable (b) in
/-- A task or null that is null or lies in `Ball_R(u)` (the values written by `tCode b R u`). -/
def InBall (R : ℕ) (u : Fin (keyData x C).n) (o : Option (Fin (keyData x C).n)) : Prop :=
  ∀ v, o = some v → v ∈ ball (params x) b R u

variable (b) in
/-- A task or null decoded, among null and the tasks of `Ball_R(u)` (where `tCode b R u` is
injective). -/
def dec1 (R : ℕ) (u : Fin (keyData x C).n) (w : List Bool) : Option (Option (Fin (keyData x C).n)) :=
  if h : ∃ o, InBall b R u o ∧ tCode b R u o = w then some h.choose else none

variable (b) in
/-- An array payload decoded: the next entry (if `hasE`; null or in `Ball_R(u)`) and the
instructions (a list of valid instructions). -/
def decArr (R : ℕ) (u : Fin (keyData x C).n) (hasE : Bool) (w : List Bool) :
    Option (Option (Fin (keyData x C).n) × List InsC) :=
  if h : ∃ o l, InBall b R u o ∧ (∀ ins ∈ l, InsValid ins) ∧
      (if hasE then tCode b R u o else []) ++ insListWord l = w then
    some (h.choose, h.choose_spec.choose) else none

/-- The level, rule, issuer, local position and end of a potential hosted port. -/
def kI (z : PV x C b) : ℕ := (pkey z).getD 1 0
/-- The rule index. -/
def kR (z : PV x C b) : ℕ := (pkey z).getD 2 0
/-- The issuer. -/
def kY (z : PV x C b) : ℕ := (pkey z).getD 3 0
/-- The local position. -/
def kK (z : PV x C b) : ℕ := (pkey z).getD 4 0

variable (b) in
/-- The `k`-th entry of `list_i` in the order `≺_i`. -/
def entryK (sl : Slots x C) (i : Fin (params x).h) (k : ℕ) : Option (Fin (keyData x C).n) :=
  (sortedEntries (P := params x) b i (sl i).lst)[k - 1]?

/-- The other end of the retained arc of an issuer's port, read on the issuer's slots: `own_i(v)`
(owner arc), the `k`-th entry (listed arc), its owner (guard, from the copy `cp_i`), `thr_i(u)`
(threshold arc); `none` if the arc does not exist. -/
def otherEnd (sl : Slots x C) (z : PV x C b) : Option (Fin (keyData x C).n) :=
  if h : kI z < (params x).h then
    let i : Fin (params x).h := ⟨kI z, h⟩
    match kR z with
    | 0 => if kK z = 1 then (sl i).own else none
    | 1 => entryK b sl i (kK z)
    | 2 => (entryK b sl i (kK z)).bind (sl i).cpL
    | 3 => if kK z = 1 then (sl i).thr else none
    | _ => none
  else none

/-- The port at the other end of the arc of an issuer's port. -/
def otherPort (sl : Slots x C) (z : PV x C b) : Option (PV x C b) :=
  (otherEnd sl z).bind fun w => pidx b (potKey (2, kI z, kR z, kY z, kK z, (w : ℕ)))

/-- The issuer's port of the arc of a potential hosted port. -/
def issuerOf (z : PV x C b) : Option (PV x C b) := pidx b (potKey (2, kI z, kR z, kY z, kK z, kY z))

/-- The anchor of a task. -/
def anchorOf (v : ℕ) : Option (PV x C b) := pidx b [0, v, 0, 0, 0, 0, 0]

/-- The vertex of a port cell. -/
def portV (q : ℕ) : Option (AtPort b q) :=
  if h : ∃ z : PV x C b, pKind z = 1 ∧ pA z = q then some ⟨h.choose, h.choose_spec⟩ else none

/-- The previous vertex in a list. -/
def prevIn (l : List (PV x C b)) (z : PV x C b) : Option (PV x C b) :=
  if z ∈ l then match l.idxOf z with
    | 0 => none
    | k + 1 => l[k]?
  else none

/-- The next vertex in a list. -/
def nextIn (l : List (PV x C b)) (z : PV x C b) : Option (PV x C b) :=
  if z ∈ l then l[l.idxOf z + 1]? else none

/-- The present hosted ports of `δ_v`, increasing. -/
def presH {v : Fin (keyData x C).n} (vs : VS b v) : List (PV x C b) :=
  (univ.filter fun z : PV x C b => pKind z = 2 ∧ ∃ h : pTask z = v ∧ pKind z ≠ 1, (vs ⟨z, h⟩).isSome).sort
    (· ≤ ·)

/-- The copy path of `v`: anchor, permanent ports, present hosted ports. -/
def chainOf {v : Fin (keyData x C).n} (vs : VS b v) : List (PV x C b) :=
  (anchorOf (b := b) v).toList ++ permOf b v ++ presH vs

/-- A relative name decoded at `z`: a hosted port of the task of `z`, adjacent to `z` in
`Γ^pot(𝔟)` (`none` for the empty word). -/
def decName (z : PV x C b) (w : List Bool) : Option (PV x C b) :=
  if w = [] then none
  else if h : ∃ y, (potGr b).Adj z y ∧ pKind y = 2 ∧ pTask y = pTask z ∧ relName z y = w then
    some h.choose else none

/-- The neighbours at the slots of a vertex `z` of `δ_v` (computed from the presence of the slots
and the slots of the task): copy edges along the copy path, the item edge (other end, read from the
issuer's slots, or the issuer's port), dummy edges. -/
def nbT {v : Fin (keyData x C).n} (sl : Slots x C) (vs : VS b v) (z : PV x C b) :
    ESlot → Option (PV x C b)
  | .prevC => if pKind z = 0 then none else prevIn (chainOf vs) z
  | .nextC => nextIn (chainOf vs) z
  | .item => if pKind z = 2 then (if IsIssuerPort z then otherPort sl z else issuerOf z) else none
  | .dumL => if pKind z = 0 ∧ 0 < pA z then anchorOf (b := b) (pA z - 1) else none
  | .dumR => if pKind z = 0 ∧ pA z + 1 < (keyData x C).n then anchorOf (b := b) (pA z + 1) else none

/-- The neighbours at the slots of a permanent port `z`: copy edges along the anchor and the
permanent ports of its task, the next copy edge of the last one read from the received *copy*
payload `cp`, and the partner port of its test pair. -/
def nbP (z : PV x C b) (cp : Option (List Bool)) : ESlot → Option (PV x C b)
  | .prevC => prevIn ((anchorOf (b := b) (pTask z)).toList ++ permOf b (pTask z)) z
  | .nextC => if (permOf b (pTask z)).getLast? = some z then (cp.bind (decName z))
      else nextIn (permOf b (pTask z)) z
  | .item => pidx b [1, if pA z % 2 = 0 then pA z + 1 else pA z - 1, 0, 0, 0, 0, 0]
  | _ => none

end LocalEval

/-! ## Local values, payloads -/

section Pay

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)}

variable (b) in
/-- **The local values of `ℒ_{𝔟,F,𝔛}`** (`tab:enc-G` with `tab:enc-fields-F`): at a task cell the
record slots, array fields and instruction lists, and the vertex slots; at a port cell the value of
its vertex; nothing at a constraint cell; `oc_u` at a test cell; `Y_ς` at a row cell; mark bit,
transcript and prefix codes at a position cell. -/
def LVm (m : ℕ) : GCell x C b m → Type
  | .inl v => TaskCore x C × VS b v
  | .inr (.inl p) => PX b p
  | .inr (.inr (.inl _)) => Unit
  | .inr (.inr (.inr (.inl _))) => Batch7.PF.Rel
  | .inr (.inr (.inr (.inr (.inl _)))) => Row (keyData x C)
  | .inr (.inr (.inr (.inr (.inr _)))) => PosV x C

instance {m : ℕ} (δ : GCell x C b m) : Fintype (LVm b m δ) := by
  rcases δ with v | p | c | u | ς | q
  · exact (inferInstance : Fintype (TaskCore x C × VS b v))
  · exact (inferInstance : Fintype (PX b p))
  · exact (inferInstance : Fintype Unit)
  · exact (inferInstance : Fintype Batch7.PF.Rel)
  · exact (inferInstance : Fintype (Row (keyData x C)))
  · exact (inferInstance : Fintype (PosV x C))

variable (b) in
/-- **The local values of the trial system**: the record slots, array fields and instruction lists
at a task cell, `Y_ς` at a row cell, mark bit, transcript and prefix codes at a position cell, and
one value at every other cell. -/
def LVt (m : ℕ) : GCell x C b m → Type
  | .inl _ => TaskCore x C
  | .inr (.inr (.inr (.inr (.inl _)))) => Row (keyData x C)
  | .inr (.inr (.inr (.inr (.inr _)))) => PosV x C
  | _ => Unit

instance {m : ℕ} (δ : GCell x C b m) : Fintype (LVt b m δ) := by
  rcases δ with v | p | c | u | ς | q
  · exact (inferInstance : Fintype (TaskCore x C))
  · exact (inferInstance : Fintype Unit)
  · exact (inferInstance : Fintype Unit)
  · exact (inferInstance : Fintype Unit)
  · exact (inferInstance : Fintype (Row (keyData x C)))
  · exact (inferInstance : Fintype (PosV x C))

/-- The junction of a task for side `s`: `a^s_h̄(v)` (`v` itself if `h̄ = 0`). -/
def jtgt (core : TaskCore x C) (v : Fin (keyData x C).n) (s : Side) : Option (Fin (keyData x C).n) :=
  if h : 0 < (params x).hbar then core.af s ⟨(params x).hbar - 1, by omega⟩ else some v

variable (b) in
/-- The payloads sent by a task cell on the links of the kinds that the trial system keeps: an
owner notice (empty) to `own_i(v)`; the copy `cp_i(u,k)` to the entry, `cp_i(u,w)` to the witness;
for every claim issued at `u` with a certificate and every step `j < i`, the four tasks of the step
to the home of `x_j` and to that of `y_j`; on the array link of type `(s, j)` to the entry
`a^s_j(v)` the next entry and the list `L^s_j(v)`; likewise for the second segment; on the
junction link the list `L^s_jn(v)`. -/
def payTask {m : ℕ} (l : RL x C b m) (core : TaskCore x C) : Option (List Bool) :=
  match l with
  | .notice i _ w => if (core.sl i).own = some w then some [] else none
  | .copyL i u v => if v ∈ (core.sl i).lst then some (tCode b (3 * 4 ^ (i : ℕ)) u ((core.sl i).cpL v))
      else none
  | .copyW i u y => if (core.sl i).wit = some y then some (tCode b (3 * 4 ^ (i : ℕ)) u (core.sl i).cpW)
      else none
  | .cert i kd u j role y => match claimOf core.sl u i kd with
    | some (ce, q) =>
      if (j : ℕ) < i ∧ (if role then (certAt ce q j).2 else (certAt ce q j).1) = y then
        some (t4Code b (3 * 4 ^ (i : ℕ)) u ((certAt ce q j).1, (certAt ce q j).2,
          (certAt ce q (j + 1)).1, (certAt ce q (j + 1)).2))
      else none
    | none => none
  | .arrF s j v y => if core.af s j = some y then
      some ((if h : (j : ℕ) + 1 < (params x).hbar then tCode b (4 ^ ((j : ℕ) + 2)) v (core.af s ⟨j + 1, h⟩)
        else []) ++ (core.lf s j).toL) else none
  | .arrS s j v y => match core.as with
    | some g => if g s j = some y then
        some ((if h : (j : ℕ) + 1 < (params x).h - (params x).hbar then
          tCode b (4 ^ ((params x).hbar + 2 + j)) v (g s ⟨j + 1, h⟩) else []) ++ (core.ls s j).toL)
      else none
    | none => none
  | .junc s v w => if jtgt core v s = some w then some (core.ljn s).toL else none
  | _ => none

/-- The payload of a *request* link: empty if the position is selected. -/
def payRow (q : Fin (M0 (params x) b)) (Y : Row (keyData x C)) : Option (List Bool) :=
  if posOf b q ∈ Y then some [] else none

/-- The payload of a *base* link of side `s`: the words of the instructions of side `s` of the
transcript, in its order (present exactly if the transcript is). -/
def payPos (s : Side) (pv : PosV x C) : Option (List Bool) :=
  pv.2.map fun pc => insListWord ((insOf (x := x) (C := C) pc.1).filter fun ins => ins.1.side = s)

/-- The relation `oc_ε` from the fields of an item edge. -/
def ocG (ei : EI x C) : Batch7.PF.Rel :=
  if (keyData x C).Dval < (ei.j : ℕ) + 1 then .eq else if ei.b = false then .lt else .gt

variable (b) in
/-- **The payload maps of `ℒ_{𝔟,F,𝔛}`**: those of `payTask`, `payRow`, `payPos`; on an *edge* link
the fields of the designated edge of the sender (issuer's port, if its arc ends at the receiving
port; even permanent port; anchor `v` for the dummy edge `{v, v+1}`); on a *copy* link the name of
the first hosted port of `v` relative to the last permanent port (empty if none); on an *outcome*
link the two-bit relation; on an *assembly*`_k` link `(z, p)` the node word `E_z(out_z, ·)` if
`ptr_z = (p, k)`. -/
def payM (m : ℕ) : (l : RL x C b m) → LVm b m (sndR l) → Option (List Bool)
  | .notice i v w => fun (z : TaskCore x C × VS b v) => payTask b (m := m) (.notice i v w) z.1
  | .copyL i u v => fun (z : TaskCore x C × VS b u) => payTask b (m := m) (.copyL i u v) z.1
  | .copyW i u y => fun (z : TaskCore x C × VS b u) => payTask b (m := m) (.copyW i u y) z.1
  | .cert i kd u j r y => fun (z : TaskCore x C × VS b u) => payTask b (m := m) (.cert i kd u j r y) z.1
  | .edgeH zz z' => fun (z : TaskCore x C × VS b (pTask zz)) =>
      if h : pKind zz ≠ 1 then (z.2 ⟨zz, rfl, h⟩).bind fun val =>
        if otherPort z.1.sl zz = some z' then some (payWordG .item val.1.1.own) else none
      else none
  | .edgeP t => fun (f : PX b (2 * t)) => (portV (2 * t)).map fun zz => payWordG .item (f zz).1.1.own
  | .dummy v => fun (z : TaskCore x C × VS b v) => match anchorOf (b := b) v with
    | some a => if h : pTask a = v ∧ pKind a ≠ 1 then (z.2 ⟨a, h⟩).map fun val =>
        payWordG .dumR val.1.1.own else none
    | none => none
  | .copy v => fun (z : TaskCore x C × VS b v) =>
      some (match (presH z.2).head?, (permOf b v).getLast? with
        | some y, some w => relName w y
        | _, _ => [])
  | .outcome t => fun (f : PX b (2 * t)) =>
      (portV (2 * t)).map fun zz => Batch7.PF.relWord (ocG (f zz).1.1.own)
  | .asmT kk zz p => fun (z : TaskCore x C × VS b (pTask zz)) =>
      if h : pKind zz ≠ 1 then (z.2 ⟨zz, rfl, h⟩).bind fun val =>
        if val.1.2.ptr = some (p, kk) then some (nodeWordG b zz (val.1.2.out zz) val.1.2.recs) else none
      else none
  | .asmP kk q p => fun (f : PX b q) => (portV q).bind fun zz =>
      if (f zz).1.2.ptr = some (p, kk) then
        some (nodeWordG b zz.1 ((f zz).1.2.out zz.1) (f zz).1.2.recs) else none
  | .request _ q => fun (Y : Row (keyData x C)) => payRow q Y
  | .base s _ => fun (pv : PosV x C) => payPos s pv
  | .arrF s j v y => fun (z : TaskCore x C × VS b v) => payTask b (m := m) (.arrF s j v y) z.1
  | .arrS s j v y => fun (z : TaskCore x C × VS b v) => payTask b (m := m) (.arrS s j v y) z.1
  | .junc s v w => fun (z : TaskCore x C × VS b v) => payTask b (m := m) (.junc s v w) z.1

variable (b) in
/-- **The payload maps of the trial system** (on the links it keeps; `none` elsewhere). -/
def payT (m : ℕ) : (l : RL x C b m) → LVt b m (sndR l) → Option (List Bool)
  | .notice i v w => fun (z : TaskCore x C) => payTask b (m := m) (.notice i v w) z
  | .copyL i u v => fun (z : TaskCore x C) => payTask b (m := m) (.copyL i u v) z
  | .copyW i u y => fun (z : TaskCore x C) => payTask b (m := m) (.copyW i u y) z
  | .cert i kd u j r y => fun (z : TaskCore x C) => payTask b (m := m) (.cert i kd u j r y) z
  | .request _ q => fun (Y : Row (keyData x C)) => payRow q Y
  | .base s _ => fun (pv : PosV x C) => payPos s pv
  | .arrF s j v y => fun (z : TaskCore x C) => payTask b (m := m) (.arrF s j v y) z
  | .arrS s j v y => fun (z : TaskCore x C) => payTask b (m := m) (.arrS s j v y) z
  | .junc s v w => fun (z : TaskCore x C) => payTask b (m := m) (.junc s v w) z
  | _ => fun _ => none

end Pay

/-! ## Checks -/

section Checks

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)}

lemma r'_eqG (x : RedInput) (C : ℕ) : (keyData x C).r' = Batch7.PF.r' x := by
  show List.length (List.map _ _) = _
  exact List.length_map ..

variable (b) in
/-- **The checks of a task cell common to both systems**, with `rd ψ` the payload received on the
potential link `ψ` (`none` if none): the pointer domains (`InDom`); (D1) with the received owner
notices; (D2), (D3); (D4) (locally, and on the received copies); (D5) at the issuer (slots exactly
for the claims, valid indices, named origin in `G_0^𝔟`, the steps whose home is the issuer) and at
the homes of the received certificate steps; (D6); (D7); the array checks (L1)-(L4) with the entry
domains and (L3) on the received array links; the routing checks (L5); and (H) for every
instruction received as home (level `0` on base links, level `j` on array links of type `(s, j)`,
and the lists kept where the target is the cell itself). -/
def CoreChk (m : ℕ) (v : Fin (keyData x C).n) (core : TaskCore x C) (rd : RL x C b m → Option (List Bool)) :
    Prop :=
  let sl := core.sl
  let baseIns : Side → List InsC := fun s =>
    (List.finRange (M0 (params x) b)).flatMap fun q => ((rd (.base s q)).bind decIns).getD []
  let jIns : Side → List InsC := fun s =>
    (if jtgt core v s = some v then (decIns (core.ljn s).toL).getD [] else []) ++
      (List.finRange (keyData x C).n).flatMap fun w => ((rd (.junc s w v)).bind decIns).getD []
  -- pointer domains, (D4) locally
  (∀ i : Fin (params x).h,
    (∀ w, (sl i).own = some w → w ∈ ball (params x) b (4 ^ (i : ℕ)) v) ∧ (sl i).lst ⊆ ball (params x) b (4 ^ (i : ℕ)) v ∧
    (sl i).lst.card ≤ (params x).t i ∧ (∀ y, (sl i).thr = some y → y ∈ ball (params x) b (2 * 4 ^ (i : ℕ)) v) ∧
    (∀ y, (sl i).wit = some y → y ∈ ball (params x) b (4 ^ (i : ℕ)) v) ∧
    (∀ w y, (sl i).cpL w = some y → y ∈ ball (params x) b (2 * 4 ^ (i : ℕ)) v) ∧
    (∀ y, (sl i).cpW = some y → y ∈ ball (params x) b (2 * 4 ^ (i : ℕ)) v) ∧
    (∀ w, w ∉ (sl i).lst → (sl i).cpL w = none) ∧ ((sl i).wit = none → (sl i).cpW = none) ∧
    (v ∈ (sl i).lst → (sl i).cpL v = (sl i).own) ∧ ((sl i).wit = some v → (sl i).cpW = (sl i).own)) ∧
  -- (D1)
  (∀ i : Fin (params x).h, ((sl i).sel = true → (params x).t i < (univ.filter fun w : Fin (keyData x C).n =>
      (w ≠ v ∧ (rd (.notice i w v)).isSome) ∨ (w = v ∧ (sl i).own = some v)).card) ∧
    (∀ w, (rd (.notice i w v)).isSome → (sl i).sel = true) ∧ ((sl i).own = some v → (sl i).sel = true)) ∧
  -- (D2), (D3)
  (∀ i : Fin (params x).h, ((sl i).sel = true → (sl i).lst = ∅) ∧ (sl i).thr.isSome = (sl i).wit.isSome ∧
    ((sl i).sel = true → (sl i).thr = none) ∧ (∀ y, (sl i).wit = some y → y ∉ (sl i).lst) ∧
    ((sl i).wit.isSome → (sl i).cpW = (sl i).thr)) ∧
  -- (D4) on received copies
  (∀ (i : Fin (params x).h) u pl, rd (.copyL i u v) = some pl → dec1 b (3 * 4 ^ (i : ℕ)) u pl = some (sl i).own) ∧
  (∀ (i : Fin (params x).h) u pl, rd (.copyW i u v) = some pl → dec1 b (3 * 4 ^ (i : ℕ)) u pl = some (sl i).own) ∧
  -- (D5) at the issuer
  (∀ i : Fin (params x).h, ((sl i).ctO.isSome ↔ (sl i).own.isSome) ∧ (∀ w, ((sl i).ctL w).isSome ↔ w ∈ (sl i).lst) ∧
    ((sl i).ctW.isSome ↔ (sl i).wit.isSome)) ∧
  (∀ (i : Fin (params x).h) kd ce q, claimOf sl v i kd = some (ce, q) →
    (∀ j < (i : ℕ), (certAt ce q j).1 ∈ ball (params x) b (2 * 4 ^ j) (certAt ce q (j + 1)).1 ∧
      (certAt ce q j).2 ∈ ball (params x) b (4 ^ j) (certAt ce q (j + 1)).2 ∧
      (certAt ce q j).1 ∈ ball (params x) b (3 * 4 ^ (i : ℕ)) v ∧ (certAt ce q j).2 ∈ ball (params x) b (3 * 4 ^ (i : ℕ)) v) ∧
    namedOrigin ce q ∈ G0 (params x) b ∧
    ∀ j : Fin (params x).h, (j : ℕ) < i →
      ((certAt ce q j).1 = v → xPart (sl j) v (certAt ce q j).2 (certAt ce q (j + 1)).1
        (certAt ce q (j + 1)).2) ∧
      ((certAt ce q j).2 = v → yPart (sl j) (certAt ce q (j + 1)).2)) ∧
  -- (D5) at the homes
  (∀ (i : Fin (params x).h) kd u (j : Fin (params x).h) role pl, rd (.cert i kd u j role v) = some pl →
    ∃ q4, dec4 b (3 * 4 ^ (i : ℕ)) u pl = some q4 ∧
      if role then q4.2.1 = v ∧ yPart (sl j) q4.2.2.2
      else q4.1 = v ∧ xPart (sl j) v q4.2.1 q4.2.2.1 q4.2.2.2) ∧
  -- (D6), (D7)
  (InV sl (params x).h ↔ v ∈ Vh b) ∧
  (∀ i : Fin (params x).h, ¬ InV sl i → sl i = Slot.fixed (keyData x C).n i) ∧
  -- entry domains
  (∀ s k y, core.af s k = some y → y ∈ ball (params x) b (4 ^ ((k : ℕ) + 1)) v) ∧
  (∀ g, core.as = some g → ∀ s k y, g s k = some y → y ∈ ball (params x) b (4 ^ ((params x).hbar + 1 + k)) v) ∧
  -- (L1)
  (∀ s (h0 : 0 < (params x).hbar), core.af s ⟨0, h0⟩ = pstepL sl s 0 v) ∧
  (∀ g, core.as = some g → ∀ s (h0 : 0 < (params x).h - (params x).hbar), g s ⟨0, h0⟩ = pstepL sl s (params x).hbar v) ∧
  -- (L2)
  (∀ s (k : ℕ) (hk : k + 1 < (params x).hbar), core.af s ⟨k, by omega⟩ = none → core.af s ⟨k + 1, hk⟩ = none) ∧
  (∀ g, core.as = some g → ∀ s (k : ℕ) (hk : k + 1 < (params x).h - (params x).hbar),
    g s ⟨k, by omega⟩ = none → g s ⟨k + 1, hk⟩ = none) ∧
  -- (L3) where the entry is the task itself
  (∀ s (k : ℕ) (hk : k + 1 < (params x).hbar), core.af s ⟨k, by omega⟩ = some v →
    core.af s ⟨k + 1, hk⟩ = pstepL sl s (k + 1) v) ∧
  (∀ g, core.as = some g → ∀ s (k : ℕ) (hk : k + 1 < (params x).h - (params x).hbar),
    g s ⟨k, by omega⟩ = some v → g s ⟨k + 1, hk⟩ = pstepL sl s ((params x).hbar + 1 + k) v) ∧
  -- (L3) and (H) on received array links
  (∀ s (k : Fin (params x).hbar) w pl, rd (.arrF s k w v) = some pl →
    ∃ ol, decArr b (4 ^ ((k : ℕ) + 2)) w (decide ((k : ℕ) + 1 < (params x).hbar)) pl = some ol ∧
      ((k : ℕ) + 1 < (params x).hbar → ol.1 = pstepL sl s ((k : ℕ) + 1) v) ∧ ∀ ins ∈ ol.2, HomeOK b sl v ins) ∧
  (∀ s (k : Fin ((params x).h - (params x).hbar)) w pl, rd (.arrS s k w v) = some pl →
    ∃ ol, decArr b (4 ^ ((params x).hbar + 2 + k)) w (decide ((k : ℕ) + 1 < (params x).h - (params x).hbar)) pl = some ol ∧
      ((k : ℕ) + 1 < (params x).h - (params x).hbar → ol.1 = pstepL sl s ((params x).hbar + 1 + k) v) ∧ ∀ ins ∈ ol.2, HomeOK b sl v ins) ∧
  -- (L4)
  (core.as.isSome ↔ InV sl (params x).hbar) ∧
  -- (L5)
  (∀ s k, (core.lf s k).toL = insListWord ((baseIns s).filter fun ins => ins.1.lvl = (k : ℕ) + 1)) ∧
  (∀ s, (core.ljn s).toL = insListWord ((baseIns s).filter fun ins => (params x).hbar < ins.1.lvl)) ∧
  (∀ s k, (core.ls s k).toL = insListWord ((jIns s).filter fun ins => ins.1.lvl = (params x).hbar + 1 + k)) ∧
  (∀ s k, (core.lf s k).toL ≠ [] → (core.af s k).isSome) ∧
  (∀ s, (core.ljn s).toL ≠ [] → (jtgt core v s).isSome) ∧
  (∀ s k, (core.ls s k).toL ≠ [] → ∃ g, core.as = some g ∧ (g s k).isSome) ∧
  -- (H)
  (∀ s, ∀ ins ∈ baseIns s, ins.1.lvl = 0 → HomeOK b sl v ins) ∧
  (∀ s k, core.af s k = some v → ∀ ins ∈ (decIns (core.lf s k).toL).getD [], HomeOK b sl v ins) ∧
  (∀ g, core.as = some g → ∀ s k, g s k = some v →
    ∀ ins ∈ (decIns (core.ls s k).toL).getD [], HomeOK b sl v ins)

variable (b) in
/-- The payloads received at the vertex `z` on *assembly* links from other cells (sender, `k`,
payload). -/
def rcAext {m : ℕ} (rd : RL x C b m → Option (List Bool)) (z : PV x C b) :
    Finset (PV x C b × ℕ × List Bool) :=
  ((univ : Finset (Fin (KmaxG x + 1) × PV x C b)).filter fun q => (rd (.asmT q.1 q.2 z)).isSome).image
      (fun q => (q.2, (q.1 : ℕ), (rd (.asmT q.1 q.2 z)).getD [])) ∪
    ((univ : Finset (Fin (KmaxG x + 1) × Fin (2 * (keyData x C).r'))).filter fun q =>
      (rd (.asmP q.1 q.2 z)).isSome ∧ (portV (b := b) q.2).isSome).image
      (fun q => ((((portV (b := b) q.2).map Subtype.val)).getD z, (q.1 : ℕ), (rd (.asmP q.1 q.2 z)).getD []))

variable (b) in
/-- **The vertex checks of a task cell `δ_v`** of `ℒ_{𝔟,F,𝔛}`: (G0) (the anchor is present; a hosted
port is present exactly if it is the issuer's port of a retained arc issued at `v` or it receives
the *edge* payload of its arc; the issuer's port of an arc names an existing port at the other end;
an absent slot receives no assembly payload; a pointer between two slots of the cell names a
present slot; the vertices that `𝔛` names as hosts or terminals are present); and at every present
vertex (C1), (C2) and (C5)-(C7) (`VChecks12G`, `VChecks567G`) with the neighbours read from the
slots and the presence of the slots, the received *edge* payload (or the fields of the issuer's port
in the same cell) and the received assembly payloads (and the pointers inside the cell). -/
def VertChk (m : ℕ) (X : Expo.Cand (nPV x C b)) (v : Fin (keyData x C).n) (core : TaskCore x C)
    (vs : VS b v) (rd : RL x C b m → Option (List Bool)) : Prop :=
  let sl := core.sl
  let rcE : AtTask b v → Option (List Bool) := fun z =>
    match incSlot z.1 with
    | some .item => (issuerOf z.1).bind fun z0 =>
        if h0 : pTask z0 = v ∧ pKind z0 ≠ 1 then (vs ⟨z0, h0⟩).bind fun val =>
          if otherPort sl z0 = some z.1 then some (payWordG .item val.1.1.own) else none
        else rd (.edgeH z0 z.1)
    | some .dumL => if h : 0 < (v : ℕ) then rd (.dummy ⟨v - 1, by omega⟩) else none
    | _ => none
  let rcA : PV x C b → Finset (PV x C b × ℕ × List Bool) := fun z =>
    rcAext b rd z ∪ ((univ : Finset (Fin (KmaxG x + 1) × AtTask b v)).filter fun q =>
      ∃ val, vs q.2 = some val ∧ val.1.2.ptr = some (z, q.1)).image fun q =>
        (q.2.1, (q.1 : ℕ), match vs q.2 with
          | some val => nodeWordG b q.2.1 (val.1.2.out q.2.1) val.1.2.recs
          | none => [])
  -- (G0)
  (∀ z : AtTask b v, pKind z.1 = 0 → (vs z).isSome) ∧
  (∀ z : AtTask b v, pKind z.1 = 2 → ((vs z).isSome ↔
    ((IsIssuerPort z.1 ∧ (otherEnd sl z.1).isSome) ∨ (¬ IsIssuerPort z.1 ∧ (rcE z).isSome)))) ∧
  (∀ z : AtTask b v, IsIssuerPort z.1 → (vs z).isSome → (otherPort sl z.1).isSome) ∧
  (∀ z : AtTask b v, vs z = none → rcA z.1 = ∅) ∧
  (∀ z : AtTask b v, ∀ val, vs z = some val → ∀ p kk, val.1.2.ptr = some (p, kk) →
    ∀ h : pTask p = v ∧ pKind p ≠ 1, (vs ⟨p, h⟩).isSome) ∧
  (∀ z : AtTask b v, (z.1 ∈ X.hosts ∨ z.1 ∈ X.terms) → (vs z).isSome) ∧
  -- (C1), (C2), (C5)-(C7)
  ∀ z : AtTask b v, ∀ val, vs z = some val →
    VChecks12G b z.1 val.1.1 ∧ VChecks567G b X z.1 val.1.1 val.1.2 (nbT sl vs z.1) (rcE z) (rcA z.1)

variable (b) in
/-- **The checks of a position cell** (T): the transcript is present exactly if the mark bit is `1`
or a *request* link is received; then (by its domain) it is a transcript of at most `c_tr λ` bits
along which `P_𝔭` outputs `1`, with one valid code of the test's width per prefix test; the halves
and the evaluation checks on operands without home hold at `𝔭`. -/
def PosChk (m : ℕ) (q : Fin (M0 (params x) b)) (pv : PosV x C) (rd : RL x C b m → Option (List Bool)) :
    Prop :=
  let p := posOf b q
  (pv.2.isSome ↔ (pv.1 = true ∨ ∃ ς : Fin m, (rd (.request ς q)).isSome)) ∧
  ∀ pc, pv.2 = some pc →
    match replay (params x) (keyData x C) (checkProg (params x)) pc.1.1 with
    | some (obs, _) =>
      (∀ ob ∈ obs, match ob with
        | .half o j bit => o.home = none → ∃ w, evalNH b p o.desc = some w ∧ w[j - 1]? = some bit
        | _ => True) ∧
      ∀ (j : ℕ) e κ, (prefTests obs)[j]? = some e → pc.1.2[j]? = some κ →
        ∀ o ∈ [e.1, e.2.1], o.home = none →
          ∃ w, evalNH b p o.desc = some w ∧ e.2.2 ≤ w.length ∧ κ.check e.2.2 (wordFin e.2.2 w)
    | none => False

/-- The relation received on the *outcome* link of the test pair `t` (indexed as in Batch 7). -/
def relAt {m : ℕ} (rd : RL x C b m → Option (List Bool)) (t : Fin (Batch7.PF.r' x)) : Option Batch7.PF.Rel :=
  (rd (.outcome (Fin.cast (r'_eqG x C).symm t))).bind Batch7.PF.relOfWord

/-- (R) at a row cell: `Y_ς ⊆ ς`. -/
def rowChk (S : List (Row (keyData x C))) (ς : Fin S.length) (Y : Row (keyData x C)) : Prop := Y ⊆ S.get ς

variable (b) in
/-- **The checks of `ℒ_{𝔟,F,𝔛}`** at a cell: `CoreChk` and `VertChk` at a task cell; (C1), (C2),
(C5)-(C7) at the vertex of a port cell; (C3) at a constraint cell (`ϖ_c = 1` on the received
relations); (C4) at a test cell; (R) `Y_ς ⊆ ς` at a row cell; (T) at a position cell. -/
def ChkM (S : List (Row (keyData x C))) (X : Expo.Cand (nPV x C b)) :
    (δ : GCell x C b S.length) → LVm b S.length δ → (RL x C b S.length → Option (List Bool)) → Prop
  | .inl v, z, rd => CoreChk b S.length v z.1 rd ∧ VertChk b S.length X v z.1 z.2 rd
  | .inr (.inl q), f, rd => match portV (b := b) q with
    | some zz =>
      let rcE : Option (List Bool) :=
        if h : (q : ℕ) % 2 = 1 then rd (.edgeP ⟨q / 2, by omega⟩) else none
      VChecks12G b zz.1 ((f : PX b q) zz).1.1 ∧
        VChecks567G b X zz.1 (f zz).1.1 (f zz).1.2 (nbP zz.1 (rd (.copy (pTask zz.1)))) rcE
          (rcAext b rd zz.1)
    | none => True
  | .inr (.inr (.inl c)), _, rd =>
    let c' : Fin (Batch7.PF.nc x) := Fin.cast rfl c
    (∀ t ∈ Batch7.PF.testsOfCon c', (relAt rd t).isSome) ∧
      Batch7.PF.varpiRel c' (fun t => (relAt rd t).getD .eq) = 1
  | .inr (.inr (.inr (.inl u))), z, rd =>
    if h : (keyData x C).r' - x.U.card + (u : ℕ) < (keyData x C).r' then
      (rd (.outcome ⟨_, h⟩)).bind Batch7.PF.relOfWord = some (z : Batch7.PF.Rel)
    else False
  | .inr (.inr (.inr (.inr (.inl ς)))), Y, _ => rowChk S ς Y
  | .inr (.inr (.inr (.inr (.inr q)))), pv, rd => PosChk b S.length q pv rd

variable (b) in
/-- **The checks of the trial system**: `CoreChk` at a task cell, (R) at a row cell, (T) at a
position cell, none elsewhere. -/
def ChkT (S : List (Row (keyData x C))) :
    (δ : GCell x C b S.length) → LVt b S.length δ → (RL x C b S.length → Option (List Bool)) → Prop
  | .inl v, z, rd => CoreChk b S.length v z rd
  | .inr (.inr (.inr (.inr (.inl ς)))), Y, _ => rowChk S ς Y
  | .inr (.inr (.inr (.inr (.inr q)))), pv, rd => PosChk b S.length q pv rd
  | _, _, _ => True

end Checks

/-! ## Additive quantities and the two local systems -/

section Systems

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)}

/-- The additive quantities of a present vertex: grade, exponent and negative-sign indicator of the
tree code of its designated edge (if not in `T`), and `F_z`. -/
def vAdd {z : PV x C b} (val : VValG b z) : Fin 11 → ℤ := fun i =>
  match (i : ℕ), val.1.1.own.code, val.1.1.own.mb with
  | 0, some cd, false => cd.1.ρ
  | 1, some cd, false => Batch7.PF.cexp (wN x C) cd.1
  | 2, some cd, false => if cd.1.plus then 0 else 1
  | 3, _, _ => (val.1.2.Fv : ℕ)
  | _, _, _ => 0

/-- The additive quantities of a position cell: the mark bit, and the total grade, total exponent
and number of negative codes of its prefix codes. -/
def posAdd (pv : PosV x C) : Fin 11 → ℤ := fun i =>
  let cs : List (ℕ × Codes.Code) := match pv.2 with
    | some pc => (prefLs x C pc.1.1).zip pc.1.2
    | none => []
  match (i : ℕ) with
  | 4 => if pv.1 then 1 else 0
  | 5 => ((cs.map fun e => (e.2.ρ : ℤ))).sum
  | 6 => ((cs.map fun e => (codeExpo e.1 e.2 : ℤ))).sum
  | 7 => ((cs.map fun e => if e.2.plus then (0 : ℤ) else 1)).sum
  | _ => 0

/-- The additive quantities of a row cell: `|Y_ς|`, `(|Y_ς| - 1)_+`, `|Y_ς| mod 2`. -/
def rowAdd (Y : Row (keyData x C)) : Fin 11 → ℤ := fun i =>
  match (i : ℕ) with
  | 8 => Y.card
  | 9 => (Y.card - 1 : ℕ)
  | 10 => (Y.card % 2 : ℕ)
  | _ => 0

variable (b) in
/-- **The additive quantities of `ℒ_{𝔟,F,𝔛}`** (eleven coordinates, modelling choice 7). -/
def addM (m : ℕ) : (δ : GCell x C b m) → LVm b m δ → Fin 11 → ℤ
  | .inl v, z, i => ∑ a : AtTask b v, match (z : TaskCore x C × VS b v).2 a with
    | some val => vAdd val i
    | none => 0
  | .inr (.inl q), f, i => match portV (b := b) q with
    | some zz => vAdd ((f : PX b q) zz) i
    | none => 0
  | .inr (.inr (.inr (.inr (.inl _)))), Y, i => rowAdd Y i
  | .inr (.inr (.inr (.inr (.inr _)))), pv, i => posAdd pv i
  | _, _, _ => 0

variable (b) in
/-- The additive quantities of the trial system (rows and positions). -/
def addT (m : ℕ) : (δ : GCell x C b m) → LVt b m δ → Fin 11 → ℤ
  | .inr (.inr (.inr (.inr (.inl _)))), Y, i => rowAdd Y i
  | .inr (.inr (.inr (.inr (.inr _)))), pv, i => posAdd pv i
  | _, _, _ => 0

variable (b) in
/-- **The local system `ℒ_{𝔟,F,𝔛}`** of the general route for the rows `S` (the rows `𝒮_𝔟` of the
branch in the reduction) and a candidate `𝔛` over `V^pot(𝔟)` (it does not depend on the class and
the case, which enter through the outer index): cells and blocks of `enc:def-blocks`, the local
values `LVm`, the potential links `OKm` with senders, receivers, types and payloads, the checks
`ChkM`, the additive quantities `addM`, and the output `y_u = 1[oc_u = <]` at `δ_u`. -/
def Lsys (S : List (Row (keyData x C))) (X : Expo.Cand (nPV x C b)) : Loc.LocalSystem x.U.card where
  Cell := GCell x C b S.length
  J := JG x
  blk := blkG x C b S.length
  X := LVm b S.length
  Link := {l : RL x C b S.length // OKm S l}
  snd ψ := sndR ψ.1
  rcv ψ := rcvR ψ.1
  rcv_ne ψ := ψ.2.2
  Ty := TyG x
  ty ψ := tyR ψ.1
  pay ψ := payM b S.length ψ.1
  chk δ z rc := decide (ChkM b S X δ z fun l =>
    if h : OKm S l ∧ rcvR l = δ then rc ⟨⟨l, h.1⟩, h.2⟩ else none)
  k := 11
  add := addM b S.length
  cellU u := .inr (.inr (.inr (.inl u)))
  ups _ z := decide ((z : Batch7.PF.Rel) = .lt)

variable (b) in
/-- **The trial system `ℒ^tr_{𝔟,𝒮}`**: the cells of `enc:def-blocks` with row cells for the rows
of `S`, the local values `LVt`, the links of kinds record, request, base, array and junction, the
checks `ChkT`, the additive quantities `addT`, and no outputs (`U = ∅`). -/
def Ltr (S : List (Row (keyData x C))) : Loc.LocalSystem 0 where
  Cell := GCell x C b S.length
  J := JG x
  blk := blkG x C b S.length
  X := LVt b S.length
  Link := {l : RL x C b S.length // OKt S l}
  snd ψ := sndR ψ.1
  rcv ψ := rcvR ψ.1
  rcv_ne ψ := ψ.2.1.2
  Ty := TyG x
  ty ψ := tyR ψ.1
  pay ψ := payT b S.length ψ.1
  chk δ z rc := decide (ChkT b S δ z fun l =>
    if h : OKt S l ∧ rcvR l = δ then rc ⟨⟨l, h.1⟩, h.2⟩ else none)
  k := 11
  add := addT b S.length
  cellU := Fin.elim0
  ups := fun u => Fin.elim0 u

end Systems

end

end G

end PaperII.Batch8
