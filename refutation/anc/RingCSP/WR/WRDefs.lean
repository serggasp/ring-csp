module

public import RingCSP.WR.OSLPDefs
public import RingCSP.Group2.G2Defs
public import RingCSP.Main.MainDefs
public import VariableBound.Net.Defs
public import VariableBound.Params.Defs

@[expose] public section

namespace RingCSP.WR

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecWRate Finset
open Groundwork Groundwork.Prog PaddedDescent.F VariableBound VariableBound.Net
open ClauseBound.ParityChecks (LD Vof)
open PaddedDescent.F.Mark (qv)

/-! ## Weighted model counts over formulas of the port -/

/-- A weight: `0`, `1` or an oracle query. -/
inductive WE (Q : Type) where
  | zero
  | one
  | q (x : Q)

/-- The value of a weight. -/
def WE.ev {Q R : Type} [CommRing R] (h : Q → R) : WE Q → R
  | .zero => 0
  | .one => 1
  | .q x => h x

/-- The one-instruction program of a weight. -/
def WE.prog {Q : Type} : WE Q → List (OInstr Q)
  | .zero => [.zero]
  | .one => [.one]
  | .q x => [.query x]

/-- Weights `w v b` of the variables `v < n` at the values `b`. -/
abbrev Wts (Q : Type) (n : ℕ) : Type := Fin n → Bool → WE Q

/-- `σ` satisfies the formula `ψ` (variables `≥ n` read as `false`). -/
def SatF {n : ℕ} (ψ : Fml) (σ : Fin n → Bool) : Prop := ∀ C ∈ ψ, ∃ l ∈ C, Mark.ext σ l.1 = l.2

instance {n : ℕ} (ψ : Fml) (σ : Fin n → Bool) : Decidable (SatF ψ σ) := by
  unfold SatF; infer_instance

/-- The weight `Π_v w_v(σ_v)` of an assignment. -/
def uw {Q R : Type} [CommRing R] (h : Q → R) {n : ℕ} (w : Wts Q n) (σ : Fin n → Bool) : R :=
  ∏ v, (w v (σ v)).ev h

/-- The weighted model count `Z_w(ψ) = Σ_{σ ⊨ ψ} Π_v w_v(σ_v)`. -/
def ZW (R : Type) [CommRing R] {Q : Type} (h : Q → R) (n : ℕ) (ψ : Fml) (w : Wts Q n) : R :=
  ∑ σ : Fin n → Bool, if SatF ψ σ then uw h w σ else 0

/-- `P` computes `Z_w(ψ)` over every commutative ring with `2^ν = 0`. -/
def WRCorrect {Q : Type} (P : List (OInstr Q)) (ν n : ℕ) (ψ : Fml) (w : Wts Q n) : Prop :=
  ∀ (R : Type) [CommRing R], (2 : R) ^ ν = 0 → ∀ h : Q → R,
    (runO R h P).getLast? = some (ZW R h n ψ w)

/-! ## 1. Unary constraints -/

namespace Unary

variable (I : WRInst)

/-- The queries `(c, a)` of the constraints with nonempty scope; `y_{c,a}` is variable
`I.n + i` for the `i`-th of them. -/
noncomputable def ys : List I.Query :=
  (univ.filter fun q : I.Query => (I.scope q.1).Nonempty).toList

/-- The number of variables after the reduction. -/
noncomputable def nU : ℕ := I.n + (ys I).length

/-- The literals `(x, a x)`, `x ∈ S_c`, of the query `(c, a)`. -/
noncomputable def lits (q : I.Query) : List (ℕ × Bool) :=
  (I.scope q.1).attach.toList.map fun x => (x.1.val, q.2 x)

/-- The clauses saying `Y ↔ (the scope of q takes the values of q)`. -/
noncomputable def yCl (Y : ℕ) (q : I.Query) : Fml :=
  ((lits I q).map fun l => [(Y, false), l]) ++ [(Y, true) :: (lits I q).map fun l => (l.1, !l.2)]

/-- The formula after the reduction. -/
noncomputable def ψU : Fml :=
  I.F.map (fun cl => cl.map fun l => (l.1.val, l.2)) ++
    ((ys I).zipIdx.flatMap fun p => yCl I (I.n + p.2) p.1)

/-- The weights after the reduction: `1` on the old variables; `f_c(a)` at `y_{c,a} = 1`, `1` at
`y_{c,a} = 0`. -/
noncomputable def wU : Wts I.Query (nU I) := fun v b =>
  if v.val < I.n then .one
  else if b then (match (ys I)[v.val - I.n]? with
    | some q => .q q
    | none => .one)
  else .one

/-- The constant factor of the constraints with empty scope. -/
def cU (R : Type) [CommRing R] (f : I.Vals R) : R :=
  ∏ c, if I.scope c = ∅ then f c (fun _ => false) else 1

end Unary

/-! ## 3. Sparsification parameter, 4. heavy variables -/

/-- The sparsification parameter `s` (`ε = 2^{-s} ≈ (log n)^{-1/2}`). -/
def sW (k n : ℕ) : ℕ := max (UniformInK.s0U k) ((Nat.log 2 (Nat.log 2 n) + 1) / 2)

/-- `Δ = γ (⌊log₂ n⌋ + 1)` with `γ = 2^{2k(4s+17)}`. -/
def ΔW (k n : ℕ) : ℕ := 2 ^ UniformInK.betaU k (sW k n) * (Nat.log 2 n + 1)

/-- The variables in more than `Δ` clauses. -/
def heavy (n Δ : ℕ) (ψ : Fml) : Finset (Fin n) :=
  univ.filter fun v => Δ < (Mark.occ ψ v.val).length

/-- The variable `x` is heavy. -/
def inH {n : ℕ} (H : Finset (Fin n)) (x : ℕ) : Bool := decide (∃ v ∈ H, v.val = x)

/-- The assignments of the heavy variables (as assignments of all variables, `false` off `H`). -/
def hAsg {n : ℕ} (H : Finset (Fin n)) : Finset (Fin n → Bool) :=
  univ.filter fun α => ∀ v, v ∉ H → α v = false

/-- `ψ` with the heavy variables fixed by `α`: satisfied clauses removed, heavy literals removed
from the others. -/
def restr {n : ℕ} (H : Finset (Fin n)) (α : Fin n → Bool) (ψ : Fml) : Fml :=
  (ψ.filter fun C => !(C.any fun l => inH H l.1 && (Mark.ext α l.1 == l.2))).map
    fun C => C.filter fun l => !inH H l.1

/-- The weights with the heavy variables fixed by `α`: weight `0` at the other value. -/
def wR {Q : Type} {n : ℕ} (w : Wts Q n) (H : Finset (Fin n)) (α : Fin n → Bool) : Wts Q n :=
  fun v b => if v ∈ H then (if b = α v then w v b else .zero) else w v b

/-! ## 5. Appendix D -/

/-- The number of nodes, about `n^{1/3}`. -/
def gW (n : ℕ) : ℕ := max 2 (2 ^ (Nat.log 2 n / 3))

/-- The parameters of Appendix D for `Φ` on `n` variables (Params of the port): `n̄`, `β`, `r̄`,
`t̄`, and the cut-off `M = r̄ + ν`. -/
def nbW (n Δ : ℕ) : ℕ := nbD n Δ
/-- `β`. -/
def βW (n Δ : ℕ) (Φ : Fml) : ℕ := AppVariables.beta n Φ.length (nbW n Δ)
/-- `r̄`. -/
def rbW (n Δ : ℕ) (Φ : Fml) : ℕ := rbD (βW n Δ Φ)
/-- `t̄`. -/
def tbW (n Δ : ℕ) (Φ : Fml) : ℕ := tbD Φ.length (nbW n Δ) (rbW n Δ Φ)
/-- `M = r̄ + ν`. -/
def MW (n Δ ν : ℕ) (Φ : Fml) : ℕ := rbW n Δ Φ + ν

/-- The list of checks: empty if `m ≤ n̄`; otherwise a list with the conditions of Step 2 and
`X = 0` (which exists, unit WR-C1). -/
noncomputable def chk (n Δ : ℕ) (Φ : Fml) : List (List ℕ) :=
  if Φ.length ≤ nbW n Δ then []
  else Classical.epsilon fun L =>
    StructD Φ.length (nbW n Δ) (rbW n Δ Φ) (tbW n Δ Φ) L ∧
      AppVariables.Xsum (Vof (n := n) Φ) (nbW n Δ) (chksD Φ.length L) = 0

/-- What the list of checks `chk` satisfies (unit WR-C1): well formed, `X = 0`, at most
`r̄ ≤ 13n` and at most `10n` checks, `n̄` as in the paper, rows of at most `16m/n̄` and at most
`sbMax Δ` clauses, loads at most `tbMax + 2`, at most `objMax` objects. -/
structure ChkOK (k n Δ : ℕ) (Φ : Fml) : Prop where
  wf : WfD k n (Φ, chk n Δ Φ)
  xzero : AppVariables.Xsum (Vof (n := n) Φ) (nbW n Δ) (chks (Φ, chk n Δ Φ)) = 0
  r_le : (chk n Δ Φ).length ≤ rbW n Δ Φ
  rb_le : rbW n Δ Φ ≤ 13 * n
  r10 : (chk n Δ Φ).length ≤ 10 * n
  isNb : AppVariables.IsNb n Δ (nbW n Δ)
  two_le : 2 ≤ nbW n Δ
  row : ∀ L ∈ chk n Δ Φ, nbW n Δ * L.length ≤ 16 * Φ.length
  sb : ∀ L ∈ chk n Δ Φ, L.length ≤ sbMax Δ
  col : ∀ e < Φ.length, colD (Φ, chk n Δ Φ) e ≤ tbMax n Δ + 2
  objs : (objs (Φ, chk n Δ Φ)).length ≤ objMax n Δ

/-- The weight of the value bits of a setting `z` of node `a`. -/
def uA {Q R : Type} [CommRing R] (h : Q → R) {n : ℕ} (g : ℕ) (w : Wts Q n) (a : ℕ)
    (z : List Bool) : R :=
  ∏ r ∈ range (qv g n), if hr : a * qv g n + r < n then (w ⟨_, hr⟩ (z.getD r false)).ev h else 1

/-- The value of the weighted network of the profile `y` (the sum F, `fl = true`): the product of
the weighted tables and of the agreement of the labels on every pair. -/
def VW (R : Type) [CommRing R] {Q : Type} (h : Q → R) (g n : ℕ) (D : Dat) (y : ℕ) (w : Wts Q n) :
    R :=
  ∑ z ∈ Fintype.piFinset fun a : Fin g => words (qv g n + (tch g n D a).length),
    (∏ a : Fin g, ((WD g n D y true a (z a) : ℤ) : R) * uA h g w a (z a)) *
      ∏ p ∈ pairs (Fin g),
        if labD g n D y p.1 p.2 (z p.1) = labD g n D y p.2 p.1 (z p.2) then (1 : R) else 0

/-! ### The network of a profile as a Ring CSP instance -/

/-- The pairs `a < b` of nodes. -/
def prs (g : ℕ) : Finset (Fin g × Fin g) := pairs (Fin g)

/-- A numbering of the pairs. -/
noncomputable def prEq (g : ℕ) : {p // p ∈ prs g} ≃ Fin (prs g).card := (prs g).equivFin

/-- The pair with number `i`. -/
noncomputable def prOf (g : ℕ) (i : Fin (prs g).card) : Fin g × Fin g := ((prEq g).symm i).1

/-- The label of `a` for `b`, as a number below `2^{c_{ab}}`. -/
def labNum (g n : ℕ) (D : Dat) (y a b : ℕ) (z : List Bool) : ℕ :=
  Nat.ofDigits 2 ((labD g n D y a b z).map fun x => if x then 1 else 0)

/-- The Ring CSP shape of the network of the profile `y`: a variable for every pair `{a, b}` with
`2^{c_{ab}+1}` values (one more bit than the labels, so that every domain has at least 2 values;
the values `≥ 2^{c_{ab}}` match no label), and a constraint for every node `a` on the pairs that
contain `a`. -/
noncomputable def netShape (g n : ℕ) (D : Dat) (y : ℕ) : Shape where
  n := (prs g).card
  m := g
  dom i := 2 ^ (capD g n D y (prOf g i).1 (prOf g i).2 + 1)
  dom_pos _ := by positivity
  scope a := univ.filter fun i => (prOf g i).1 = a ∨ (prOf g i).2 = a

/-- The other node of the pair `i` that contains `a`. -/
noncomputable def other (g : ℕ) (a : Fin g) (i : Fin (prs g).card) : Fin g :=
  if (prOf g i).1 = a then (prOf g i).2 else (prOf g i).1

/-- The settings of node `a` whose labels are the values `θ`. -/
noncomputable def agreeZ (g n : ℕ) (D : Dat) (y : ℕ) (a : Fin g)
    (θ : (netShape g n D y).Assign ((netShape g n D y).scope a)) : Finset (List Bool) :=
  (words (qv g n + (tch g n D a).length)).filter fun z =>
    ∀ i : (netShape g n D y).scope a, ((θ i : ℕ) = labNum g n D y a (other g a i.1) z)

/-- The value of the constraint of node `a` at the labels `θ`:
`Σ_z W_a(z) u_a(z) Π_b [θ_{ab} = label of z for b]`. -/
noncomputable def nodeVal {Q : Type} (R : Type) [CommRing R] (h : Q → R) (g n : ℕ) (D : Dat)
    (y : ℕ) (w : Wts Q n) : Fns (netShape g n D y) R :=
  fun a θ => ∑ z ∈ agreeZ g n D y a θ, ((WD g n D y true a z : ℤ) : R) * uA h g w a z

/-- The program of a node value: a sum over the agreeing settings of the table entry (an integer
constant) times the weights of the value bits. -/
noncomputable def nodeProg {Q : Type} (g n : ℕ) (D : Dat) (y : ℕ) (w : Wts Q n)
    (q : EvalIdx (netShape g n D y)) : List (OInstr Q) :=
  osumProg (fun z => obinop .mul (oInt (WD g n D y true q.1 z))
      (oprodProg (fun r : ℕ => if hr : q.1.val * qv g n + r < n then
          (w ⟨_, hr⟩ (z.getD r false)).prog else [.one]) (List.range (qv g n))))
    (agreeZ g n D y q.1 q.2).toList

/-- The program of one profile: the program `A₀` of `thm:rcsp-sqrt` for `netShape`, with its
queries replaced by the programs of the node values. -/
noncomputable def profProg {Q : Type} (A₀ : Alg) (g n : ℕ) (D : Dat) (y : ℕ) (w : Wts Q n) :
    List (OInstr Q) := by
  classical
  exact oSubst (nodeProg g n D y w) (univ : Finset (EvalIdx (netShape g n D y))).toList
    ((A₀ (netShape g n D y)).map (ofInstr _))

/-- The admissible profiles for `F` (`fl = true`). -/
def admList (k g n nb M : ℕ) (D : Dat) : List ℕ :=
  (List.range (nPr g D)).filter fun y => admD k g n nb M D true y

/-- The program for a sparse formula `Φ` (every variable in at most `Δ` clauses): the sum over the
admissible profiles of the programs of their networks, with the list of checks `chk`. -/
noncomputable def sparseProg {Q : Type} (A₀ : Alg) (k n Δ ν : ℕ) (Φ : Fml) (w : Wts Q n) :
    List (OInstr Q) :=
  osumProg (fun y => profProg A₀ (gW n) n (Φ, chk n Δ Φ) y w)
    (admList k (gW n) n (nbW n Δ) (MW n Δ ν Φ) (Φ, chk n Δ Φ))

/-- Brute force: the sum over the satisfying assignments of the products of the weights. -/
noncomputable def bruteProg {Q : Type} (n : ℕ) (ψ : Fml) (w : Wts Q n) : List (OInstr Q) :=
  osumProg (fun σ : Fin n → Bool => oprodProg (fun v => (w v (σ v)).prog) (List.finRange n))
    (univ.filter fun σ : Fin n → Bool => SatF ψ σ).toList

/-- The program for a formula `ψ` with nonempty clauses of width `≤ k` on `n` variables, `n`
large: sparsify; on every leaf fix the heavy variables in all ways; on every restricted formula
run `sparseProg` (or output `0` if it has an empty clause). -/
noncomputable def coreProg {Q : Type} (A₀ : Alg) (k n ν : ℕ) (ψ : Fml) (w : Wts Q n) :
    List (OInstr Q) :=
  osumProg (fun y => osumProg (fun α =>
      if [] ∈ restr (heavy n (ΔW k n) (RingCSP.Main.leafG y)) α (RingCSP.Main.leafG y) then [.zero]
      else sparseProg A₀ k n (ΔW k n) ν
        (restr (heavy n (ΔW k n) (RingCSP.Main.leafG y)) α (RingCSP.Main.leafG y))
        (wR w (heavy n (ΔW k n) (RingCSP.Main.leafG y)) α))
      (hAsg (heavy n (ΔW k n) (RingCSP.Main.leafG y))).toList)
    (RingCSP.Main.spLeaves k (sW k n) n ψ)

/-! ## 6. Costs -/

/-- `P = ⌈2P₀⌉` with the formula-free bounds `t̄ ≤ tbMax`, `r̄ ≤ 10n`, `s̄ ≤ sbMax`, on `gW n` nodes:
it bounds the width of the settings of a node. -/
def PW (n Δ : ℕ) : ℕ := PD (gW n) n Δ (tbMax n Δ) (10 * n) (sbMax Δ)

/-- A bound on the total `U` of the network of an admissible profile, for `M ≤ 13n + ν`. -/
def UW (k n Δ ν : ℕ) : ℕ :=
  6 * k * (n + LD Δ) + 2 * k * (13 * n + ν) * Nat.clog 2 (96 * Δ * LD Δ) + 2 * gW n ^ 2

/-- A bound on the number of numbers tried as profiles. -/
def nPrW (n Δ : ℕ) : ℕ := (objMax n Δ + 1) ^ (2 * gW n ^ 2)

/-- A bound on the length of the program of one node value (`2^{PW}` settings, each an integer
of at most `BD k M + 1` bits and at most `qv` weights). -/
def nodeCost (k n Δ ν : ℕ) : ℕ :=
  2 ^ PW n Δ * (4 * BD k (13 * n + ν) + 2 * qv (gW n) n + 20) + 1

/-- A bound on the number of node values: `g · 2^{P + g}` (the constraint widths are at most
`P + g`). -/
def nValW (n Δ : ℕ) : ℕ := gW n * 2 ^ (PW n Δ + gW n)

/-- The cost of one profile, for the constant `c₀` of `thm:rcsp-sqrt`. -/
noncomputable def profCost (c₀ : ℝ) (k n Δ ν : ℕ) : ℝ :=
  (nValW n Δ * (nodeCost k n Δ ν + 1) + 1 : ℕ) +
    (2 : ℝ) ^ (c₀ * RingCSP.Group2.rate ((UW k n Δ ν + gW n ^ 2 : ℕ) : ℝ) ((PW n Δ + gW n : ℕ) : ℝ)) +
    2 * nValW n Δ + 2

/-- The cost of a sparse formula: all profiles. -/
noncomputable def sparseCost (c₀ : ℝ) (k n Δ ν : ℕ) : ℝ :=
  nPrW n Δ * (profCost c₀ k n Δ ν + 1) + 1

/-- The cost of `coreProg`: at most `2^{⌊n/2^s⌋+1}` leaves, at most `2^{⌊kn/(⌊log₂ n⌋+1)⌋}`
assignments of the heavy variables of a leaf. -/
noncomputable def coreCost (c₀ : ℝ) (k n ν : ℕ) : ℝ :=
  (2 : ℝ) ^ (n / 2 ^ sW k n + 1) *
    ((2 : ℝ) ^ (k * n / (Nat.log 2 n + 1)) * (sparseCost c₀ k n (ΔW k n) ν + 1) + 1) + 1

/-- The length bound of `bruteProg`. -/
def bruteCost (n : ℕ) : ℕ := 2 ^ n * (3 * n + 4) + 1

end RingCSP.WR
