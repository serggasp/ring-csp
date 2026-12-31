module

public import RingCSP.SpecSparsify2
public import RingCSP.Sparse
public import RingCSP.WFree.PtDefs
public import RingCSP.Cont.PMDefs

@[expose] public section

namespace RingCSP.Sparse2

open Groundwork RingCSPSpecSparsify RingCSPSpecSparsify2 RingCSP.ContSp RingCSP.WFree

/-! ## Arithmetic of `𝔽₂[z]/(f)` on bit lists -/

/-- Coordinatewise xor. -/
def gfAdd (x y : List Bool) : List Bool := List.zipWith (fun a b => a != b) x y

/-- `z · x mod f` (`fl` the low coefficients of the monic `f`). -/
def gfZ (fl x : List Bool) : List Bool :=
  if x.getLastD false then gfAdd (false :: x.dropLast) fl else false :: x.dropLast

/-- The zero element (length `|fl|`). -/
def gfZero (fl : List Bool) : List Bool := fl.map fun _ => false

/-- The element `1` (length `|fl|`). -/
def gfOne (fl : List Bool) : List Bool :=
  match fl with
  | [] => []
  | _ :: t => true :: t.map fun _ => false

/-- `x · y mod f`, Horner's rule in the coefficients of `y`. -/
def gfMul (fl x y : List Bool) : List Bool :=
  y.foldr (fun b acc => if b then gfAdd (gfZ fl acc) x else gfZ fl acc) (gfZero fl)

/-- `⟨x, y⟩ ∈ ℤ/2`: the parity of the coordinates where both are `1`. -/
def gfIp (x y : List Bool) : Bool := (List.zipWith (· && ·) x y).foldr (fun a b => a != b) false

/-- The monic polynomial `z^{|fl|} + Σ fl_i z^i`. -/
noncomputable def polyOf (fl : List Bool) : Polynomial (ZMod 2) :=
  Polynomial.X ^ fl.length + ∑ i : Fin fl.length, (if fl[i] then 1 else 0) * Polynomial.X ^ (i : ℕ)

/-- The polynomial with coefficient list `cf` (low first). -/
noncomputable def polyOfCoeffs (cf : List Bool) : Polynomial (ZMod 2) :=
  ∑ i : Fin cf.length, (if cf[i] then 1 else 0) * Polynomial.X ^ (i : ℕ)

/-- The remainder of `Σ cf_i z^i` modulo the monic polynomial with low coefficients `gl`. -/
def polyRem (gl cf : List Bool) : List Bool :=
  cf.foldr (fun b r => if b then gfAdd (gfZ gl r) (gfOne gl) else gfZ gl r) (gfZero gl)

/-- `g ∣ f` for monic `g`, `f` given by their low coefficients. -/
def divides (gl fl : List Bool) : Bool := !(polyRem gl (fl ++ [true])).any id

/-- The element `Σ x_i z^i` of `(ℤ/2)[z]/(f)` (`f = polyOf fl`); a ring for every `fl`, a field
when `polyOf fl` is irreducible. -/
noncomputable def gfToF (fl x : List Bool) : AdjoinRoot (polyOf fl) :=
  ∑ i : Fin x.length, (if x[i] then 1 else 0) * AdjoinRoot.root (polyOf fl) ^ (i : ℕ)

/-- `ξ^v` on bit lists (`v` multiplications by `ξ`, from `1`). -/
def gfPow (fl ξ : List Bool) (v : ℕ) : List Bool := (fun acc => gfMul fl acc ξ)^[v] (gfOne fl)

/-! ## The irreducible polynomial -/

/-- The `t`-th monic candidate of degree `μ` (`t < 2^μ`). -/
def candOf (μ t : ℕ) : List Bool := (Nat.bits (2 ^ μ + t)).dropLast

/-- The `s`-th monic candidate divisor (degree `≥ 1`). -/
def divIdx (s : ℕ) : List Bool := (Nat.bits (s + 2)).dropLast

/-- No monic polynomial of degree `1, …, ⌊μ/2⌋` divides `f` (`μ = |fl|`). -/
def irrTest (fl : List Bool) : Bool :=
  (List.range (2 ^ (fl.length / 2 + 1) - 2)).all fun s => !divides (divIdx s) fl

/-- The index of the first candidate of degree `μ` that passes `irrTest`. -/
def firstIrr (μ : ℕ) : ℕ := ((List.range (2 ^ μ)).find? fun t => irrTest (candOf μ t)).getD 0

/-- The field polynomial of degree `μ`. -/
def fieldOf (μ : ℕ) : List Bool := candOf μ (firstIrr μ)

/-- `2^k` from the pad (`2^{min k |pad|}`), so that it is polynomial in the pad. -/
def pow2P (pad : List Unit) (k : ℕ) : ℕ := (pad.take k).foldl (fun a _ => 2 * a) 1

/-- `irrTest` as a loop: on `(pad, fl)`. -/
def irrM : Stepped (List Unit × List Bool) Bool :=
  Stepped.foldRange (fun x : List Unit × List Bool => pow2P x.1 (x.2.length / 2 + 1) - 2)
    (Stepped.ofFun fun p : (List Unit × List Bool) × ℕ => !divides (divIdx p.2) p.1.2)
    (fun acc _ b => acc && b) (fun _ => true)

/-- The candidate `t` of degree `μ` from the pad. -/
def candP (pad : List Unit) (μ t : ℕ) : List Bool := (Nat.bits (pow2P pad μ + t)).dropLast

/-- The first passing index so far. -/
def firstUpd (acc : Option ℕ) (t : ℕ) (b : Bool) : Option ℕ :=
  match acc with
  | some s => some s
  | none => if b then some t else none

/-- The field search: on `(pad, μ)`, the first candidate of degree `μ` that passes `irrTest`. -/
def fieldM : Stepped (List Unit × ℕ) (List Bool) :=
  Stepped.bind
    (Stepped.foldRange (fun x : List Unit × ℕ => pow2P x.1 x.2)
      (Stepped.mapIn (fun p : (List Unit × ℕ) × ℕ => (p.1.1, candP p.1.1 p.1.2 p.2)) irrM)
      firstUpd (fun _ => none))
    (Stepped.ofFun fun q : (List Unit × ℕ) × Option ℕ => candP q.1.1 q.1.2 (q.2.getD 0))

/-- A bound on the rounds of `fieldM` on `μ`. -/
def fieldT (μ : ℕ) : ℕ := 16 * 4 ^ μ + 16

/-! ## The sets `C ⊆ [c]` with `|C| ≤ a` -/

/-- Go up: increment the last element that can be incremented (reversed list `R`, head = last). -/
def combUp (c : ℕ) : List ℕ → Option (List ℕ)
  | [] => none
  | x :: R => if x + 1 ≤ c then some ((x + 1) :: R) else combUp c R

/-- The preorder successor of `R` (reversed increasing list of elements of `[c]`, `|R| ≤ a`). -/
def combNextR (c a : ℕ) (R : List ℕ) : Option (List ℕ) :=
  if R.length < a ∧ R.headD 0 < c then some ((R.headD 0 + 1) :: R) else combUp c R

/-- The orbit of `nxt` from `o`, at most `k` points. -/
def orbitL {τ : Type} (nxt : τ → Option τ) : ℕ → Option τ → List τ
  | 0, _ => []
  | _ + 1, none => []
  | k + 1, some x => x :: orbitL nxt k (nxt x)

/-- The sets `C` in the order of the search (as decreasing lists). -/
def combList (c a : ℕ) : List (List ℕ) := orbitL (combNextR c a) (2 ^ c + 1) (some [])

/-! ## The list `𝓛_{N,a,c}` -/

/-- The context `(pad, N, a, c, P, fl)`. -/
abbrev LCtx : Type := List Unit × ℕ × ℕ × ℕ × ℕ × List Bool

/-- An index `(hi, R, p)`. -/
abbrev LIdx : Type := ℕ × List ℕ × ℕ

/-- `μ = ⌈log₂ N⌉ + 2a`. -/
def lMu (N a : ℕ) : ℕ := Nat.clog 2 N + 2 * a

/-- The pad. -/
def lcPad (lc : LCtx) : List Unit := lc.1
/-- `N`. -/
def lcN (lc : LCtx) : ℕ := lc.2.1
/-- `a`. -/
def lcA (lc : LCtx) : ℕ := lc.2.2.1
/-- `c`. -/
def lcC (lc : LCtx) : ℕ := lc.2.2.2.1
/-- `P`. -/
def lcP (lc : LCtx) : ℕ := lc.2.2.2.2.1
/-- The field polynomial. -/
def lcFl (lc : LCtx) : List Bool := lc.2.2.2.2.2

/-- The number of hash entries `(P − 1) P`. -/
def lHL (lc : LCtx) : ℕ := ((lcP lc) - 1) * (lcP lc)

/-- The number of pairs `4^μ = 2^{2|fl|}` (from the pad). -/
def lQ (lc : LCtx) : ℕ := pow2P (lcPad lc) (2 * (lcFl lc).length)

/-- The first index. -/
def lopStart (lc : LCtx) : Option LIdx := if 0 < lHL lc ∧ 0 < lQ lc then some (0, [], 0) else none

/-- The next index: `p`, then `R`, then `hi`. -/
def lopNext (lc : LCtx) (x : LIdx) : Option LIdx :=
  if x.2.2 + 1 < lQ lc then some (x.1, x.2.1, x.2.2 + 1)
  else match combNextR (lcC lc) (lcA lc) x.2.1 with
    | some R => some (x.1, R, 0)
    | none => if x.1 + 1 < lHL lc then some (x.1 + 1, [], 0) else none

/-- The hash value `1 + ((θ v + θ') mod P) mod c` of the entry `hi`, `θ = 1 + hi/P`, `θ' = hi % P`. -/
def hashP (P c hi v : ℕ) : ℕ := 1 + (((1 + hi / P) * v + hi % P) % P) % c

/-- The entry `h^{-1}(C) ∩ g_{ξ,η}` of the index `x`, increasing. -/
def lopEntry (lc : LCtx) (x : LIdx) : List ℕ :=
  let B := pow2P (lcPad lc) (lcFl lc).length
  let ξ := (Nat.bits (B + x.2.2 / B)).dropLast
  let η := (Nat.bits (B + x.2.2 % B)).dropLast
  (((lcPad lc).take (lcN lc)).foldl (fun (st : List Bool × ℕ × List ℕ) _ =>
      (gfMul (lcFl lc) st.1 ξ, st.2.1 + 1,
        if x.2.1.contains (hashP (lcP lc) (lcC lc) x.1 (st.2.1 + 1)) && gfIp (gfMul (lcFl lc) st.1 ξ) η
        then st.2.2 ++ [st.2.1 + 1] else st.2.2))
    (gfOne (lcFl lc), 0, [])).2.2

/-- The indices in order (fuel: all of them, plus one). -/
def lopIdxList (lc : LCtx) : List LIdx :=
  orbitL (lopNext lc) (lHL lc * (2 ^ (lcC lc) + 1) * lQ lc + 1) (lopStart lc)

/-- The list `𝓛_{N,a,c}` of the context. -/
def lopListC (lc : LCtx) : List (List ℕ) := (lopIdxList lc).map (lopEntry lc)

/-- The length of the pad needed for `(N, a)`: `N` (the pass over `[N]`) and `2μ` (powers). -/
def lPadLen (N a : ℕ) : ℕ := N + 2 * lMu N a + 1

/-- The reachable contexts: a long pad, `P` the least prime `> N`, the field polynomial. -/
def LCtxOK (lc : LCtx) : Prop :=
  1 ≤ (lcN lc) ∧ 1 ≤ (lcA lc) ∧ (lcA lc) ≤ (lcC lc) ∧ lPadLen (lcN lc) (lcA lc) ≤ (lcPad lc).length ∧
    (lcP lc) = leastPrimeAbove (lcN lc) ∧ (lcFl lc) = fieldOf (lMu (lcN lc) (lcA lc))

/-- The context of `(N, a, c)` as `lwCoreM` builds it. -/
def lcOfIn (N a c : ℕ) : LCtx :=
  (List.replicate (lPadLen N a) (), N, a, c, leastPrimeAbove N, fieldOf (lMu N a))

/-! ## The fold over the entries -/

/-- The body `B` on `(x, entry)` for every entry of `𝓛` of the context `lcOf x`, folded by `g`. -/
def lopFoldM {X β γ : Type} [HasSize X] [HasSize β] [HasSize γ] (lcOf : X → LCtx)
    (B : Stepped (X × List ℕ) β) (g : γ → β → γ) (c₀ : X → γ) : Stepped X γ :=
  Stepped.foldWhile (fun x : X => (lopStart (lcOf x)).map fun i => (x, i))
    (fun p : X × LIdx => (lopNext (lcOf p.1) p.2).map fun i => (p.1, i))
    (Stepped.mapIn (fun p : X × LIdx => (p.1, lopEntry (lcOf p.1) p.2)) B)
    (fun acc _ b => g acc b) c₀

/-! ## Writing out (`LemLopsidedTM`) -/

/-- Pick the `i`-th entry: `(i, count, result)`. -/
def pickUpd {β : Type} (acc : ℕ × ℕ × Option β) (b : β) : ℕ × ℕ × Option β :=
  (acc.1, acc.2.1 + 1, if acc.2.1 = acc.1 then some b else acc.2.2)

/-- The input `(N, a, c, i)` from the word. -/
def lwPre (x : List Bool) : ℕ × ℕ × ℕ × ℕ :=
  let l := RingCSP.Group3.decNats x
  (l.headD 0, l.getD 1 0, l.getD 2 0, l.getD 3 0)

/-- The `i`-th entry: pad, prime, field, then the fold with `pickUpd`. -/
def lwCoreM : Stepped (ℕ × ℕ × ℕ × ℕ) (Option (List ℕ)) :=
  Stepped.bind (RingCSP.Cont.Pack.unaryM fun z : ℕ × ℕ × ℕ × ℕ => lPadLen z.1 z.2.1)
    (Stepped.bind (Stepped.mapIn (fun q : (ℕ × ℕ × ℕ × ℕ) × List Unit => q.1.1 + 1) primeFromM)
      (Stepped.bind
        (Stepped.mapIn (fun q : ((ℕ × ℕ × ℕ × ℕ) × List Unit) × ℕ =>
          (q.1.2, lMu q.1.1.1 q.1.1.2.1)) fieldM)
        (Stepped.mapOut
          (lopFoldM (fun q : (((ℕ × ℕ × ℕ × ℕ) × List Unit) × ℕ) × List Bool =>
              ((q.1.1.2, q.1.1.1.1, q.1.1.1.2.1, q.1.1.1.2.2.1, q.1.2, q.2) : LCtx))
            (Stepped.ofFun fun p : ((((ℕ × ℕ × ℕ × ℕ) × List Unit) × ℕ) × List Bool) × List ℕ => p.2)
            pickUpd (fun q => (q.1.1.1.2.2.2, 0, none)))
          fun r => r.2.2)))

/-- **The machine of `LemLopsidedTM`.** -/
def lopWriteM : Stepped (List Bool) (List Bool) :=
  Stepped.mapOut (Stepped.mapIn lwPre lwCoreM) optListWord

end RingCSP.Sparse2
