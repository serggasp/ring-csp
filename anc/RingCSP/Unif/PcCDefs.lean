module

public import Mathlib
public import RingCSP.Unif.PcUDefs

@[expose] public section

namespace RingCSP.Unif

open RingCSP.Rcsp RingCSP.Rcsp.Pc

/-! ### Operations as data -/

/-- Ring operations on a carrier `α`; `inv k` stands for `1/k`. -/
structure ROps (α : Type) where
  zero : α
  one : α
  add : α → α → α
  mul : α → α → α
  neg : α → α
  nat : ℕ → α
  inv : ℕ → α

/-- The operations of a commutative ring, with the given inverses. -/
def ringOps (R : Type) [CommRing R] (inv : ℕ → R) : ROps R :=
  ⟨0, 1, (· + ·), (· * ·), Neg.neg, Nat.cast, inv⟩

/-- Residues modulo `M` (natural numbers `< M`), with the given inverses. -/
def modOps (M : ℕ) (inv : ℕ → ℕ) : ROps ℕ :=
  ⟨0, 1 % M, fun a b => (a + b) % M, fun a b => (a * b) % M, fun a => (M - a % M) % M,
    fun k => k % M, inv⟩

/-- `f` maps the operations of `A` to those of `B`, and `inv k` for `1 ≤ k ≤ K`. -/
structure ROps.Hom {α β : Type} (A : ROps α) (B : ROps β) (f : α → β) (K : ℕ) : Prop where
  zero : f A.zero = B.zero
  one : f A.one = B.one
  add : ∀ a b, f (A.add a b) = B.add (f a) (f b)
  mul : ∀ a b, f (A.mul a b) = B.mul (f a) (f b)
  neg : ∀ a, f (A.neg a) = B.neg (f a)
  nat : ∀ k, f (A.nat k) = B.nat k
  inv : ∀ k, 1 ≤ k → k ≤ K → f (A.inv k) = B.inv k

namespace ROps

variable {α : Type} (A : ROps α)

/-- A sum. -/
def sum (l : List α) : α := l.foldr A.add A.zero

/-- `(-1)^i`. -/
def sgn (i : ℕ) : α := if i % 2 = 0 then A.one else A.neg A.one

/-- The sum of two vectors (entrywise). -/
def vadd (a b : List α) : List α := List.zipWith A.add a b

/-- A multiple of a vector. -/
def vscale (c : α) (a : List α) : List α := a.map (A.mul c)

/-- The sum of a list of vectors of length `n`. -/
def vsumN (n : ℕ) (l : List (List α)) : List α := l.foldr A.vadd (List.replicate n A.zero)

/-- An entry of a vector (`0` out of range). -/
def get (v : List α) (i : ℕ) : α := v.getD i A.zero

/-- An entry of a matrix. -/
def getM (X : List (List α)) (i j : ℕ) : α := A.get (X.getD i []) j

end ROps

/-! ### Partitions -/

/-- A list sorted into nonincreasing order. -/
def msort (l : List ℕ) : List ℕ := l.insertionSort (fun a b => b ≤ a)

/-- The partitions of all weights `≤ N`. -/
def allParts (N : ℕ) : List (List ℕ) := (List.range (N + 1)).flatMap partsL

/-- `z_μ = ∏_k k^{m_k} m_k!`. -/
def zC (μ : List ℕ) : ℕ := (μ.dedup.map fun k => k ^ μ.count k * (μ.count k).factorial).prod

/-- The coefficient of `∂^β t^σ`: `∏_k (m_k(σ))_{m_k(β)}` (falling factorials). -/
def fallC (σ β : List ℕ) : ℕ := (β.dedup.map fun k => Nat.descFactorial (σ.count k) (β.count k)).prod

/-- The conjugate partition (`j`-th part = number of parts `> j`). -/
def conjL (μ : List ℕ) : List ℕ := (List.range (μ.headD 0)).map fun j => (μ.filter fun p => j < p).length

/-- The index of a partition of `E` in `partsL E`. -/
def pidx (E : ℕ) (μ : List ℕ) : ℕ := (partsL E).idxOf μ

/-- The partition of `E` with index `i`. -/
def ppart (E i : ℕ) : List ℕ := (partsL E).getD i []

/-! ### Homogeneous vectors -/

variable {α : Type} (A : ROps α)

/-- The zero vector of weight `E`. -/
def zeroV (E : ℕ) : List α := (partsL E).map fun _ => A.zero

/-- The basis vector `t^μ` of weight `E`. -/
def basisV (E : ℕ) (μ : List ℕ) : List α := (partsL E).map fun ν => if ν = μ then A.one else A.zero

/-- The product of `a` (weight `E1`) and `b` (weight `E2`). -/
def vmul (E1 E2 : ℕ) (a b : List α) : List α :=
  (partsL (E1 + E2)).map fun κ => A.sum <|
    (List.range (partsL E1).length).flatMap fun i => (List.range (partsL E2).length).map fun j =>
      if msort (ppart E1 i ++ ppart E2 j) = κ then A.mul (A.get a i) (A.get b j) else A.zero

/-- Newton step for `h`: append `h_{n+1} = (1/(n+1)) Σ_{k ≤ n} t_{k+1} h_{n-k}`. -/
def hStep (tab : List (List α)) (n : ℕ) : List (List α) :=
  tab ++ [A.vscale (A.inv (n + 1)) (A.vsumN (partsL (n + 1)).length ((List.range (n + 1)).map
    fun k => vmul A (k + 1) (n - k) (basisV A (k + 1) [k + 1]) (tab.getD (n - k) [])))]

/-- Newton step for `e`: append `e_{n+1} = (1/(n+1)) Σ_{k ≤ n} (-1)^k t_{k+1} e_{n-k}`. -/
def eStep (tab : List (List α)) (n : ℕ) : List (List α) :=
  tab ++ [A.vscale (A.inv (n + 1)) (A.vsumN (partsL (n + 1)).length ((List.range (n + 1)).map
    fun k => A.vscale (A.sgn k) (vmul A (k + 1) (n - k) (basisV A (k + 1) [k + 1])
      (tab.getD (n - k) []))))]

/-- `[h_0, …, h_W]`. -/
def hTab (W : ℕ) : List (List α) := (List.range W).foldl (hStep A) [[A.one]]

/-- `[e_0, …, e_W]`. -/
def eTab (W : ℕ) : List (List α) := (List.range W).foldl (eStep A) [[A.one]]

/-- `∏_i tab[ρ_i]` (weight `ρ.sum`). -/
def productV (tab : List (List α)) (ρ : List ℕ) : List α :=
  (ρ.foldl (fun (acc : ℕ × List α) n => (acc.1 + n, vmul A acc.1 n acc.2 (tab.getD n [])))
    (0, [A.one])).2

/-- The Hall pairing of two vectors of weight `E`. -/
def hallV (E : ℕ) (a b : List α) : α :=
  A.sum ((List.range (partsL E).length).map fun i =>
    A.mul (A.nat (zC (ppart E i))) (A.mul (A.get a i) (A.get b i)))

/-! ### The Gram matrix, its inverse, the dual family, the coordinates -/

/-- `G[μ][ν] = ⟨h_μ, e_ν⟩` on `partsL E`. -/
def gramC (ht et : List (List α)) (E : ℕ) : List (List α) :=
  (partsL E).map fun μ => (partsL E).map fun ν => hallV A E (productV A ht μ) (productV A et ν)

/-- The product of two `d × d` matrices. -/
def mmul (d : ℕ) (X Y : List (List α)) : List (List α) :=
  (List.range d).map fun i => (List.range d).map fun j =>
    A.sum ((List.range d).map fun k => A.mul (A.getM X i k) (A.getM Y k j))

/-- The sum of two `d × d` matrices. -/
def madd (d : ℕ) (X Y : List (List α)) : List (List α) :=
  (List.range d).map fun i => (List.range d).map fun j => A.add (A.getM X i j) (A.getM Y i j)

/-- The identity matrix. -/
def mid (d : ℕ) : List (List α) :=
  (List.range d).map fun i => (List.range d).map fun j => if i = j then A.one else A.zero

/-- `Σ_{k < d} N^k`. -/
def neumann (d : ℕ) (N : List (List α)) : List (List α) :=
  ((List.range d).foldl (fun (st : List (List α) × List (List α)) _ =>
    (madd A d st.1 st.2, mmul A d st.2 N))
    ((List.range d).map (fun _ => (List.range d).map fun _ => A.zero), mid A d)).1

/-- The inverse of the Gram matrix: `H = G·Q`, `H⁻¹ = Σ (I − H)^k`, `G⁻¹[ν] = H⁻¹[ν']`. -/
def ginvC (ht et : List (List α)) (E : ℕ) : List (List α) :=
  let d := (partsL E).length
  let G := gramC A ht et E
  let N := (List.range d).map fun i => (List.range d).map fun j =>
    A.add (if i = j then A.one else A.zero) (A.neg (A.getM G i (pidx E (conjL (ppart E j)))))
  let Hi := neumann A d N
  (List.range d).map fun i => Hi.getD (pidx E (conjL (ppart E i))) []

/-- The dual vector `f_ν = Σ_ρ G⁻¹[ν][ρ] h_ρ` (`ν` given by its index). -/
def fV (ht et : List (List α)) (E νi : ℕ) : List α :=
  A.vsumN (partsL E).length ((List.range (partsL E).length).map fun ρ =>
    A.vscale (A.getM (ginvC A ht et E) νi ρ) (productV A ht (ppart E ρ)))

/-- The `e`-coordinate `ν` (index) of a vector `w` of weight `E`. -/
def coordC (ht et : List (List α)) (E νi : ℕ) (w : List α) : α := hallV A E (fV A ht et E νi) w

/-! ### Graded vectors, `Φ`, `a⟨i⟩` -/

/-- The product of graded vectors, components up to weight `W`. -/
def gmul (W : ℕ) (a b : List (List α)) : List (List α) :=
  (List.range (W + 1)).map fun w => A.vsumN (partsL w).length ((List.range (w + 1)).map fun w1 =>
    vmul A w1 (w - w1) (a.getD w1 []) (b.getD (w - w1) []))

/-- The graded unit. -/
def gone (W : ℕ) : List (List α) := (List.range (W + 1)).map fun w => if w = 0 then [A.one] else zeroV A w

/-- `Φ(t_n) = (-1)^{n-1} Σ_{j=1}^n C(n,j) t_j`. -/
def phiP (W n : ℕ) : List (List α) :=
  (List.range (W + 1)).map fun w =>
    if 1 ≤ w ∧ w ≤ n then A.vscale (A.mul (A.sgn (n - 1)) (A.nat (n.choose w))) (basisV A w [w])
    else zeroV A w

/-- `Φ(t^μ)`. -/
def phiMono (W : ℕ) (μ : List ℕ) : List (List α) := μ.foldl (fun acc n => gmul A W acc (phiP A W n)) (gone A W)

/-- `Φ(v)` for `v` of weight `E` (components up to `W`). -/
def phiV (W E : ℕ) (v : List α) : List (List α) :=
  (List.range (W + 1)).map fun w => A.vsumN (partsL w).length
    ((List.range (partsL E).length).map fun i => A.vscale (A.get v i) ((phiMono A W (ppart E i)).getD w []))

/-- `a⟨i⟩ = Σ_{h' ≤ h} C(h'+h, i) ā_{h'}`. -/
def abrC (h : ℕ) (a : List (List α)) (i : ℕ) : List (List α) :=
  (List.range (h + 1)).map fun h' => A.vscale (A.nat ((h' + h).choose i)) (a.getD h' [])

/-- A homogeneous vector of weight `E` as a graded vector. -/
def gOf (E : ℕ) (v : List α) : List (List α) := (List.range (E + 1)).map fun w => if w = E then v else zeroV A w

/-! ### Symbols and the operators `a[r]` -/

/-- The truncated symbol monomials `(α, β)`, `|α| ≤ T`, `|β| ≤ E`. -/
def symIdx (E T : ℕ) : List (List ℕ × List ℕ) :=
  (allParts T).flatMap fun a => (allParts E).map fun b => (a, b)

/-- The coefficient of `t̂_l` in `Ĵ_n`: `C(l-1, n-1)`. -/
def jc (n l : ℕ) : α := A.nat ((l - 1).choose (n - 1))

/-- The coefficient of `d̂_k` in `Ĵ_n`: `(-1)^{n-1} C(k+n-1, n-1) k`. -/
def jd (n k : ℕ) : α := A.mul (A.sgn (n - 1)) (A.nat ((k + n - 1).choose (n - 1) * k))

/-- Multiplication of a truncated symbol by `Ĵ_n`. -/
def jmul (E T n : ℕ) (S : List α) : List α :=
  (symIdx E T).map fun p =>
    A.add (A.sum (p.1.dedup.map fun l =>
        A.mul (jc A n l) (A.get S ((symIdx E T).idxOf (p.1.erase l, p.2)))))
      (A.sum (p.2.dedup.map fun k =>
        A.mul (jd A n k) (A.get S ((symIdx E T).idxOf (p.1, p.2.erase k)))))

/-- The truncated symbol of `t^μ`: `∏_i Ĵ_{μ_i}`. -/
def symMono (E T : ℕ) (μ : List ℕ) : List α :=
  μ.foldl (fun S n => jmul A E T n S)
    ((symIdx E T).map fun p => if p = ([], []) then A.one else A.zero)

/-- The symbol monomial with index `pi`. -/
def symAt (E T pi : ℕ) : List ℕ × List ℕ := (symIdx E T).getD pi ([], [])

/-- The weight-`r` part of the symbol `S`, normally ordered, applied to `f` of weight `E`. -/
def applySym (E : ℕ) (r : ℤ) (S f : List α) : List α :=
  (partsL (E + r).toNat).map fun κ => A.sum <|
    (List.range (partsL E).length).flatMap fun si =>
      (List.range (symIdx E (E + r).toNat).length).map fun pi =>
        if ((symAt E (E + r).toNat pi).1.sum : ℤ) - ((symAt E (E + r).toNat pi).2.sum : ℤ) = r ∧
            msort ((ppart E si).diff (symAt E (E + r).toNat pi).2 ++
              (symAt E (E + r).toNat pi).1) = κ then
          A.mul (A.get S pi)
            (A.mul (A.nat (fallC (ppart E si) (symAt E (E + r).toNat pi).2)) (A.get f si))
        else A.zero

/-- `a[r] f` for a graded `a` and `f` of weight `E` (a vector of weight `(E + r).toNat`). -/
def vopC (E : ℕ) (r : ℤ) (a : List (List α)) (f : List α) : List α :=
  A.vsumN (partsL (E + r).toNat).length <|
    (List.range a.length).flatMap fun w => (List.range (partsL w).length).map fun i =>
      A.vscale (A.get (a.getD w []) i)
        (applySym A E r (symMono A E (E + r).toNat (ppart w i)) f)

/-- `Q_s(a, b) f = Σ_{i ≤ 2h} (-1)^i a⟨i⟩[s-h+i] (b[h-s-i] f)` for `f` of weight `E` (a term whose
middle weight `E + h - s - i` is negative is `0`; the result has weight `E`). -/
def QsC (h : ℕ) (s : ℤ) (a b : List (List α)) (E : ℕ) (f : List α) : List α :=
  A.vsumN (partsL E).length <| (List.range (2 * h + 1)).map fun i : ℕ =>
    if 0 ≤ (E : ℤ) + h - s - (i : ℤ) then
      A.vscale (A.sgn i)
        (vopC A ((E : ℤ) + h - s - i).toNat (s - h + i) (abrC A h a i)
          (vopC A E ((h : ℤ) - s - i) b f))
    else zeroV A E

/-! ### The pieces -/

/-- The least `n < N` with `p n` (`N` if none). -/
def findNat (p : ℕ → Bool) (N : ℕ) : ℕ := ((List.range N).find? p).getD N

/-- Part A's `hch`: the least `h ≥ 2` with `p(h) ≥ 2^λ`. -/
def hchC (lam : ℕ) : ℕ := findNat (fun n => decide (2 ≤ n ∧ 2 ^ lam ≤ (partsL n).length)) (2 ^ lam + 3)

/-- The index of `μ(x)` in `partsL h`. -/
def muIdx (h x : ℕ) : ℕ := x % (partsL h).length

/-- `a_x` (graded, weights `≤ h`). -/
def axC (h : ℕ) (ht et : List (List α)) (x : ℕ) : List (List α) :=
  phiV A h h (fV A ht et h (muIdx h x))

/-- `b_v` (weight `h`). -/
def bvC (h : ℕ) (et : List (List α)) (v : ℕ) : List α := productV A et (ppart h (muIdx h v))

/-- `A_θ(x,y,u,v)` (inside the box). -/
def AC (h : ℕ) (ht et : List (List α)) (θ x y u v : ℕ) : α :=
  coordC A ht et h (muIdx h u)
    (QsC A h ((θ : ℤ) - 2 * h) (axC A h ht et x) (gOf A h (bvC A h et v)) h (bvC A h et y))

/-- The row factor `frU` (inside the box, `ℓ < |rowL|`). -/
def frC (h : ℕ) (ht et : List (List α)) (θ x y ℓ : ℕ) : α :=
  let s : ℤ := (θ : ℤ) - 2 * h
  let p := (rowL h s).getD ℓ (0, [])
  A.mul (A.sgn p.1) (coordC A ht et (s + p.1).toNat (pidx (s + p.1).toNat p.2)
    (vopC A h (s - h + p.1) (abrC A h (axC A h ht et x) p.1) (bvC A h et y)))

/-- The row factor `hrU` (inside the box, `ℓ < |rowL|`). -/
def hrC (h : ℕ) (ht et : List (List α)) (θ u v ℓ : ℕ) : α :=
  let s : ℤ := (θ : ℤ) - 2 * h
  let p := (rowL h s).getD ℓ (0, [])
  coordC A ht et h (muIdx h u)
    (vopC A (s + p.1).toNat ((h : ℤ) - s - p.1) (gOf A h (bvC A h et v)) (productV A et p.2))

/-- The column factor `fcU` (inside the box, `ℓ < |colL|`). -/
def fcC (h : ℕ) (ht et : List (List α)) (θ x u ℓ : ℕ) : α :=
  let s : ℤ := (θ : ℤ) - 2 * h
  let p := (colL h s).getD ℓ (0, [])
  A.mul (A.sgn p.1) (coordC A ht et h (muIdx h u)
    (vopC A (2 * (h : ℤ) - s - p.1).toNat (s - h + p.1) (abrC A h (axC A h ht et x) p.1)
      (productV A et p.2)))

/-- The column factor `hcU` (inside the box, `ℓ < |colL|`). -/
def hcC (h : ℕ) (ht et : List (List α)) (θ y v ℓ : ℕ) : α :=
  let s : ℤ := (θ : ℤ) - 2 * h
  let p := (colL h s).getD ℓ (0, [])
  coordC A ht et (2 * (h : ℤ) - s - p.1).toNat (pidx (2 * (h : ℤ) - s - p.1).toNat p.2)
    (vopC A h ((h : ℤ) - s - p.1) (gOf A h (bvC A h et v)) (bvC A h et y))

/-- The table of a factor: `θ < N`, `a, b < B`, `ℓ < 2^{c θ}`. -/
def facTab (N B : ℕ) (c : ℕ → ℕ) (F : ℕ → ℕ → ℕ → ℕ → ℤ) : List (List ℤ) :=
  (List.range N).map fun θ => (List.range B).flatMap fun a => (List.range B).flatMap fun b =>
    (List.range (2 ^ c θ)).map fun ℓ => F θ a b ℓ

/-- The table of the pieces at `λ`, computed with `A`, values decoded by `dec`. Factors are `0`
for `ℓ ≥ |rowL|` (resp. `|colL|`). -/
def tabOfOps (dec : α → ℤ) (lam : ℕ) : PTab :=
  let h := hchC lam
  let ht := hTab A (4 * h)
  let et := eTab A (4 * h)
  let N := 4 * h + 1
  let B := 2 ^ lam
  let cr : ℕ → ℕ := fun θ => Nat.clog 2 (rowL h ((θ : ℤ) - 2 * h)).length
  let cc : ℕ → ℕ := fun θ => Nat.clog 2 (colL h ((θ : ℤ) - 2 * h)).length
  { lam := lam
    N := N
    cr := (List.range N).map cr
    cc := (List.range N).map cc
    A := (List.range N).map fun θ => (List.range B).flatMap fun x => (List.range B).flatMap fun y =>
      (List.range B).flatMap fun u => (List.range B).map fun v => dec (AC A h ht et θ x y u v)
    fr := facTab N B cr fun θ a b ℓ =>
      if ℓ < (rowL h ((θ : ℤ) - 2 * h)).length then dec (frC A h ht et θ a b ℓ) else 0
    hr := facTab N B cr fun θ a b ℓ =>
      if ℓ < (rowL h ((θ : ℤ) - 2 * h)).length then dec (hrC A h ht et θ a b ℓ) else 0
    fc := facTab N B cc fun θ a b ℓ =>
      if ℓ < (colL h ((θ : ℤ) - 2 * h)).length then dec (fcC A h ht et θ a b ℓ) else 0
    hc := facTab N B cc fun θ a b ℓ =>
      if ℓ < (colL h ((θ : ℤ) - 2 * h)).length then dec (hcC A h ht et θ a b ℓ) else 0 }

/-! ### The machine's table: residues modulo `M = D^N + 1` -/

/-- `D = (4h+1)!`. -/
def DC (lam : ℕ) : ℕ := (4 * hchC lam + 1).factorial

/-- The exponent `N = 2^{c1 λ} + 2`. -/
def NC (c1 lam : ℕ) : ℕ := 2 ^ (c1 * lam) + 2

/-- The modulus `M = D^N + 1`. -/
def MC (c1 lam : ℕ) : ℕ := DC lam ^ NC c1 lam + 1

/-- `1/k = (D/k) · D⁻¹ mod M`, with `D⁻¹ = M − D^{N−1}`. -/
def invMod (c1 lam k : ℕ) : ℕ := (DC lam / k) * (MC c1 lam - DC lam ^ (NC c1 lam - 1)) % MC c1 lam

/-- The signed value of a residue `v < M`. -/
def signedOf (M v : ℕ) : ℤ := if 2 * v < M then (v : ℤ) else (v : ℤ) - M

/-- The machine's table of the pieces at `λ`. -/
def piecesTab (c1 lam : ℕ) : PTab :=
  tabOfOps (modOps (MC c1 lam) (invMod c1 lam)) (signedOf (MC c1 lam)) lam

end RingCSP.Unif
