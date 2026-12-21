module

public import RingCSP.Unif.PcCDefs

@[expose] public section

namespace RingCSP.Unif

open RingCSP.Rcsp RingCSP.Rcsp.Pc

/-! ### Data -/

/-- A table of partitions: entry `E` lists the partitions of `E`. -/
abbrev PartT : Type := List (List (List ℕ))

/-- The operations modulo `M` with `1/k = (D/k)·Di mod M`. -/
def opsMD (M D Di : ℕ) : ROps ℕ := modOps M (fun k => D / k * Di % M)

/-- `List.range (min n |PT|)`. -/
def rangeQ (PT : PartT) (n : ℕ) : List ℕ := List.range (min n PT.length)

/-- `(min n |PT|).choose k`. -/
def chooseQ (PT : PartT) (n k : ℕ) : ℕ := (min n PT.length).choose k

/-! ### The partition table, by dynamic programming -/

/-- Row `n` of the dynamic program: entry `k ≤ Q` is `partsAux n n k` (the partitions of `n` with
parts `≤ k`), read from the rows `< n`. -/
def ptRow (rows : List PartT) (Q n : ℕ) : PartT :=
  (List.range (Q + 1)).map fun k =>
    if n = 0 then [[]] else (List.range (min n k)).flatMap fun i =>
      ((rows.getD (n - (i + 1)) []).getD (i + 1) []).map fun l => (i + 1) :: l

/-- The rows `0, …, Q`. -/
def ptRows (Q : ℕ) : List PartT :=
  (List.range (Q + 1)).foldl (fun rows n => rows ++ [ptRow rows Q n]) []

/-- The partitions of `0, …, Q`: entry `E` is `partsL E`. -/
def ptab (Q : ℕ) : PartT := (List.range (Q + 1)).map fun n => ((ptRows Q).getD n []).getD n []

/-! ### Partitions -/

/-- The partitions of all weights `≤ N`. -/
def allPartsQ (PT : PartT) (N : ℕ) : List (List ℕ) := (rangeQ PT (N + 1)).flatMap fun E => PT.getD E []

/-- The conjugate partition. -/
def conjLQ (PT : PartT) (μ : List ℕ) : List ℕ :=
  (rangeQ PT (μ.headD 0)).map fun j => (μ.filter fun p => j < p).length

/-- The index of a partition of `E`. -/
def pidxQ (PT : PartT) (E : ℕ) (μ : List ℕ) : ℕ := (PT.getD E []).idxOf μ

/-- The partition of `E` with index `i`. -/
def ppartQ (PT : PartT) (E i : ℕ) : List ℕ := (PT.getD E []).getD i []

/-! ### Homogeneous vectors -/

variable {α : Type} (A : ROps α)

/-- The zero vector of weight `E`. -/
def zeroVQ (PT : PartT) (E : ℕ) : List α := (PT.getD E []).map fun _ => A.zero

/-- The basis vector `t^μ` of weight `E`. -/
def basisVQ (PT : PartT) (E : ℕ) (μ : List ℕ) : List α :=
  (PT.getD E []).map fun ν => if ν = μ then A.one else A.zero

/-- The product of `a` (weight `E1`) and `b` (weight `E2`). -/
def vmulQ (PT : PartT) (E1 E2 : ℕ) (a b : List α) : List α :=
  (PT.getD (E1 + E2) []).map fun κ => A.sum <|
    (List.range (PT.getD E1 []).length).flatMap fun i =>
      (List.range (PT.getD E2 []).length).map fun j =>
        if msort (ppartQ PT E1 i ++ ppartQ PT E2 j) = κ then A.mul (A.get a i) (A.get b j)
        else A.zero

/-- Newton step for `h`. -/
def hStepQ (PT : PartT) (tab : List (List α)) (n : ℕ) : List (List α) :=
  tab ++ [A.vscale (A.inv (n + 1)) (A.vsumN (PT.getD (n + 1) []).length ((rangeQ PT (n + 1)).map
    fun k => vmulQ A PT (k + 1) (n - k) (basisVQ A PT (k + 1) [k + 1]) (tab.getD (n - k) [])))]

/-- Newton step for `e`. -/
def eStepQ (PT : PartT) (tab : List (List α)) (n : ℕ) : List (List α) :=
  tab ++ [A.vscale (A.inv (n + 1)) (A.vsumN (PT.getD (n + 1) []).length ((rangeQ PT (n + 1)).map
    fun k => A.vscale (A.sgn k) (vmulQ A PT (k + 1) (n - k) (basisVQ A PT (k + 1) [k + 1])
      (tab.getD (n - k) []))))]

/-- `[h_0, …, h_W]`. -/
def hTabQ (PT : PartT) (W : ℕ) : List (List α) := (rangeQ PT W).foldl (hStepQ A PT) [[A.one]]

/-- `[e_0, …, e_W]`. -/
def eTabQ (PT : PartT) (W : ℕ) : List (List α) := (rangeQ PT W).foldl (eStepQ A PT) [[A.one]]

/-- `∏_i tab[ρ_i]`. -/
def productVQ (PT : PartT) (tab : List (List α)) (ρ : List ℕ) : List α :=
  (ρ.foldl (fun (acc : ℕ × List α) n => (acc.1 + n, vmulQ A PT acc.1 n acc.2 (tab.getD n [])))
    (0, [A.one])).2

/-- The Hall pairing of two vectors of weight `E`. -/
def hallVQ (PT : PartT) (E : ℕ) (a b : List α) : α :=
  A.sum ((List.range (PT.getD E []).length).map fun i =>
    A.mul (A.nat (zC (ppartQ PT E i))) (A.mul (A.get a i) (A.get b i)))

/-! ### The Gram matrix, its inverse, the dual family, the coordinates -/

/-- `G[μ][ν] = ⟨h_μ, e_ν⟩`. -/
def gramCQ (PT : PartT) (ht et : List (List α)) (E : ℕ) : List (List α) :=
  (PT.getD E []).map fun μ => (PT.getD E []).map fun ν =>
    hallVQ A PT E (productVQ A PT ht μ) (productVQ A PT et ν)

/-- The inverse of the Gram matrix. -/
def ginvCQ (PT : PartT) (ht et : List (List α)) (E : ℕ) : List (List α) :=
  let d := (PT.getD E []).length
  let G := gramCQ A PT ht et E
  let N := (List.range d).map fun i => (List.range d).map fun j =>
    A.add (if i = j then A.one else A.zero) (A.neg (A.getM G i (pidxQ PT E (conjLQ PT (ppartQ PT E j)))))
  let Hi := neumann A d N
  (List.range d).map fun i => Hi.getD (pidxQ PT E (conjLQ PT (ppartQ PT E i))) []

/-- The dual vector `f_ν`. -/
def fVQ (PT : PartT) (ht et : List (List α)) (E νi : ℕ) : List α :=
  A.vsumN (PT.getD E []).length ((List.range (PT.getD E []).length).map fun ρ =>
    A.vscale (A.getM (ginvCQ A PT ht et E) νi ρ) (productVQ A PT ht (ppartQ PT E ρ)))

/-- The `e`-coordinate `ν` of `w`. -/
def coordCQ (PT : PartT) (ht et : List (List α)) (E νi : ℕ) (w : List α) : α :=
  hallVQ A PT E (fVQ A PT ht et E νi) w

/-! ### Graded vectors, `Φ`, `a⟨i⟩` -/

/-- The product of graded vectors. -/
def gmulQ (PT : PartT) (W : ℕ) (a b : List (List α)) : List (List α) :=
  (rangeQ PT (W + 1)).map fun w => A.vsumN (PT.getD w []).length ((rangeQ PT (w + 1)).map fun w1 =>
    vmulQ A PT w1 (w - w1) (a.getD w1 []) (b.getD (w - w1) []))

/-- The graded unit. -/
def goneQ (PT : PartT) (W : ℕ) : List (List α) :=
  (rangeQ PT (W + 1)).map fun w => if w = 0 then [A.one] else zeroVQ A PT w

/-- `Φ(t_n)`. -/
def phiPQ (PT : PartT) (W n : ℕ) : List (List α) :=
  (rangeQ PT (W + 1)).map fun w =>
    if 1 ≤ w ∧ w ≤ n then A.vscale (A.mul (A.sgn (n - 1)) (A.nat (chooseQ PT n w))) (basisVQ A PT w [w])
    else zeroVQ A PT w

/-- `Φ(t^μ)`. -/
def phiMonoQ (PT : PartT) (W : ℕ) (μ : List ℕ) : List (List α) :=
  μ.foldl (fun acc n => gmulQ A PT W acc (phiPQ A PT W n)) (goneQ A PT W)

/-- `Φ(v)` for `v` of weight `E`. -/
def phiVQ (PT : PartT) (W E : ℕ) (v : List α) : List (List α) :=
  (rangeQ PT (W + 1)).map fun w => A.vsumN (PT.getD w []).length
    ((List.range (PT.getD E []).length).map fun i =>
      A.vscale (A.get v i) ((phiMonoQ A PT W (ppartQ PT E i)).getD w []))

/-- `a⟨i⟩`. -/
def abrCQ (PT : PartT) (h : ℕ) (a : List (List α)) (i : ℕ) : List (List α) :=
  (rangeQ PT (h + 1)).map fun h' => A.vscale (A.nat (chooseQ PT (h' + h) i)) (a.getD h' [])

/-- A homogeneous vector as a graded vector. -/
def gOfQ (PT : PartT) (E : ℕ) (v : List α) : List (List α) :=
  (rangeQ PT (E + 1)).map fun w => if w = E then v else zeroVQ A PT w

/-! ### Symbols and the operators `a[r]` -/

/-- The truncated symbol monomials. -/
def symIdxQ (PT : PartT) (E T : ℕ) : List (List ℕ × List ℕ) :=
  (allPartsQ PT T).flatMap fun a => (allPartsQ PT E).map fun b => (a, b)

/-- The coefficient of `t̂_l` in `Ĵ_n`. -/
def jcQ (PT : PartT) (n l : ℕ) : α := A.nat (chooseQ PT (l - 1) (n - 1))

/-- The coefficient of `d̂_k` in `Ĵ_n`. -/
def jdQ (PT : PartT) (n k : ℕ) : α := A.mul (A.sgn (n - 1)) (A.nat (chooseQ PT (k + n - 1) (n - 1) * k))

/-- Multiplication of a truncated symbol by `Ĵ_n`. -/
def jmulQ (PT : PartT) (E T n : ℕ) (S : List α) : List α :=
  (symIdxQ PT E T).map fun p =>
    A.add (A.sum (p.1.dedup.map fun l =>
        A.mul (jcQ A PT n l) (A.get S ((symIdxQ PT E T).idxOf (p.1.erase l, p.2)))))
      (A.sum (p.2.dedup.map fun k =>
        A.mul (jdQ A PT n k) (A.get S ((symIdxQ PT E T).idxOf (p.1, p.2.erase k)))))

/-- The truncated symbol of `t^μ`. -/
def symMonoQ (PT : PartT) (E T : ℕ) (μ : List ℕ) : List α :=
  μ.foldl (fun S n => jmulQ A PT E T n S)
    ((symIdxQ PT E T).map fun p => if p = ([], []) then A.one else A.zero)

/-- The symbol monomial with index `pi`. -/
def symAtQ (PT : PartT) (E T pi : ℕ) : List ℕ × List ℕ := (symIdxQ PT E T).getD pi ([], [])

/-- The weight-`r` part of `S` applied to `f` of weight `E`. -/
def applySymQ (PT : PartT) (E : ℕ) (r : ℤ) (S f : List α) : List α :=
  (PT.getD (E + r).toNat []).map fun κ => A.sum <|
    (List.range (PT.getD E []).length).flatMap fun si =>
      (List.range (symIdxQ PT E (E + r).toNat).length).map fun pi =>
        if ((symAtQ PT E (E + r).toNat pi).1.sum : ℤ) - ((symAtQ PT E (E + r).toNat pi).2.sum : ℤ) = r ∧
            msort ((ppartQ PT E si).diff (symAtQ PT E (E + r).toNat pi).2 ++
              (symAtQ PT E (E + r).toNat pi).1) = κ then
          A.mul (A.get S pi)
            (A.mul (A.nat (fallC (ppartQ PT E si) (symAtQ PT E (E + r).toNat pi).2)) (A.get f si))
        else A.zero

/-- `a[r] f`. -/
def vopCQ (PT : PartT) (E : ℕ) (r : ℤ) (a : List (List α)) (f : List α) : List α :=
  A.vsumN (PT.getD (E + r).toNat []).length <|
    (List.range a.length).flatMap fun w => (List.range (PT.getD w []).length).map fun i =>
      A.vscale (A.get (a.getD w []) i)
        (applySymQ A PT E r (symMonoQ A PT E (E + r).toNat (ppartQ PT w i)) f)

/-- `Q_s(a, b) f`. -/
def QsCQ (PT : PartT) (h : ℕ) (s : ℤ) (a b : List (List α)) (E : ℕ) (f : List α) : List α :=
  A.vsumN (PT.getD E []).length <| (rangeQ PT (2 * h + 1)).map fun i : ℕ =>
    if 0 ≤ (E : ℤ) + h - s - (i : ℤ) then
      A.vscale (A.sgn i)
        (vopCQ A PT ((E : ℤ) + h - s - i).toNat (s - h + i) (abrCQ A PT h a i)
          (vopCQ A PT E ((h : ℤ) - s - i) b f))
    else zeroVQ A PT E

/-! ### The pieces -/

/-- The row index pairs. -/
def rowLQ (PT : PartT) (h : ℕ) (s : ℤ) : List (ℕ × List ℕ) :=
  (rangeQ PT (2 * h + 1)).flatMap fun i : ℕ =>
    if 0 ≤ s + (i : ℤ) then (PT.getD (s + (i : ℤ)).toNat []).map fun σ => (i, σ) else []

/-- The column index pairs. -/
def colLQ (PT : PartT) (h : ℕ) (s : ℤ) : List (ℕ × List ℕ) :=
  (rangeQ PT (2 * h + 1)).flatMap fun i : ℕ =>
    if 0 ≤ 2 * (h : ℤ) - s - (i : ℤ) then
      (PT.getD (2 * (h : ℤ) - s - (i : ℤ)).toNat []).map fun σ => (i, σ)
    else []

/-- `hch`, searched in the table: the least `n ≥ 2` with `2^λ ≤ |PT[n]|` (`|PT|` if none). -/
def hchQ (PT : PartT) (lam : ℕ) : ℕ :=
  findNat (fun n => decide (2 ≤ n ∧ 2 ^ lam ≤ (PT.getD n []).length)) PT.length

/-- The index of `μ(x)`. -/
def muIdxQ (PT : PartT) (h x : ℕ) : ℕ := x % (PT.getD h []).length

/-- `a_x`. -/
def axCQ (PT : PartT) (h : ℕ) (ht et : List (List α)) (x : ℕ) : List (List α) :=
  phiVQ A PT h h (fVQ A PT ht et h (muIdxQ PT h x))

/-- `b_v`. -/
def bvCQ (PT : PartT) (h : ℕ) (et : List (List α)) (v : ℕ) : List α :=
  productVQ A PT et (ppartQ PT h (muIdxQ PT h v))

/-- `A_θ(x,y,u,v)`. -/
def ACQ (PT : PartT) (h : ℕ) (ht et : List (List α)) (θ x y u v : ℕ) : α :=
  coordCQ A PT ht et h (muIdxQ PT h u)
    (QsCQ A PT h ((θ : ℤ) - 2 * h) (axCQ A PT h ht et x) (gOfQ A PT h (bvCQ A PT h et v)) h
      (bvCQ A PT h et y))

/-- The row factor `frU`. -/
def frCQ (PT : PartT) (h : ℕ) (ht et : List (List α)) (θ x y ℓ : ℕ) : α :=
  let s : ℤ := (θ : ℤ) - 2 * h
  let p := (rowLQ PT h s).getD ℓ (0, [])
  A.mul (A.sgn p.1) (coordCQ A PT ht et (s + p.1).toNat (pidxQ PT (s + p.1).toNat p.2)
    (vopCQ A PT h (s - h + p.1) (abrCQ A PT h (axCQ A PT h ht et x) p.1) (bvCQ A PT h et y)))

/-- The row factor `hrU`. -/
def hrCQ (PT : PartT) (h : ℕ) (ht et : List (List α)) (θ u v ℓ : ℕ) : α :=
  let s : ℤ := (θ : ℤ) - 2 * h
  let p := (rowLQ PT h s).getD ℓ (0, [])
  coordCQ A PT ht et h (muIdxQ PT h u)
    (vopCQ A PT (s + p.1).toNat ((h : ℤ) - s - p.1) (gOfQ A PT h (bvCQ A PT h et v))
      (productVQ A PT et p.2))

/-- The column factor `fcU`. -/
def fcCQ (PT : PartT) (h : ℕ) (ht et : List (List α)) (θ x u ℓ : ℕ) : α :=
  let s : ℤ := (θ : ℤ) - 2 * h
  let p := (colLQ PT h s).getD ℓ (0, [])
  A.mul (A.sgn p.1) (coordCQ A PT ht et h (muIdxQ PT h u)
    (vopCQ A PT (2 * (h : ℤ) - s - p.1).toNat (s - h + p.1) (abrCQ A PT h (axCQ A PT h ht et x) p.1)
      (productVQ A PT et p.2)))

/-- The column factor `hcU`. -/
def hcCQ (PT : PartT) (h : ℕ) (ht et : List (List α)) (θ y v ℓ : ℕ) : α :=
  let s : ℤ := (θ : ℤ) - 2 * h
  let p := (colLQ PT h s).getD ℓ (0, [])
  coordCQ A PT ht et (2 * (h : ℤ) - s - p.1).toNat (pidxQ PT (2 * (h : ℤ) - s - p.1).toNat p.2)
    (vopCQ A PT h ((h : ℤ) - s - p.1) (gOfQ A PT h (bvCQ A PT h et v)) (bvCQ A PT h et y))

/-- The table of the pieces at `λ` from the partition table `PT`. The box size `2^λ` is clamped
to `|PT[h]|` (equal to it when `h = hch λ`, since `2^λ ≤ p(h)`). -/
def tabOfOpsQ (PT : PartT) (dec : α → ℤ) (lam : ℕ) : PTab :=
  let h := hchQ PT lam
  let ht := hTabQ A PT (4 * h)
  let et := eTabQ A PT (4 * h)
  let N := 4 * h + 1
  let B := min (2 ^ lam) (PT.getD h []).length
  let cr : ℕ → ℕ := fun θ => Nat.clog 2 (rowLQ PT h ((θ : ℤ) - 2 * h)).length
  let cc : ℕ → ℕ := fun θ => Nat.clog 2 (colLQ PT h ((θ : ℤ) - 2 * h)).length
  { lam := lam
    N := N
    cr := (List.range N).map cr
    cc := (List.range N).map cc
    A := (List.range N).map fun θ => (List.range B).flatMap fun x => (List.range B).flatMap fun y =>
      (List.range B).flatMap fun u => (List.range B).map fun v => dec (ACQ A PT h ht et θ x y u v)
    fr := facTab N B cr fun θ a b ℓ =>
      if ℓ < (rowLQ PT h ((θ : ℤ) - 2 * h)).length then dec (frCQ A PT h ht et θ a b ℓ) else 0
    hr := facTab N B cr fun θ a b ℓ =>
      if ℓ < (rowLQ PT h ((θ : ℤ) - 2 * h)).length then dec (hrCQ A PT h ht et θ a b ℓ) else 0
    fc := facTab N B cc fun θ a b ℓ =>
      if ℓ < (colLQ PT h ((θ : ℤ) - 2 * h)).length then dec (fcCQ A PT h ht et θ a b ℓ) else 0
    hc := facTab N B cc fun θ a b ℓ =>
      if ℓ < (colLQ PT h ((θ : ℤ) - 2 * h)).length then dec (hcCQ A PT h ht et θ a b ℓ) else 0 }

/-! ### The clamped machine table -/

/-- The weight bound `Q = min (cQ (λ+1)²) (cQ (log₂|pad| + 1)²)`. -/
def QQ (cQ : ℕ) (pad : List Unit) (lam : ℕ) : ℕ :=
  min (cQ * (lam + 1) ^ 2) (cQ * (Nat.log 2 pad.length + 1) ^ 2)

/-- The exponent `N = 2^{min (c1 λ) (log₂|pad|)} + 2`. -/
def NQ (c1 : ℕ) (pad : List Unit) (lam : ℕ) : ℕ := 2 ^ min (c1 * lam) (Nat.log 2 pad.length) + 2

/-- The machine's table, clamped by the pad: `λ` is replaced by `min λ |pad|`. -/
def piecesTabQ (c1 cQ : ℕ) (pad : List Unit) (lam : ℕ) : PTab :=
  let l := min lam pad.length
  let PT := ptab (QQ cQ pad l)
  let D := (4 * hchQ PT l + 1).factorial
  let N := NQ c1 pad l
  let M := D ^ N + 1
  tabOfOpsQ (opsMD M D (M - D ^ (N - 1))) PT (signedOf M) l

end RingCSP.Unif
