module

public import RingCSP.ContSp.AppSDefs

@[expose] public section

namespace RingCSP.WFree

open Groundwork RingCSP.Unif RingCSP.UnifSeg RingCSP.Cont RingCSP.ContSp RingCSP.Value

/-! ### Arithmetic -/

/-- `b^e mod M` by the binary method (most significant bit first). -/
def powMod (b e M : ℕ) : ℕ :=
  (Nat.bits e).foldr (fun bit acc => if bit then acc * acc % M * b % M else acc * acc % M) (1 % M)

/-- The Teichmüller point `T(x) = x^{q^{K−1}} mod q^K`. -/
def teich (q K x : ℕ) : ℕ := powMod x (q ^ (K - 1)) (q ^ K)

/-- The inverse of `q − 1` modulo `q^K`: `q^K − (1 + q + … + q^{K−1})`. -/
def invQm1 (q K : ℕ) : ℕ := q ^ K - (q ^ K - 1) / (q - 1)

/-! ### The prime search -/

/-- Trial division, one divisor per step: `2 ≤ q` and no `d` with `2 ≤ d < q` divides `q`. -/
def isPrimeM : Stepped ℕ Bool :=
  Stepped.foldRange (fun q : ℕ => q)
    (Stepped.ofFun fun p : ℕ × ℕ => decide (p.2 < 2 ∨ p.1 % p.2 ≠ 0))
    (fun acc _ b => acc && b) (fun q => decide (2 ≤ q))

/-- One round of the search: test `q`; stop with `q` if it is prime, else go on with `q + 1`. -/
def primeStepM : Stepped ℕ (ℕ ⊕ ℕ) :=
  Stepped.bind isPrimeM (Stepped.ofFun fun p : ℕ × Bool => if p.2 then Sum.inr p.1 else Sum.inl (p.1 + 1))

/-- The least prime `≥ a`. -/
def primeFromM : Stepped ℕ ℕ := whileM primeStepM

/-- The least prime `≥ a` (pure form). -/
def primeFrom (a : ℕ) : ℕ := Nat.find (Nat.exists_infinite_primes a)

/-! ### Selection -/

/-- The selector: an immediate answer, or the prepared data and the reduced target `e − a0`. -/
def ptSel (ev : List ℕ → ℕ → List ℕ → Option ℕ) (z : BCsp × ℕ) : ℕ ⊕ (EPrep × ℕ) :=
  let b := z.1
  let e := z.2
  match a0 ev b with
  | none => .inl 0
  | some a =>
    if e < a then .inl 0
    else if keptC b = [] then .inl (if e = a then freeF b else 0)
    else .inr ((redSD b, b.dat, b.dom, b.sc, keptC b, KV (redSD b), 0, [], a, freeF b), e - a)

/-! ### One evaluation -/

/-- The environment of one evaluation: prepared data, reduced target `e'`, point, modulus. -/
abbrev PtEnv : Type := EPrep × ℕ × ℕ × ℕ

/-- The oracle: `x^a mod M` for a constraint value `some a` with `a ≤ e'`, else `0`. -/
def ptLf (ev : List ℕ → ℕ → List ℕ → Option ℕ) (z : PtEnv) (q : UO) : ℤ :=
  match redEv ev z.1 q with
  | none => 0
  | some a => if a ≤ z.2.1 then (powMod z.2.2.1 a (max 1 z.2.2.2) : ℤ) else 0

/-- The modulus of an evaluation. -/
def ptMod (z : PtEnv) : ℕ := z.2.2.2

/-- The shape word of an evaluation (as the old engine). -/
def ptWord (z : PtEnv) : List Bool := eWord z.1

/-- One evaluation of the segment tree at the point of the environment. -/
def ptEvalM (c1 cp x0 : ℕ) (ev : List ℕ → ℕ → List ℕ → Option ℕ) : Stepped PtEnv ℕ :=
  segEvalM c1 cp x0 ptWord ptMod (ptLf ev)

/-! ### The Fourier sum -/

/-- The data of the sum: prepared data, `e'`, the prime `q`, the modulus `M = q^K`. -/
abbrev PtData : Type := EPrep × ℕ × ℕ × ℕ

/-- The prime of the data. -/
def PtData.q (d : PtData) : ℕ := d.2.2.1
/-- The modulus of the data. -/
def PtData.M (d : PtData) : ℕ := d.2.2.2

/-- The environment of the point number `j` (`x = j + 1`). -/
def ptEnvAt (z : PtData × ℕ) : PtEnv :=
  (z.1.1, z.1.2.1, teich z.1.q z.1.1.K (z.2 + 1), z.1.M)

/-- The weighted term `T(x)^{(q−2) e'} · P(T(x)) mod M` of the point number `j`. -/
def ptTerm (z : (PtData × ℕ) × ℕ) : ℕ :=
  let d := z.1.1
  powMod (teich d.q d.1.K (z.1.2 + 1)) ((d.q - 2) * d.2.1) (max 1 d.M) * z.2 % d.M

/-- The sum over the points `x = 1, …, q − 1` (not reduced: each term is `< M`). -/
def ptSumM (c1 cp x0 : ℕ) (ev : List ℕ → ℕ → List ℕ → Option ℕ) : Stepped PtData ℕ :=
  Stepped.foldRange (fun d : PtData => d.q - 1)
    (Stepped.bind (Stepped.mapIn ptEnvAt (ptEvalM c1 cp x0 ev)) (Stepped.ofFun ptTerm))
    (fun acc _ v => acc + v) (fun _ => 0)

/-- The lower end of the prime search: `m' e' + 2`. -/
def ptLow (z : EPrep × ℕ) : ℕ := z.1.kc.length * z.2 + 2

/-- The data of the sum from the prime. -/
def ptData (z : (EPrep × ℕ) × ℕ) : PtData := (z.1.1, z.1.2, z.2, z.2 ^ z.1.1.K)

/-- The coefficient from the sum. -/
def ptFin (z : PtData × ℕ) : ℕ := invQm1 z.1.q z.1.1.K * z.2 % z.1.M

/-- The coefficient `redCoef e'` of the reduced instance. -/
def ptCoefCore (c1 cp x0 : ℕ) (ev : List ℕ → ℕ → List ℕ → Option ℕ) : Stepped (EPrep × ℕ) ℕ :=
  Stepped.bind (Stepped.mapIn ptLow primeFromM)
    (Stepped.mapIn ptData (Stepped.bind (ptSumM c1 cp x0 ev) (Stepped.ofFun ptFin)))

/-- **The W-free engine**: on `(b, e)`, the coefficient `gfCoef ev b e` (the field `deg` of `b`
is ignored). -/
def engPtM (c1 cp x0 : ℕ) (ev : List ℕ → ℕ → List ℕ → Option ℕ) : Stepped (BCsp × ℕ) ℕ :=
  Stepped.branch (ptSel ev) (Stepped.ofFun (id : ℕ → ℕ))
    (Stepped.bind (ptCoefCore c1 cp x0 ev) (Stepped.ofFun fun z : (EPrep × ℕ) × ℕ => z.1.1.F * z.2))

/-! ### Semantics and measure -/

/-- The truncated coefficient: assignments of the reduced instance all of whose constraint
values are `≤ e'` and whose total is `i`. -/
def truncCoef (ev : List ℕ → ℕ → List ℕ → Option ℕ) (p : EPrep) (e' i : ℕ) : ℕ :=
  (Finset.univ.filter fun φ : (redShape p).FullAssign =>
    optSum ((List.finRange (redShape p).m).map fun c =>
      (redF ev p c (fun x => φ x)).bind fun a => if a ≤ e' then some a else none) = some i).card

/-- The measure: `1` for an immediate answer, else `⌈TsqU c S'⌉₊` of the reduced shape. -/
noncomputable def ptLam (c : ℝ) (ev : List ℕ → ℕ → List ℕ → Option ℕ) (b : BCsp) (e : ℕ) : ℕ :=
  match ptSel ev (b, e) with
  | .inl _ => 1
  | .inr z => ⌈TsqU c (redShape z.1)⌉₊

end RingCSP.WFree
