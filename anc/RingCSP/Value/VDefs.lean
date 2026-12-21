module

public import RingCSP.SpecValue
public import RingCSP.Unif.UKDefs
public import StepMachines.Prog.Comb

@[expose] public section

namespace RingCSP.Value

open RingCSPSpec RingCSPSpecUniform RingCSPSpecValue RingCSP.Unif RingCSP.Rcsp Groundwork

/-! ### Instances as tuples -/

/-- A constraint: `(scope, cost table)`. -/
abbrev VCon : Type := List ℕ × List ℕ

/-- An instance as a tuple `(n, dom, constraints)`. -/
abbrev VT : Type := ℕ × List ℕ × List VCon

/-- The tuple of an instance. -/
def toVT (I : VInst) : VT := (I.n, I.dom, I.C.map fun c => (c.scope, c.cost))

/-- The domain size of `x` (`1` out of range), as `VInst.domOf`. -/
def domL (dom : List ℕ) (x : ℕ) : ℕ := dom.getD x 1

/-- `Π_{x ∈ s} dom x`: the number of table entries of a scope. -/
def prodDom (dom : List ℕ) (s : List ℕ) : ℕ := (s.map (domL dom)).prod

/-- Well-formed tuple data: positive domains, scopes of distinct variables `< |dom|`, tables of
`prodDom` entries (`toVT_wf`, V01). -/
def VWF (dom : List ℕ) (C : List VCon) : Prop :=
  (∀ k ∈ dom, 1 ≤ k) ∧
    ∀ c ∈ C, (∀ x ∈ c.1, x < dom.length) ∧ c.1.Nodup ∧ c.2.length = prodDom dom c.1

/-! ### Parsing -/

/-- One constraint from the front of `r`, and the rest (the table cut at the length of the
rest). -/
def parseVCon (dom : List ℕ) (r : List ℕ) : VCon × List ℕ :=
  let ℓ := r.headD 0
  let r1 := r.drop 1
  let s := r1.take ℓ
  let r2 := r1.drop ℓ
  let t := min (prodDom dom s) r2.length
  ((s, r2.take t), r2.drop t)

/-- `m` items from the front of `r` with the one-item parser `p` (at most `|r|` rounds; a copy of
G3W's `loopP`). -/
def loopV {α : Type} (p : List ℕ → α × List ℕ) (m : ℕ) (r : List ℕ) : List α × List ℕ :=
  (List.replicate (min m r.length) ()).foldl
    (fun (st : List α × List ℕ) (_ : Unit) => (st.1 ++ [(p st.2).1], (p st.2).2)) ([], r)

/-- The parser of `h :: I.nats`. -/
def parseV (l : List ℕ) : ℕ × VT :=
  let l1 := l.drop 1
  let n := l1.headD 0
  let dom := (l1.drop 1).take n
  let r := (l1.drop 1).drop n
  (l.headD 0, (n, dom, (loopV (parseVCon dom) (r.headD 0) (r.drop 1)).1))

/-! ### Preprocessing -/

/-- The scope variables of domain `≥ 2`, in the scope's order. -/
def effScope (dom : List ℕ) (s : List ℕ) : List ℕ := s.filter fun x => 2 ≤ domL dom x

/-- A constant constraint: no scope variable of domain `≥ 2`. -/
def isConst (dom : List ℕ) (c : VCon) : Bool := (effScope dom c.1).isEmpty

/-- `κ`: the sum of the constant costs, each capped at `h`. -/
def kapV (h : ℕ) (dom : List ℕ) (C : List VCon) : ℕ :=
  ((C.filter (isConst dom)).map fun c => min (c.2.getD 0 0) h).sum

/-- A table capped at `b`. -/
def capT (b : ℕ) (t : List ℕ) : List ℕ := t.map fun v => min v b

/-- The remaining constraints: non-constant, some nonzero entry; scope `effScope`, table capped
at `h'`. -/
def remV (h' : ℕ) (dom : List ℕ) (C : List VCon) : List VCon :=
  (C.filter fun c => !isConst dom c && c.2.any (· != 0)).map
    fun c => (effScope dom c.1, capT h' c.2)

/-- The largest table length (`max_c |Dom(S_c)|`). -/
def tabLenMax (R : List VCon) : ℕ := (R.map fun c => c.2.length).foldr max 0

/-- The kept variables `X'`: those `x < |dom|` in some scope of `R`, increasing. -/
def kvars (dom : List ℕ) (R : List VCon) : List ℕ :=
  (List.range dom.length).filter fun x => R.any fun c => c.1.contains x

/-- The shape data of the reduced shape: new variable `i` is `(kvars dom R)[i]`. -/
def sdV (dom : List ℕ) (R : List VCon) : SData :=
  let X := kvars dom R
  ⟨X.length, R.length, X.map (domL dom),
    R.map fun c => (List.range X.length).filter fun i => c.1.contains (X.getD i 0)⟩

/-- `K = Σ_x size (dom x) + 1`, so that `Π_x dom x < 2^K`. -/
def KV (sd : SData) : ℕ := (sd.dom.map Nat.size).sum + 1

/-- `N = K (m h' + 1)`: the register width. -/
def NV (K m h' : ℕ) : ℕ := K * (m * h' + 1)

/-- The prepared data `(sd', R, dom, K, h', N)`. -/
abbrev VPrep : Type := SData × List VCon × List ℕ × ℕ × ℕ × ℕ

/-- The shape data. -/
def VPrep.sd (p : VPrep) : SData := p.1
/-- The remaining constraints. -/
def VPrep.R (p : VPrep) : List VCon := p.2.1
/-- The domain sizes (original numbering). -/
def VPrep.dom (p : VPrep) : List ℕ := p.2.2.1
/-- `K`. -/
def VPrep.K (p : VPrep) : ℕ := p.2.2.2.1
/-- `h'`. -/
def VPrep.h' (p : VPrep) : ℕ := p.2.2.2.2.1
/-- `N`. -/
def VPrep.N (p : VPrep) : ℕ := p.2.2.2.2.2

/-- The preprocessing on the parsed numbers: an immediate answer or the prepared data. -/
def vPrepT (p : ℕ × VT) : Bool ⊕ VPrep :=
  let h := p.1
  let dom := p.2.2.1
  let C := p.2.2.2
  let κ := kapV h dom C
  if h ≤ κ then .inl true else
  let h' := h - κ
  let R := remV h' dom C
  if R.isEmpty then .inl false
  else if tabLenMax R * h' ≤ R.length then .inl true
  else .inr (sdV dom R, R, dom, KV (sdV dom R), h', NV (KV (sdV dom R)) R.length h')

/-- The selector of the machine. -/
def vSel (w : List Bool) : Bool ⊕ VPrep := vPrepT (parseV (RingCSP.Group3.decNats w))

/-! ### The reduced shape -/

/-- The description numbers of shape data (as `shapeNats`). -/
def sdNats (sd : SData) : List ℕ :=
  [sd.n, sd.m] ++ sd.dom ++ (sd.sc.map fun s => s.length :: s).flatten

/-- The input word of the emitter. -/
def vWord (p : VPrep) : List Bool := encNats (sdNats p.sd)

/-- The shape of shape data (domains raised to `1`, scopes cut to `< n`). -/
def shapeOfSD (sd : SData) : Shape where
  n := sd.n
  m := sd.m
  dom x := max 1 (sd.d x)
  dom_pos _ := lt_of_lt_of_le Nat.one_pos (le_max_left _ _)
  scope c := ((List.finRange sd.n).filter fun x => (sd.scope c).contains x.val).toFinset

/-- The reduced shape `S'`. -/
def vS (dom : List ℕ) (R : List VCon) : Shape := shapeOfSD (sdV dom R)

/-! ### The oracle -/

/-- The table index of the values `ys` (in increasing variable order) on the scope `s` (in its own
order): mixed radix with `φ x = ys[#{y ∈ s | y < x}]`. -/
def idxQ (dom : List ℕ) (s : List ℕ) (ys : List ℕ) : ℕ :=
  s.foldr (fun x acc => ys.getD (s.countP (· < x)) 0 + domL dom x * acc) 0

/-- The capped cost of the query `(k, ys)`. -/
def costQ (dom : List ℕ) (R : List VCon) (q : UO) : ℕ :=
  (R.getD q.1 ([], [])).2.getD (idxQ dom (R.getD q.1 ([], [])).1 q.2) 0

/-- The oracle answer `2^{K · cost} mod 2^{N'}` (the power guarded by `K · cost < N'`). -/
def oracleV (N' K : ℕ) (dom : List ℕ) (R : List VCon) (q : UO) : ℕ :=
  if K * costQ dom R q < N' then 2 ^ (K * costQ dom R q) else 0

/-- One instruction (as its numbers `onats i`) on the registers, modulo `2^{N'}`. -/
def execV (N' K : ℕ) (dom : List ℕ) (R : List VCon) (regs w : List ℕ) : ℕ :=
  let t := w.headD 0
  let a := regs.getD ((w.drop 1).headD 0) 0
  let b := regs.getD ((w.drop 2).headD 0) 0
  if t = 0 then 0
  else if t = 1 then 1 % 2 ^ N'
  else if t = 2 then (2 ^ N' - a % 2 ^ N') % 2 ^ N'
  else if t = 3 then (a + b) % 2 ^ N'
  else if t = 4 then (a * b) % 2 ^ N'
  else oracleV N' K dom R ((w.drop 1).headD 0, w.drop 2)

/-! ### The interpreter -/

/-- The interpreter's state: pad, `N`, `K`, `h'`, `dom`, `R`, instructions left, registers. -/
abbrev SlpState : Type :=
  List Unit × ℕ × ℕ × ℕ × List ℕ × List VCon × List (List ℕ) × List ℕ

/-- The initial state: decode the emitted numbers. -/
def slpInit (a : VPrep × List Bool) : SlpState :=
  ([], a.1.N, a.1.K, a.1.h', a.1.dom, a.1.R,
    (parseInstrs a.1.sd (RingCSP.Group3.decNats a.2).length (RingCSP.Group3.decNats a.2)).map onats, [])

/-- One step: grow the pad to `N`, then one instruction. -/
def slpStep (s : SlpState) : SlpState :=
  if s.1.length < s.2.1 then (() :: s.1, s.2)
  else match s.2.2.2.2.2.2.1 with
    | [] => s
    | w :: ws => (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1, ws,
        s.2.2.2.2.2.2.2 ++ [execV (min s.2.1 s.1.length) s.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2.1
          s.2.2.2.2.2.2.2 w])

/-- Halted when the pad is full and no instruction is left: `2^{K h'} ≤ Z`. -/
def slpOut (s : SlpState) : Option Bool :=
  if s.2.1 ≤ s.1.length ∧ s.2.2.2.2.2.2.1 = [] then
    some (decide (s.2.2.1 * s.2.2.2.1 < Nat.size (s.2.2.2.2.2.2.2.getLastD 0)))
  else none

/-- The interpreter. -/
def slpM : Stepped (VPrep × List Bool) Bool where
  σ := SlpState
  init := slpInit
  step := slpStep
  out := slpOut

/-- Emit, then interpret. -/
def vCore (c1 cp x0 : ℕ) : Stepped VPrep Bool :=
  Stepped.bind (Stepped.mapIn vWord (UM c1 cp x0)) slpM

/-- The machine of `cor:value`. -/
def vM (c1 cp x0 : ℕ) : Stepped (List Bool) (List Bool) :=
  Stepped.mapOut (Stepped.branch vSel (Stepped.ofFun (id : Bool → Bool)) (vCore c1 cp x0))
    fun b => [b]

/-! ### Semantics and measures -/

/-- The values of an assignment of a scope, in `scopeList` order (as `instrNats`). -/
def ysOf (S : Shape) (c : Fin S.m) (y : S.Assign (S.scope c)) : List ℕ :=
  (scopeList S c).attach.map fun x => (y ⟨x.1, by simpa [scopeList] using x.2⟩).val

/-- The capped costs as constraint functions of a shape. -/
def costF (S : Shape) (dom : List ℕ) (R : List VCon) : Fns S ℕ :=
  fun c y => costQ dom R (c.val, ysOf S c y)

/-- The cost of a constraint of `R` at an assignment of the original variables. -/
def costAtR (dom : List ℕ) (c : VCon) (φ : ℕ → ℕ) : ℕ :=
  c.2.getD ((⟨0, dom, []⟩ : VInst).tabIdx φ c.1) 0

/-- The total cost of `R` at an assignment of the original variables. -/
def costR (dom : List ℕ) (R : List VCon) (φ : ℕ → ℕ) : ℕ :=
  (R.map fun c => costAtR dom c φ).sum

/-- `Σ_{φ ∈ FullAssign} 2^{K · Σ_c f_c(φ)}` over `ℕ`. -/
def gZ (S : Shape) (K : ℕ) (f : Fns S ℕ) : ℕ :=
  ∑ φ : S.FullAssign, 2 ^ (K * ∑ c, f c (fun x => φ x))

/-- The oracle of the interpreter over `ZMod (2^N)`. -/
def vEnv (p : VPrep) : UO → ZMod (2 ^ p.N) :=
  fun q => ((oracleV p.N p.K p.dom p.R q : ℕ) : ZMod (2 ^ p.N))

/-- The answer. -/
noncomputable def vAns (h : ℕ) (I : VInst) : Bool :=
  @decide (I.HasCost h) (Classical.propDecidable _)

/-- The measure of the run (see the header). -/
noncomputable def vLam (c : ℝ) (h : ℕ) (I : VInst) : ℕ :=
  match vPrepT (h, toVT I) with
  | .inl _ => 1
  | .inr p => ⌈TsqU c (shapeOfSD p.sd)⌉₊ * (p.N + 1)

/-! ### Small facts (proved here) -/

theorem vAns_eq_true (h : ℕ) (I : VInst) : vAns h I = true ↔ I.HasCost h := by
  unfold vAns
  exact @decide_eq_true_iff _ (Classical.propDecidable _)

/-- The prepared data of the `inr` case. -/
theorem vPrepT_inr {h : ℕ} {t : VT} {p : VPrep} (hp : vPrepT (h, t) = .inr p) :
    kapV h t.2.1 t.2.2 < h ∧ remV (h - kapV h t.2.1 t.2.2) t.2.1 t.2.2 ≠ [] ∧
      (remV (h - kapV h t.2.1 t.2.2) t.2.1 t.2.2).length <
        tabLenMax (remV (h - kapV h t.2.1 t.2.2) t.2.1 t.2.2) * (h - kapV h t.2.1 t.2.2) ∧
      p = (sdV t.2.1 (remV (h - kapV h t.2.1 t.2.2) t.2.1 t.2.2),
        remV (h - kapV h t.2.1 t.2.2) t.2.1 t.2.2, t.2.1,
        KV (sdV t.2.1 (remV (h - kapV h t.2.1 t.2.2) t.2.1 t.2.2)), h - kapV h t.2.1 t.2.2,
        NV (KV (sdV t.2.1 (remV (h - kapV h t.2.1 t.2.2) t.2.1 t.2.2)))
          (remV (h - kapV h t.2.1 t.2.2) t.2.1 t.2.2).length (h - kapV h t.2.1 t.2.2)) := by
  simp only [vPrepT] at hp
  split_ifs at hp with h1 h2 h3
  refine ⟨by omega, ?_, by omega, ?_⟩
  · intro h0
    rw [h0] at h2
    exact h2 rfl
  · exact (Sum.inr.inj hp).symm

theorem vLam_inr {c : ℝ} {h : ℕ} {I : VInst} {p : VPrep} (hp : vPrepT (h, toVT I) = .inr p) :
    vLam c h I = ⌈TsqU c (shapeOfSD p.sd)⌉₊ * (p.N + 1) := by
  unfold vLam
  rw [hp]

theorem vLam_inl {c : ℝ} {h : ℕ} {I : VInst} {b : Bool} (hb : vPrepT (h, toVT I) = .inl b) :
    vLam c h I = 1 := by
  unfold vLam
  rw [hb]

end RingCSP.Value
