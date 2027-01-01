module

public import RingCSP.Rcsp.AmpDefs

/-!
# Definitions for the iteration and for general instances

* `Kseq`, `eseq`, `kseq`: the sequences `K_j = 256^{12^j}`, `e_j` and the constants `κ_j` of
  `lem:iterate`.
* `RT.rtGI S`: the read-twice form of a shape (paper `lem:readtwice`): every variable `x` gets a
  copy on each pair of consecutive constraints that contain it, and the function of `c` sums its
  oracle over the assignments to its scope that agree with all copies at `c`.
* `RT.blockOf`: the blocks of `lem:general` in closed form: the block of `c_i` is
  `min(g-1, ⌊g·(width of c_1, …, c_{i-1}) / L⌋)`.
* `generalCost`: the cost bound of `lem:general` for level `j`.
-/

@[expose] public section

namespace RingCSP.Rcsp

open RingCSPSpec

/-! ### The iteration -/

/-- `K_0 = 256`, `K_{j+1} = K_j^{12}`. -/
def Kseq : ℕ → ℕ
  | 0 => 256
  | j + 1 => Kseq j ^ 12

/-- `e_0 = 1/2`, `e_{j+1} = (ρ + 3/K_j) e_j + 1/K_j`. -/
noncomputable def eseq : ℕ → ℝ
  | 0 => 1 / 2
  | j + 1 => (rho + 3 / (Kseq j : ℝ)) * eseq j + 1 / (Kseq j : ℝ)

/-- `κ_0 = 8`, `κ_{j+1} = κ_j · 2^{2 K_{j+1}²}`. -/
noncomputable def kseq : ℕ → ℝ
  | 0 => 8
  | j + 1 => kseq j * (2 : ℝ) ^ (2 * ((Kseq (j + 1) : ℕ) : ℝ) ^ 2)

/-! ### Read-twice form -/

namespace RT

variable (S : Shape)

/-- The constraints containing `x`, in increasing order. -/
def cons (x : Fin S.n) : List (Fin S.m) :=
  (List.finRange S.m).filter fun c => decide (x ∈ S.scope c)

/-- The pairs of consecutive constraints containing `x`; each carries one copy of `x`. -/
def links (x : Fin S.n) : List (Fin S.m × Fin S.m) := (cons S x).zip (cons S x).tail

/-- `x` has a copy on the pair `e` of constraints. -/
def Linked (e : Sym2 (Fin S.m)) (x : Fin S.n) : Prop := ∃ p ∈ links S x, s(p.1, p.2) = e

instance (e : Sym2 (Fin S.m)) : DecidablePred (Linked S e) := fun x => by
  unfold Linked; infer_instance

/-- The read-twice instance of `lem:readtwice`, as a graph instance on the constraints. -/
def rtGI : GI (SOracle S) where
  ι := Fin S.m
  D e := (x : {x : Fin S.n // Linked S e x}) → Fin (S.dom x)
  F c z := OVal.sum
    ((Finset.univ : Finset (S.Assign (S.scope c))).filter fun y =>
      ∀ (b : {b : Fin S.m // b ≠ c}) (x : {x : Fin S.n // Linked S s(c, b.1) x})
        (hx : x.1 ∈ S.scope c), z b x = y ⟨x.1, hx⟩)
    (fun y => OVal.ev ⟨c, y⟩)

/-- The width of the constraints before `c_i`. -/
noncomputable def prefixW (i : Fin S.m) : ℝ :=
  ∑ c ∈ (Finset.univ : Finset (Fin S.m)).filter (fun c => c < i), S.cwidth c

/-- The block of `c_i`: `min(g-1, ⌊g · prefixW i / L⌋)`. -/
noncomputable def blockOf (g : ℕ) (hg : 0 < g) (i : Fin S.m) : Fin g :=
  ⟨min (g - 1) ⌊(g : ℝ) * prefixW S i / S.totalWidth⌋₊, by omega⟩

end RT

/-! ### The cost bound of `lem:general` -/

/-- Cost of a function of the read-twice instance when constraint widths are at most `B`. -/
noncomputable def t1 (B : ℝ) : ℕ := 2 * ⌈(2 : ℝ) ^ B⌉₊ + 1

/-- The width bound `τ = L/g + B` of a block. -/
noncomputable def tau (L B : ℝ) (g : ℕ) : ℝ := L / g + B

/-- Cost of a block function: at most `2^τ` internal assignments, each a product of at most
`m` functions of cost `t1 B`. -/
noncomputable def t2 (L B : ℝ) (g m : ℕ) : ℕ := ⌈(2 : ℝ) ^ tau L B g⌉₊ * (m * (t1 B + 1) + 2) + 1

/-- The cost bound of `lem:general` at level `j`, for total width `L`, largest constraint width
`B` and `m` constraints. -/
noncomputable def generalCost (j : ℕ) (L B : ℝ) (m : ℕ) : ℕ :=
  ⌊kseq j * (2 : ℝ) ^ (eseq j * ((Kseq j : ℕ) : ℝ) ^ 2 *
      gLam (Kseq j) (2 * L) (2 * tau L B (Kseq j ^ 6)) (Kseq j ^ 6))⌋₊ *
    (gT (gLam (Kseq j) (2 * L) (2 * tau L B (Kseq j ^ 6)) (Kseq j ^ 6)) (Kseq j ^ 6)
      (t2 L B (Kseq j ^ 6) m) + 2) + 2

end RingCSP.Rcsp
