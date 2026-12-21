module

public import RingCSP.SpecGroup2

@[expose] public section

namespace RingCSP.Group2.Mps

open RingCSPSpec RingCSPSpecGroup2

variable (M : MPSShape)

/-- Variables of `S⁺`: original variables and interior bonds `⟨c, k⟩` (bond number `k + 1`). -/
abbrev PVar : Type := Fin M.S.n ⊕ (Σ c : Fin M.S.m, Fin (M.arity c - 1))

/-- Constraints of `S⁺`: pairs `⟨c, i⟩`, the factor `h_{i+1}` of `c`. -/
abbrev PCon : Type := Σ c : Fin M.S.m, Fin (M.arity c)

/-- Number of variables of `S⁺`. -/
def pn : ℕ := M.S.n + ∑ c, (M.arity c - 1)

/-- Number of constraints of `S⁺`. -/
def pm : ℕ := ∑ c, M.arity c

/-- Numbering of the variables of `S⁺`. -/
def varEquiv : PVar M ≃ Fin (pn M) :=
  (Equiv.sumCongr (Equiv.refl _) finSigmaFinEquiv).trans finSumFinEquiv

/-- Numbering of the constraints of `S⁺`. -/
def conEquiv : PCon M ≃ Fin (pm M) := finSigmaFinEquiv

/-- Domain sizes of the variables of `S⁺`. -/
def pdom : PVar M → ℕ
  | .inl x => M.S.dom x
  | .inr _ => M.p

theorem pdom_pos (hp : 0 < M.p) (v : PVar M) : 0 < pdom M v := by
  cases v with
  | inl x => exact M.S.dom_pos x
  | inr _ => exact hp

/-- Assignments of all variables of `S⁺`, indexed by `PVar M`. -/
abbrev PAssign : Type := (v : PVar M) → Fin (pdom M v)

/-- Bond `j` of `c` as a variable of `S⁺` if it is interior (`1 ≤ j < arity c`), else `none`. -/
def bondVar (c : Fin M.S.m) (j : ℕ) : Option (PVar M) :=
  if h : 1 ≤ j ∧ j < M.arity c then some (.inr ⟨c, ⟨j - 1, by omega⟩⟩) else none

/-- Scope of the constraint `⟨c, i⟩` of `S⁺`: `y_{i+1}` and the interior bonds among `i`, `i+1`. -/
def pscope (k : PCon M) : Finset (PVar M) :=
  insert (.inl ((M.ord k.1).get k.2))
    ((bondVar M k.1 k.2).toFinset ∪ (bondVar M k.1 (k.2 + 1)).toFinset)

/-- The expanded shape `S⁺`. -/
def plusShape (hp : 0 < M.p) : Shape where
  n := pn M
  m := pm M
  dom v := pdom M ((varEquiv M).symm v)
  dom_pos _ := pdom_pos M hp _
  scope k := (pscope M ((conEquiv M).symm k)).map (varEquiv M).toEmbedding

/-- The value of bond `j ≤ arity c` of `c` given the interior bond values `β`. -/
def bondValB (c : Fin M.S.m) (β : Fin (M.arity c - 1) → Fin M.p) (j : ℕ) (hj : j ≤ M.arity c) :
    Fin (M.bond c j) :=
  if h : 1 ≤ j ∧ j < M.arity c then
    Fin.cast (by unfold MPSShape.bond; split_ifs <;> omega) (β ⟨j - 1, by omega⟩)
  else ⟨0, by unfold MPSShape.bond; split_ifs <;> omega⟩

/-- The oracle query of the factor `h_{i+1}` of `c` at `φ` and the interior bond values `β`. -/
def qOfB (φ : M.S.FullAssign) (c : Fin M.S.m) (β : Fin (M.arity c - 1) → Fin M.p)
    (i : Fin (M.arity c)) : M.Query :=
  ⟨c, i, bondValB M c β i (by have := i.2; omega), φ ((M.ord c).get i),
    bondValB M c β (i + 1) (by have := i.2; omega)⟩

/-- The oracle query of the constraint `k` of `S⁺` at an assignment `ψ` of all its variables. -/
def qOf (ψ : PAssign M) (k : PCon M) : M.Query :=
  qOfB M (fun x => ψ (.inl x)) k.1 (fun b => ψ (.inr ⟨k.1, b⟩)) k.2

/-- The assignment of `S⁺` given by `ψ : PAssign M`. -/
def liftAssign (hp : 0 < M.p) (ψ : PAssign M) : (plusShape M hp).FullAssign :=
  fun v => ψ ((varEquiv M).symm v)

/-- Extends a scope assignment `y` of the constraint `k` of `S⁺` to all variables (by `0`). -/
def getV (hp : 0 < M.p) (k : Fin (pm M))
    (y : (plusShape M hp).Assign ((plusShape M hp).scope k)) : PAssign M := fun v =>
  if hv : v ∈ pscope M ((conEquiv M).symm k) then
    Fin.cast (congrArg (pdom M) ((varEquiv M).symm_apply_apply v))
      (y ⟨varEquiv M v, Finset.mem_map_of_mem (varEquiv M).toEmbedding hv⟩)
  else ⟨0, pdom_pos M hp v⟩

/-- The oracle query of the constraint `k` of `S⁺` at a scope assignment `y`. -/
def toQuery (hp : 0 < M.p) (k : Fin (pm M))
    (y : (plusShape M hp).Assign ((plusShape M hp).scope k)) : M.Query :=
  qOf M (getV M hp k y) ((conEquiv M).symm k)

/-- The constraint functions of `S⁺` given by the factors `h`. -/
def fP (hp : 0 < M.p) (R : Type) (h : M.Query → R) : Fns (plusShape M hp) R :=
  fun k y => h (toQuery M hp k y)

/-- Translation of an instruction of `S⁺` into an oracle instruction. -/
def transl (hp : 0 < M.p) : Instr (plusShape M hp) → OInstr M.Query
  | .zero => .zero
  | .one => .one
  | .neg i => .neg i
  | .add i j => .add i j
  | .mul i j => .mul i j
  | .eval k y => .query (toQuery M hp k y)

end Mps

/-- The matrix-product algorithm built from an algorithm `A₀` for ordinary shapes. -/
def algP (A₀ : RingCSPSpec.Alg) : RingCSPSpecGroup2.MPSAlg := fun M =>
  if hp : 0 < M.p then (A₀ (Mps.plusShape M hp)).map (Mps.transl M hp) else []

end RingCSP.Group2
