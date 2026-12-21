module

public import RingCSP.SpecCosts
public import RingCSP.Group2.G2MpsDefs

@[expose] public section

namespace RingCSP.Costs.Lin

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecCosts RingCSP.Group2.Mps

/-! ### Substituting subprograms for queries (generic) -/

section Subst

variable {Q Q' : Type}

/-- Relocate the operands of an instruction by `o`. -/
def shiftI (o : ℕ) : OInstr Q' → OInstr Q'
  | .neg i => .neg (o + i)
  | .add i j => .add (o + i) (o + j)
  | .mul i j => .mul (o + i) (o + j)
  | ins => ins

/-- One source instruction: its block is appended; the position of its result is recorded. A
source operand that is not an earlier result reads the zero register (index 0). -/
def substStep (sub : Q → List (OInstr Q')) (st : List (OInstr Q') × List ℕ) (ins : OInstr Q) :
    List (OInstr Q') × List ℕ :=
  let o := st.1.length
  let rd : ℕ → ℕ := fun i => if i < st.2.length then st.2.getD i 0 else 0
  let blk : List (OInstr Q') := match ins with
    | .zero => [.zero]
    | .one => [.one]
    | .neg i => [.neg (rd i)]
    | .add i j => [.add (rd i) (rd j)]
    | .mul i j => [.mul (rd i) (rd j)]
    | .query q => if sub q = [] then [.zero] else (sub q).map (shiftI o)
  (st.1 ++ blk, st.2 ++ [o + blk.length - 1])

/-- The program with every query `q` replaced by the subprogram `sub q`, and the positions of the
results of the source instructions. -/
def substP (sub : Q → List (OInstr Q')) (P : List (OInstr Q)) : List (OInstr Q') × List ℕ :=
  P.foldl (substStep sub) ([.zero], [])

end Subst

/-! ### The matrix-product shape -/

/-- The variables of a clause below `n`, without repetition. -/
def clFin (n : ℕ) (cl : List ℕ) : List (Fin n) :=
  (cl.filterMap fun v => if h : v < n then some ⟨v, h⟩ else none).dedup

/-- The orders: `[x]` for the unary constraint `x < n`, clause `c - n` otherwise. -/
def ordL (n : ℕ) (sh : List (List ℕ)) (c : Fin (n + sh.length)) : List (Fin n) :=
  if h : (c : ℕ) < n then [⟨c, h⟩] else clFin n (sh.getD (c - n) [])

theorem ordL_nodup (n : ℕ) (sh : List (List ℕ)) (c : Fin (n + sh.length)) :
    (ordL n sh c).Nodup := by
  unfold ordL
  split
  · exact List.nodup_singleton _
  · exact List.nodup_dedup _

/-- The matrix-product shape of a formula with occurrence structure `sh` on `n` variables. -/
def lM (n : ℕ) (sh : List (List ℕ)) : MPSShape where
  S := { n := n, m := n + sh.length, dom := fun _ => 2, dom_pos := fun _ => Nat.two_pos,
         scope := fun c => (ordL n sh c).toFinset }
  ord := ordL n sh
  ord_nodup := ordL_nodup n sh
  ord_scope := fun _ => rfl
  p := 2

theorem lM_p_pos (n : ℕ) (sh : List (List ℕ)) : 0 < (lM n sh).p := Nat.two_pos

/-- The expanded shape (bond variables of domain 2). -/
abbrev lP (n : ℕ) (sh : List (List ℕ)) : Shape := plusShape (lM n sh) (lM_p_pos n sh)

/-- The column `a_{·,x}` as a monomial exponent. -/
noncomputable def colE {n s : ℕ} (a : Fin s → Fin n → ℕ) (x : Fin n) : Fin s →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j => a j x

/-- The polarity of literal `j` of clause `c` (`false` out of range). -/
def polOf (F : List (List (ℕ × Bool))) (c j : ℕ) : Bool := ((F.getD c []).getD j (0, false)).2

/-- The factors (see the header). -/
noncomputable def lH (n s : ℕ) (sh : List (List ℕ)) (pol : ℕ → ℕ → Bool)
    (a : Fin s → Fin n → ℕ) : (lM n sh).Query → MvPolynomial (Fin s) ℤ := by
  classical
  exact fun q => match q with
    | ⟨c, i, ℓ, y, ℓ'⟩ =>
      if hc : (c : ℕ) < n then
        (if (y : ℕ) = 1 then MvPolynomial.monomial (colE a ⟨c, hc⟩) 1 else 1)
      else if ((((i : ℕ) + 1 = (lM n sh).arity c ∨ (ℓ' : ℕ) = 1)) ↔
          ((ℓ : ℕ) = 1 ∨ ((y : ℕ) = 1 ↔ pol (c - n) i = true))) then 1 else 0

/-- The subprogram answering the coefficient query `(k, y, e)` of `lP` (coefficient `e` of the
constraint value `fP … (lH …) k y`) with polarity and column queries. -/
noncomputable def subQ (n s D : ℕ) (sh : List (List ℕ)) (q : CoefIdx (lP n sh) s D) :
    List (OInstr (LQ n s)) := by
  classical
  exact match toQuery (lM n sh) (lM_p_pos n sh) q.1 q.2.1 with
    | ⟨c, i, ℓ, y, ℓ'⟩ =>
      if hc : (c : ℕ) < n then
        (if (y : ℕ) = 1 then [.query (.inr (⟨c, hc⟩, fun j => (q.2.2 j : ℕ)))]
          else if q.2.2 = 0 then [.one] else [.zero])
      else if q.2.2 ≠ 0 then [.zero]
      else if (ℓ : ℕ) = 1 then
        (if ((i : ℕ) + 1 = (lM n sh).arity c ∨ (ℓ' : ℕ) = 1) then [.one] else [.zero])
      else if (((i : ℕ) + 1 = (lM n sh).arity c ∨ (ℓ' : ℕ) = 1) ↔ (y : ℕ) = 1) then
        [.query (.inl (c - n, i))]
      else [.one, .query (.inl (c - n, i)), .neg 1, .add 0 2]

end RingCSP.Costs.Lin
