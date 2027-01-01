/-
Sanity checks for the batch-6 statements and shared Appendix A definitions
(`PaperII/Spec/Batch6.lean`): evaluations on tiny inputs and satisfiable hypotheses. Nothing here
proves a statement of the paper.
-/
import PaperII.Spec.Batch6

namespace PaperII.Batch6.Sanity

open RingCSPSpec PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc

/-! ### `𝒬_∅` -/

/-- With `U = ∅`, `𝒬_∅` has one constraint with empty scope and value `0`, so `Z(𝒬_∅^A) = 0`. -/
example : (NF.qEmpty 0).ZA (fun _ : Fin 0 → Bool => 5) = 0 := by decide

/-- With `|U| = 1`: one variable `y_0` in one scope, `Z = 0`. -/
example : (NF.qEmpty 1).ZA (fun _ : Fin 1 → Bool => 5) = 0 := by decide

example : (NF.qEmpty 1).TwoScopes := by
  refine ⟨Function.injective_id, fun z => ?_⟩
  fin_cases z
  decide

/-! ### Normal form and keys -/

/-- The empty instance. -/
def x0 : RedInput := ⟨⟨0, Fin.elim0, Fin.elim0, [], []⟩, ∅, 0⟩

/-- Its normal form is defined and has the single task `⊥`. -/
example : NF.Defined x0 := by intro c hc; cases hc

example : (NF.I1 x0).n0 = 1 := rfl

/-- The constant `0` is a tie rank of the empty instance (the hypotheses of `EncKeysM` and
`NFFirstDiffM` on tie ranks are satisfiable). -/
example : NF.IsTieRank x0 (fun _ => 0) := by
  refine ⟨fun a b _ => Subsingleton.elim (α := Fin 1) a b, fun _ => by positivity, ?_, ?_⟩ <;>
    intro c hc <;> cases hc

/-- One variable with domain `{0, 1}` and the weak comparison `x ≤ x`: the comparison lies in one
strongly connected component, the normal form is defined, and `𝓘_1` keeps no comparison. -/
abbrev x1 : RedInput := ⟨⟨1, fun _ => 0, fun _ => 1, [⟨0, 0, false⟩], []⟩, ∅, 0⟩

example : NF.Defined x1 := by
  intro c hc hs
  change c ∈ [⟨0, 0, false⟩] at hc
  rw [List.mem_singleton] at hc
  subst hc
  simp at hs

example : NF.cmp1 x1 = [] := by
  unfold NF.cmp1
  rw [List.filter_eq_nil_iff.mpr fun c hc => by
    change c ∈ [⟨0, 0, false⟩] at hc
    rw [List.mem_singleton] at hc
    subst hc
    simp [NF.SameSCC, Relation.ReflTransGen.refl]]
  rfl

/-- The same with a strict comparison `x < x`: the normal form is not defined. -/
abbrev x2 : RedInput := ⟨⟨1, fun _ => 0, fun _ => 1, [⟨0, 0, true⟩], []⟩, ∅, 0⟩

example : ¬ NF.Defined x2 := by
  intro h
  exact h ⟨0, 0, true⟩ (List.mem_singleton_self _) rfl
    ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩

/-- Digits are numbered from the most significant: `5 = 101₂` with `D = 3`. -/
example : NF.digit 3 5 1 = true ∧ NF.digit 3 5 2 = false ∧ NF.digit 3 5 3 = true := by decide

/-! ### Codes -/

example : Codes.lamW 1 = 1 ∧ Codes.lamW 2 = 2 ∧ Codes.lamW 3 = 3 ∧ Codes.lamW 4 = 3 := by decide

/-- Width `1`, grade `1`: only the branch `+η_1`, whose summand is a word `y ∈ {0,1}`. -/
example : Codes.Code.sumLen 1 ⟨1, true, []⟩ = 1 := by decide

/-- A code of grade `2` and width `4` with the branch `-η_1` has `ρ' = 1 < 4`, so a summand of
`2(1 + λ_4) = 8` bits and coefficient `-2^{-4}`. -/
example : Codes.Code.sumLen 4 ⟨2, false, []⟩ = 8 ∧
    Codes.Code.coef 4 ⟨2, false, []⟩ = -1 / 16 := by
  refine ⟨by decide, ?_⟩
  simp [Codes.Code.coef, Codes.Code.rho', Codes.lamW]
  norm_num

/-! ### Exposure -/

open Expo in
/-- The combination of no statuses is `none`. -/
example : combine (∅ : Finset ℕ) (fun _ => Status.conflict) = .none := by
  simp [combine, Status.ofFlags]

open Expo in
/-- `bit 0` and `bit 1` combine to `conflict`. -/
example : combine ({0, 1} : Finset ℕ) (fun i => .bit (decide (i = 1))) = .conflict := by
  simp [combine, Status.ofFlags, Status.hasF, Status.hasT]

open Expo in
/-- `(j, ∞)` lies above the priorities of weight at most `j` and below the others. -/
example : Above (.inf 2) (toLex (3, 0)) ∧ ¬ Above (.inf 3) (toLex (3, 7)) := by
  simp [Above, Prio.weight]

open Expo in
/-- If the whole tree has mass at most `B_e`, it is one small piece. -/
example {n : ℕ} (F : Frame n) (T : SimpleGraph (Fin n)) (Be : ℕ)
    (h : F.massOf Finset.univ ≤ Be) : IsPiece F T Be Finset.univ :=
  Or.inl ⟨RecSet.root, h⟩

/-! ### Local systems -/

open Loc in
/-- A local system with one cell (one block), local values `Bool`, no links, the check "value is
`true`", one output read from the cell. -/
def L1 : LocalSystem 1 where
  Cell := Unit
  J := 1
  blk _ := 0
  X _ := Bool
  Link := Empty
  snd e := e.elim
  rcv e := e.elim
  rcv_ne e := e.elim
  Ty := Unit
  ty e := e.elim
  pay e := e.elim
  chk _ b _ := b
  k := 0
  add _ _ i := i.elim0
  cellU _ := ()
  ups _ b := b

open Loc in
/-- Its only locally valid term is `true`, with output `1`. -/
example : L1.Valid (fun _ => true) ∧ ¬ L1.Valid (fun _ => false) := by
  constructor
  · intro δ; rfl
  · intro h; exact absurd (h ()) (by decide)

end PaperII.Batch6.Sanity
