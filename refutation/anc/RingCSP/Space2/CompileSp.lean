module

public import RingCSP.Space2.Determ
public import Algolean.Models.SingleTapeTM.Compiler
import all Algolean.Models.SingleTapeTM.Compiler.Basic
import Algolean.Models.SingleTapeTM.Compiler.Internal.Correctness
import Algolean.Models.SingleTapeTM.Compiler.Internal.Description

/-!
# The compiled machine stays in the final allocated cells

Algolean's compiler keeps the source tape in the compiled configuration
(`Compiler.Internal.encodeCfg … cfg = ⟨…, cfg.BiTape⟩`); a compiled run is
`Internal.execute_runsWithMoves` (charged moves = `TMQuery.move` steps, stationary transitions =
`write`/`update`/`branchCode`/`whileCode`; `BiTape.spaceUsed_write` is `rfl`). Prove, by the same
induction on `fuel` as `execute_runsWithMoves` (`Compiler/Internal/Correctness.lean`), a
strengthened statement: along the execution from a state `s` satisfying the invariant
`Inv s` := (`s.cellsAllocated` is an interval `Icc lo hi` containing `s.headPos`, and every cell
of `s.config.BiTape` outside it is blank, i.e. the tape's non-blank cells and the head lie in it),
every compiled configuration reachable before the halt has a tape whose `spaceUsed ≤
final.cellsAllocated.card`, and the invariant is preserved (`TMState.move` inserts the adjacent
cell, `TMState.write` writes at the head, which is allocated). Then `hull ≤ card` of an interval
containing all non-blank cells and the head. The initial state satisfies the invariant
(`TMState.allocatedInterval_init`, `BiTape.mk₁`). Conclude with `runsInSpace_of_reach` (S01): a
configuration reachable from `initCfg` lies on the (deterministic) compiled path, which halts
(`stationary_halt`, `machine_halt`), so it is one of those configurations.
-/

@[expose] public section

namespace RingCSP.Space2

open RingCSPSpecSpace2 Algolean.Algorithms TMQuery
variable {Symbol : Type} [Inhabited Symbol] [Fintype Symbol] [DecidableEq Symbol]
  {tm : Cslib.Turing.SingleTapeTM Symbol} [DecidableEq tm.State]

/-- The tape of `s` lies inside an allocated interval around the head. -/
private def S02_Inv (s : TMState tm) : Prop :=
  ∃ lo hi : ℤ, s.cellsAllocated = Finset.Icc lo hi ∧
    (s.config.BiTape.left.length : ℤ) ≤ s.headPos - lo ∧
    (s.config.BiTape.right.length : ℤ) ≤ hi - s.headPos

omit [Inhabited Symbol] [Fintype Symbol] [DecidableEq Symbol] in
private theorem S02_tail_length (l : Cslib.Turing.StackTape Symbol) :
    l.tail.length = l.length - 1 := by
  rcases l with ⟨_ | ⟨a, t⟩, h⟩ <;> rfl

omit [DecidableEq Symbol] [DecidableEq tm.State] in
private theorem S02_inv_space (s : TMState tm) (h : S02_Inv s) :
    s.config.BiTape.spaceUsed ≤ s.cellsAllocated.card := by
  obtain ⟨lo, hi, hs, hl, hr⟩ := h
  rw [hs, Int.card_Icc]
  unfold Cslib.Turing.BiTape.spaceUsed
  omega

private theorem S02_inv_step {α β : Type} (q : TMQuery tm α) (next : α → Prog (TMQuery tm) β)
    (s : TMState tm) (h : S02_Inv s) : S02_Inv (TMQuery.step q next s).machine := by
  obtain ⟨lo, hi, hs, hl, hr⟩ := h
  have hlo : lo ≤ s.headPos := by omega
  have hhi : s.headPos ≤ hi := by omega
  cases q with
  | move dir =>
    cases dir with
    | Left =>
      refine ⟨min lo (s.headPos - 1), hi, ?_, ?_, ?_⟩
      · simp only [TMQuery.step, hs]
        ext z; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      · simp only [TMQuery.step, Cslib.Turing.BiTape.moveLeft, S02_tail_length]
        omega
      · simp only [TMQuery.step, Cslib.Turing.BiTape.moveLeft]
        have := Cslib.Turing.StackTape.length_cons_le s.config.BiTape.head s.config.BiTape.right
        omega
    | Right =>
      refine ⟨lo, max hi (s.headPos + 1), ?_, ?_, ?_⟩
      · simp only [TMQuery.step, hs]
        ext z; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      · simp only [TMQuery.step, Cslib.Turing.BiTape.moveRight]
        have := Cslib.Turing.StackTape.length_cons_le s.config.BiTape.head s.config.BiTape.left
        omega
      · simp only [TMQuery.step, Cslib.Turing.BiTape.moveRight, S02_tail_length]
        omega
    | Stop =>
      refine ⟨lo, hi, ?_, ?_, ?_⟩
      · simp only [TMQuery.step, hs]
        ext z; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      · simpa only [TMQuery.step] using hl
      · simpa only [TMQuery.step] using hr
  | write v => exact ⟨lo, hi, hs, hl, hr⟩
  | update st => exact ⟨lo, hi, hs, hl, hr⟩
  | branchCode c y n => exact ⟨lo, hi, hs, hl, hr⟩
  | whileCode c b => exact ⟨lo, hi, hs, hl, hr⟩

omit [DecidableEq Symbol] in
private theorem S02_halt_rtg {M : Cslib.Turing.SingleTapeTM Symbol}
    {t : Cslib.Turing.BiTape Symbol} {c : M.Cfg}
    (h : Relation.ReflTransGen M.TransitionRelation ⟨none, t⟩ c) : c = ⟨none, t⟩ := by
  rcases h.cases_head with h | ⟨b, hb, _⟩
  · exact h.symm
  · simp [Cslib.Turing.SingleTapeTM.TransitionRelation, Cslib.Turing.SingleTapeTM.step] at hb

open Compiler.Internal in
private theorem S02_main (program : Prog (TMQuery tm) Unit) (fuel : ℕ)
    (pending : Prog (TMQuery tm) Unit)
    (hp : pending ∈ programPositions program) (s : TMState tm)
    (result : Algolean.AddWriter TMCost Unit) (final : ExecutionState tm)
    (h : execute fuel pending s = some (result, final)) (hs : S02_Inv s) :
    ∀ c, Relation.ReflTransGen (machine program).TransitionRelation
      (encodeCfg program pending hp s.config) c →
      c.BiTape.spaceUsed ≤ final.machine.cellsAllocated.card := by
  have hmono := TMQuery.execute_cellsAllocated fuel pending s result final h
  have hstart : s.config.BiTape.spaceUsed ≤ final.machine.cellsAllocated.card :=
    (S02_inv_space s hs).trans (by omega)
  induction fuel generalizing pending s result final with
  | zero =>
    cases pending with
    | pure value =>
      cases value
      intro c hc
      rcases hc.cases_head with hc | ⟨b, hb, hbc⟩
      · rw [← hc]; exact hstart
      · have hhalt := machine_halt program hp s.config
        simp only [← Cslib.FreeM.pure_eq_pure] at hhalt
        change (machine program).step _ = _ at hb
        rw [hhalt] at hb
        cases Option.some.inj hb
        rw [S02_halt_rtg hbc]; exact hstart
    | liftBind query next =>
      simp only [execute, FuelExecMonad.execute_zero_liftBind] at h
      cases h
  | succ fuel ih =>
    cases pending with
    | pure value =>
      cases value
      intro c hc
      rcases hc.cases_head with hc | ⟨b, hb, hbc⟩
      · rw [← hc]; exact hstart
      · have hhalt := machine_halt program hp s.config
        simp only [← Cslib.FreeM.pure_eq_pure] at hhalt
        change (machine program).step _ = _ at hb
        rw [hhalt] at hb
        cases Option.some.inj hb
        rw [S02_halt_rtg hbc]; exact hstart
    | liftBind query next =>
      intro c hc
      rcases hc.cases_head with hc | ⟨b, hb, hbc⟩
      · rw [← hc]; exact hstart
      rw [execute, FuelExecMonad.execute_liftBind_succ] at h
      cases hr : execute fuel (TMQuery.step query next s).program
          (TMQuery.step query next s).machine with
      | none => simp [hr] at h
      | some pair =>
        obtain ⟨r, u⟩ := pair
        change (do
          let (result, final) ← execute fuel (TMQuery.step query next s).program
            (TMQuery.step query next s).machine
          pure ((⟨result.ret, (TMQuery.step query next s).cost + result.tell⟩ :
            Algolean.AddWriter TMCost Unit), final)) = _ at h
        simp only [hr, Option.pure_def] at h
        obtain ⟨rfl, rfl⟩ := h
        have hmem := advance_eq_step_program query next s ▸
          advance_mem_programPositions program (.liftBind query next) hp
            s.config.state s.config.BiTape.head
        have hstep := machine_step program query next hp s
        change (machine program).step _ = _ at hb
        rw [hstep] at hb
        cases Option.some.inj hb
        have hs' := S02_inv_step query next s hs
        have hmono' := TMQuery.execute_cellsAllocated fuel _ _ r u hr
        exact ih _ _ _ _ _ hr hs' hmono'
          ((S02_inv_space _ hs').trans (by omega)) c hbc

/-- **S02.** If a query program completes from the initial state on `input`, the compiled
machine uses at most as many cells as the program has allocated at the end. -/
theorem compile_runsInSpace (program : Prog (TMQuery tm) Unit) (input : List Symbol)
    (cost : TMCost) (final : TMState tm)
    (h : Completes program (TMState.init tm input) cost final) :
    RunsInSpace (Compiler.compile program).machine input final.cellsAllocated.card := by
  obtain ⟨fuel, hrun⟩ := h
  apply runsInSpace_of_reach
  intro c hc
  let M := Compiler.Internal.machine program
  have hc0 : Relation.ReflTransGen (Compiler.Internal.describe M).machine.TransitionRelation
      (Compiler.Internal.cfgEquiv M (M.initCfg input)) c := hc
  have hc' : Relation.ReflTransGen M.TransitionRelation (M.initCfg input)
      ((Compiler.Internal.cfgEquiv M).symm c) := by
    have := hc0.lift (Compiler.Internal.cfgEquiv M).symm (fun a b hab => by
      apply (Compiler.Internal.describe_transition_iff M _ _).mpr
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact hab)
    simpa only [Function.onFun, Equiv.symm_apply_apply] using this
  rw [← Compiler.Internal.encodeCfg_init] at hc'
  have hinv : S02_Inv (TMState.init tm input) := by
    refine ⟨0 - ((TMState.init tm input).config.BiTape.left.length : ℤ),
      0 + ((TMState.init tm input).config.BiTape.right.length : ℤ), rfl, ?_, ?_⟩ <;>
      simp [TMState.init]
  exact S02_main program fuel program _ (TMState.init tm input) _ _ hrun hinv _ hc'

end RingCSP.Space2
