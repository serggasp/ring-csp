import PaperII.Proofs.Enc8BijGComp
import PaperII.Proofs.Enc8BijGUniq
import PaperII.Proofs.Enc8BijGRec

/-! `enc:bijection` (Part G): **the received payloads of the trial system.** A term of
`ℒ^tr_{𝔟,𝒮}` is locally valid exactly if every cell passes `ChkT` with the payloads `rcvT` that it
receives; at a task cell these are the payloads that the task cores send on *record* links
(`RdRec`) and that the cells send on *base*, *junction* and *array* links (`RdRest`). -/

set_option linter.unusedSimpArgs false

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)} {S : List (Row (keyData x C))}

/-- The payloads received at `δ` in a trial term, on the raw links. -/
def rcvT (t : (Ltr b S).Term) (δ : GCell x C b S.length) : RL x C b S.length → Option (List Bool) :=
  fun l => if _h : OKt S l ∧ rcvR l = δ then payT b S.length l (t (sndR l)) else none

/-- **Local validity of a trial term** is `ChkT` at every cell with the received payloads. -/
lemma validT_iff (t : (Ltr b S).Term) : (Ltr b S).Valid t ↔ ∀ δ, ChkT b S δ (t δ) (rcvT t δ) := by
  unfold Loc.LocalSystem.Valid
  refine forall_congr' fun δ => ?_
  change decide (ChkT b S δ (t δ) _) = true ↔ _
  rw [decide_eq_true_iff]
  rfl

/-- The task cores of a trial term. -/
def coresOf (t : (Ltr b S).Term) : Fin (keyData x C).n → TaskCore x C := fun v => t (.inl v)

/-- The position values of a trial term. -/
def posvOf (t : (Ltr b S).Term) : Fin (M0 (params x) b) → PosV x C :=
  fun q => t (.inr (.inr (.inr (.inr (.inr q)))))

lemma rdRec_rcvT (t : (Ltr b S).Term) (v : Fin (keyData x C).n) :
    RdRec b (coresOf t) v (rcvT t (.inl v)) := by
  refine ⟨fun i w => ?_, fun i u => ?_, fun i u => ?_, fun i kd u j role => ?_⟩
  all_goals
    unfold rcvT
    split
    · rename_i hc
      rw [if_pos ⟨hc.1.1.1, fun e => hc.1.1.2 (congrArg Sum.inl e.symm)⟩]; rfl
    · rename_i hc
      rw [if_neg fun h => hc ⟨⟨⟨h.1, fun e => h.2 (Sum.inl.inj e).symm⟩, trivial⟩, rfl⟩]

lemma rdRest_rcvT (t : (Ltr b S).Term) (v : Fin (keyData x C).n) :
    RdRest b (coresOf t) (posvOf t) v (rcvT t (.inl v)) := by
  refine ⟨fun s q => ?_, fun s w => ?_, fun s k w => ?_, fun s k w => ?_⟩
  · unfold rcvT
    by_cases hc : baseTask (posOf b q) s = v
    · rw [if_pos hc, dif_pos ⟨⟨⟨trivial, fun e => by cases e⟩, trivial⟩, congrArg Sum.inl hc⟩]; rfl
    · rw [if_neg hc, dif_neg fun h => hc (Sum.inl.inj h.2)]
  all_goals
    unfold rcvT
    split
    · rename_i hc
      rw [if_pos ⟨hc.1.1.1, fun e => hc.1.1.2 (congrArg Sum.inl e.symm)⟩]; rfl
    · rename_i hc
      rw [if_neg fun h => hc ⟨⟨⟨h.1, fun e => h.2 (Sum.inl.inj e).symm⟩, trivial⟩, rfl⟩]

end

end PaperII.Batch8.G.BijG
