import PaperII.Spec.Batch8h

/-! `enc:bijection` (Part G): **the additive quantities of `ℒ_{𝔟,F,𝔛}` and of the trial systems
are nonnegative** (grades, exponents, indicators, `F_z`, marks, `|Y_ς|` and its derived
quantities), so subtotals of valid terms lie in `[0, subBOf]` (`Enc8BijGAdmGen.sub_bounds`). -/

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)}

lemma vAdd_nonneg {z : PV x C b} (val : VValG b z) (i : Fin 11) : 0 ≤ vAdd val i := by
  unfold vAdd
  split <;> positivity

lemma posAdd_nonneg (pv : PosV x C) (i : Fin 11) : 0 ≤ posAdd (x := x) (C := C) pv i := by
  unfold posAdd
  split <;> split
  all_goals first
    | (split_ifs <;> norm_num)
    | (apply List.sum_nonneg; intro a ha; simp only [List.mem_map] at ha
       obtain ⟨e, -, rfl⟩ := ha; first | positivity | norm_num)
    | exact le_refl 0

lemma rowAdd_nonneg (Y : Row (keyData x C)) (i : Fin 11) : 0 ≤ rowAdd Y i := by
  unfold rowAdd
  split <;> positivity

theorem addM_nonneg (m : ℕ) (δ : GCell x C b m) (z : LVm b m δ) (i : Fin 11) : 0 ≤ addM b m δ z i := by
  rcases δ with v | p | c | u | ς | q
  · exact sum_nonneg fun a _ => by
      show 0 ≤ (match (z : TaskCore x C × VS b v).2 a with
        | some val => vAdd val i
        | none => 0)
      split
      · exact vAdd_nonneg _ _
      · exact le_refl 0
  · show 0 ≤ (match portV (b := b) p with
      | some zz => vAdd ((z : PX b p) zz) i
      | none => 0)
    split
    · exact vAdd_nonneg _ _
    · exact le_refl 0
  · exact le_refl 0
  · exact le_refl 0
  · exact rowAdd_nonneg _ _
  · exact posAdd_nonneg _ _

theorem addT_nonneg (m : ℕ) (δ : GCell x C b m) (z : LVt b m δ) (i : Fin 11) : 0 ≤ addT b m δ z i := by
  rcases δ with v | p | c | u | ς | q
  · exact le_refl 0
  · exact le_refl 0
  · exact le_refl 0
  · exact le_refl 0
  · exact rowAdd_nonneg _ _
  · exact posAdd_nonneg _ _

end

end PaperII.Batch8.G.BijG

#print axioms PaperII.Batch8.G.BijG.addM_nonneg
#print axioms PaperII.Batch8.G.BijG.addT_nonneg
