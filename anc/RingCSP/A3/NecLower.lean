module

public import RingCSP.A3.A3Defs
public import RingCSP.SLP

@[expose] public section

namespace RingCSP.A3

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecA3 Algolean.Algorithms

private theorem necLower_runFrom_congr {S : Shape} {R : Type} [CommRing R] (f f' : Fns S R)
    (P : List (Instr S)) (h : ∀ c y, Instr.eval c y ∈ P → f c y = f' c y) (regs : List R) :
    SLP.runFrom f regs P = SLP.runFrom f' regs P := by
  induction P generalizing regs with
  | nil => rfl
  | cons ins P ih =>
    simp only [SLP.runFrom_cons]
    have hs : SLP.step f regs ins = SLP.step f' regs ins := by
      cases ins with
      | eval c y => exact h c y (by simp)
      | _ => rfl
    rw [hs]
    exact ih (fun c y hy => h c y (List.mem_cons_of_mem _ hy)) _

theorem rem_necessary_lower : RemNecessaryLower := by
  intro R _ _ d hd P hP
  classical
  have hmem : ∀ y : (oneVarShape d hd).Assign ((oneVarShape d hd).scope (oneC d hd)),
      Instr.eval (oneC d hd) y ∈ P := by
    intro y₀
    by_contra hy₀
    let f : Fns (oneVarShape d hd) R := fun _ _ => 0
    let f' : Fns (oneVarShape d hd) R := fun _ y => if y = y₀ then 1 else 0
    have hagree : ∀ c y, Instr.eval c y ∈ P → f c y = f' c y := by
      intro c y hy
      obtain rfl : c = oneC d hd := Fin.ext (by
        have := c.isLt; simp only [oneVarShape] at this; simp only [oneC]; omega)
      have : y ≠ y₀ := by rintro rfl; exact hy₀ hy
      simp [f, f', this]
    have hrun : runSLP _ R f P = runSLP _ R f' P := by
      rw [SLP.runSLP_eq_runFrom, SLP.runSLP_eq_runFrom]
      exact necLower_runFrom_congr f f' P hagree []
    have h1 := hP f
    have h2 := hP f'
    rw [hrun, h2] at h1
    have hZ0 : partitionFn (oneVarShape d hd) R f = 0 := by
      show ∑ φ : (oneVarShape d hd).FullAssign, ∏ c : Fin 1, f c (fun x => φ x) = 0
      simp [f]
    have hZ1 : partitionFn (oneVarShape d hd) R f' = 1 := by
      let φ₀ : (oneVarShape d hd).FullAssign := fun x => y₀ ⟨x, Finset.mem_univ _⟩
      show ∑ φ : (oneVarShape d hd).FullAssign, ∏ c : Fin 1, f' c (fun x => φ x) = 1
      simp only [Fin.prod_univ_one]
      rw [Finset.sum_eq_single φ₀]
      · dsimp only [f']
        split_ifs with h
        · rfl
        · exact absurd rfl h
      · intro φ _ hφ
        have : (fun (x : ↥((oneVarShape d hd).scope (oneC d hd))) => φ x) ≠ y₀ := by
          intro hx
          apply hφ
          funext x
          show φ x = y₀ ⟨x, Finset.mem_univ _⟩
          rw [← hx]
        dsimp only [f']
        split_ifs with h
        · exact absurd h this
        · rfl
      · simp
    rw [hZ0, hZ1] at h1
    exact one_ne_zero (Option.some_injective _ h1)
  refine ⟨hmem, ?_⟩
  let g : Fin d → Fin P.length := fun i =>
    ⟨P.idxOf (Instr.eval (oneC d hd) (fun _ => i)), List.idxOf_lt_length_of_mem (hmem _)⟩
  have hg : Function.Injective g := by
    intro i j hij
    have h := congrArg Fin.val hij
    simp only [g] at h
    have hi := List.getElem_idxOf (List.idxOf_lt_length_of_mem (hmem (fun _ => i)))
    have hj := List.getElem_idxOf (List.idxOf_lt_length_of_mem (hmem (fun _ => j)))
    have : Instr.eval (oneC d hd) (fun (_ : ↥((oneVarShape d hd).scope (oneC d hd))) => i) =
        Instr.eval (oneC d hd) (fun _ => j) := by
      rw [← hi, ← hj]; simp only [h]
    injection this with _ h3
    exact congrFun h3 ⟨⟨0, Nat.one_pos⟩, Finset.mem_univ _⟩
  simpa using Fintype.card_le_of_injective g hg

end RingCSP.A3
