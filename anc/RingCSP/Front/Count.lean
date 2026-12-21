module

public import RingCSP.Front.Reduce

@[expose] public section

namespace RingCSP.Front

open Algolean.Problems.SAT

theorem eval_ren (F : RingCSPSpec.Formula) (a : ℕ → Bool) :
    (ren F).eval a = F.eval (fun v => a ((occ F).idxOf v)) := by
  have hl : ∀ l : Literal Variable,
      (a ((occ F).idxOf l.name) == Literal.pol l) = l.eval (fun v => a ((occ F).idxOf v)) := by
    intro l; cases l <;> simp [Literal.pol, Literal.eval]
  rw [Bool.eq_iff_iff]
  simp only [ren, RCNF.eval, RCNF.clauseEval, CNF.eval, Clause.eval, List.all_eq_true,
    List.mem_dedup, List.mem_map, List.and, List.or, List.any_eq_true, List.all_map, List.any_map,
    Function.comp_def, id_eq]
  constructor
  · intro h cl hcl
    obtain ⟨x, hx, hxe⟩ := h _ ⟨cl, hcl, rfl⟩
    obtain ⟨l, hl', rfl⟩ := List.mem_map.1 hx
    exact ⟨l, hl', (hl l).symm.trans hxe⟩
  · rintro h _ ⟨cl, hcl, rfl⟩
    obtain ⟨l, hlm, hx⟩ := h cl hcl
    exact ⟨_, List.mem_map_of_mem hlm, (hl l).trans hx⟩

/-- **F04.** The count of `RingCSPSpec` is the count of the renamed, clause-deduplicated formula
over `Fin (nVars F)`. -/
theorem countSat_eq_numSat (F : RingCSPSpec.Formula) :
    RingCSPSpec.countSat F = (ren F).numSat (nVars F) := by
  have hmem : ∀ v, v ∈ RingCSPSpec.vars F ↔ v ∈ occ F := by
    intro v; simp [RingCSPSpec.vars, occ, List.mem_dedup]
  let e : {v // v ∈ RingCSPSpec.vars F} ≃ Fin (nVars F) :=
    { toFun := fun x => ⟨(occ F).idxOf x.1, List.idxOf_lt_length_iff.2 ((hmem _).1 x.2)⟩
      invFun := fun i => ⟨(occ F)[i.1], (hmem _).2 (List.getElem_mem i.2)⟩
      left_inv := fun x => by ext; simp
      right_inv := fun i => by ext; simp [List.Nodup.idxOf_getElem (occ_nodup F)] }
  rw [RCNF.numSat, ← Fintype.card_subtype, RingCSPSpec.countSat]
  refine Fintype.card_congr (Equiv.subtypeEquiv (e.arrowCongr (Equiv.refl Bool)) ?_)
  intro φ
  rw [eval_ren]
  refine Eq.congr_left (CNF.eval_eq_of_agree _ _ _ ?_)
  intro l hl
  have hv : l.name ∈ occ F := by
    rw [mem_occ]; obtain ⟨cl, hcl, hlc⟩ := List.mem_flatten.1 hl; exact ⟨cl, hcl, l, hlc, rfl⟩
  have hv' := (hmem _).2 hv
  have hlt : (occ F).idxOf l.name < nVars F := List.idxOf_lt_length_iff.2 hv
  simp only [hv', hlt, dite_true, Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply,
    id_eq]
  congr 1
  apply e.injective
  simp [e]

theorem numSat_nil (n : ℕ) : RCNF.numSat n [] = 2 ^ n := by
  simp [RCNF.numSat, RCNF.eval]

theorem numSat_of_nil_mem (n : ℕ) (G : RCNF) (h : [] ∈ G) : G.numSat n = 0 := by
  rw [RCNF.numSat, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro a _
  simp only [RCNF.eval, List.all_eq_true, not_forall, Bool.not_eq_true]
  exact ⟨[], h, rfl⟩

theorem numSat_le (n : ℕ) (G : RCNF) : G.numSat n ≤ 2 ^ n := by
  refine (Finset.card_filter_le _ _).trans ?_
  simp

/-- `PLAN-tm.md` §7 S5: a formula with an empty clause has count 0. -/
theorem countSat_of_hasEmpty (F : RingCSPSpec.Formula) (h : hasEmpty F = true) :
    RingCSPSpec.countSat F = 0 := by
  rw [countSat_eq_numSat]
  exact numSat_of_nil_mem _ _ ((nil_mem_ren_iff F).2 h)

theorem countSat_le (F : RingCSPSpec.Formula) : RingCSPSpec.countSat F ≤ 2 ^ (RingCSPSpec.vars F).card := by
  rw [countSat_eq_numSat, vars_card]
  exact numSat_le _ _

end RingCSP.Front
