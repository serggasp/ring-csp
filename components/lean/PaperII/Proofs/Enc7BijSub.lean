import PaperII.Proofs.Enc7BijCells

/-! `enc:bijection-fixed`: the subtotals of a term. The first three coordinates add up the grades,
exponents and negative signs of the codes of the edges outside `T`; the fourth adds up the local
free counts. -/

namespace PaperII.Batch7.Proofs.Bij

open PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6 PaperII.Batch7 PaperII.Batch7.PF
open PaperII.Batch7.Proofs PaperII.Batch7.Proofs.TreePart

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ}

/-- The value of a code in coordinate `i` of the additive quantities. -/
def cval (i : Fin 4) (cd : CodeT x) : ℤ :=
  match i with
  | 0 => cd.1.ρ
  | 1 => cexp (wν x) cd.1
  | 2 => if cd.1.plus then 0 else 1
  | _ => 0

/-- The value of an edge field in coordinate `i`. -/
def fval (i : Fin 4) (ei : EInfo x C) : ℤ :=
  match ei.code, ei.mb with
  | some cd, false => cval i cd
  | _, _ => 0

lemma add_inl (i : Fin 4) (hi : i ≠ 3) (v : Fin (nV x)) (z : LV x C (.inl v)) :
    add x C (.inl v) z i = fval i ((z : VVal (C := C) v).1.1.own) := by
  simp only [add, fval]
  rcases hc : (z : VVal (C := C) v).1.1.own.code with _ | cd <;>
    rcases hm : (z : VVal (C := C) v).1.1.own.mb with _ | _ <;>
    fin_cases i <;> simp_all [cval]

lemma add_inl3 (v : Fin (nV x)) (z : LV x C (.inl v)) :
    add x C (.inl v) z 3 = (((z : VVal (C := C) v).1.2.Fv : ℕ) : ℤ) := by
  simp only [add]

lemma sum_cells (tm : (δ : Cell x) → LV x C δ) (i : Fin 4) :
    ∑ δ, add x C δ (tm δ) i = ∑ v : Fin (nV x), add x C (.inl v) (tm (.inl v)) i := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [add]

lemma subTot_eq (X : Expo.Cand (nV x)) (tm : (δ : Cell x) → LV x C δ) (i : Fin 4) :
    subTot (C := C) ⟨X, (Lsys x C X).outer tm⟩ i = ∑ δ, add x C δ (tm δ) i := by
  unfold subTot
  simp only [Loc.LocalSystem.outer]
  exact Finset.sum_fiberwise _ _ _

/-- The coordinates `0, 1, 2` of the total of the additive quantities. -/
lemma sum_code (tm : (δ : Cell x) → LV x C δ) (i : Fin 4) (hi : i ≠ 3) :
    ∑ δ, add x C δ (tm δ) i =
      ∑ e, ((fdOf fun w => (zOf tm w).1).2.2 e).elim 0 (cval i) := by
  set pr : Fin (nV x) → Prim x C := fun w => (zOf tm w).1 with hpr
  have hP : ∀ v, PrimShape v (pr v) := fun v => (tm (.inl v)).2.1
  rw [sum_cells]
  simp only [add_inl i hi]
  change ∑ v, fval i (pr v).own = _
  set cf := (fdOf pr).2.2
  set NC := (Finset.univ : Finset (Fin (M1 x))).filter fun e => ¬ IsCopy x e
  have hcopy : ∀ e, IsCopy x e → cf e = none := by
    intro e he
    have : e ∈ (primData pr).2.1 := by simp [primData, he]
    simp only [cf, fdOf, if_pos this]
  have h1 : ∑ e, (cf e).elim 0 (cval i) = ∑ e ∈ NC, (cf e).elim 0 (cval i) := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun e _ he => ?_).symm
    simp only [NC, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at he
    rw [hcopy e he]; rfl
  have h2 : ∀ e ∈ NC, (cf e).elim 0 (cval i) = fval i (pr (ends x e).1).own := by
    intro e he
    simp only [NC, Finset.mem_filter, Finset.mem_univ, true_and] at he
    have hw := own_WF hP e he
    simp only [cf, fdOf, primData, Finset.mem_filter, Finset.mem_univ, true_and, he, false_or]
    unfold fval
    rcases hm : (pr (ends x e).1).own.mb with _ | _
    · simp only [Bool.false_eq_true, if_false]
      rcases hc : (pr (ends x e).1).own.code with _ | cd <;> rfl
    · have : (pr (ends x e).1).own.code = none := by
        cases hh : (pr (ends x e).1).own.code with
        | none => rfl
        | some _ => have := hw.1.1 (by simp [hh]); rw [hm] at this; simp at this
      simp [this]
  rw [h1, Finset.sum_congr rfl h2]
  rw [← Finset.sum_image (f := fun v => fval i (pr v).own) (g := fun e => (ends x e).1)]
  · refine (Finset.sum_subset (Finset.subset_univ _) fun v _ hv => ?_).symm
    have hd : desEdge x v = none := by
      cases hh : desEdge x v with
      | none => rfl
      | some e =>
        exfalso; apply hv
        obtain ⟨hc, he⟩ := desEdge_eq_some.1 hh
        exact Finset.mem_image.2 ⟨e, by simp [NC, hc], he⟩
    have := (hP v).1
    rw [hd] at this
    simp only at this
    rw [this]; rfl
  · intro e he e' he' h
    simp only [NC, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at he he'
    exact noncopy_ends_inj he he' (Or.inl h)

lemma sum_Fv (tm : (δ : Cell x) → LV x C δ) :
    ∑ δ, add x C δ (tm δ) 3 = ∑ v : Fin (nV x), (((zOf tm v).2.Fv : ℕ) : ℤ) := by
  rw [sum_cells]
  simp only [add_inl3]

end

end PaperII.Batch7.Proofs.Bij
