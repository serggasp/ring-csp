import PaperII.Proofs.Enc7BijAdm3
import PaperII.Proofs.Enc7DecUnique

/-! `enc:bijection-fixed`, admissibility: the subtotals of the outer data of every term lie in
`[0, subB]`, and admissible outer data with these ranges lie in the enumerated image. -/

namespace PaperII.Batch7.Proofs.Bij

open PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6 PaperII.Batch7 PaperII.Batch7.PF
open PaperII.Batch7.Proofs

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ}

/-- The bound on one additive quantity of a vertex. -/
abbrev addB (x : RedInput) (C : ℕ) : ℕ := wν x + lν x + D x C * Be x + 1

lemma add_vertex_bounds (v : Fin (nV x)) (z : LV x C (.inl v)) (i : Fin 4) :
    0 ≤ add x C (.inl v) z i ∧ add x C (.inl v) z i ≤ (addB x C : ℤ) := by
  have hFv : ((z : VVal (C := C) v).1.2.Fv : ℕ) ≤ D x C * Be x :=
    Nat.lt_succ_iff.1 (z : VVal (C := C) v).1.2.Fv.2
  have hFv' : ((((z : VVal (C := C) v).1.2.Fv : ℕ)) : ℤ) ≤ ((D x C * Be x : ℕ) : ℤ) := by
    exact_mod_cast hFv
  have h0 : (0 : ℤ) ≤ ((D x C * Be x : ℕ) : ℤ) := Nat.cast_nonneg _
  simp only [add]
  generalize (z : VVal (C := C) v).1.1.own.code = oc
  generalize (z : VVal (C := C) v).1.1.own.mb = mb
  have hc0 : (0 : ℤ) ≤ (wν x : ℤ) + lν x := by positivity
  rcases oc with _ | cd
  · match i, mb with
    | 0, _ => simp only [addB, Nat.cast_add, Nat.cast_one]; omega
    | 1, _ => simp only [addB, Nat.cast_add, Nat.cast_one]; omega
    | 2, _ => simp only [addB, Nat.cast_add, Nat.cast_one]; omega
    | 3, _ => simp only [addB, Nat.cast_add, Nat.cast_one]; omega
  · obtain ⟨h1, h2, -⟩ := codeSet_spec cd.mem
    match i, mb with
    | 0, false => simp only [addB, Nat.cast_add, Nat.cast_one]; omega
    | 0, true => simp only [addB, Nat.cast_add, Nat.cast_one]; omega
    | 1, false =>
      simp only [addB, Nat.cast_add, Nat.cast_one]; unfold cexp lν; split_ifs <;> omega
    | 1, true => simp only [addB, Nat.cast_add, Nat.cast_one]; omega
    | 2, false => simp only [addB, Nat.cast_add, Nat.cast_one]; split_ifs <;> omega
    | 2, true => simp only [addB, Nat.cast_add, Nat.cast_one]; omega
    | 3, _ => simp only [addB, Nat.cast_add, Nat.cast_one]; omega

/-- The cap on the additive quantities of a cell. -/
def addCap (x : RedInput) (C : ℕ) : Cell x → ℤ
  | .inl _ => (addB x C : ℤ)
  | _ => 0

lemma add_bounds (δ : Cell x) (z : LV x C δ) (i : Fin 4) :
    0 ≤ add x C δ z i ∧ add x C δ z i ≤ addCap x C δ := by
  rcases δ with v | c | u
  · exact add_vertex_bounds v z i
  · exact ⟨le_rfl, le_rfl⟩
  · exact ⟨le_rfl, le_rfl⟩

/-- The subtotals of the outer data of any term lie in `[0, subB]`. -/
lemma sub_bounds {X : Expo.Cand (nV x)} (t : (Lsys x C X).Term) (g : Fin (J x)) (i : Fin 4) :
    0 ≤ ((Lsys x C X).outer t).sub g i ∧ ((Lsys x C X).outer t).sub g i ≤ subB x C := by
  show 0 ≤ ∑ δ ∈ Finset.univ.filter (fun δ : Cell x => blk x δ = g), add x C δ (t δ) i ∧
    ∑ δ ∈ Finset.univ.filter (fun δ : Cell x => blk x δ = g), add x C δ (t δ) i ≤ subB x C
  refine ⟨Finset.sum_nonneg fun δ _ => (add_bounds δ (t δ) i).1, ?_⟩
  calc _ ≤ ∑ δ ∈ Finset.univ.filter (fun δ : Cell x => blk x δ = g), addCap x C δ :=
        Finset.sum_le_sum fun δ _ => (add_bounds δ (t δ) i).2
    _ ≤ ∑ δ, addCap x C δ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun δ _ _ => by rcases δ with v | c | u <;> simp only [addCap] <;> positivity
    _ = subB x C := by
        rw [Fintype.sum_sum_type]
        simp only [addCap, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        simp only [mul_zero, add_zero, subB, addB]
        push_cast; ring

lemma le_kind_sum {X : Expo.Cand (nV x)} (f : (Lsys x C X).Chan → ℕ) (γ : (Lsys x C X).Chan) :
    f γ ≤ ∑ γ' ∈ Finset.univ.filter (fun γ' : (Lsys x C X).Chan =>
      kindOf γ'.1.2.2 = kindOf γ.1.2.2), f γ' :=
  Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _)
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩)

lemma le_three {m : Fin 3 → ℕ} (κ : Fin 3) : m κ ≤ m 0 + m 1 + m 2 := by
  fin_cases κ <;> simp <;> omega

/-- Admissible outer data lie in the admissible set. -/
lemma mem_admSet {B : ℕ} {X : Expo.Cand (nV x)} {o : (Lsys x C X).OuterData}
    (h : Admissible x C B X o) : o ∈ admSet x C B X := by
  unfold admSet
  refine Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨(fun g i => ⟨(o.sub g i).toNat, ?_⟩,
    fun γ => ⟨o.cnt γ, ?_⟩, fun γ => ⟨o.len γ, ?_⟩), Finset.mem_univ _, ?_⟩, h⟩
  · have := h.1 g i; omega
  · have h1 := le_kind_sum (C := C) o.cnt γ
    have h2 := (h.2.2.2.2.1 (kindOf γ.1.2.2)).1
    have h3 := le_three (m := cntMax x) (kindOf γ.1.2.2)
    omega
  · have h1 := le_kind_sum (C := C) o.len γ
    have h2 := (h.2.2.2.2.1 (kindOf γ.1.2.2)).2
    have h3 := le_three (m := lenMax x C) (kindOf γ.1.2.2)
    omega
  · obtain ⟨sub, cnt, len⟩ := o
    simp only [Loc.LocalSystem.OuterData.mk.injEq, and_true]
    refine funext fun g => funext fun i => ?_
    have := (h.1 g i).1
    simp only at this ⊢
    omega

end

end PaperII.Batch7.Proofs.Bij

#print axioms PaperII.Batch7.Proofs.Bij.sub_bounds
#print axioms PaperII.Batch7.Proofs.Bij.mem_admSet
