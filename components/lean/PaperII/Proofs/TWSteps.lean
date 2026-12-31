/-
Proofs of steps of thm:tandon-width: `TandonViaWidthR` (thm:tandon as the case `L = 0`) and
`TWScaleR` (the step *integer values*). Does not depend on `TandonHyp`.
-/
import PaperII.Spec.Batch5

namespace PaperII.Batch5
namespace TWStepsProof

open TW

theorem tandonViaWidth : TandonViaWidthR := by
  intro I
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show ∑ a ∈ I.assignments, ∑ _b : (y : Fin 0) → Fin (Fin.elim0 y), I.weight a * 1 = _
    simp [OrderInst.Z]
  · intro c hc; exact absurd hc List.not_mem_nil
  · intro a _ b b' _ _ y; exact Fin.elim0 y
  · simp [WideInst.totalWidth, toWide]
  · simp [TW.Bw, toWide]

variable (I : WideInst) (q : Fin I.wide.length → ℕ)

lemma list_eq_ofFn {α β : Type} (l : List α) (g : α → β) :
    l.map g = List.ofFn fun i => g (l.get i) := by
  conv_lhs => rw [← List.ofFn_get l]
  rw [List.map_ofFn]; rfl

lemma scale_map_cwidth :
    (scale I q).wide.map (scale I q).cwidth = I.wide.map I.cwidth := by
  rw [list_eq_ofFn I.wide]
  simp only [scale, List.map_ofFn]
  rfl

lemma scale_map_ascope :
    (scale I q).wide.map (fun c => c.ascope) = I.wide.map (fun c => c.ascope) := by
  rw [list_eq_ofFn I.wide]
  simp only [scale, List.map_ofFn]
  rfl

lemma scale_wideWeight (a : Fin I.ord.n0 → ℤ) (b : (y : Fin I.na) → Fin (I.adom y)) :
    (scale I q).wideWeight a b = (∏ i, (q i : ℚ)) * I.wideWeight a b := by
  unfold WideInst.wideWeight
  rw [list_eq_ofFn I.wide]
  simp only [scale, List.map_ofFn, List.prod_ofFn, Function.comp_def]
  rw [Finset.prod_mul_distrib]
  rfl

lemma filter_len_of_map {n na : ℕ} {adom : Fin na → ℕ} (l1 l2 : List (WideConstraint n na adom))
    (h : l1.map (fun c => c.ascope) = l2.map (fun c => c.ascope)) (y : Fin na) :
    (l1.filter fun c => decide (y ∈ c.ascope)).length =
      (l2.filter fun c => decide (y ∈ c.ascope)).length := by
  rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
  have := congrArg (List.countP (fun s : Finset (Fin na) => decide (y ∈ s))) h
  simpa [List.countP_map, Function.comp_def] using this

lemma mem_scale {c : WideConstraint I.ord.n0 I.na I.adom} (hc : c ∈ (scale I q).wide) :
    ∃ i, c = ⟨(I.wide.get i).iscope, (I.wide.get i).ascope,
      fun a b => (q i : ℚ) * (I.wide.get i).f a b⟩ := by
  obtain ⟨i, hi⟩ := List.mem_ofFn.mp hc
  exact ⟨i, hi.symm⟩

lemma scaled_mem (i : Fin I.wide.length) :
    (⟨(I.wide.get i).iscope, (I.wide.get i).ascope,
      fun a b => (q i : ℚ) * (I.wide.get i).f a b⟩ : WideConstraint I.ord.n0 I.na I.adom) ∈
      (scale I q).wide :=
  List.mem_ofFn.mpr ⟨i, rfl⟩

lemma scale_determined (_hq : ∀ i, 1 ≤ q i) (h : I.Determined) : (scale I q).Determined := by
  intro a ha b b' hb hb' y hy
  refine h a ha b b' ?_ ?_ y (le_of_le_of_eq hy (filter_len_of_map _ _ (scale_map_ascope I q) y))
  · intro c hc
    obtain ⟨i, rfl⟩ := List.get_of_mem hc
    have := hb _ (scaled_mem I q i)
    dsimp only at this
    intro h0; exact this ((congrArg (fun t => (q i : ℚ) * t) h0).trans (mul_zero _))
  · intro c hc
    obtain ⟨i, rfl⟩ := List.get_of_mem hc
    have := hb' _ (scaled_mem I q i)
    dsimp only at this
    intro h0; exact this ((congrArg (fun t => (q i : ℚ) * t) h0).trans (mul_zero _))

theorem twScale : TWScaleR := by
  intro I q hq
  refine ⟨?_, rfl, ?_, ?_, ?_, scale_determined I q hq, ?_⟩
  · unfold WideInst.Z
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have h := scale_wideWeight I q a b
    calc I.ord.weight a * (scale I q).wideWeight a b
        = I.ord.weight a * ((∏ i, (q i : ℚ)) * I.wideWeight a b) := congrArg _ h
      _ = _ := by ring
  · unfold WideInst.totalWidth; rw [scale_map_cwidth]
  · unfold TW.Bw; rw [scale_map_cwidth]
  · intro hW c hc
    obtain ⟨i, rfl⟩ := mem_scale I q hc
    exact hW (I.wide.get i) (List.get_mem _ _)
  · intro h0 hfur hint
    obtain ⟨hW, hD, hA, hY, hS, hL⟩ := h0
    refine ⟨?_, scale_determined I q hq hD, hA, ?_, ?_, hL, hfur, ?_⟩
    · intro c hc
      obtain ⟨i, rfl⟩ := mem_scale I q hc
      exact hW (I.wide.get i) (List.get_mem _ _)
    · intro y
      obtain ⟨c, hc, hyc⟩ := hY y
      obtain ⟨i, rfl⟩ := List.get_of_mem hc
      exact ⟨_, scaled_mem I q i, hyc⟩
    · intro c hc
      obtain ⟨i, rfl⟩ := mem_scale I q hc
      exact hS (I.wide.get i) (List.get_mem _ _)
    · intro c hc a b hab
      obtain ⟨i, rfl⟩ := mem_scale I q hc
      exact hint i a b hab

end TWStepsProof

theorem tandonViaWidthR : TandonViaWidthR := TWStepsProof.tandonViaWidth
theorem twScaleR : TWScaleR := TWStepsProof.twScale

end PaperII.Batch5

#print axioms PaperII.Batch5.tandonViaWidthR
#print axioms PaperII.Batch5.twScaleR
