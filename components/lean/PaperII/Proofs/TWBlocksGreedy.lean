/-
The greedy cut of the step *wide blocks* of thm:tandon-width: at most `J` blocks, each of total
width at most `L/J + B_w`. Does not depend on `TandonHyp`.
-/
import PaperII.Spec.Batch5

namespace PaperII.Batch5
namespace TWBlocksProof

open TW

lemma greedy_length (cap : ℝ) (ws : List ℝ) (j : ℕ) (acc : ℝ) :
    (greedy cap ws j acc).length = ws.length := by
  induction ws generalizing j acc with
  | nil => rfl
  | cons w ws ih => simp only [greedy]; split_ifs <;> simp [ih]

lemma greedy_ge (cap : ℝ) (ws : List ℝ) (j : ℕ) (acc : ℝ) :
    ∀ x ∈ greedy cap ws j acc, j ≤ x := by
  induction ws generalizing j acc with
  | nil => simp [greedy]
  | cons w ws ih =>
    simp only [greedy]
    split_ifs
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | h
      · exact le_rfl
      · exact ih j _ x h
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | h
      · omega
      · exact (Nat.le_succ j).trans (ih (j + 1) _ x h)

lemma greedy_count (cap B' : ℝ) (ws : List ℝ) (hw : ∀ w ∈ ws, 0 ≤ w ∧ w ≤ B') (j : ℕ) (acc : ℝ)
    (hacc : 0 ≤ acc) :
    ∃ T : ℕ, (∀ x ∈ greedy cap ws j acc, x ≤ j + T) ∧ (T = 0 ∨ T * (cap - B') < acc + ws.sum) := by
  induction ws generalizing j acc with
  | nil => exact ⟨0, by simp [greedy], Or.inl rfl⟩
  | cons w ws ih =>
    have hw0 := hw w (List.mem_cons_self ..)
    have hws : ∀ w ∈ ws, 0 ≤ w ∧ w ≤ B' := fun x hx => hw x (List.mem_cons_of_mem _ hx)
    have hsum : 0 ≤ ws.sum := List.sum_nonneg fun x hx => (hws x hx).1
    simp only [greedy]
    split_ifs with hc
    · obtain ⟨T, h1, h2⟩ := ih hws j (acc + w) (by linarith)
      refine ⟨T, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | h
        · omega
        · exact h1 x h
      · rcases h2 with h | h
        · exact Or.inl h
        · right; simp only [List.sum_cons]; linarith
    · obtain ⟨T, h1, h2⟩ := ih hws (j + 1) w hw0.1
      refine ⟨T + 1, ?_, Or.inr ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | h
        · omega
        · have := h1 x h; omega
      · have h3 : (T : ℝ) * (cap - B') ≤ w + ws.sum := by
          rcases h2 with h | h
          · rw [h]; simp; linarith
          · exact h.le
        push_cast
        simp only [List.sum_cons]
        nlinarith

lemma greedy_block (cap : ℝ) (ws : List ℝ) (hw : ∀ w ∈ ws, 0 ≤ w ∧ w ≤ cap) (j : ℕ) (acc : ℝ)
    (hacc : 0 ≤ acc) (hcap : acc ≤ cap) (j' : ℕ) :
    (if j' = j then acc else 0) + ∑ k ∈ Finset.range ws.length,
      (if (greedy cap ws j acc).getD k 0 = j' then ws.getD k 0 else 0) ≤ cap := by
  induction ws generalizing j acc with
  | nil => simp only [List.length_nil, Finset.range_zero, Finset.sum_empty, add_zero]; split_ifs <;> linarith
  | cons w ws ih =>
    have hw0 := hw w (List.mem_cons_self ..)
    have hws : ∀ w ∈ ws, 0 ≤ w ∧ w ≤ cap := fun x hx => hw x (List.mem_cons_of_mem _ hx)
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    by_cases hc : acc + w ≤ cap
    · have e : greedy cap (w :: ws) j acc = j :: greedy cap ws j (acc + w) := by
        simp only [greedy, if_pos hc]
      rw [e]
      simp only [List.getD_cons_succ, List.getD_cons_zero]
      have := ih hws j (acc + w) (by linarith) hc
      by_cases h1 : j' = j
      · subst h1; simp only [if_true] at this ⊢; linarith
      · rw [if_neg h1] at this; rw [if_neg h1, if_neg (Ne.symm h1)]; linarith
    · have e : greedy cap (w :: ws) j acc = (j + 1) :: greedy cap ws (j + 1) w := by
        simp only [greedy, if_neg hc]
      rw [e]
      simp only [List.getD_cons_succ, List.getD_cons_zero]
      by_cases h1 : j' = j
      · subst h1
        have hz : ∑ k ∈ Finset.range ws.length,
            (if (greedy cap ws (j' + 1) w).getD k 0 = j' then ws.getD k 0 else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro k hk
          rw [if_neg]
          intro he
          have hk' : k < (greedy cap ws (j' + 1) w).length := by
            rw [greedy_length]; exact Finset.mem_range.mp hk
          have := greedy_ge cap ws (j' + 1) w _ (List.getElem_mem hk')
          rw [List.getD_eq_getElem _ _ hk'] at he
          omega
        rw [hz, if_pos rfl, if_neg (by omega)]
        linarith
      · have := ih hws (j + 1) w hw0.1 hw0.2
        rw [if_neg h1]
        by_cases hj : j' = j + 1
        · subst hj
          rw [if_pos rfl] at this
          rw [if_pos rfl]
          linarith
        · rw [if_neg hj] at this
          rw [if_neg (Ne.symm hj)]
          linarith

lemma sum_filter_map_ite {α M : Type} [AddCommMonoid M] (l : List α) (p : α → Bool) (g : α → M) :
    ((l.filter p).map g).sum = (l.map fun x => if p x then g x else 0).sum := by
  induction l with
  | nil => simp
  | cons x l ih => by_cases h : p x <;> simp [h, ih]

lemma prod_filter_map_ite {α M : Type} [CommMonoid M] (l : List α) (p : α → Bool) (g : α → M) :
    ((l.filter p).map g).prod = (l.map fun x => if p x then g x else 1).prod := by
  induction l with
  | nil => simp
  | cons x l ih => by_cases h : p x <;> simp [h, ih]

lemma le_foldr_max_real {l : List ℝ} {x : ℝ} (hx : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rcases List.mem_cons.mp hx with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

lemma foldr_max_nonneg_real (l : List ℝ) : 0 ≤ l.foldr max 0 := by
  induction l with
  | nil => simp
  | cons a l ih => exact ih.trans (le_max_right _ _)

lemma le_foldr_max_nat {l : List ℕ} {x : ℕ} (hx : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rcases List.mem_cons.mp hx with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

lemma foldr_max_le_nat {l : List ℕ} {M : ℕ} (h : ∀ x ∈ l, x ≤ M) : l.foldr max 0 ≤ M := by
  induction l with
  | nil => simp
  | cons a l ih =>
    exact max_le (h a (List.mem_cons_self ..)) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

variable (I : WideInst)

lemma logb_nat_nonneg (n : ℕ) : 0 ≤ Real.logb 2 (n : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · simp
  · exact Real.logb_nonneg (by norm_num) (by exact_mod_cast h)

lemma cwidth_nonneg (c : WideConstraint I.ord.n0 I.na I.adom) : 0 ≤ I.cwidth c := by
  unfold WideInst.cwidth
  exact add_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun y _ => logb_nat_nonneg _)

lemma totalWidth_nonneg : 0 ≤ I.totalWidth :=
  List.sum_nonneg fun x hx => by
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hx; exact cwidth_nonneg I c

lemma cwidth_le_Bw {c} (hc : c ∈ I.wide) : I.cwidth c ≤ Bw I :=
  le_foldr_max_real (List.mem_map_of_mem hc)

lemma Bw_nonneg : 0 ≤ Bw I := foldr_max_nonneg_real _

lemma Bw_le_cap : Bw I ≤ cap I := by
  unfold cap
  have : 0 ≤ I.totalWidth / J I := div_nonneg (totalWidth_nonneg I) (Nat.cast_nonneg _)
  linarith

lemma ws_bound : ∀ w ∈ I.wide.map I.cwidth, 0 ≤ w ∧ w ≤ Bw I := by
  intro w hw
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hw
  exact ⟨cwidth_nonneg I c, cwidth_le_Bw I hc⟩

lemma blk_lt (k : Fin I.wide.length) : blk I k < nBlocks I := by
  unfold nBlocks
  exact Nat.lt_of_succ_le (le_foldr_max_nat (List.mem_ofFn.mpr ⟨k, rfl⟩))

lemma list_sum_nonpos (l : List ℝ) (h : ∀ x ∈ l, x ≤ 0) : l.sum ≤ 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.sum_cons]
    have := h a (List.mem_cons_self ..)
    have := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    linarith

lemma Bw_pos (hL : 0 < I.totalWidth) : 0 < Bw I := by
  by_contra h
  push_neg at h
  have : I.totalWidth ≤ 0 := by
    unfold WideInst.totalWidth
    apply list_sum_nonpos
    intro x hx
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
    exact (cwidth_le_Bw I hc).trans h
  linarith

lemma J_pos (hL : 0 < I.totalWidth) : 1 ≤ J I := by
  unfold J
  rw [Nat.one_le_iff_ne_zero, Ne, Nat.ceil_eq_zero, not_le]
  exact lt_min (Real.rpow_pos_of_pos hL _) (div_pos hL (Bw_pos I hL))

lemma nBlocks_le_J (hL : 0 < I.totalWidth) : nBlocks I ≤ J I := by
  obtain ⟨T, h1, h2⟩ := greedy_count (cap I) (Bw I) (I.wide.map I.cwidth) (ws_bound I) 0 0 le_rfl
  have hJ := J_pos I hL
  have hT : T + 1 ≤ J I := by
    rcases h2 with h | h
    · omega
    · by_contra hc
      push_neg at hc
      have hJr : (J I : ℝ) ≤ T := by exact_mod_cast (by omega : J I ≤ T)
      have hJ0 : (0 : ℝ) < J I := by exact_mod_cast hJ
      have e : cap I - Bw I = I.totalWidth / J I := by unfold cap; ring
      rw [e, zero_add] at h
      have h' : (T : ℝ) * (I.totalWidth / J I) < I.totalWidth := h
      have : I.totalWidth ≤ T * (I.totalWidth / J I) := by
        rw [mul_div_assoc', le_div_iff₀ hJ0]
        nlinarith
      linarith
  refine (foldr_max_le_nat fun x hx => ?_).trans hT
  obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hx
  show blk I k + 1 ≤ T + 1
  unfold blk
  by_cases hk : (k : ℕ) < (greedy (cap I) (I.wide.map I.cwidth) 0 0).length
  · rw [List.getD_eq_getElem _ _ hk]
    have := h1 _ (List.getElem_mem hk)
    omega
  · rw [List.getD_eq_default _ _ (by omega)]
    omega

lemma block_sum_le (j : ℕ) :
    (((List.finRange I.wide.length).filter fun k => blk I k = j).map
        fun k => I.cwidth (I.wide.get k)).sum ≤ cap I := by
  have hw : ∀ w ∈ I.wide.map I.cwidth, 0 ≤ w ∧ w ≤ cap I := fun w hw =>
    ⟨(ws_bound I w hw).1, (ws_bound I w hw).2.trans (Bw_le_cap I)⟩
  have hcap : 0 ≤ cap I := (Bw_nonneg I).trans (Bw_le_cap I)
  have := greedy_block (cap I) (I.wide.map I.cwidth) hw 0 0 le_rfl hcap j
  rw [sum_filter_map_ite, ← Fin.sum_univ_def]
  have e : (∑ k : Fin I.wide.length, if decide (blk I k = j) = true then I.cwidth (I.wide.get k)
      else 0) = ∑ k ∈ Finset.range (I.wide.map I.cwidth).length,
        (if (greedy (cap I) (I.wide.map I.cwidth) 0 0).getD k 0 = j then
          (I.wide.map I.cwidth).getD k 0 else 0) := by
    rw [List.length_map, ← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro k _
    have hk : (greedy (cap I) (I.wide.map I.cwidth) 0 0).getD k 0 = blk I k := rfl
    have hw : (I.wide.map I.cwidth).getD k 0 = I.cwidth (I.wide.get k) := by
      rw [List.getD_eq_getElem _ _ (by simp)]; simp
    rw [hk, hw]
    simp only [decide_eq_true_eq]
  rw [e]
  split_ifs at this <;> linarith

end TWBlocksProof
end PaperII.Batch5
