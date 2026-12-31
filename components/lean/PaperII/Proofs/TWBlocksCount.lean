/-
The step *wide blocks* of thm:tandon-width: at most `2L` copy variables and `y_u` together, and
at most `4(L/J + B_w)` variables in the scope of every `c_𝒲`. Does not depend on `TandonHyp`.
-/
import PaperII.Proofs.TWBlocksBasic

namespace PaperII.Batch5
namespace TWBlocksProof

open TW

variable (I : WideInst)

/-- The wide constraints containing `x`. -/
noncomputable def occK : Var I → Finset (Fin I.wide.length)
  | .inl u => Finset.univ.filter fun k => u ∈ (I.wide.get k).iscope
  | .inr y => Finset.univ.filter fun k => y ∈ (I.wide.get k).ascope

lemma mem_occK {x : Var I} {k : Fin I.wide.length} : k ∈ occK I x ↔ inW I (I.wide.get k) x := by
  cases x <;> simp [occK, inW]

lemma hh_le_occ (x : Var I) : hh I x ≤ (occK I x).card := by
  classical
  unfold hh
  rw [← List.toFinset_card_of_nodup (blocksOf_nodup I x)]
  refine le_trans (Finset.card_le_card ?_) (Finset.card_image_le (f := blk I))
  intro j hj
  obtain ⟨_, k, hk, hx⟩ := (mem_blocksOf I).1 (List.mem_toFinset.mp hj)
  exact Finset.mem_image.mpr ⟨k, (mem_occK I).2 hx, hk⟩

lemma clog_le_two_logb {d : ℕ} (hd : 2 ≤ d) : (Nat.clog 2 d : ℝ) ≤ 2 * Real.logb 2 d := by
  set k := Nat.clog 2 d with hk
  have h1 : 2 ^ (k - 1) < d := by
    have := Nat.pow_pred_clog_lt_self 2 (by omega : 1 < d)
    simpa [Nat.pred_eq_sub_one] using this
  have h2 : ((k - 1 : ℕ) : ℝ) < Real.logb 2 d := by
    rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by exact_mod_cast (by omega : 0 < d))]
    rw [Real.rpow_natCast]; exact_mod_cast h1
  have h3 : (1 : ℝ) ≤ Real.logb 2 d := by
    rw [← Real.logb_self_eq_one (b := (2 : ℝ)) (by norm_num)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hd)
  have h4 : (k : ℝ) ≤ ((k - 1 : ℕ) : ℝ) + 1 := by
    have : k ≤ (k - 1) + 1 := by omega
    exact_mod_cast this
  linarith

lemma totalWidth_eq_sum : I.totalWidth = ∑ k : Fin I.wide.length,
    (((I.wide.get k).iscope.card : ℝ) + ∑ y ∈ (I.wide.get k).ascope, Real.logb 2 (I.adom y)) := by
  unfold WideInst.totalWidth
  conv_lhs => rw [← List.map_get_finRange I.wide, List.map_map]
  rw [← Fin.sum_univ_def]
  rfl

lemma sum_iscope (s : Finset (Fin I.wide.length)) :
    ∑ k ∈ s, ((I.wide.get k).iscope.card : ℝ) =
      ∑ u : Fin I.ord.n0, ((s.filter fun k => u ∈ (I.wide.get k).iscope).card : ℝ) := by
  have h : ∀ k, ((I.wide.get k).iscope.card : ℝ) =
      ∑ u : Fin I.ord.n0, if u ∈ (I.wide.get k).iscope then (1 : ℝ) else 0 := by
    intro k; rw [Finset.sum_boole]; simp
  simp only [h]
  rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro u _; rw [Finset.sum_boole]

lemma sum_ascope (s : Finset (Fin I.wide.length)) (g : Fin I.na → ℝ) :
    ∑ k ∈ s, ∑ y ∈ (I.wide.get k).ascope, g y =
      ∑ y : Fin I.na, ((s.filter fun k => y ∈ (I.wide.get k).ascope).card : ℝ) * g y := by
  have h : ∀ k, ∑ y ∈ (I.wide.get k).ascope, g y =
      ∑ y : Fin I.na, if y ∈ (I.wide.get k).ascope then g y else 0 := by
    intro k; rw [← Finset.sum_filter]; simp
  simp only [h]
  rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro y _
  rw [Finset.card_filter]; push_cast; rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro k _; split_ifs <;> simp

lemma card_CVar : Fintype.card (CVar I) = ∑ x : Var I, (hh I x - 1) * nbits I x := by
  unfold CVar
  rw [Fintype.card_sigma]
  simp

/-- **(B4)**, first part. -/
theorem card_CVar_U (hNF : NF I) :
    ((Fintype.card (CVar I) + (Uset I).card : ℕ) : ℝ) ≤ 2 * I.totalWidth := by
  rw [card_CVar, totalWidth_eq_sum, Finset.sum_add_distrib, sum_iscope, sum_ascope,
    Fintype.sum_sum_type]
  have hU : ((Uset I).card : ℝ) = ∑ u : Fin I.ord.n0, if u ∈ Uset I then (1 : ℝ) else 0 := by
    unfold Uset; rw [Finset.sum_boole]; simp
  push_cast
  rw [hU]
  have hint : ∀ u : Fin I.ord.n0, (((hh I (.inl u) - 1) * nbits I (.inl u) : ℕ) : ℝ) +
      (if u ∈ Uset I then (1 : ℝ) else 0) ≤
      ((Finset.univ.filter fun k => u ∈ (I.wide.get k).iscope).card : ℝ) := by
    intro u
    have h1 := hh_le_occ I (.inl u)
    rw [nbits_inl, mul_one]
    have e : occK I (.inl u) = Finset.univ.filter fun k => u ∈ (I.wide.get k).iscope := rfl
    rw [e] at h1
    split_ifs with hu
    · have hpos : 1 ≤ (Finset.univ.filter fun k => u ∈ (I.wide.get k).iscope).card := by
        obtain ⟨c, hc, huc⟩ := (Finset.mem_filter.mp hu).2
        obtain ⟨k, rfl⟩ := List.get_of_mem hc
        exact Finset.one_le_card.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huc⟩⟩
      have : hh I (.inl u) - 1 + 1 ≤ (Finset.univ.filter fun k => u ∈ (I.wide.get k).iscope).card :=
        by omega
      exact_mod_cast this
    · have : hh I (.inl u) - 1 ≤ (Finset.univ.filter fun k => u ∈ (I.wide.get k).iscope).card :=
        by omega
      have h2 : ((hh I (.inl u) - 1 : ℕ) : ℝ) ≤
          ((Finset.univ.filter fun k => u ∈ (I.wide.get k).iscope).card : ℝ) := by
        exact_mod_cast this
      simpa using h2
  have haux : ∀ y : Fin I.na, (((hh I (.inr y) - 1) * nbits I (.inr y) : ℕ) : ℝ) ≤
      2 * (((Finset.univ.filter fun k => y ∈ (I.wide.get k).ascope).card : ℝ) *
        Real.logb 2 (I.adom y)) := by
    intro y
    have h1 := hh_le_occ I (.inr y)
    have e : occK I (.inr y) = Finset.univ.filter fun k => y ∈ (I.wide.get k).ascope := rfl
    rw [e] at h1
    have hc := clog_le_two_logb (hNF.2.2.1 y)
    have hl : 0 ≤ Real.logb 2 (I.adom y) := logb_nat_nonneg _
    push_cast
    have : ((hh I (.inr y) - 1 : ℕ) : ℝ) ≤
        ((Finset.univ.filter fun k => y ∈ (I.wide.get k).ascope).card : ℝ) := by
      exact_mod_cast (by omega : hh I (.inr y) - 1 ≤ _)
    calc ((hh I (.inr y) - 1 : ℕ) : ℝ) * (nbits I (.inr y) : ℝ)
        ≤ ((Finset.univ.filter fun k => y ∈ (I.wide.get k).ascope).card : ℝ) *
          (2 * Real.logb 2 (I.adom y)) := by
          apply mul_le_mul this hc (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      _ = _ := by ring
  have s1 := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) => hint u
  have s2 := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => haux y
  rw [Finset.sum_add_distrib] at s1
  rw [← Finset.mul_sum] at s2
  have s3 : 0 ≤ ∑ u : Fin I.ord.n0,
      ((Finset.univ.filter fun k => u ∈ (I.wide.get k).iscope).card : ℝ) :=
    Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  push_cast at s1 s2
  linarith

lemma card_two_idx (n m : ℕ) :
    (Finset.univ.filter fun i : Fin n => (i : ℕ) + 1 = m ∨ (i : ℕ) = m).card ≤ 2 := by
  refine le_trans ?_ (Finset.card_le_two (a := m - 1) (b := m))
  apply Finset.card_le_card_of_injOn (f := fun i : Fin n => (i : ℕ))
  · intro i hi
    have := (Finset.mem_filter.mp hi).2
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    omega
  · intro a _ b _ h; exact Fin.ext h

lemma card_bcs (j : ℕ) : (blockCopyScope I j).card ≤
    ∑ x : Var I, if j ∈ blocksOf I x then 2 * nbits I x else 0 := by
  unfold blockCopyScope
  rw [Finset.card_filter, Fintype.sum_sigma]
  apply Finset.sum_le_sum
  intro x _
  by_cases hj : j ∈ blocksOf I x
  · rw [if_pos hj, Fintype.sum_prod_type]
    simp only [hj, true_and]
    have : ∀ i : Fin (hh I x - 1), (∑ _b : Fin (nbits I x),
        if (i : ℕ) + 1 = (blocksOf I x).idxOf j ∨ (i : ℕ) = (blocksOf I x).idxOf j then 1 else 0) =
        (if (i : ℕ) + 1 = (blocksOf I x).idxOf j ∨ (i : ℕ) = (blocksOf I x).idxOf j then 1 else 0) *
          nbits I x := by
      intro i; rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
    simp only [this]
    rw [← Finset.sum_mul, ← Finset.card_filter, mul_comm]
    have := card_two_idx (hh I x - 1) ((blocksOf I x).idxOf j)
    nlinarith
  · rw [if_neg hj]
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro b _
    rw [if_neg]
    intro h; exact hj h.1

lemma card_bY (j : ℕ) : (blockY I j).card ≤
    ∑ u : Fin I.ord.n0, if j ∈ blocksOf I (.inl u) then 1 else 0 := by
  rw [← Finset.card_filter]
  apply Finset.card_le_card_of_injOn (fun i => ((uIso I) i).1)
  · intro i hi
    have := (mem_blockY I).1 hi
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
    exact List.mem_of_mem_head? this
  · intro a _ b _ h
    exact (uIso I).injective (Subtype.ext h)

lemma blockWidth_eq (j : ℕ) :
    (((List.finRange I.wide.length).filter fun k => blk I k = j).map
        fun k => I.cwidth (I.wide.get k)).sum =
      ∑ k ∈ Finset.univ.filter (fun k : Fin I.wide.length => blk I k = j),
        (((I.wide.get k).iscope.card : ℝ) + ∑ y ∈ (I.wide.get k).ascope, Real.logb 2 (I.adom y)) := by
  rw [sum_filter_map_ite, ← Fin.sum_univ_def, Finset.sum_filter]
  simp only [decide_eq_true_eq]
  rfl

/-- **(B4)**, second part. -/
theorem block_scope_card (hNF : NF I) (j : ℕ) :
    (((blockCopyScope I j).card + (blockY I j).card : ℕ) : ℝ) ≤ 4 * cap I := by
  have hW := block_sum_le I j
  rw [blockWidth_eq, Finset.sum_add_distrib, sum_iscope, sum_ascope] at hW
  have h1 := card_bcs I j
  have h2 := card_bY I j
  rw [Fintype.sum_sum_type] at h1
  simp only [nbits_inl] at h1
  have hu : ∀ u : Fin I.ord.n0, (((if j ∈ blocksOf I (.inl u) then 2 * 1 else 0 : ℕ) : ℝ) +
      ((if j ∈ blocksOf I (.inl u) then 1 else 0 : ℕ) : ℝ)) ≤
      4 * (((Finset.univ.filter fun k : Fin I.wide.length => blk I k = j).filter
        fun k => u ∈ (I.wide.get k).iscope).card : ℝ) := by
    intro u
    split_ifs with h
    · obtain ⟨_, k, hk, hx⟩ := (mem_blocksOf I).1 h
      have : 1 ≤ ((Finset.univ.filter fun k : Fin I.wide.length => blk I k = j).filter
          fun k => u ∈ (I.wide.get k).iscope).card :=
        Finset.one_le_card.mpr ⟨k, by simp [hk]; exact hx⟩
      have := (Nat.one_le_cast (α := ℝ)).mpr this
      push_cast; linarith
    · simp
  have hy : ∀ y : Fin I.na, (((if j ∈ blocksOf I (.inr y) then 2 * nbits I (.inr y) else 0 : ℕ)
      : ℝ)) ≤ 4 * (((Finset.univ.filter fun k : Fin I.wide.length => blk I k = j).filter
        fun k => y ∈ (I.wide.get k).ascope).card * Real.logb 2 (I.adom y)) := by
    intro y
    split_ifs with h
    · obtain ⟨_, k, hk, hx⟩ := (mem_blocksOf I).1 h
      have : 1 ≤ ((Finset.univ.filter fun k : Fin I.wide.length => blk I k = j).filter
          fun k => y ∈ (I.wide.get k).ascope).card :=
        Finset.one_le_card.mpr ⟨k, by simp [hk]; exact hx⟩
      have h1' := (Nat.one_le_cast (α := ℝ)).mpr this
      have hc := clog_le_two_logb (hNF.2.2.1 y)
      have hl : 0 ≤ Real.logb 2 (I.adom y) := logb_nat_nonneg _
      push_cast
      have : Real.logb 2 (I.adom y) ≤ ((Finset.univ.filter fun k : Fin I.wide.length =>
          blk I k = j).filter fun k => y ∈ (I.wide.get k).ascope).card * Real.logb 2 (I.adom y) := by
        nlinarith
      show 2 * (Nat.clog 2 (I.adom y) : ℝ) ≤ _
      linarith
    · simp only [Nat.cast_zero]
      exact mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) (logb_nat_nonneg _))
  have s1 := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) => hu u
  have s2 := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => hy y
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at s1
  rw [← Finset.mul_sum] at s2
  have c1 : ((blockCopyScope I j).card : ℝ) ≤ (∑ u : Fin I.ord.n0,
      ((if j ∈ blocksOf I (.inl u) then 2 * 1 else 0 : ℕ) : ℝ)) + ∑ y : Fin I.na,
      ((if j ∈ blocksOf I (.inr y) then 2 * nbits I (.inr y) else 0 : ℕ) : ℝ) := by
    exact_mod_cast h1
  have c2 : ((blockY I j).card : ℝ) ≤ ∑ u : Fin I.ord.n0,
      ((if j ∈ blocksOf I (.inl u) then 1 else 0 : ℕ) : ℝ) := by
    exact_mod_cast h2
  push_cast
  linarith

end TWBlocksProof
end PaperII.Batch5
