module

public import RingCSP.SpecGroup2

@[expose] public section

namespace RingCSP.Group2

open RingCSPSpec

variable (S : Shape)

private theorem g2w_width_nonneg' (x : Fin S.n) : 0 ≤ S.width x := by
  unfold Shape.width
  have h1 : (1:ℝ) ≤ ((S.dom x : ℕ) : ℝ) := by exact_mod_cast (S.dom_pos x : 1 ≤ S.dom x)
  exact Real.logb_nonneg (by norm_num) h1

theorem width_nonneg (x : Fin S.n) : 0 ≤ S.width x :=
  g2w_width_nonneg' S x

theorem one_le_width (hS : S.Reduced) (x : Fin S.n) : 1 ≤ S.width x := by
  unfold Shape.width
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by exact_mod_cast S.dom_pos x)]
  rw [Real.rpow_one]
  exact_mod_cast hS.2.2.1 x

theorem cwidth_nonneg (c : Fin S.m) : 0 ≤ S.cwidth c := by
  unfold Shape.cwidth
  exact Finset.sum_nonneg fun x _ => width_nonneg S x

theorem totalWidth_nonneg : 0 ≤ S.totalWidth := by
  unfold Shape.totalWidth
  exact Finset.sum_nonneg fun c _ => cwidth_nonneg S c

/-- The number of variables of a scope is at most its width. -/
theorem card_scope_le_cwidth (hS : S.Reduced) (c : Fin S.m) :
    ((S.scope c).card : ℝ) ≤ S.cwidth c := by
  unfold Shape.cwidth
  have h1 : ((S.scope c).card : ℝ) = ∑ _x ∈ S.scope c, (1:ℝ) := by simp
  rw [h1]
  exact Finset.sum_le_sum fun x _ => one_le_width S hS x

private theorem g2w_cwidth_ge_one (hS : S.Reduced) (c : Fin S.m) : 1 ≤ S.cwidth c := by
  have hc : 1 ≤ (S.scope c).card := Finset.card_pos.mpr (hS.2.1 c)
  have h1 : (1:ℝ) ≤ ((S.scope c).card : ℝ) := by exact_mod_cast hc
  exact h1.trans (card_scope_le_cwidth S hS c)

theorem cwidth_le_maxWidth (c : Fin S.m) : S.cwidth c ≤ S.maxWidth := by
  unfold Shape.maxWidth
  exact le_ciSup (Set.finite_range _).bddAbove c

theorem maxWidth_nonneg : 0 ≤ S.maxWidth := by
  unfold Shape.maxWidth
  exact Real.iSup_nonneg fun c => cwidth_nonneg S c

theorem one_le_maxWidth (hS : S.Reduced) : 1 ≤ S.maxWidth :=
  (g2w_cwidth_ge_one S hS ⟨0, hS.1⟩).trans (cwidth_le_maxWidth S ⟨0, hS.1⟩)

theorem maxWidth_le_totalWidth (hS : S.Reduced) : S.maxWidth ≤ S.totalWidth := by
  have : Nonempty (Fin S.m) := ⟨⟨0, hS.1⟩⟩
  unfold Shape.maxWidth
  apply ciSup_le
  intro c
  exact Finset.single_le_sum (fun d _ => cwidth_nonneg S d) (Finset.mem_univ c)

theorem totalWidth_le_m_mul_maxWidth : S.totalWidth ≤ S.m * S.maxWidth := by
  unfold Shape.totalWidth
  calc ∑ c, S.cwidth c ≤ ∑ _c : Fin S.m, S.maxWidth :=
        Finset.sum_le_sum fun c _ => cwidth_le_maxWidth S c
    _ = S.m * S.maxWidth := by simp

theorem maxWidth_le_of_cwidth_le (hm : 0 < S.m) {X : ℝ} (h : ∀ c, S.cwidth c ≤ X) :
    S.maxWidth ≤ X := by
  have : Nonempty (Fin S.m) := ⟨⟨0, hm⟩⟩
  unfold Shape.maxWidth
  exact ciSup_le h

theorem cwidth_le_card_mul_logb {d : ℕ} (hd : ∀ x, S.dom x ≤ d) (c : Fin S.m) :
    S.cwidth c ≤ (S.scope c).card * Real.logb 2 d := by
  unfold Shape.cwidth
  calc ∑ x ∈ S.scope c, S.width x ≤ ∑ _x ∈ S.scope c, Real.logb 2 (d : ℝ) :=
        Finset.sum_le_sum fun x _ => by
          unfold Shape.width
          exact Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast S.dom_pos x)
            (by exact_mod_cast hd x)
    _ = (S.scope c).card * Real.logb 2 d := by rw [Finset.sum_const, nsmul_eq_mul]

end RingCSP.Group2
