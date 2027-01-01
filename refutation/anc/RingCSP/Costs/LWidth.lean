module

public import RingCSP.Costs.LinBitDefs
public import RingCSP.Costs.LMShape
public import RingCSP.Group2.MpsReduced
public import RingCSP.Group2.MpsWidth
public import RingCSP.Group2.G2Width

@[expose] public section

namespace RingCSP.Costs.Lin

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecCosts RingCSP.Group2.Mps

variable (n : ℕ) (F : List (List (ℕ × Bool))) (hn : 0 < n) (hv : ∀ cl ∈ F, ∀ l ∈ cl, l.1 < n)
  (hnd : ∀ cl ∈ F, (cl.map Prod.fst).Nodup) (hne : ∀ cl ∈ F, cl ≠ [])
include hn hv hnd hne

theorem lP_reduced : (lP n (occ F)).Reduced := by
  exact plusShape_reduced _ _ le_rfl (lM_reduced n F hn hv hne)

theorem lP_totalWidth_le :
    (lP n (occ F)).totalWidth ≤ 3 * (n + ((F.map List.length).sum : ℕ)) := by
  have h1 := totalWidth_plusShape_le (lM n (occ F)) (lM_p_pos n (occ F)) le_rfl
    (lM_reduced n F hn hv hne)
  rw [lM_totalWidth n F hv hnd] at h1
  have h2 : Real.logb 2 ((lM n (occ F)).p : ℝ) = 1 := by
    show Real.logb 2 ((2 : ℕ) : ℝ) = 1
    simp
  rw [h2, mul_one] at h1
  exact h1

theorem lP_totalWidth_ge : (n : ℝ) ≤ (lP n (occ F)).totalWidth := by
  have hR := lP_reduced n F hn hv hnd hne
  have hm := lP_m n F hv hnd
  have h1 : ∀ k, (1 : ℝ) ≤ (lP n (occ F)).cwidth k := by
    intro k
    have hc : 1 ≤ ((lP n (occ F)).scope k).card := Finset.card_pos.mpr (hR.2.1 k)
    exact le_trans (by exact_mod_cast hc) (RingCSP.Group2.card_scope_le_cwidth _ hR k)
  have h2 : ((lP n (occ F)).m : ℝ) ≤ (lP n (occ F)).totalWidth := by
    unfold Shape.totalWidth
    calc ((lP n (occ F)).m : ℝ) = ∑ _k : Fin (lP n (occ F)).m, (1 : ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum fun k _ => h1 k
  refine le_trans ?_ h2
  rw [hm]
  exact_mod_cast Nat.le_add_right n _

theorem lP_maxWidth : 1 ≤ (lP n (occ F)).maxWidth ∧ (lP n (occ F)).maxWidth ≤ 3 := by
  have hR := lP_reduced n F hn hv hnd hne
  refine ⟨RingCSP.Group2.one_le_maxWidth _ hR, ?_⟩
  have h := maxWidth_plusShape_le (lM n (occ F)) (lM_p_pos n (occ F))
    (lM_reduced n F hn hv hne) (d := 2) le_rfl (fun _ => le_rfl)
  have h3 : Real.logb 2 (((2 : ℕ) : ℝ) * ((lM n (occ F)).p : ℝ) ^ 2) = 3 := by
    show Real.logb 2 (((2 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) ^ 2) = 3
    norm_num
    rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.logb_pow]
    simp
  rw [h3] at h
  exact h

end RingCSP.Costs.Lin
