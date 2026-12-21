module

public import RingCSP.Space.REmit
public import RingCSP.Space.Bridge
public import RingCSP.Space.SqrtArith
public import RingCSP.Unif.UZFinal
public import RingCSP.Unif.UNTop
public import RingCSP.Unif.UNLocal
public import RingCSP.Unif.UNHeight
public import RingCSP.Unif.UKC1

@[expose] public section

namespace RingCSP.Space

open RingCSPSpec RingCSPSpecSpace RingCSP.Unif RingCSP.Rcsp

/-- **`rem:space`/`prop:space` for `thm:rcsp-sqrt`.** -/
theorem spaceRcspSqrt : SpaceRcspSqrt := by
  obtain ⟨c1, hc1⟩ := exists_C1OK
  obtain ⟨x0, c, hc, hbd⟩ := uwz_top_le c1 hc1
  refine ⟨c + 2, by linarith, 28, 1, ralgU c1 x0, fun S hS => ?_⟩
  have hL0 : (0 : ℝ) ≤ S.totalWidth :=
    le_trans (Nat.cast_nonneg _) (RingCSP.m_le_totalWidth hS)
  refine ⟨?_, ?_, ?_⟩
  · -- length
    have h1 : ((ralgU c1 x0 S).length : ℝ) ≤ 2 * ((progU c1 x0 (sdata S)).length : ℝ) := by
      have := (uTree c1).remitF_length_le ((uTree c1).height (top x0 (sdata S))) (top x0 (sdata S)) 0
      have h2 : (progU c1 x0 (sdata S)).length =
          (uTree c1).ulen ((uTree c1).height (top x0 (sdata S))) (top x0 (sdata S)) :=
        emitF_length (uTree c1) _ _ _
      simp only [ralgU, rprogU, List.length_map]
      rw [h2]
      exact_mod_cast this
    calc ((ralgU c1 x0 S).length : ℝ) ≤ 2 * ((progU c1 x0 (sdata S)).length : ℝ) := h1
      _ ≤ 2 * (2 : ℝ) ^ (c * S.totalWidth /
            Real.sqrt (Real.logb 2 (2 + S.totalWidth / S.maxWidth))) := by
          have := (hbd S hS).2
          linarith
      _ ≤ _ := two_mul_sqrtBound_le c hc S hS
  · -- registers
    intro ins hins i hi
    simp only [ralgU, List.mem_map] at hins
    obtain ⟨ins', hins', rfl⟩ := hins
    rw [regs_toRInstr] at hi
    have h1 := ((uTree c1).remitF_regs _ _ 0 ins' hins' i hi).2
    have h2 := height_top_le c1 x0 S hS
    have h3 : (i : ℝ) < ((uTree c1).height (top x0 (sdata S)) : ℝ) + 2 := by
      exact_mod_cast (by omega : i < (uTree c1).height (top x0 (sdata S)) + 2)
    simp only [pow_one]
    push_cast
    linarith
  · -- value
    intro R _ env
    have hh : ∀ n, (uTree c1).Reach (top x0 (sdata S)) n → (uTree c1).HeightOK n :=
      fun n _ => uTree_heightOK c1 n
    have hval := UTree.valU_eq_mean (uTree c1) (envS S (fun c y => env ⟨c, y⟩))
      (UNode.mean (envS S (fun c y => env ⟨c, y⟩))) (top x0 (sdata S))
      (fun n _ => localRec_all (envS S (fun c y => env ⟨c, y⟩)) c1 hc1 n) hh _ .refl
      ((uTree c1).height (top x0 (sdata S))) le_rfl
    have hmean := mean_top (R := R) x0 S hS (fun c y => env ⟨c, y⟩)
    have hrun := rrunFrom_map_toRInstr S (fun c y => env ⟨c, y⟩) (fun _ => 0)
      (rprogU c1 x0 (sdata S))
    rw [rrun_eq_rrunFrom]
    simp only [ralgU]
    refine (congrFun hrun 0).trans ?_
    simp only [rprogU]
    rw [UTree.remitF_run]
    exact hval.trans hmean

end RingCSP.Space
