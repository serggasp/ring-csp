module

public import RingCSP.Rcsp.General
public import RingCSP.Rcsp.GeneralExplicit
public import RingCSP.Rcsp.RateArith
public import RingCSP.Rcsp.OracleBridge
public import RingCSP.BruteForce

@[expose] public section

namespace RingCSP.Rcsp

open RingCSPSpec

private lemma u38_cwidth_ge_one (S : Shape) (hS : S.Reduced) (c : Fin S.m) : 1 ≤ S.cwidth c := by
  obtain ⟨x, hx⟩ := hS.2.1 c
  exact (RingCSP.one_le_width (hS.2.2.1 x)).trans
    (Finset.single_le_sum (fun y _ => RingCSP.width_nonneg y) hx)

private lemma u38_one_le_maxWidth (S : Shape) (hS : S.Reduced) : 1 ≤ S.maxWidth := by
  have hc0 : 1 ≤ S.cwidth ⟨0, hS.1⟩ := u38_cwidth_ge_one S hS _
  have hbdd : BddAbove (Set.range S.cwidth) := (Set.finite_range _).bddAbove
  unfold Shape.maxWidth
  exact hc0.trans (le_ciSup hbdd _)

private lemma u38_one_le_totalWidth (S : Shape) (hS : S.Reduced) : 1 ≤ S.totalWidth := by
  have h1 : (1:ℝ) ≤ S.m := by exact_mod_cast (show 1 ≤ S.m from hS.1)
  exact le_trans h1 (RingCSP.m_le_totalWidth hS)

private lemma u38_cwidth_nonneg (S : Shape) (c : Fin S.m) : 0 ≤ S.cwidth c :=
  Finset.sum_nonneg (fun y _ => RingCSP.width_nonneg y)

private lemma u38_maxWidth_le_totalWidth (S : Shape) (hS : S.Reduced) :
    S.maxWidth ≤ S.totalWidth := by
  have : Nonempty (Fin S.m) := ⟨⟨0, hS.1⟩⟩
  unfold Shape.maxWidth
  apply ciSup_le
  intro c
  exact Finset.single_le_sum (fun d _ => u38_cwidth_nonneg S d) (Finset.mem_univ c)

/-- `(L+1)^2 = 2^(2 log₂(L+1))` for `L ≥ 0`. -/
private lemma u38_sq_eq (L : ℝ) (hL : 0 ≤ L) :
    (L + 1) ^ 2 = (2:ℝ) ^ (2 * Real.logb 2 (L + 1)) := by
  rw [show (2:ℝ) * Real.logb 2 (L + 1) = Real.logb 2 (L + 1) * 2 by ring,
    Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (by linarith),
    Real.rpow_two]

theorem thm_rcsp_rate : RingCSPSpec.ThmRcspRate := by
  obtain ⟨c, hc0, hc⟩ := rate_choice
  refine ⟨c, hc0, ?_⟩
  have hall : ∀ S : Shape, ∃ P : List (Instr S), S.Reduced →
      ((P.length : ℝ) ≤ (2 : ℝ) ^ (c * S.totalWidth /
          (Real.logb 2 (2 + S.totalWidth / S.maxWidth)) ^ ((1 : ℝ) / 61)) ∧
        ∀ (R : Type) [CommRing R] (f : Fns S R),
          (runSLP S R f P).getLast? = some (partitionFn S R f)) := by
    intro S
    by_cases hS : S.Reduced
    · have hB1 := u38_one_le_maxWidth S hS
      have hL1 := u38_one_le_totalWidth S hS
      have hBL := u38_maxWidth_le_totalWidth S hS
      have hmL := RingCSP.m_le_totalWidth hS
      rcases hc S.totalWidth S.maxWidth hB1 hBL with h4 | ⟨j, hj⟩
      · have hb := RingCSP.bruteForce_computesWithin (S := S) hS
        unfold RingCSPSpec.ComputesWithin at hb
        obtain ⟨hlen, hcomp⟩ := hb
        refine ⟨RingCSP.bruteForce S, fun _ => ⟨?_, fun R _ f => hcomp R f⟩⟩
        exact le_trans hlen (Real.rpow_le_rpow_of_exponent_le (by norm_num) h4)
      · obtain ⟨P, hP, hcomp⟩ := OCost.toSpec (general j S hS)
        have hlenR : (P.length : ℝ) ≤ (generalCost j S.totalWidth S.maxWidth S.m : ℝ) := by
          exact_mod_cast hP
        have hg := general_arith_explicit j S.totalWidth S.maxWidth S.m hL1 hB1 hmL
        have hfin : (2:ℝ) ^ ((3 * eseq j + 2 / ((Kseq j : ℕ) : ℝ) ^ 2) * S.totalWidth +
              8 * ((Kseq j : ℕ) : ℝ) ^ 5 * S.maxWidth) * (S.totalWidth + 1) ^ 2 ≤
            (2:ℝ) ^ (c * S.totalWidth /
              (Real.logb 2 (2 + S.totalWidth / S.maxWidth)) ^ ((1 : ℝ) / 61)) := by
          rw [u38_sq_eq S.totalWidth (by linarith), ← Real.rpow_add (by norm_num)]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hj
        refine ⟨P, fun _ => ⟨le_trans hlenR (le_trans hg hfin), fun R _ f => hcomp R f⟩⟩
    · exact ⟨[], fun h => absurd h hS⟩
  choose A hA using hall
  refine ⟨A, fun S hS => ?_⟩
  obtain ⟨hlen, hcomp⟩ := hA S hS
  unfold RingCSPSpec.ComputesWithin
  exact ⟨hlen, hcomp⟩

end RingCSP.Rcsp
