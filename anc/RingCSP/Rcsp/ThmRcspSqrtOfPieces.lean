module

public import RingCSP.Rcsp.IterateS
public import RingCSP.Rcsp.GeneralS
public import RingCSP.Rcsp.GeneralArithS
public import RingCSP.Rcsp.SqrtChoice
public import RingCSP.Rcsp.OracleBridge
public import RingCSP.BruteForce

@[expose] public section

namespace RingCSP.Rcsp

open RingCSPSpec

private lemma sqrtPieces_one_le_maxWidth (S : Shape) (hS : S.Reduced) : 1 ≤ S.maxWidth := by
  have hc0 : 1 ≤ S.cwidth ⟨0, hS.1⟩ := by
    obtain ⟨x, hx⟩ := hS.2.1 ⟨0, hS.1⟩
    exact (RingCSP.one_le_width (hS.2.2.1 x)).trans
      (Finset.single_le_sum (fun y _ => RingCSP.width_nonneg y) hx)
  have hbdd : BddAbove (Set.range S.cwidth) := (Set.finite_range _).bddAbove
  unfold Shape.maxWidth
  exact hc0.trans (le_ciSup hbdd _)

private lemma sqrtPieces_one_le_totalWidth (S : Shape) (hS : S.Reduced) : 1 ≤ S.totalWidth := by
  have h1 : (1:ℝ) ≤ S.m := by exact_mod_cast (show 1 ≤ S.m from hS.1)
  exact le_trans h1 (RingCSP.m_le_totalWidth hS)

private lemma sqrtPieces_cwidth_nonneg (S : Shape) (c : Fin S.m) : 0 ≤ S.cwidth c :=
  Finset.sum_nonneg (fun y _ => RingCSP.width_nonneg y)

private lemma sqrtPieces_maxWidth_le_totalWidth (S : Shape) (hS : S.Reduced) :
    S.maxWidth ≤ S.totalWidth := by
  have : Nonempty (Fin S.m) := ⟨⟨0, hS.1⟩⟩
  unfold Shape.maxWidth
  apply ciSup_le
  intro c
  exact Finset.single_le_sum (fun d _ => sqrtPieces_cwidth_nonneg S d) (Finset.mem_univ c)

/-- `(L+1)^2 = 2^(2 log₂(L+1))` for `L ≥ 0`. -/
private lemma sqrtPieces_sq_eq (L : ℝ) (hL : 0 ≤ L) :
    (L + 1) ^ 2 = (2:ℝ) ^ (2 * Real.logb 2 (L + 1)) := by
  rw [show (2:ℝ) * Real.logb 2 (L + 1) = Real.logb 2 (L + 1) * 2 by ring,
    Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (by linarith),
    Real.rpow_two]

/-- `256 ≤ K_j` once `24 ≤ x0`. -/
private lemma sqrtPieces_K_ge (x0 j : ℕ) (hx : 24 ≤ x0) : 256 ≤ Khat x0 j := by
  rw [Khat_eq]
  have h1 : x0 * 2 ^ j ≤ kk x0 j := kk_lower x0 j
  have h2 : 24 ≤ x0 * 2 ^ j := le_trans hx (Nat.le_mul_of_pos_right _ (by positivity))
  calc 256 = 2 ^ 8 := by norm_num
    _ ≤ 2 ^ kk x0 j := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- The level `x0 := c₀ + 24 + ⌈C⌉₊` satisfies `2C ≤ 2^(6 x0)`. -/
private lemma sqrtPieces_x0_bound (C : ℝ) (c₀ : ℕ) :
    2 * C ≤ (2:ℝ) ^ (6 * (c₀ + 24 + ⌈C⌉₊)) := by
  set x0 := c₀ + 24 + ⌈C⌉₊ with hx0
  have hceil : C ≤ (x0 : ℝ) := by
    have h1 := Nat.le_ceil C
    have h2 : (⌈C⌉₊ : ℝ) ≤ (x0 : ℝ) := by
      rw [hx0]; push_cast; linarith [(Nat.cast_nonneg c₀ : (0:ℝ) ≤ c₀)]
    linarith
  have hlt : x0 < 2 ^ x0 := Nat.lt_two_pow_self
  have hx1 : 1 ≤ x0 := by omega
  have h2 : 2 ^ (x0 + 1) ≤ 2 ^ (6 * x0) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hN : 2 * x0 < 2 ^ (6 * x0) := by
    have : 2 * x0 < 2 ^ (x0 + 1) := by rw [pow_succ]; omega
    omega
  have hNR : (2 * x0 : ℝ) < ((2 ^ (6 * x0) : ℕ) : ℝ) := by exact_mod_cast hN
  push_cast at hNR
  linarith

theorem thm_rcsp_sqrt_of_pieces (c₀ DP : ℕ) (hPS : PiecesSpec c₀ DP) : RingCSPSpec.ThmRcspSqrt := by
  obtain ⟨C, hC1, hseq⟩ := achievableS_seq c₀ DP hPS
  set x0 := c₀ + 24 + ⌈C⌉₊ with hx0
  have hx24 : 24 ≤ x0 := by omega
  have hc0x : c₀ ≤ x0 := by omega
  have hC6 : 2 * C ≤ (2:ℝ) ^ (6 * x0) := sqrtPieces_x0_bound C c₀
  obtain ⟨c, hc0, hc⟩ := sqrt_choice C hC1 x0 hx24 hC6
  refine ⟨c, hc0, ?_⟩
  have hall : ∀ S : Shape, ∃ P : List (Instr S), S.Reduced →
      ((P.length : ℝ) ≤ (2 : ℝ) ^ (c * S.totalWidth /
          Real.sqrt (Real.logb 2 (2 + S.totalWidth / S.maxWidth))) ∧
        ∀ (R : Type) [CommRing R] (f : Fns S R),
          (runSLP S R f P).getLast? = some (partitionFn S R f)) := by
    intro S
    by_cases hS : S.Reduced
    · have hB1 := sqrtPieces_one_le_maxWidth S hS
      have hL1 := sqrtPieces_one_le_totalWidth S hS
      have hBL := sqrtPieces_maxWidth_le_totalWidth S hS
      have hmL := RingCSP.m_le_totalWidth hS
      rcases hc S.totalWidth S.maxWidth hB1 hBL with h4 | ⟨j, hj⟩
      · have hb := RingCSP.bruteForce_computesWithin (S := S) hS
        unfold RingCSPSpec.ComputesWithin at hb
        obtain ⟨hlen, hcomp⟩ := hb
        refine ⟨RingCSP.bruteForce S, fun _ => ⟨?_, fun R _ f => hcomp R f⟩⟩
        exact le_trans hlen (Real.rpow_le_rpow_of_exponent_le (by norm_num) h4)
      · obtain ⟨P, hP, hcomp⟩ := OCost.toSpec (general_S (Khat x0 j)
          (by have := sqrtPieces_K_ge x0 j hx24; omega) (hseq x0 hx24 hc0x j) S hS)
        have hlenR : (P.length : ℝ) ≤ (generalCostG (Khat x0 j) (ehat x0 j) (Dhat x0 C j)
            S.totalWidth S.maxWidth S.m : ℝ) := by
          exact_mod_cast hP
        have hg := general_arith_S (Khat x0 j) (sqrtPieces_K_ge x0 j hx24) (ehat x0 j)
          (Dhat x0 C j) (ehat_pos x0 j) (ehat_le_one x0 j hx24)
          (Dhat_nonneg x0 C (by linarith) j) S.totalWidth S.maxWidth S.m hL1 hB1 hmL
        have hfin : (2:ℝ) ^ ((3 * ehat x0 j + 2 / (Khat x0 j : ℝ) ^ 2) * S.totalWidth +
              8 * (Khat x0 j : ℝ) ^ 5 * S.maxWidth +
              Dhat x0 C j * phi (S.totalWidth + 4 * S.maxWidth * (Khat x0 j : ℝ) ^ 3 + 2)) *
              (S.totalWidth + 1) ^ 2 ≤
            (2:ℝ) ^ (c * S.totalWidth / Real.sqrt (Real.logb 2 (2 + S.totalWidth / S.maxWidth))) := by
          rw [sqrtPieces_sq_eq S.totalWidth (by linarith), ← Real.rpow_add (by norm_num)]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hj
        refine ⟨P, fun _ => ⟨le_trans hlenR (le_trans hg hfin), fun R _ f => hcomp R f⟩⟩
    · exact ⟨[], fun h => absurd h hS⟩
  choose A hA using hall
  refine ⟨A, fun S hS => ?_⟩
  obtain ⟨hlen, hcomp⟩ := hA S hS
  unfold RingCSPSpec.ComputesWithin
  exact ⟨hlen, hcomp⟩

end RingCSP.Rcsp
