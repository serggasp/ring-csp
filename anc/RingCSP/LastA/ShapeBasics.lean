module

public import RingCSP.SpecLastA
public import RingCSP.Rcsp.GeneralArithS
public import RingCSP.BruteForce

@[expose] public section

namespace RingCSP.LastA

open RingCSPSpec RingCSP.Rcsp

private lemma M4_cwidth_nonneg (S : Shape) (c : Fin S.m) : 0 ≤ S.cwidth c :=
  Finset.sum_nonneg (fun y _ => RingCSP.width_nonneg y)

private lemma M4_lam_le {K : ℕ} {L B : ℝ} (hK : (256:ℝ) ≤ (K:ℝ)) (hL : 1 ≤ L) (hB : 1 ≤ B) :
    ((gLam K (2 * L) (2 * tau L B (K ^ 6)) (K ^ 6) : ℕ) : ℝ) ≤ L + 4 * B * (K:ℝ) ^ 3 + 2 := by
  have hK1 : (1:ℝ) ≤ (K:ℝ) := by linarith
  have hKpos : (0:ℝ) < (K:ℝ) := by linarith
  have hL0 : (0:ℝ) ≤ L := by linarith
  have hB0 : (0:ℝ) ≤ B := by linarith
  have hgR : ((K ^ 6 : ℕ) : ℝ) = (K:ℝ) ^ 6 := by push_cast; ring
  have hsq : Real.sqrt ((K ^ 6 : ℕ) : ℝ) = (K:ℝ) ^ 3 := by
    rw [hgR, show (K:ℝ) ^ 6 = ((K:ℝ) ^ 3) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  have htau : tau L B (K ^ 6) = L / (K:ℝ) ^ 6 + B := by
    unfold tau; rw [hgR]
  have hτ0 : 0 ≤ tau L B (K ^ 6) := by
    rw [htau]
    have : 0 ≤ L / (K:ℝ) ^ 6 := div_nonneg hL0 (by positivity)
    linarith
  have hW : (0:ℝ) ≤ 2 * L := by linarith
  have hP : (0:ℝ) ≤ 2 * tau L B (K ^ 6) := by linarith
  have h : ((gLam K (2 * L) (2 * tau L B (K ^ 6)) (K ^ 6) : ℕ) : ℝ)
      ≤ 2 * L / (K:ℝ) ^ 2 + 2 * (2 * tau L B (K ^ 6)) * Real.sqrt ((K ^ 6 : ℕ) : ℝ) + 2 := by
    unfold gLam
    rw [Nat.cast_max, Nat.cast_one]
    apply max_le
    · have hy : 0 ≤ 2 * L / (K:ℝ) ^ 2 + 2 * (2 * tau L B (K ^ 6)) * Real.sqrt ((K ^ 6 : ℕ) : ℝ) :=
        add_nonneg (div_nonneg hW (sq_nonneg _))
          (mul_nonneg (mul_nonneg (by norm_num) hP) (Real.sqrt_nonneg _))
      linarith
    · have hy : 0 ≤ 2 * L / (K:ℝ) ^ 2 + 2 * (2 * tau L B (K ^ 6)) * Real.sqrt ((K ^ 6 : ℕ) : ℝ) :=
        add_nonneg (div_nonneg hW (sq_nonneg _))
          (mul_nonneg (mul_nonneg (by norm_num) hP) (Real.sqrt_nonneg _))
      have := Nat.ceil_lt_add_one hy
      linarith
  rw [hsq] at h
  have heq : 2 * L / (K:ℝ) ^ 2 + 2 * (2 * tau L B (K ^ 6)) * (K:ℝ) ^ 3
      = 2 * (L / (K:ℝ) ^ 2) + 4 * (L / (K:ℝ) ^ 3) + 4 * (B * (K:ℝ) ^ 3) := by
    rw [htau]; field_simp; ring
  have hK2 : (4:ℝ) ≤ (K:ℝ) ^ 2 := by nlinarith
  have hK3 : (16:ℝ) ≤ (K:ℝ) ^ 3 := by nlinarith
  have h1 : L / (K:ℝ) ^ 2 ≤ L / 4 := by
    rw [div_le_div_iff₀ (pow_pos hKpos 2) (by norm_num)]
    linarith [mul_le_mul_of_nonneg_left hK2 hL0]
  have h2 : L / (K:ℝ) ^ 3 ≤ L / 16 := by
    rw [div_le_div_iff₀ (pow_pos hKpos 3) (by norm_num)]
    linarith [mul_le_mul_of_nonneg_left hK3 hL0]
  nlinarith [h, heq, h1, h2]

theorem one_le_maxWidthR (S : Shape) (hS : S.Reduced) : 1 ≤ S.maxWidth := by
  have hc0 : 1 ≤ S.cwidth ⟨0, hS.1⟩ := by
    obtain ⟨x, hx⟩ := hS.2.1 ⟨0, hS.1⟩
    exact (RingCSP.one_le_width (hS.2.2.1 x)).trans
      (Finset.single_le_sum (fun y _ => RingCSP.width_nonneg y) hx)
  have hbdd : BddAbove (Set.range S.cwidth) := (Set.finite_range _).bddAbove
  unfold Shape.maxWidth
  exact hc0.trans (le_ciSup hbdd _)

theorem one_le_totalWidthR (S : Shape) (hS : S.Reduced) : 1 ≤ S.totalWidth := by
  have h1 : (1:ℝ) ≤ S.m := by exact_mod_cast (show 1 ≤ S.m from hS.1)
  exact le_trans h1 (RingCSP.m_le_totalWidth hS)

theorem maxWidth_le_totalWidthR (S : Shape) (hS : S.Reduced) : S.maxWidth ≤ S.totalWidth := by
  have : Nonempty (Fin S.m) := ⟨⟨0, hS.1⟩⟩
  unfold Shape.maxWidth
  apply ciSup_le
  intro c
  exact Finset.single_le_sum (fun d _ => M4_cwidth_nonneg S d) (Finset.mem_univ c)

theorem m_le_totalWidthR (S : Shape) (hS : S.Reduced) : (S.m : ℝ) ≤ S.totalWidth :=
  RingCSP.m_le_totalWidth hS

theorem gLam_le_ceil (K : ℕ) (hK : 256 ≤ K) (L B : ℝ) (hL : 1 ≤ L) (hB : 1 ≤ B) :
    gLam K (2 * L) (2 * tau L B (K ^ 6)) (K ^ 6) ≤ ⌈L + 5 * (K : ℝ) ^ 3 * B⌉₊ := by
  have hKR : (256:ℝ) ≤ (K:ℝ) := by exact_mod_cast hK
  have hK1 : (1:ℝ) ≤ (K:ℝ) := by linarith
  have hK2 : (256:ℝ) ≤ (K:ℝ) ^ 2 := by nlinarith
  have hK3 : (2:ℝ) ≤ (K:ℝ) ^ 3 := by
    have : (K:ℝ) ^ 3 = (K:ℝ) ^ 2 * K := by ring
    rw [this]; nlinarith
  have hK3B : (2:ℝ) ≤ (K:ℝ) ^ 3 * B := by nlinarith
  have hx : ((gLam K (2 * L) (2 * tau L B (K ^ 6)) (K ^ 6) : ℕ) : ℝ)
      ≤ L + 5 * (K : ℝ) ^ 3 * B := by
    have := M4_lam_le (K := K) (L := L) (B := B) hKR hL hB
    nlinarith
  exact_mod_cast hx.trans (Nat.le_ceil _)

end RingCSP.LastA
