module

public import RingCSP.Unif.SWidth
public import RingCSP.Rcsp.SqrtParams

@[expose] public section

namespace RingCSP.Unif

open RingCSPSpec RingCSPSpecUniform RingCSP.Rcsp

private theorem SLevel_maxWidth_ge_one (S : Shape) (hS : S.Reduced) : 1 ≤ S.maxWidth := by
  obtain ⟨hm, hsc, hd, -⟩ := hS
  let c : Fin S.m := ⟨0, hm⟩
  obtain ⟨x, hx⟩ := hsc c
  have hw : ∀ y, 0 ≤ S.width y := fun y => by
    unfold Shape.width
    apply Real.logb_nonneg (by norm_num)
    exact_mod_cast (show 1 ≤ S.dom y by have := hd y; omega)
  have h1 : 1 ≤ S.width x := by
    unfold Shape.width
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by exact_mod_cast (show 0 < S.dom x by have := hd x; omega))]
    simpa using (show (2:ℝ) ≤ S.dom x by exact_mod_cast hd x)
  have h2 : S.width x ≤ S.cwidth c :=
    Finset.single_le_sum (f := S.width) (fun y _ => hw y) hx
  have h3 : S.cwidth c ≤ S.maxWidth :=
    le_ciSup (Finite.bddAbove_range _) c
  linarith

private theorem SLevel_totalWidth_nonneg (S : Shape) (hS : S.Reduced) : 0 ≤ S.totalWidth := by
  obtain ⟨-, -, hd, -⟩ := hS
  unfold Shape.totalWidth Shape.cwidth
  apply Finset.sum_nonneg; intro c _
  apply Finset.sum_nonneg; intro y _
  unfold Shape.width
  apply Real.logb_nonneg (by norm_num)
  exact_mod_cast (show 1 ≤ S.dom y by have := hd y; omega)

private theorem SLevel_Dmax_ge_two (S : Shape) (hS : S.Reduced) : 2 ≤ Dmax (sdata S) := by
  have h := two_rpow_maxWidth S hS.1
  have h1 := SLevel_maxWidth_ge_one S hS
  have : (2:ℝ) ≤ (Dmax (sdata S) : ℝ) := by
    rw [← h]
    calc (2:ℝ) = 2 ^ (1:ℝ) := by simp
      _ ≤ 2 ^ S.maxWidth := Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
  exact_mod_cast this

private theorem SLevel_cap (D M K : ℕ) (hM : 2 ≤ M) :
    D < M ^ min K (Nat.log 2 D + 1) ↔ D < M ^ K := by
  rcases le_total K (Nat.log 2 D + 1) with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h]
    have h1 : D < 2 ^ (Nat.log 2 D + 1) := Nat.lt_pow_succ_log_self (by norm_num) D
    have h2 : 2 ^ (Nat.log 2 D + 1) ≤ M ^ (Nat.log 2 D + 1) := Nat.pow_le_pow_left hM _
    have h3 : M ^ (Nat.log 2 D + 1) ≤ M ^ K := Nat.pow_le_pow_right (by omega) h
    constructor <;> intro _ <;> omega

private theorem SLevel_firstTrue (p : ℕ → Bool) : ∀ N : ℕ, (∃ i < N, p i = true) →
    ∃ j, (List.range N).find? p = some j ∧ p j = true ∧ ∀ i < j, p i = false := by
  intro N
  induction N with
  | zero => rintro ⟨i, hi, -⟩; omega
  | succ N ih =>
    intro hex
    rw [List.range_succ, List.find?_append]
    by_cases h : ∃ i < N, p i = true
    · obtain ⟨j, hj, hpj, hlt⟩ := ih h
      exact ⟨j, by simp [hj], hpj, hlt⟩
    · push Not at h
      obtain ⟨i, hi, hpi⟩ := hex
      have hiN : i = N := by
        by_contra hne
        exact absurd hpi (by simp [h i (by omega)])
      subst hiN
      have hnone : (List.range i).find? p = none := by
        rw [List.find?_eq_none]
        intro x hx
        have := h x (List.mem_range.1 hx)
        simp [this]
      refine ⟨i, by simp [hnone, hpi], hpi, fun k hk => ?_⟩
      have := h k hk
      simpa using this

/-- **S05.** `levLt` decides `L/B < K^30`. -/
theorem levLt_iff (S : Shape) (hS : S.Reduced) (K : ℕ) :
    levLt (sdata S) K = true ↔ S.totalWidth / S.maxWidth < (K : ℝ) ^ 30 := by
  have hM := SLevel_Dmax_ge_two S hS
  have hB := SLevel_maxWidth_ge_one S hS
  unfold levLt
  rw [decide_eq_true_iff, SLevel_cap _ _ _ hM, div_lt_iff₀ (by linarith)]
  rw [← Nat.cast_lt (α := ℝ), Nat.cast_pow, ← two_rpow_totalWidth, ← two_rpow_maxWidth S hS.1,
    ← Real.rpow_mul_natCast (by norm_num), Real.rpow_lt_rpow_left_iff (by norm_num)]
  push_cast
  constructor <;> intro h <;> linarith

/-- **S05.** Brute force iff `L/B < K̂_0^30`. -/
theorem jSel_eq_none (x0 : ℕ) (S : Shape) (hS : S.Reduced) :
    jSel x0 (sdata S) = none ↔ S.totalWidth / S.maxWidth < (Khat x0 0 : ℝ) ^ 30 := by
  rw [← levLt_iff S hS]
  unfold jSel
  split <;> simp_all

/-- **S05.** Otherwise `j` is the least level with `L/B < K̂_{j+1}^30`. -/
theorem jSel_eq_some (x0 : ℕ) (hx : 1 ≤ x0) (S : Shape) (hS : S.Reduced) (j : ℕ)
    (h : jSel x0 (sdata S) = some j) :
    (Khat x0 0 : ℝ) ^ 30 ≤ S.totalWidth / S.maxWidth ∧
      S.totalWidth / S.maxWidth < (Khat x0 (j + 1) : ℝ) ^ 30 ∧
      ∀ i < j, (Khat x0 (i + 1) : ℝ) ^ 30 ≤ S.totalWidth / S.maxWidth := by
  unfold jSel at h
  split at h
  · simp at h
  rename_i h0
  simp only [Option.some.injEq] at h
  have h0' : ¬ S.totalWidth / S.maxWidth < (Khat x0 0 : ℝ) ^ 30 := by
    rw [← levLt_iff S hS]; simpa using h0
  set p : ℕ → Bool := fun i => levLt (sdata S) (Khat x0 (i + 1)) with hp
  set N := Nat.size (Nat.size (Dtot (sdata S))) + 1
  have hex : ∃ i < N, p i = true := by
    refine ⟨Nat.size (Nat.size (Dtot (sdata S))), by omega, ?_⟩
    simp only [hp]
    rw [levLt_iff S hS]
    set i0 := Nat.size (Nat.size (Dtot (sdata S)))
    have hB := SLevel_maxWidth_ge_one S hS
    have hL := SLevel_totalWidth_nonneg S hS
    -- L < size Dtot
    have hLs : S.totalWidth < (Nat.size (Dtot (sdata S)) : ℝ) := by
      have h1 : (Dtot (sdata S) : ℝ) < (2:ℝ) ^ ((Nat.size (Dtot (sdata S)) : ℕ) : ℝ) := by
        rw [Real.rpow_natCast]; exact_mod_cast Nat.lt_size_self _
      rw [← two_rpow_totalWidth] at h1
      exact (Real.rpow_lt_rpow_left_iff (by norm_num)).1 h1
    have hs : Nat.size (Dtot (sdata S)) < Khat x0 (i0 + 1) ^ 30 := by
      have a1 : Nat.size (Dtot (sdata S)) < 2 ^ i0 := Nat.lt_size_self _
      have a2 : 2 ^ i0 ≤ x0 * 2 ^ (i0 + 1) := by
        rw [pow_succ]; nlinarith [Nat.one_le_two_pow (n := i0)]
      have a3 := kk_lower x0 (i0 + 1)
      have a4 : kk x0 (i0 + 1) < Khat x0 (i0 + 1) := by
        rw [Khat_eq]; exact Nat.lt_two_pow_self
      have a5 : Khat x0 (i0 + 1) ≤ Khat x0 (i0 + 1) ^ 30 := Nat.le_self_pow (by norm_num) _
      omega
    have hdiv : S.totalWidth / S.maxWidth ≤ S.totalWidth :=
      div_le_self hL hB
    have : ((Nat.size (Dtot (sdata S)) : ℕ) : ℝ) < ((Khat x0 (i0 + 1) ^ 30 : ℕ) : ℝ) :=
      by exact_mod_cast hs
    push_cast at this
    linarith
  obtain ⟨j', hj', hpj, hlt⟩ := SLevel_firstTrue p N hex
  have hjj : firstTrue p N = j' := by unfold firstTrue; rw [hj']; rfl
  rw [hjj] at h
  subst h
  refine ⟨not_lt.1 h0', ?_, fun i hi => ?_⟩
  · have := hpj; simp only [hp] at this; rwa [levLt_iff S hS] at this
  · have := hlt i hi
    simp only [hp] at this
    exact not_lt.1 (fun hc => by rw [← levLt_iff S hS] at hc; simp [hc] at this)

end RingCSP.Unif
