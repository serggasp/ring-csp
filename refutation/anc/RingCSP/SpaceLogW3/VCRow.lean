module

public import RingCSP.SpaceLogW3.W3Defs
public import RingCSP.SpaceLogW3.VCHalf
public import RingCSP.SpaceLogW2.KHitting
public import RingCSP.SpaceLogW2.KScale
public import RingCSP.SpaceLogW2.QAlgLemmas
public import RingCSP.SpaceLogW.GalBasic
public import RingCSP.SpaceLogW.RHom

@[expose] public section

namespace RingCSP.SpaceLogW3

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecSpace RingCSPSpecSpace2 RingCSPSpecSpace4 RingCSPSpecWRate RingCSPSpecSpaceLogW
  RingCSPSpecSpaceLogW2 RingCSPSpecSpaceLogW3

theorem VCRow_logb_le_sqrt {y : ℝ} (hy : 0 < y) : Real.logb 2 y ≤ 4 * Real.sqrt y := by
  have hl2 : (1 : ℝ) / 2 < Real.log 2 := by
    have := Real.log_two_gt_d9; norm_num at this ⊢; linarith
  have hs : 0 < Real.sqrt y := Real.sqrt_pos.2 hy
  have h1 : Real.log y = 2 * Real.log (Real.sqrt y) := by
    rw [Real.log_sqrt hy.le]; ring
  have h2 : Real.log (Real.sqrt y) ≤ Real.sqrt y - 1 := Real.log_le_sub_one_of_pos hs
  unfold Real.logb
  rw [div_le_iff₀ (by linarith)]
  nlinarith [mul_nonneg hs.le (sub_nonneg.2 hl2.le)]

theorem VCRow_logb_le_self {y : ℝ} (hy : 0 < y) : Real.logb 2 y ≤ 2 * y := by
  have hl2 : (1 : ℝ) / 2 < Real.log 2 := by
    have := Real.log_two_gt_d9; norm_num at this ⊢; linarith
  have h := Real.log_le_sub_one_of_pos hy
  unfold Real.logb
  rw [div_le_iff₀ (by linarith)]
  nlinarith [mul_nonneg hy.le (sub_nonneg.2 hl2.le)]

theorem VCRow_T {t M : ℝ} (ht : 0 ≤ t) (htM : t ≤ M) :
    (t + 1) * Real.logb 2 (Real.logb 2 (t + 4)) / Real.sqrt (Real.logb 2 (t + 4)) ≤
      16 * ((M + 1) * Real.logb 2 (Real.logb 2 (M + 4)) / Real.sqrt (Real.logb 2 (M + 4))) := by
  have hA2 : 2 ≤ Real.logb 2 (t + 4) := RingCSP.SpaceLogW2.KScale_two_le_logb (by linarith)
  have hB2 : 2 ≤ Real.logb 2 (M + 4) := RingCSP.SpaceLogW2.KScale_two_le_logb (by linarith)
  have hAB : Real.logb 2 (t + 4) ≤ Real.logb 2 (M + 4) :=
    (Real.logb_le_logb (by norm_num) (by linarith) (by linarith)).2 (by linarith)
  have hL1B : 1 ≤ Real.logb 2 (Real.logb 2 (M + 4)) :=
    RingCSP.SpaceLogW2.KScale_one_le_logb hB2
  have hA1 : 1 ≤ Real.logb 2 (t + 4) := RingCSP.SpaceLogW2.KScale_one_le_logb (by linarith)
  have hL1A : 0 ≤ Real.logb 2 (Real.logb 2 (t + 4)) :=
    Real.logb_nonneg (by norm_num) (by linarith)
  have hApos : 0 < Real.logb 2 (t + 4) := by linarith
  have hBpos : 0 < Real.logb 2 (M + 4) := by linarith
  set A := Real.logb 2 (t + 4) with hAdef
  set B := Real.logb 2 (M + 4) with hBdef
  have hsA : 0 < Real.sqrt A := Real.sqrt_pos.2 hApos
  have hsB : 0 < Real.sqrt B := Real.sqrt_pos.2 hBpos
  rcases le_total (M + 4) ((t + 4) ^ 2) with hc | hc
  · -- case 1: `B ≤ 2A`
    have hBA : B ≤ 2 * A := by
      have h1 : Real.logb 2 (M + 4) ≤ Real.logb 2 ((t + 4) ^ 2) :=
        (Real.logb_le_logb (by norm_num) (by linarith) (pow_pos (by linarith) 2)).2 hc
      have h2 : Real.logb 2 ((t + 4) ^ 2) = 2 * A := by
        rw [sq, Real.logb_mul (by linarith) (by linarith)]; ring
      linarith
    have hba : Real.sqrt B ≤ 2 * Real.sqrt A := by
      nlinarith [Real.sq_sqrt hApos.le, Real.sq_sqrt hBpos.le, Real.sqrt_nonneg A, Real.sqrt_nonneg B]
    have h1 : Real.logb 2 A ≤ Real.logb 2 B :=
      (Real.logb_le_logb (by norm_num) (by linarith) (by linarith)).2 hAB
    have h2 : Real.logb 2 A / Real.sqrt A ≤ 2 * Real.logb 2 B / Real.sqrt B := by
      rw [div_le_div_iff₀ hsA hsB]
      nlinarith [mul_le_mul_of_nonneg_right h1 hsB.le,
        mul_nonneg (by linarith : (0:ℝ) ≤ Real.logb 2 B) (by linarith : (0:ℝ) ≤ 2 * Real.sqrt A - Real.sqrt B)]
    have h3 : (t + 1) * (Real.logb 2 A / Real.sqrt A) ≤ (M + 1) * (2 * Real.logb 2 B / Real.sqrt B) :=
      mul_le_mul (by linarith) h2 (div_nonneg hL1A hsA.le) (by linarith)
    have h4 : 0 ≤ (M + 1) * Real.logb 2 B / Real.sqrt B :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) hsB.le
    have e1 : (t + 1) * Real.logb 2 A / Real.sqrt A = (t + 1) * (Real.logb 2 A / Real.sqrt A) := by ring
    have e2 : (M + 1) * (2 * Real.logb 2 B / Real.sqrt B) = 2 * ((M + 1) * Real.logb 2 B / Real.sqrt B) := by ring
    have e3 : (M + 1) * Real.logb 2 B / Real.sqrt B = (M + 1) * Real.logb 2 B / Real.sqrt B := rfl
    rw [e1]
    linarith
  · -- case 2: `(t+4)^2 ≤ M+4`
    have hlogA : Real.logb 2 A / Real.sqrt A ≤ 4 := by
      rw [div_le_iff₀ hsA]
      have := VCRow_logb_le_sqrt (y := A) hApos
      linarith
    have hBB : B ≤ 2 * (M + 4) := VCRow_logb_le_self (by linarith)
    have hbsq : Real.sqrt B ^ 2 ≤ 2 * (M + 4) := by rw [Real.sq_sqrt hBpos.le]; exact hBB
    have hM : 12 ≤ M := by nlinarith
    have hta : (t + 1) ^ 2 ≤ M + 4 := by nlinarith
    have key : ((t + 1) * Real.sqrt B) ^ 2 ≤ (4 * (M + 1)) ^ 2 := by
      rw [mul_pow]
      calc (t + 1) ^ 2 * Real.sqrt B ^ 2 ≤ (M + 4) * (2 * (M + 4)) :=
            mul_le_mul hta hbsq (sq_nonneg _) (by linarith)
        _ ≤ (4 * (M + 1)) ^ 2 := by nlinarith
    have key2 : (t + 1) * Real.sqrt B ≤ 4 * (M + 1) := by
      nlinarith [key, mul_nonneg (by linarith : (0:ℝ) ≤ t + 1) hsB.le]
    have hq : 1 / Real.sqrt B ≤ Real.logb 2 B / Real.sqrt B :=
      div_le_div_of_nonneg_right hL1B hsB.le
    have h5 : (t + 1) * (Real.logb 2 A / Real.sqrt A) ≤ (t + 1) * 4 :=
      mul_le_mul_of_nonneg_left hlogA (by linarith)
    have h7 : 4 * (t + 1) ≤ 16 * (M + 1) / Real.sqrt B := by
      rw [le_div_iff₀ hsB]; nlinarith [key2]
    have h8 : 16 * (M + 1) / Real.sqrt B = 16 * ((M + 1) * (1 / Real.sqrt B)) := by ring
    have h9 : (M + 1) * (1 / Real.sqrt B) ≤ (M + 1) * (Real.logb 2 B / Real.sqrt B) :=
      mul_le_mul_of_nonneg_left hq (by linarith)
    have e1 : (t + 1) * Real.logb 2 A / Real.sqrt A = (t + 1) * (Real.logb 2 A / Real.sqrt A) := by ring
    have e3 : (M + 1) * Real.logb 2 B / Real.sqrt B = (M + 1) * (Real.logb 2 B / Real.sqrt B) := by ring
    rw [e1, e3]
    linarith

/-- Monotonicity of `linBound` in `n` (up to the constant `16`). -/
theorem VCRow_linBound_mono_n {c : ℝ} (hc : 0 ≤ c) {m M : ℕ} (hmM : m ≤ M) (W : ℕ) :
    linBound c m 1 W ≤ linBound (16 * c) M 1 W := by
  have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
  have hmM' : (m:ℝ) ≤ M := by exact_mod_cast hmM
  have hW : (0:ℝ) ≤ W := Nat.cast_nonneg W
  have hbase : (m:ℝ) * W + 2 ≤ (M:ℝ) * W + 2 := by nlinarith
  have hbase1 : (1:ℝ) ≤ (M:ℝ) * W + 2 := by nlinarith
  have hexp1 : c * ((m:ℝ) + 1) * Real.logb 2 (Real.logb 2 ((m:ℝ) + 4)) /
        Real.sqrt (Real.logb 2 ((m:ℝ) + 4)) ≤
      16 * c * ((M:ℝ) + 1) * Real.logb 2 (Real.logb 2 ((M:ℝ) + 4)) /
        Real.sqrt (Real.logb 2 ((M:ℝ) + 4)) := by
    have key := VCRow_T hm0 hmM'
    have e1 : c * ((m:ℝ) + 1) * Real.logb 2 (Real.logb 2 ((m:ℝ) + 4)) /
        Real.sqrt (Real.logb 2 ((m:ℝ) + 4)) =
        c * (((m:ℝ) + 1) * Real.logb 2 (Real.logb 2 ((m:ℝ) + 4)) /
          Real.sqrt (Real.logb 2 ((m:ℝ) + 4))) := by ring
    have e2 : 16 * c * ((M:ℝ) + 1) * Real.logb 2 (Real.logb 2 ((M:ℝ) + 4)) /
        Real.sqrt (Real.logb 2 ((M:ℝ) + 4)) =
        c * (16 * (((M:ℝ) + 1) * Real.logb 2 (Real.logb 2 ((M:ℝ) + 4)) /
          Real.sqrt (Real.logb 2 ((M:ℝ) + 4)))) := by ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left key hc
  simp only [linBound, Nat.cast_one, mul_one]
  apply mul_le_mul
  · exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp1
  · calc ((m:ℝ) * W + 2) ^ c ≤ ((M:ℝ) * W + 2) ^ c :=
          Real.rpow_le_rpow (by positivity) hbase hc
      _ ≤ ((M:ℝ) * W + 2) ^ (16 * c) :=
          Real.rpow_le_rpow_of_exponent_le hbase1 (by linarith)
  · positivity
  · positivity

/-- Passing from `h` to `h + 1` weights costs a constant factor `2` in the constant. -/
theorem VCRow_linBound_W {c : ℝ} (hc : 0 ≤ c) (h : ℕ) :
    linBound c h 1 (h + 1) ≤ linBound (2 * c) h 1 h := by
  have hh0 : (0:ℝ) ≤ h := Nat.cast_nonneg h
  have hA1 : 1 ≤ Real.logb 2 ((h:ℝ) + 4) :=
    RingCSP.SpaceLogW2.KScale_one_le_logb (by linarith)
  have hX : 0 ≤ Real.logb 2 (Real.logb 2 ((h:ℝ) + 4)) :=
    Real.logb_nonneg (by norm_num) (by linarith)
  simp only [linBound, Nat.cast_one, mul_one, Nat.cast_add]
  apply mul_le_mul
  · apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    have : 0 ≤ c * ((h:ℝ) + 1) * Real.logb 2 (Real.logb 2 ((h:ℝ) + 4)) :=
      mul_nonneg (mul_nonneg hc (by linarith)) hX
    nlinarith
  · have hx : (h:ℝ) * ((h:ℝ) + 1) + 2 ≤ ((h:ℝ) * h + 2) ^ 2 := by
      nlinarith [sq_nonneg ((h:ℝ) - 1/6), sq_nonneg ((h:ℝ) * h)]
    have hy0 : (0:ℝ) ≤ (h:ℝ) * h + 2 := by positivity
    calc ((h:ℝ) * ((h:ℝ) + 1) + 2) ^ c ≤ (((h:ℝ) * h + 2) ^ 2) ^ c :=
          Real.rpow_le_rpow (by positivity) hx hc
      _ = ((h:ℝ) * h + 2) ^ (2 * c) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hy0]; norm_num
  · positivity
  · positivity

/-- A space bound at `(m, h + 1)` with `m ≤ 2h` is a space bound at `(h, h)`. -/
theorem VCRow_logSpace_le {c' : ℝ} (hc' : 0 ≤ c') (m h : ℕ) (hm : m ≤ 2 * h) :
    logSpace c' m 1 (h + 1) ≤ logSpace (c' * (2:ℝ) ^ c' + c' + 1) h 1 h := by
  have hh0 : (0:ℝ) ≤ h := Nat.cast_nonneg h
  have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
  have hm' : (m:ℝ) ≤ 2 * h := by exact_mod_cast hm
  have hL0 : 0 ≤ Real.logb 2 ((h:ℝ) * h + 2) :=
    Real.logb_nonneg (by norm_num) (by nlinarith)
  have hB0 : (1:ℝ) ≤ (h:ℝ) + Real.logb 2 ((h:ℝ) * h + 2) + 2 := by linarith
  have hL1 : Real.logb 2 ((m:ℝ) * ((h:ℝ) + 1) + 2) ≤ 2 * Real.logb 2 ((h:ℝ) * h + 2) := by
    have hx : (m:ℝ) * ((h:ℝ) + 1) + 2 ≤ ((h:ℝ) * h + 2) * ((h:ℝ) * h + 2) := by
      nlinarith [mul_nonneg (sub_nonneg.2 hm') (by linarith : (0:ℝ) ≤ (h:ℝ) + 1),
        sq_nonneg ((h:ℝ) - 1/2), sq_nonneg ((h:ℝ) * h)]
    have h2 : Real.logb 2 (((h:ℝ) * h + 2) * ((h:ℝ) * h + 2)) =
        2 * Real.logb 2 ((h:ℝ) * h + 2) := by
      rw [Real.logb_mul (by positivity) (by positivity)]; ring
    rw [← h2]
    exact (Real.logb_le_logb (by norm_num) (by nlinarith) (by positivity)).2 hx
  have hB1 : (m:ℝ) + Real.logb 2 ((m:ℝ) * ((h:ℝ) + 1) + 2) + 2 ≤
      2 * ((h:ℝ) + Real.logb 2 ((h:ℝ) * h + 2) + 2) := by linarith
  have hB1nn : 0 ≤ (m:ℝ) + Real.logb 2 ((m:ℝ) * ((h:ℝ) + 1) + 2) + 2 := by
    have : 0 ≤ Real.logb 2 ((m:ℝ) * ((h:ℝ) + 1) + 2) :=
      Real.logb_nonneg (by norm_num) (by nlinarith)
    linarith
  set cS := c' * (2:ℝ) ^ c' + c' + 1 with hcS
  have hc2 : 0 ≤ c' * (2:ℝ) ^ c' := mul_nonneg hc' (Real.rpow_nonneg (by norm_num) _)
  have hcS' : c' ≤ cS := by linarith
  have hcS0 : 0 ≤ cS := by linarith
  have hBc : (h:ℝ) + Real.logb 2 ((h:ℝ) * h + 2) + 2 ≥ 0 := by linarith
  unfold logSpace
  simp only [Nat.cast_one, one_mul, Nat.cast_add]
  calc c' * ((m:ℝ) + Real.logb 2 ((m:ℝ) * ((h:ℝ) + 1) + 2) + 2) ^ c'
      ≤ c' * (2 * ((h:ℝ) + Real.logb 2 ((h:ℝ) * h + 2) + 2)) ^ c' :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hB1nn hB1 hc') hc'
    _ = c' * ((2:ℝ) ^ c' * ((h:ℝ) + Real.logb 2 ((h:ℝ) * h + 2) + 2) ^ c') := by
        rw [Real.mul_rpow (by norm_num) hBc]
    _ = (c' * (2:ℝ) ^ c') * ((h:ℝ) + Real.logb 2 ((h:ℝ) * h + 2) + 2) ^ c' := by ring
    _ ≤ cS * ((h:ℝ) + Real.logb 2 ((h:ℝ) * h + 2) + 2) ^ c' :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hBc _)
    _ ≤ cS * ((h:ℝ) + Real.logb 2 ((h:ℝ) * h + 2) + 2) ^ cS :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hB0 hcS') hcS0

theorem VCRow_logSpace_nonneg {c : ℝ} (hc : 0 ≤ c) (n s W : ℕ) : 0 ≤ logSpace c n s W := by
  unfold logSpace
  apply mul_nonneg hc
  apply Real.rpow_nonneg
  have h1 : 0 ≤ Real.logb 2 ((n:ℝ) * W + 2) :=
    Real.logb_nonneg (by norm_num) (by nlinarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) W])
  have h2 : (0:ℝ) ≤ s := Nat.cast_nonneg s
  nlinarith [mul_nonneg h2 h1, Nat.cast_nonneg (α := ℝ) n]

theorem VCRow_foldr_max_le (l : List ℕ) (B : ℝ) (hB : 0 ≤ B) (hl : ∀ a ∈ l, (a:ℝ) ≤ B) :
    ((l.foldr max 0 : ℕ) : ℝ) ≤ B := by
  induction l with
  | nil => simpa using hB
  | cons a l ih =>
    simp only [List.foldr_cons]
    rcases le_total a (l.foldr max 0) with hle | hle
    · rw [max_eq_right hle]
      exact ih (fun b hb => hl b (List.mem_cons_of_mem _ hb))
    · rw [max_eq_left hle]
      exact hl a (List.mem_cons_self)

theorem VCRow_list_sum_range {M : Type*} [AddCommMonoid M] (f : ℕ → M) (k : ℕ) :
    ((List.range k).map f).sum = ∑ a ∈ Finset.range k, f a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

theorem VCRow_gCost_map {Q Q' : Type} (g : Q → Q') (ν β : ℕ) (P : List (RInstr Q)) :
    gCost ν β (RingCSP.SpaceLogW.rMapQ g P) = gCost ν β P := by
  unfold gCost
  rw [RingCSP.SpaceLogW.rBitCost_rMapQ]

theorem VCRow_gSpace_map {Q Q' : Type} (g : Q → Q') (ν β : ℕ) (P : List (RInstr Q)) :
    gSpace ν β (RingCSP.SpaceLogW.rMapQ g P) = gSpace ν β P := by
  unfold gSpace
  rw [RingCSP.SpaceLogW.rNumRegs_rMapQ]

/-! ### Capped weights -/

theorem VCRow_capw_le {n : ℕ} (h : ℕ) (w : Fin n → ℕ) (C : Finset (Fin n))
    (hC : ∑ v ∈ C, (capW h w v : ℕ) ≤ h) : ∑ v ∈ C, w v ≤ h := by
  have hw : ∀ v ∈ C, w v ≤ h := by
    intro v hv
    have h1 : (capW h w v : ℕ) ≤ ∑ u ∈ C, (capW h w u : ℕ) :=
      Finset.single_le_sum (f := fun u => (capW h w u : ℕ)) (fun _ _ => Nat.zero_le _) hv
    have h2 : (capW h w v : ℕ) = min (w v) (h + 1) := rfl
    omega
  have : ∑ v ∈ C, w v = ∑ v ∈ C, (capW h w v : ℕ) := by
    apply Finset.sum_congr rfl
    intro v hv
    have h2 : (capW h w v : ℕ) = min (w v) (h + 1) := rfl
    have := hw v hv
    omega
  omega

theorem VCRow_capw_of_w {n : ℕ} (h : ℕ) (w : Fin n → ℕ) (C : Finset (Fin n))
    (hC : ∑ v ∈ C, w v ≤ h) : ∑ v ∈ C, (capW h w v : ℕ) ≤ h := by
  calc ∑ v ∈ C, (capW h w v : ℕ) ≤ ∑ v ∈ C, w v :=
        Finset.sum_le_sum (fun v _ => by
          show min (w v) (h + 1) ≤ w v
          exact min_le_left _ _)
    _ ≤ h := hC

theorem VCRow_capsum_le {n : ℕ} (x : Fin n → Fin 3) (h : ℕ) (w : Fin n → ℕ)
    (C : Finset (Fin n)) (hC : ∀ v ∈ C, x v ≠ 0) :
    ∑ v ∈ C, (capW h w v : ℕ) ≤ vcN x * (h + 1) := by
  have h1 : ∑ v ∈ C, (capW h w v : ℕ) ≤ ∑ v ∈ C, (h + 1) :=
    Finset.sum_le_sum (fun v _ => by have := (capW h w v).isLt; omega)
  have h2 : C.card ≤ vcN x := by
    unfold vcN
    apply Finset.card_le_card
    intro v hv
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hC v hv⟩
  rw [Finset.sum_const, smul_eq_mul] at h1
  exact h1.trans (Nat.mul_le_mul_right _ h2)

/-! ### The enumeration of `{x ≠ 0}`, the formula and the queries -/

/-- The enumeration of the `vcN x` vertices with `x v ≠ 0`. -/
noncomputable def VCRow_e {n : ℕ} (x : Fin n → Fin 3) : Fin (vcN x) → Fin n :=
  fun i => (Finset.univ.filter fun v => x v ≠ 0).orderEmbOfFin rfl i

theorem VCRow_e_mem {n : ℕ} (x : Fin n → Fin 3) (i : Fin (vcN x)) : x (VCRow_e x i) ≠ 0 := by
  have h1 := Finset.orderEmbOfFin_mem (Finset.univ.filter fun v => x v ≠ 0) rfl i
  rw [Finset.mem_filter] at h1
  exact h1.2

theorem VCRow_e_inj {n : ℕ} (x : Fin n → Fin 3) : Function.Injective (VCRow_e x) :=
  ((Finset.univ.filter fun v => x v ≠ 0).orderEmbOfFin rfl).injective

theorem VCRow_e_surj {n : ℕ} (x : Fin n → Fin 3) {v : Fin n} (hv : x v ≠ 0) :
    ∃ i, VCRow_e x i = v := by
  have hr := Finset.range_orderEmbOfFin (Finset.univ.filter fun v => x v ≠ 0) rfl
  have hv' : v ∈ Set.range ((Finset.univ.filter fun v => x v ≠ 0).orderEmbOfFin rfl) := by
    rw [hr]
    simpa using hv
  obtain ⟨i, hi⟩ := hv'
  exact ⟨i, hi⟩

/-- The clauses of the Min-Ones formula on the `vcN x` vertices with `x ≠ 0`: a unit clause for
each vertex with `x = 2`, and an edge clause for each edge of `E` between such vertices. -/
noncomputable def VCRow_F {n : ℕ} (E : List (Fin n × Fin n)) (x : Fin n → Fin 3) : Clauses (vcN x) :=
  (Finset.univ.filter fun i : Fin (vcN x) => x (VCRow_e x i) = 2).toList.map (fun i => [(i, true)]) ++
    (Finset.univ.filter fun p : Fin (vcN x) × Fin (vcN x) =>
      (VCRow_e x p.1, VCRow_e x p.2) ∈ E).toList.map (fun p => [(p.1, true), (p.2, true)])

theorem VCRow_mem_F {n : ℕ} {E : List (Fin n × Fin n)} {x : Fin n → Fin 3}
    {cl : List (Fin (vcN x) × Bool)} :
    cl ∈ VCRow_F E x ↔
      (∃ i, x (VCRow_e x i) = 2 ∧ cl = [(i, true)]) ∨
      (∃ p : Fin (vcN x) × Fin (vcN x), (VCRow_e x p.1, VCRow_e x p.2) ∈ E ∧
        cl = [(p.1, true), (p.2, true)]) := by
  simp only [VCRow_F, List.mem_append, List.mem_map, Finset.mem_toList, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro (⟨i, hi, rfl⟩ | ⟨p, hp, rfl⟩)
    · exact Or.inl ⟨i, hi, rfl⟩
    · exact Or.inr ⟨p, hp, rfl⟩
  · rintro (⟨i, hi, rfl⟩ | ⟨p, hp, rfl⟩)
    · exact Or.inl ⟨i, hi, rfl⟩
    · exact Or.inr ⟨p, hp, rfl⟩

theorem VCRow_F_len {n : ℕ} (E : List (Fin n × Fin n)) (x : Fin n → Fin 3) :
    ∀ cl ∈ VCRow_F E x, cl.length ≤ 2 := by
  intro cl hcl
  rcases VCRow_mem_F.1 hcl with ⟨i, _, rfl⟩ | ⟨p, _, rfl⟩ <;> simp

theorem VCRow_F_sat {n : ℕ} (E : List (Fin n × Fin n)) (x : Fin n → Fin 3)
    (φ : Fin (vcN x) → Bool) :
    (∀ cl ∈ VCRow_F E x, ∃ l ∈ cl, φ l.1 = l.2) ↔
      (∀ i, x (VCRow_e x i) = 2 → φ i = true) ∧
        (∀ i j, (VCRow_e x i, VCRow_e x j) ∈ E → φ i = true ∨ φ j = true) := by
  constructor
  · intro H
    constructor
    · intro i hi
      obtain ⟨l, hl, hφ⟩ := H [(i, true)] (VCRow_mem_F.2 (Or.inl ⟨i, hi, rfl⟩))
      simp only [List.mem_singleton] at hl
      subst hl
      simpa using hφ
    · intro i j hij
      obtain ⟨l, hl, hφ⟩ := H [(i, true), (j, true)]
        (VCRow_mem_F.2 (Or.inr ⟨(i, j), hij, rfl⟩))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · exact Or.inl (by simpa using hφ)
      · exact Or.inr (by simpa using hφ)
  · rintro ⟨H1, H2⟩ cl hcl
    rcases VCRow_mem_F.1 hcl with ⟨i, hi, rfl⟩ | ⟨⟨i, j⟩, hij, rfl⟩
    · exact ⟨(i, true), by simp, by simpa using H1 i hi⟩
    · rcases H2 i j hij with h | h
      · exact ⟨(i, true), by simp, by simpa using h⟩
      · exact ⟨(j, true), by simp, by simpa using h⟩

/-- The queries of `kOracleG` along the enumeration: a query on the `vcN x` variables is sent to
the query on the vertices. -/
noncomputable def VCRow_g {m n W : ℕ} (e : Fin m → Fin n) : KQ m W → KQ n W
  | .inl q => .inl (e q.1, q.2)
  | .inr p => .inr p

theorem VCRow_oracle {n m W : ℕ} (e : Fin m → Fin n) (w : Fin n → Fin (W + 1)) (ν β : ℕ)
    (f : Polynomial ℤ) :
    (fun q => kOracleG w ν β f (VCRow_g e q)) = kOracleG (fun i => w (e i)) ν β f := by
  funext q
  rcases q with ⟨i, p⟩ | p <;> rfl

/-- The run of the renamed program is the count of the formula, as a nonzero test. -/
theorem VCRow_run_ne {n m h : ℕ} (e : Fin m → Fin n) (w : Fin n → ℕ) (F : Clauses m)
    (B : ℕ → List (RInstr (KQ m (h + 1)))) (f : Polynomial ℤ)
    (hf : IsGaloisModulus 2 (betaFor 1 (m * (h + 1))) f)
    (hR : ∀ (w' : Fin m → Fin (h + 1 + 1)) (f : Polynomial ℤ),
      IsGaloisModulus 2 (betaFor 1 (m * (h + 1))) f → ∀ a, a ≤ m * (h + 1) →
        ∃ u : ZMod (2 ^ (m + 1)), algebraMap (ZMod (2 ^ (m + 1))) (GalRing 2 (m + 1) f) u =
          rrun (kOracleG w' (m + 1) (betaFor 1 (m * (h + 1))) f) (B a) 0 ∧
          u.val = moCount (W := h + 1) F w' a)
    (a : ℕ) (ha : a ≤ m * (h + 1)) :
    rrun (kOracleG (capW h w) (m + 1) (betaFor 1 (m * (h + 1))) f)
        (RingCSP.SpaceLogW.rMapQ (VCRow_g e) (B a)) 0 ≠ 0 ↔
      moCount (W := h + 1) F (fun i => capW h w (e i)) a ≠ 0 := by
  rw [RingCSP.SpaceLogW.rrun_rMapQ, VCRow_oracle]
  obtain ⟨u, hu1, hu2⟩ := hR (fun i => capW h w (e i)) f hf a ha
  rw [← hu1, ← hu2]
  have hβ : 1 ≤ betaFor 1 (m * (h + 1)) := by
    unfold betaFor
    have := Nat.clog_pos (b := 2) (n := (m * (h + 1) + 1) ^ 1 + 1) (by norm_num) (by
      rw [pow_one]; omega)
    omega
  constructor
  · intro h0 hv
    apply h0
    rw [(ZMod.val_eq_zero _).1 hv, map_zero]
  · intro hv h0
    apply hv
    have hu0 : u = 0 := (RingCSP.SpaceLogW.galRing_injective 2 (m + 1) (betaFor 1 (m * (h + 1))) f
      Nat.prime_two hβ hf) (by rw [h0, map_zero])
    rw [hu0, ZMod.val_zero]

open Classical in
/-- The outMin of a list of runs labelled by naturals. -/
theorem VCRow_outMin_ne_top {Q G : Type} [CommRing G] (env : Q → G) (L : List ℕ)
    (P : ℕ → List (RInstr Q)) :
    QAlg.outMin env (L.map fun a => (⟨a, P a⟩ : QRun Q)) ≠ ⊤ ↔
      ∃ a ∈ L, rrun env (P a) 0 ≠ 0 := by
  rw [RingCSP.SpaceLogW2.qAlg_outMin_map]
  constructor
  · intro hne
    by_contra hno
    push_neg at hno
    apply hne
    have hempty : (L.toFinset.filter fun a => rrun env (P a) 0 ≠ 0) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro a ha
      push_neg
      exact hno a (List.mem_toFinset.1 ha)
    rw [hempty, Finset.inf_empty]
  · rintro ⟨a, ha, hne⟩ htop
    have hmem : a ∈ (L.toFinset.filter fun a => rrun env (P a) 0 ≠ 0) :=
      Finset.mem_filter.2 ⟨List.mem_toFinset.2 ha, hne⟩
    have hle := Finset.inf_le (f := fun a : ℕ => ((a : ℕ) : WithTop ℕ)) hmem
    rw [htop] at hle
    exact WithTop.coe_ne_top (top_le_iff.1 hle)

open Classical in
/-- Nonzero counts of the formula are the covers with `V₁ ⊆ C ⊆ {x ≠ 0}` of capped weight `a`. -/
theorem VCRow_count {n : ℕ} (E : List (Fin n × Fin n)) (x : Fin n → Fin 3)
    (hx : HalfFeasible E x) (h : ℕ) (w : Fin n → ℕ) (a : ℕ) :
    moCount (W := h + 1) (VCRow_F E x) (fun i => capW h w (VCRow_e x i)) a ≠ 0 ↔
      ∃ C : Finset (Fin n), (∀ v, x v = 2 → v ∈ C) ∧ (∀ v ∈ C, x v ≠ 0) ∧ IsVC E C ∧
        ∑ v ∈ C, (capW h w v : ℕ) = a := by
  have key : ∀ p q : Fin 3, 2 ≤ (p : ℕ) + (q : ℕ) → p = 0 → q = 2 := by decide
  unfold moCount
  constructor
  · intro hne
    obtain ⟨φ, hφ⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hne)
    rw [Finset.mem_filter] at hφ
    obtain ⟨-, hsat, hsum⟩ := hφ
    obtain ⟨hU, hE⟩ := (VCRow_F_sat E x φ).1 hsat
    have hmemK : ∀ i, φ i = true →
        VCRow_e x i ∈ (Finset.univ.filter fun i => φ i = true).image (VCRow_e x) :=
      fun i hi => Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩, rfl⟩
    have hmemV : ∀ v, x v = 2 →
        v ∈ (Finset.univ.filter fun i => φ i = true).image (VCRow_e x) := by
      intro v hv
      obtain ⟨i, rfl⟩ := VCRow_e_surj x (by rw [hv]; decide)
      exact hmemK i (hU i hv)
    refine ⟨(Finset.univ.filter fun i => φ i = true).image (VCRow_e x), hmemV, ?_, ?_, ?_⟩
    · intro v hv
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hv
      exact VCRow_e_mem x i
    · intro p hp
      obtain ⟨u, v⟩ := p
      show u ∈ _ ∨ v ∈ _
      have hf : 2 ≤ (x u : ℕ) + (x v : ℕ) := hx (u, v) hp
      by_cases hu : x u = 0
      · exact Or.inr (hmemV v (key _ _ hf hu))
      · by_cases hv : x v = 0
        · have hu2 := key (x v) (x u) (by omega) hv
          exact Or.inl (hmemV u hu2)
        · obtain ⟨i, rfl⟩ := VCRow_e_surj x hu
          obtain ⟨j, rfl⟩ := VCRow_e_surj x hv
          rcases hE i j hp with h1 | h1
          · exact Or.inl (hmemK i h1)
          · exact Or.inr (hmemK j h1)
    · rw [Finset.sum_image (fun a _ b _ hab => VCRow_e_inj x hab), ← hsum, Finset.sum_filter]
  · rintro ⟨C, hU, hK, hC, hsum⟩
    let φ : Fin (vcN x) → Bool := fun i => decide (VCRow_e x i ∈ C)
    have hφ_eq : ∀ i, φ i = true ↔ VCRow_e x i ∈ C := fun i => by simp [φ]
    have hsat : ∀ cl ∈ VCRow_F E x, ∃ l ∈ cl, φ l.1 = l.2 := by
      rw [VCRow_F_sat]
      refine ⟨fun i hi => (hφ_eq i).2 (hU _ hi), fun i j hij => ?_⟩
      rcases hC _ hij with h1 | h1
      · exact Or.inl ((hφ_eq i).2 h1)
      · exact Or.inr ((hφ_eq j).2 h1)
    have himg : (Finset.univ.filter fun i => φ i = true).image (VCRow_e x) = C := by
      ext v
      constructor
      · intro hv
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hv
        exact (hφ_eq i).1 (Finset.mem_filter.1 hi).2
      · intro hv
        obtain ⟨i, rfl⟩ := VCRow_e_surj x (hK _ hv)
        exact Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, (hφ_eq i).2 hv⟩, rfl⟩
    have hsum' : ∑ i, (if φ i = true then (capW h w (VCRow_e x i) : ℕ) else 0) = a := by
      rw [← hsum, ← himg, Finset.sum_image (fun a _ b _ hab => VCRow_e_inj x hab), Finset.sum_filter]
    have hpos : 0 < (Finset.univ.filter fun φ : Fin (vcN x) → Bool =>
        (∀ cl ∈ VCRow_F E x, ∃ l ∈ cl, φ l.1 = l.2) ∧
          ∑ i, (if φ i = true then (capW h w (VCRow_e x i) : ℕ) else 0) = a).card :=
      Finset.card_pos.2 ⟨φ, Finset.mem_filter.2 ⟨Finset.mem_univ _, hsat, hsum'⟩⟩
    exact Nat.pos_iff_ne_zero.1 hpos

/-- The algorithm: the runs of the Min-Ones row, renamed to the vertices, for the weights
`a ≤ min h (vcN x · (h+1))`; no runs when `vcN x > 2h` (no cover exists by `vc_size`). -/
noncomputable def VCRow_list (A₀ : (n W : ℕ) → Clauses n → ℕ → List (RInstr (KQ n W)))
    (n h : ℕ) (E : List (Fin n × Fin n)) (x : Fin n → Fin 3) : QAlg (KQ n (h + 1)) :=
  (List.range (min h (vcN x * (h + 1)) + 1)).map fun a =>
    (⟨a, RingCSP.SpaceLogW.rMapQ (VCRow_g (VCRow_e x)) (A₀ (vcN x) (h + 1) (VCRow_F E x) a)⟩ :
      QRun (KQ n (h + 1)))

/-- The algorithm: no runs when `vcN x > 2h` (then no cover of weight `≤ h` exists by `vc_size`). -/
noncomputable def VCRow_alg (A₀ : (n W : ℕ) → Clauses n → ℕ → List (RInstr (KQ n W)))
    (n h : ℕ) (E : List (Fin n × Fin n)) (x : Fin n → Fin 3) : QAlg (KQ n (h + 1)) :=
  if vcN x ≤ 2 * h then VCRow_list A₀ n h E x else []

theorem VCRow_linBound_nonneg (c : ℝ) (n s W : ℕ) : 0 ≤ linBound c n s W := by
  unfold linBound
  exact mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (by positivity) _)

/-- **W9.** Row (F) Vertex Cover with weights, parameter `h`. -/
theorem tabFVertexCoverLogW : TabFVertexCoverLogW := by
  obtain ⟨c', hc', A₀, hA⟩ := RingCSP.SpaceLogW2.tabKMinOnesLogW 2 le_rfl
  obtain ⟨C₀, hC₀1, hC₀⟩ := RingCSP.SpaceLogW2.linBound_scale 2 (by norm_num)
  have hC0nn : 0 ≤ C₀ := by linarith
  have hcF0 : 0 ≤ 2 * (C₀ * (16 * c')) :=
    mul_nonneg (by norm_num) (mul_nonneg hC0nn (by linarith))
  have hcS1 : 1 ≤ c' * (2:ℝ) ^ c' + c' + 1 := by
    have : 0 ≤ c' * (2:ℝ) ^ c' := mul_nonneg hc'.le (Real.rpow_nonneg (by norm_num) _)
    linarith
  unfold TabFVertexCoverLogW
  refine ⟨2 * (C₀ * (16 * c')) + (c' * (2:ℝ) ^ c' + c' + 1), by linarith, VCRow_alg A₀, ?_⟩
  intro n h E x hh
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro w hw hx hC
    obtain ⟨C, hC1, hC2⟩ := hC
    have := vc_size E w x h hw hx C hC1 hC2
    omega
  · intro w hw hx f hf
    have hinst := hA (vcN x) (h + 1) (VCRow_F E x) (by omega) (VCRow_F_len E x)
    have hR := hinst.1
    by_cases hm : vcN x ≤ 2 * h
    · have hs : VCRow_alg A₀ n h E x = VCRow_list A₀ n h E x := by
        unfold VCRow_alg; rw [if_pos hm]
      rw [hs]
      unfold VCRow_list
      rw [VCRow_outMin_ne_top]
      constructor
      · rintro ⟨a, ha, hne⟩
        rw [List.mem_range] at ha
        have hmod := (VCRow_run_ne (VCRow_e x) w (VCRow_F E x)
          (A₀ (vcN x) (h + 1) (VCRow_F E x)) f hf hR a
          (le_trans (Nat.lt_succ_iff.1 ha) (min_le_right _ _))).1 hne
        obtain ⟨C, _, _, hC3, hC4⟩ := (VCRow_count E x hx.1 h w a).1 hmod
        exact ⟨C, hC3, VCRow_capw_le h w C (by
          rw [hC4]; exact le_trans (Nat.lt_succ_iff.1 ha) (min_le_left _ _))⟩
      · rintro ⟨C, hC3, hCh⟩
        obtain ⟨C', hV, hU, hK, hW⟩ := vc_persist E w x hx C hC3
        have hcap : ∑ v ∈ C', (capW h w v : ℕ) ≤ h :=
          VCRow_capw_of_w h w C' (le_trans hW hCh)
        have hcap2 := VCRow_capsum_le x h w C' hK
        refine ⟨∑ v ∈ C', (capW h w v : ℕ), List.mem_range.2
          (Nat.lt_succ_of_le (le_min hcap hcap2)), ?_⟩
        exact (VCRow_run_ne (VCRow_e x) w (VCRow_F E x)
          (A₀ (vcN x) (h + 1) (VCRow_F E x)) f hf hR _ hcap2).2
          ((VCRow_count E x hx.1 h w _).2 ⟨C', hU, hK, hV, rfl⟩)
    · have hs : VCRow_alg A₀ n h E x = [] := by
        unfold VCRow_alg; rw [if_neg hm]
      rw [hs]
      constructor
      · intro hne
        exfalso
        apply hne
        unfold QAlg.outMin
        simp
      · rintro ⟨C, hC3, hCh⟩
        exfalso
        have := vc_size E w x h hw hx C hC3 hCh
        exact hm (by omega)
  · -- cost
    have hinst := hA (vcN x) (h + 1) (VCRow_F E x) (by omega) (VCRow_F_len E x)
    by_cases hm : vcN x ≤ 2 * h
    · have hs : VCRow_alg A₀ n h E x = VCRow_list A₀ n h E x := by
        unfold VCRow_alg; rw [if_pos hm]
      rw [hs]
      have hcs := RingCSP.SpaceLogW2.qAlg_cost_space_map (vcN x + 1)
        (betaFor 1 (vcN x * (h + 1))) (List.range (min h (vcN x * (h + 1)) + 1))
        (fun a => RingCSP.SpaceLogW.rMapQ (VCRow_g (VCRow_e x)) (A₀ (vcN x) (h + 1) (VCRow_F E x) a))
      have hcost : ((QAlg.cost (vcN x + 1) (betaFor 1 (vcN x * (h + 1)))
          (VCRow_list A₀ n h E x) : ℕ) : ℝ) ≤
          ∑ a ∈ Finset.range (min h (vcN x * (h + 1)) + 1),
            ((gCost (vcN x + 1) (betaFor 1 (vcN x * (h + 1)))
              (A₀ (vcN x) (h + 1) (VCRow_F E x) a) : ℕ) : ℝ) := by
        unfold VCRow_list
        rw [hcs.1]
        simp only [VCRow_gCost_map]
        rw [VCRow_list_sum_range (fun a => gCost (vcN x + 1) (betaFor 1 (vcN x * (h + 1)))
          (A₀ (vcN x) (h + 1) (VCRow_F E x) a))]
        push_cast
        exact le_rfl
      have hsub : ∑ a ∈ Finset.range (min h (vcN x * (h + 1)) + 1),
            ((gCost (vcN x + 1) (betaFor 1 (vcN x * (h + 1)))
              (A₀ (vcN x) (h + 1) (VCRow_F E x) a) : ℕ) : ℝ)
          ≤ ∑ a ∈ Finset.range (vcN x * (h + 1) + 1),
            ((gCost (vcN x + 1) (betaFor 1 (vcN x * (h + 1)))
              (A₀ (vcN x) (h + 1) (VCRow_F E x) a) : ℕ) : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.le_iff_subset.1 (Finset.range_mono (Nat.add_le_add_right (min_le_right _ _) 1)))
          (fun _ _ _ => Nat.cast_nonneg _)
      calc _ ≤ _ := hcost
        _ ≤ _ := hsub
        _ ≤ linBound c' (vcN x) 1 (h + 1) := hinst.2.1
        _ ≤ linBound (16 * c') (h * 2) 1 (h + 1) :=
            VCRow_linBound_mono_n hc'.le (by omega) (h + 1)
        _ ≤ linBound (C₀ * (16 * c')) h 1 (h + 1) := hC₀ (16 * c') (by linarith) h (h + 1)
        _ ≤ linBound (2 * (C₀ * (16 * c'))) h 1 h :=
            VCRow_linBound_W (mul_nonneg hC0nn (by linarith)) h
        _ ≤ linBound (2 * (C₀ * (16 * c')) + (c' * (2:ℝ) ^ c' + c' + 1)) h 1 h :=
            RingCSP.SpaceLogW2.linBound_mono_c (by linarith) h 1 h
    · have hs : VCRow_alg A₀ n h E x = [] := by
        unfold VCRow_alg; rw [if_neg hm]
      rw [hs]
      unfold QAlg.cost
      simp only [List.map_nil, List.sum_nil, Nat.cast_zero]
      exact VCRow_linBound_nonneg _ _ _ _
  · -- space
    have hinst := hA (vcN x) (h + 1) (VCRow_F E x) (by omega) (VCRow_F_len E x)
    by_cases hm : vcN x ≤ 2 * h
    · have hs : VCRow_alg A₀ n h E x = VCRow_list A₀ n h E x := by
        unfold VCRow_alg; rw [if_pos hm]
      rw [hs]
      have hcs := RingCSP.SpaceLogW2.qAlg_cost_space_map (vcN x + 1)
        (betaFor 1 (vcN x * (h + 1))) (List.range (min h (vcN x * (h + 1)) + 1))
        (fun a => RingCSP.SpaceLogW.rMapQ (VCRow_g (VCRow_e x)) (A₀ (vcN x) (h + 1) (VCRow_F E x) a))
      have hsp1 : ((QAlg.space (vcN x + 1) (betaFor 1 (vcN x * (h + 1)))
          (VCRow_list A₀ n h E x) : ℕ) : ℝ) ≤ logSpace c' (vcN x) 1 (h + 1) := by
        unfold VCRow_list
        rw [hcs.2]
        apply VCRow_foldr_max_le _ _ (VCRow_logSpace_nonneg hc'.le _ _ _)
        intro y hy
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hy
        simp only [VCRow_gSpace_map]
        exact hinst.2.2 a (le_trans (Nat.lt_succ_iff.1 (List.mem_range.1 ha)) (min_le_right _ _))
      calc _ ≤ logSpace c' (vcN x) 1 (h + 1) := hsp1
        _ ≤ logSpace (c' * (2:ℝ) ^ c' + c' + 1) h 1 h := VCRow_logSpace_le hc'.le (vcN x) h hm
        _ ≤ logSpace (2 * (C₀ * (16 * c')) + (c' * (2:ℝ) ^ c' + c' + 1)) h 1 h :=
            RingCSP.SpaceLogW2.logSpace_mono_c hcS1 (by linarith) h 1 h
    · have hs : VCRow_alg A₀ n h E x = [] := by
        unfold VCRow_alg; rw [if_neg hm]
      rw [hs]
      unfold QAlg.space
      simp only [List.map_nil, List.foldr_nil, Nat.cast_zero]
      exact VCRow_logSpace_nonneg (by linarith) _ _ _

end RingCSP.SpaceLogW3
