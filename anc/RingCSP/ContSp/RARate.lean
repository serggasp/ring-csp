module

public import RingCSP.ContSp.RAValue
public import RingCSP.Cont.ELarge
public import RingCSP.Cont.EShape

@[expose] public section

namespace RingCSP.ContSp

open RingCSPSpec RingCSPSpecUniform RingCSP.Cont RingCSP.Front RingCSP.Main RingCSP.Unif Groundwork

private theorem RAS3_width_nonneg (S : Shape) (x : Fin S.n) : 0 ≤ S.width x := by
  unfold Shape.width
  exact Real.logb_nonneg one_lt_two (by exact_mod_cast S.dom_pos x)

private theorem RAS3_cwidth_nonneg (S : Shape) (j : Fin S.m) : 0 ≤ S.cwidth j := by
  unfold Shape.cwidth
  exact Finset.sum_nonneg fun x _ => RAS3_width_nonneg S x

private theorem RAS3_total_nonneg (S : Shape) : 0 ≤ S.totalWidth := by
  unfold Shape.totalWidth
  exact Finset.sum_nonneg fun j _ => RAS3_cwidth_nonneg S j

private theorem RAS3_max_pos (S : Shape) (hS : S.Reduced) : 0 < S.maxWidth := by
  obtain ⟨hm, hne, hdom, -⟩ := hS
  let j : Fin S.m := ⟨0, hm⟩
  obtain ⟨x, hx⟩ := hne j
  have hw : 0 < S.width x := by
    unfold Shape.width
    exact Real.logb_pos one_lt_two (by exact_mod_cast (hdom x : 2 ≤ S.dom x))
  have h1 : S.width x ≤ S.cwidth j := by
    unfold Shape.cwidth
    exact Finset.single_le_sum (fun y _ => RAS3_width_nonneg S y) hx
  have h2 : S.cwidth j ≤ S.maxWidth := by
    unfold Shape.maxWidth
    exact le_ciSup (Finite.bddAbove_range _) j
  linarith

/-- `log₂ t ≤ t² - 1` for `t ≥ 1`. -/
private theorem RAS3_logb_le (t : ℝ) (ht : 1 ≤ t) : Real.logb 2 t ≤ t ^ 2 - 1 := by
  have h1 : Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have h2 : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have h3 : 0 ≤ Real.log t := Real.log_nonneg ht
  unfold Real.logb
  rw [div_le_iff₀ (by linarith)]
  have h4 : 0 ≤ t ^ 2 - 1 := by nlinarith
  have h5 : (t ^ 2 - 1) * (1 / 2) ≤ (t ^ 2 - 1) * Real.log 2 :=
    mul_le_mul_of_nonneg_left h2.le h4
  nlinarith

/-- **Monotonicity** of `x ↦ x / √log₂(2 + x/B)` on `x ≥ 0`. -/
private theorem RAS3_mono (L X B : ℝ) (hB : 0 < B) (hL : 0 ≤ L) (hLX : L ≤ X) :
    L / Real.sqrt (Real.logb 2 (2 + L / B)) ≤ X / Real.sqrt (Real.logb 2 (2 + X / B)) := by
  have hX : 0 ≤ X := hL.trans hLX
  have hge : ∀ y : ℝ, 0 ≤ y → 1 ≤ Real.logb 2 (2 + y / B) := fun y hy => by
    rw [Real.le_logb_iff_rpow_le one_lt_two (by positivity), Real.rpow_one]
    have : 0 ≤ y / B := div_nonneg hy hB.le
    linarith
  set a := Real.logb 2 (2 + L / B) with ha_def
  set b := Real.logb 2 (2 + X / B) with hb_def
  have ha : 1 ≤ a := hge L hL
  have hb : 1 ≤ b := hge X hX
  rcases hL.eq_or_lt with h0 | hLpos
  · rw [← h0, zero_div]; positivity
  have hXpos : 0 < X := lt_of_lt_of_le hLpos hLX
  -- `b ≤ a + log₂(X/L)`
  have ht : 1 ≤ X / L := by rw [le_div_iff₀ hLpos]; linarith
  have hba : b ≤ a + Real.logb 2 (X / L) := by
    rw [ha_def, hb_def, ← Real.logb_mul (by positivity) (by positivity)]
    apply Real.logb_le_logb_of_le one_lt_two (by positivity)
    have e : (2 + L / B) * (X / L) = 2 * (X / L) + X / B := by
      field_simp
    rw [e]; linarith
  have hlog := RAS3_logb_le (X / L) ht
  -- `L² b ≤ X² a`
  have key : L ^ 2 * b ≤ X ^ 2 * a := by
    have e1 : L ^ 2 * Real.logb 2 (X / L) ≤ L ^ 2 * ((X / L) ^ 2 - 1) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    have e2 : L ^ 2 * ((X / L) ^ 2 - 1) = X ^ 2 - L ^ 2 := by
      field_simp
    have e3 : L ^ 2 * b ≤ L ^ 2 * (a + Real.logb 2 (X / L)) :=
      mul_le_mul_of_nonneg_left hba (by positivity)
    have e4 : 0 ≤ X ^ 2 - L ^ 2 := by nlinarith
    nlinarith
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.2 (by linarith)
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.2 (by linarith)
  rw [div_le_div_iff₀ hsa hsb]
  have l1 : L * Real.sqrt b = Real.sqrt (L ^ 2 * b) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hL]
  have l2 : X * Real.sqrt a = Real.sqrt (X ^ 2 * a) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hX]
  rw [l1, l2]
  exact Real.sqrt_le_sqrt key

/-- The exponent bound. -/
private theorem RAS3_expo (c : ℝ) (hc : 0 < c) (k m L B : ℝ) (hm : 0 ≤ m) (hB0 : 0 < B)
    (hBk : B ≤ k) (hL : 0 ≤ L) (hLX : L ≤ k * m) :
    c * L / Real.sqrt (Real.logb 2 (2 + L / B)) ≤
      c * k * m / Real.sqrt (Real.logb 2 (2 + m)) := by
  have _hk : 0 < k := lt_of_lt_of_le hB0 hBk
  have h1 := RAS3_mono L (k * m) B hB0 hL hLX
  have hX : 0 ≤ k * m := by positivity
  have hmB : m ≤ k * m / B := by
    rw [le_div_iff₀ hB0]; nlinarith
  have hs1 : 1 ≤ Real.sqrt (Real.logb 2 (2 + m)) := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    apply Real.sqrt_le_sqrt
    rw [Real.le_logb_iff_rpow_le one_lt_two (by linarith), Real.rpow_one]; linarith
  have hs2 : Real.sqrt (Real.logb 2 (2 + m)) ≤ Real.sqrt (Real.logb 2 (2 + k * m / B)) := by
    apply Real.sqrt_le_sqrt
    exact Real.logb_le_logb_of_le one_lt_two (by linarith) (by linarith)
  have h2 : k * m / Real.sqrt (Real.logb 2 (2 + k * m / B)) ≤
      k * m / Real.sqrt (Real.logb 2 (2 + m)) :=
    div_le_div_of_nonneg_left hX (by linarith) hs2
  rw [mul_div_assoc, mul_assoc, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (h1.trans h2) hc.le

/-- The constraint widths of the instance are `≤ k`. -/
private theorem RAS3_clause (k : ℕ) (F : RingCSPSpec.Formula) (hF : IsKCNF k F) :
    ∀ cl ∈ ren F, cl.length ≤ k := by
  intro cl hcl
  unfold ren at hcl
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 (List.mem_dedup.1 hcl)
  rw [List.length_map]; exact hF c hc

private theorem RAS3_bCw (k : ℕ) (F : RingCSPSpec.Formula) (hF : IsKCNF k F) (j : ℕ) :
    bCw (raBF F) j ≤ k := by
  have h := bCw_le (raBF F) j 1 (fun x _ => by
    simp only [BCsp.domAt, BCsp.dom, raBF, raB]
    rw [List.getD_eq_getElem?_getD]
    cases hx : ((List.map (fun _ => 2) (List.replicate (nVars F) ())))[x]? with
    | none => simp
    | some v =>
      have := List.mem_of_getElem? hx
      simp at this; rw [this.2]; simp)
  have hlen : ((raBF F).scope j).length ≤ k := by
    simp only [BCsp.scope, BCsp.sc, raBF, raB]
    rw [List.getD_eq_getElem?_getD]
    cases hx : ((ren F).map raScope)[j]? with
    | none => simp
    | some v =>
      obtain ⟨cl, hcl, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? hx)
      simp only [Option.getD_some, raScope]
      exact ((List.dedup_sublist _).length_le.trans (by simp)).trans (RAS3_clause k F hF cl hcl)
  have : (((raBF F).scope j).length : ℝ) ≤ k := by exact_mod_cast hlen
  push_cast at h; linarith

/-- The total width of the instance is `≤ k |F|`. -/
private theorem RAS3_bTw (k : ℕ) (F : RingCSPSpec.Formula) (hF : IsKCNF k F) :
    bTw (raBF F) ≤ k * F.length := by
  unfold bTw
  have h := List.sum_le_length_nsmul ((List.range (raBF F).m).map (bCw (raBF F))) (k : ℝ)
    (fun y hy => by
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hy
      exact RAS3_bCw k F hF j)
  have hm : (raBF F).m ≤ F.length := by
    simp only [BCsp.m, BCsp.sc, raBF, raB, List.length_map]
    unfold ren
    exact (List.dedup_sublist _).length_le.trans (by simp)
  have hm' : ((raBF F).m : ℝ) ≤ F.length := by exact_mod_cast hm
  simp only [List.length_map, List.length_range, nsmul_eq_mul] at h
  nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

/-- **RA-S3.** The engine measure on a `k`-CNF is at most `1 + 2^{c k m / √log₂(2 + m)}`. -/
theorem raLam_le (c : ℝ) (hc : 0 < c) (k : ℕ) (hk : 1 ≤ k) (F : RingCSPSpec.Formula)
    (hF : IsKCNF k F) :
    (engLam c RingCSP.ContSp.raEv (raBF F) : ℝ) ≤
      1 + (2 : ℝ) ^ (c * k * F.length / Real.sqrt (Real.logb 2 (2 + F.length))) := by
  have hpos : 0 < (2 : ℝ) ^ (c * k * F.length / Real.sqrt (Real.logb 2 (2 + F.length))) :=
    Real.rpow_pos_of_pos (by norm_num) _
  unfold engLam
  split
  · push_cast; linarith
  · rename_i p h
    have hb := raB_wf F
    obtain ⟨hred, -⟩ := redShape_reduced raEv (raBF F) hb p h
    obtain ⟨hw1, hw2⟩ := redShape_widths raEv (raBF F) hb p h
    have hBk : (redShape p).maxWidth ≤ k := by
      have : Nonempty (Fin (redShape p).m) := ⟨⟨0, hred.1⟩⟩
      unfold Shape.maxWidth
      exact ciSup_le (hw2 k fun j _ => RAS3_bCw k F hF j)
    have hE := RAS3_expo c hc k F.length (redShape p).totalWidth (redShape p).maxWidth
      (by positivity) (RAS3_max_pos _ hred) hBk (RAS3_total_nonneg _)
      (hw1.trans (RAS3_bTw k F hF))
    have hT : TsqU c (redShape p) ≤
        (2 : ℝ) ^ (c * k * F.length / Real.sqrt (Real.logb 2 (2 + F.length))) := by
      unfold TsqU
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hE
    have hTpos : 0 ≤ TsqU c (redShape p) := by unfold TsqU; positivity
    have := Nat.ceil_lt_add_one hTpos
    linarith

end RingCSP.ContSp
