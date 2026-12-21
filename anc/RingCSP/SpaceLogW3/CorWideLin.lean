module

public import RingCSP.SpaceLogW3.W3Defs
public import RingCSP.SpaceLogW3.ProgSum
public import RingCSP.SpaceLogW3.LeafSem
public import RingCSP.SpaceLogW3.WideArith
public import RingCSP.SpaceLogW2.KHitting
public import RingCSP.Group3W.OBinom
public import RingCSP.SpaceLogW.GalBasic

@[expose] public section

namespace RingCSP.SpaceLogW3

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecSpace RingCSPSpecSpace2 RingCSPSpecSpace4 RingCSPSpecWRate RingCSPSpecSpaceLogW
  RingCSPSpecSpaceLogW2 RingCSPSpecSpaceLogW3

/-- `logSpace c n 1 W = c X^c` with `X = n + log₂(nW+2) + 2`. -/
private theorem CorWideLin_logSpace (c : ℝ) (n W : ℕ) :
    logSpace c n 1 W = c * ((n : ℝ) + Real.logb 2 ((n : ℝ) * W + 2) + 2) ^ c := by
  simp [logSpace]

/-- Summing a list of sums over a finset: the sum over `a` and the sum over the list commute. -/
private theorem CorWideLin_sum_swap {ι : Type} (s : Finset ℕ) (L : List ι) (f : ι → ℕ → ℝ) :
    ∑ a ∈ s, (L.map fun G => f G a).sum = (L.map fun G => ∑ a ∈ s, f G a).sum := by
  induction L with
  | nil => simp
  | cons G L ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

/-- The register bound of `progSum`: if every program `P` of `Ps` has `g · rNumRegs P ≤ S`, then
`g (rmax Ps + 1) ≤ S + 2g`. -/
private theorem CorWideLin_rmax {Q : Type} (Ps : List (List (RInstr Q))) (g S : ℝ) (hg : 1 ≤ g)
    (hS : 0 ≤ S) (h : ∀ P ∈ Ps, g * (rNumRegs P : ℝ) ≤ S) :
    g * ((rmax Ps : ℝ) + 1) ≤ S + 2 * g := by
  have hg0 : 0 < g := by linarith
  have hB : rmax Ps ≤ ⌊S / g⌋₊ + 1 := by
    apply rmax_le
    intro P hP
    apply Nat.le_floor
    rw [le_div_iff₀ hg0]
    linarith [h P hP]
  have hBle : ((⌊S / g⌋₊ : ℕ) : ℝ) ≤ S / g := Nat.floor_le (div_nonneg hS hg0.le)
  have hBg : ((⌊S / g⌋₊ : ℕ) : ℝ) * g ≤ S := (le_div_iff₀ hg0).1 hBle
  have hr : (rmax Ps : ℝ) + 1 ≤ ((⌊S / g⌋₊ : ℕ) : ℝ) + 2 := by
    have : (rmax Ps : ℝ) ≤ ((⌊S / g⌋₊ : ℕ) : ℝ) + 1 := by exact_mod_cast hB
    linarith
  have := mul_le_mul_of_nonneg_left hr hg0.le
  nlinarith

/-- Sum over a list of a constant. -/
private theorem CorWideLin_const_sum {ι : Type} (L : List ι) (B : ℝ) :
    (L.map fun _ => B).sum = (L.length : ℝ) * B := by
  simp

/-- `cor:costs` with linear weights (the form used by the rows (S)). -/
theorem corWideLinLogW : CorWideLinLogW := by
  intro k hk A hA δ hδ
  obtain ⟨k₀, -, hk₀⟩ := RingCSP.Group3W.oBinom A (δ / 2) (by linarith)
  obtain ⟨k', hk'₀, hkk', hk'2⟩ : ∃ k' : ℕ, k₀ ≤ k' ∧ k ≤ k' ∧ 2 ≤ k' :=
    ⟨max k₀ k, le_max_left _ _, le_max_right _ _, le_trans hk (le_max_right _ _)⟩
  have hk1 : 1 ≤ k' := by omega
  obtain ⟨c', hc', A', hA'⟩ := RingCSP.SpaceLogW2.tabKMinOnesLogW k' hk'2
  obtain ⟨C₁, hC₁, hS₁⟩ := logSpace_le_exp c' (δ / 8) hc' (by linarith)
  obtain ⟨C₂, hC₂, hS₂⟩ := logSpace_le_exp 2 (δ / 8) (by norm_num) (by linarith)
  obtain ⟨C₃, hC₃, hL₃⟩ := linBound_le_exp c' (δ / 2) hc' (by linarith)
  set c : ℝ := c' + 4 * (C₁ + C₂ + C₃) + 3 with hcdef
  refine ⟨c, by linarith, fun n W F a => progSum ((leafFs k' n F).map fun G => A' n W G a), ?_⟩
  intro n W F hW hF
  -- correctness
  have hcorr : ∀ (w : Fin n → Fin (W + 1)) (f : Polynomial ℤ),
      IsGaloisModulus 2 (betaFor 1 (n * W)) f → ∀ a : ℕ, a ≤ n * W →
        ∃ u : ZMod (2 ^ (n + 1)),
          algebraMap (ZMod (2 ^ (n + 1))) (GalRing 2 (n + 1) f) u =
            rrun (kOracleG w (n + 1) (betaFor 1 (n * W)) f)
              (progSum ((leafFs k' n F).map fun G => A' n W G a)) 0 ∧
          u.val = moCount F w a := by
    intro w f hf a ha
    have : NeZero (2 ^ (n + 1)) := ⟨by positivity⟩
    have hleaf : ∀ G ∈ leafFs k' n F,
        rrun (kOracleG w (n + 1) (betaFor 1 (n * W)) f) (A' n W G a) 0 =
          algebraMap (ZMod (2 ^ (n + 1))) (GalRing 2 (n + 1) f)
            ((moCount G w a : ℕ) : ZMod (2 ^ (n + 1))) := by
      intro G hG
      obtain ⟨hcorrL, -, -⟩ := hA' n W G hW (leafFs_width k' n hk1 F G hG)
      obtain ⟨u, hu1, hu2⟩ := hcorrL w f hf a ha
      rw [← hu1, ← hu2, ZMod.natCast_zmod_val]
    refine ⟨((moCount F w a : ℕ) : ZMod (2 ^ (n + 1))), ?_, ?_⟩
    · have key : ((leafFs k' n F).map fun G => A' n W G a).map
          (fun P => rrun (kOracleG w (n + 1) (betaFor 1 (n * W)) f) P 0) =
          (leafFs k' n F).map fun G => algebraMap (ZMod (2 ^ (n + 1))) (GalRing 2 (n + 1) f)
            ((moCount G w a : ℕ) : ZMod (2 ^ (n + 1))) := by
        rw [List.map_map]
        exact List.map_congr_left (fun G hG => hleaf G hG)
      rw [rrun_progSum, key]
      simp only [map_natCast]
      rw [moCount_leafFs k' n W hk1 F w a, Nat.cast_list_sum, List.map_map]
      rfl
    · rw [ZMod.val_natCast, Nat.mod_eq_of_lt]
      have h1 := moCount_le F w a
      have hpos : 0 < 2 ^ n := by positivity
      rw [pow_succ]
      omega
  -- real quantities
  have hW1 : (1 : ℝ) ≤ W := by exact_mod_cast hW
  have hnW0 : (0 : ℝ) ≤ (n : ℝ) * W := by positivity
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  obtain ⟨Y, hYdef⟩ : ∃ Y : ℝ, Y = (n : ℝ) * W + 2 := ⟨_, rfl⟩
  obtain ⟨X, hXdef⟩ : ∃ X : ℝ, X = (n : ℝ) + Real.logb 2 ((n : ℝ) * W + 2) + 2 := ⟨_, rfl⟩
  have hL0 : 0 ≤ Real.logb 2 ((n : ℝ) * W + 2) :=
    Real.logb_nonneg (by norm_num) (by linarith)
  have hX1 : 1 ≤ X := by rw [hXdef]; linarith
  have hY1 : 1 ≤ Y := by rw [hYdef]; linarith
  have hY0 : 0 < Y := by linarith
  have hlogc : ∀ c0 : ℝ, logSpace c0 n 1 W = c0 * X ^ c0 := by
    intro c0
    rw [CorWideLin_logSpace, hXdef]
  have hS0 : 0 ≤ logSpace c' n 1 W := by
    rw [hlogc c']
    exact mul_nonneg hc'.le (Real.rpow_nonneg (by linarith) _)
  obtain ⟨g, hgdef⟩ : ∃ g : ℝ, g = ((gBits (n + 1) (betaFor 1 (n * W)) : ℕ) : ℝ) + 1 :=
    ⟨_, rfl⟩
  have hg1 : 1 ≤ g := by
    rw [hgdef]
    have : (0 : ℝ) ≤ ((gBits (n + 1) (betaFor 1 (n * W)) : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  have hgX : g ≤ X ^ (2 : ℝ) := by
    have hβ := RingCSP.SpaceLogW.betaFor_le_real 1 (n * W)
    push_cast at hβ
    rw [hgdef, Real.rpow_two, hXdef]
    unfold gBits
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hβ (by linarith : (0:ℝ) ≤ (n:ℝ) + 1)]
  -- leaves: space and the register bound
  have hleafS : ∀ G ∈ leafFs k' n F, ∀ a : ℕ, a ≤ n * W →
      g * (rNumRegs (A' n W G a) : ℝ) ≤ logSpace c' n 1 W := by
    intro G hG a ha
    obtain ⟨-, -, hsp⟩ := hA' n W G hW (leafFs_width k' n hk1 F G hG)
    have h := hsp a ha
    unfold gSpace at h
    rw [hgdef]
    exact_mod_cast h
  have hsumS : ∀ a : ℕ, a ≤ n * W → ∀ P ∈ (leafFs k' n F).map (fun G => A' n W G a),
      g * (rNumRegs P : ℝ) ≤ logSpace c' n 1 W := by
    intro a ha P hP
    obtain ⟨G, hG, rfl⟩ := List.mem_map.1 hP
    exact hleafS G hG a ha
  -- the number of leaves
  have hMR : ((leafFs k' n F).length : ℝ) ≤ (2 : ℝ) ^ ((δ / 2) * (n : ℝ)) := by
    have h1 := leafFs_length k' n hk1 F
    have h2 := hk₀ k' hk'₀ (longCount k' F) n n (le_trans (longCount_mono hkk' F) hF) le_rfl
    have h3 : ((leafFs k' n F).length : ℝ) ≤
        ((∑ j ∈ Finset.range (n / k' + 1), (longCount k' F + n / k').choose j : ℕ) : ℝ) := by
      exact_mod_cast h1
    linarith
  have hE₂1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((δ / 2) * (n : ℝ)) :=
    Real.one_le_rpow (by norm_num) (mul_nonneg (by linarith) hn0)
  -- cost of one `a`
  have hcostA : ∀ a : ℕ, a ≤ n * W →
      ((gCost (n + 1) (betaFor 1 (n * W))
        (progSum ((leafFs k' n F).map fun G => A' n W G a)) : ℕ) : ℝ) ≤
        (((leafFs k' n F).map fun G => ((gCost (n + 1) (betaFor 1 (n * W))
          (A' n W G a) : ℕ) : ℝ)).sum) +
          (((leafFs k' n F).length : ℝ) + 1) * (logSpace c' n 1 W + 2 * g) := by
    intro a ha
    have h1 := gCost_progSum (n + 1) (betaFor 1 (n * W))
      ((leafFs k' n F).map fun G => A' n W G a)
    have h2 := CorWideLin_rmax ((leafFs k' n F).map fun G => A' n W G a) g
      (logSpace c' n 1 W) hg1 hS0 (hsumS a ha)
    have hM1' : (0 : ℝ) ≤ ((leafFs k' n F).length : ℝ) + 1 := by positivity
    have h4 := (Nat.cast_le (α := ℝ)).2 h1
    rw [hgdef] at h2 ⊢
    push_cast [List.map_map, Function.comp_def, List.length_map] at h4 ⊢
    nlinarith [h2, mul_le_mul_of_nonneg_left h2 hM1']
  -- the sum over `a`
  have hcostSum : (∑ a ∈ Finset.range (n * W + 1),
      ((gCost (n + 1) (betaFor 1 (n * W))
        (progSum ((leafFs k' n F).map fun G => A' n W G a)) : ℕ) : ℝ)) ≤
      ((leafFs k' n F).length : ℝ) * linBound c' n 1 W +
        ((n : ℝ) * W + 1) * (((leafFs k' n F).length : ℝ) + 1) * (logSpace c' n 1 W + 2 * g) := by
    have hsw := CorWideLin_sum_swap (Finset.range (n * W + 1)) (leafFs k' n F)
      (fun G a => ((gCost (n + 1) (betaFor 1 (n * W)) (A' n W G a) : ℕ) : ℝ))
    have hle : (∑ a ∈ Finset.range (n * W + 1),
        (((leafFs k' n F).map fun G => ((gCost (n + 1) (betaFor 1 (n * W))
          (A' n W G a) : ℕ) : ℝ)).sum +
          (((leafFs k' n F).length : ℝ) + 1) * (logSpace c' n 1 W + 2 * g))) =
        (((leafFs k' n F).map fun G => ∑ a ∈ Finset.range (n * W + 1),
          ((gCost (n + 1) (betaFor 1 (n * W)) (A' n W G a) : ℕ) : ℝ)).sum) +
          ((n * W + 1 : ℕ) : ℝ) * (((leafFs k' n F).length : ℝ) + 1) *
            (logSpace c' n 1 W + 2 * g) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← hsw]
      push_cast
      ring
    have hsum2 : ((leafFs k' n F).map fun G => ∑ a ∈ Finset.range (n * W + 1),
          ((gCost (n + 1) (betaFor 1 (n * W)) (A' n W G a) : ℕ) : ℝ)).sum ≤
        ((leafFs k' n F).map fun _ => linBound c' n 1 W).sum :=
      List.sum_le_sum fun G hG => (hA' n W G hW (leafFs_width k' n hk1 F G hG)).2.1
    rw [CorWideLin_const_sum] at hsum2
    calc _ ≤ ∑ a ∈ Finset.range (n * W + 1),
          (((leafFs k' n F).map fun G => ((gCost (n + 1) (betaFor 1 (n * W))
          (A' n W G a) : ℕ) : ℝ)).sum +
          (((leafFs k' n F).length : ℝ) + 1) * (logSpace c' n 1 W + 2 * g)) :=
        Finset.sum_le_sum fun a ha => hcostA a (Nat.lt_succ_iff.1 (Finset.mem_range.1 ha))
      _ = _ := hle
      _ ≤ _ := by
        push_cast at hsum2 ⊢
        nlinarith [hsum2]
  obtain ⟨E₂, hE₂⟩ : ∃ E₂ : ℝ, E₂ = (2 : ℝ) ^ ((δ / 2) * (n : ℝ)) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = (2 : ℝ) ^ ((δ / 8) * (n : ℝ)) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = (2 : ℝ) ^ (δ * (n : ℝ)) := ⟨_, rfl⟩
  have hE₂0 : 0 < E₂ := by rw [hE₂]; positivity
  have hE0 : 0 < E := by rw [hE]; positivity
  have hT0 : 0 < T := by rw [hT]; positivity
  have hEE : E₂ * E ≤ T := by
    rw [hE₂, hE, hT, ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith [mul_nonneg hδ.le hn0])
  have hE₂E₂ : E₂ * E₂ = T := by
    rw [hE₂, hT, ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    congr 1
    ring
  rw [← hE₂] at hMR
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = Y ^ (c - 1) := ⟨_, rfl⟩
  have hQR : Y ^ c = R * Y := by
    have h := Real.rpow_add_one hY0.ne' (c - 1)
    rw [show c - 1 + 1 = c by ring] at h
    rw [h, hR]
  have hYc1 : ∀ e : ℝ, e ≤ c - 1 → Y ^ e ≤ R := fun e he => by
    rw [hR]; exact Real.rpow_le_rpow_of_exponent_le hY1 he
  have hYc' : Y ^ c' ≤ Y ^ c := Real.rpow_le_rpow_of_exponent_le hY1 (by linarith)
  have hQ0 : 0 ≤ Y ^ c := Real.rpow_nonneg hY0.le _
  have hlinB : linBound c' n 1 W ≤ C₃ * E₂ * Y ^ c' := by
    have h := hL₃ n W hW
    rw [← hE₂, ← hYdef] at h
    exact h
  have hlin0 : 0 ≤ linBound c' n 1 W := by unfold linBound; positivity
  have hS1B : logSpace c' n 1 W ≤ C₁ * E * R := by
    have h := hS₁ n W hW
    rw [← hE, ← hYdef] at h
    have h' := mul_le_mul_of_nonneg_left (hYc1 C₁ (by linarith)) (mul_nonneg hC₁.le hE0.le)
    linarith
  have hS2B : 2 * g ≤ C₂ * E * R := by
    have h2 := hS₂ n W hW
    rw [← hE, ← hYdef] at h2
    have hYC := mul_le_mul_of_nonneg_left (hYc1 C₂ (by linarith)) (mul_nonneg hC₂.le hE0.le)
    have hg2 : 2 * g ≤ logSpace 2 n 1 W := by
      rw [hlogc 2]
      linarith [hgX]
    linarith
  have hSg : logSpace c' n 1 W + 2 * g ≤ (C₁ + C₂) * E * R := by linarith
  have hA : ((leafFs k' n F).length : ℝ) * linBound c' n 1 W ≤ C₃ * T * Y ^ c := by
    calc ((leafFs k' n F).length : ℝ) * linBound c' n 1 W ≤ E₂ * (C₃ * E₂ * Y ^ c') :=
          mul_le_mul hMR hlinB hlin0 hE₂0.le
      _ = C₃ * (E₂ * E₂) * Y ^ c' := by ring
      _ = C₃ * T * Y ^ c' := by rw [hE₂E₂]
      _ ≤ C₃ * T * Y ^ c := mul_le_mul_of_nonneg_left hYc' (mul_nonneg hC₃.le hT0.le)
  have hB : ((n : ℝ) * W + 1) * (((leafFs k' n F).length : ℝ) + 1) *
      (logSpace c' n 1 W + 2 * g) ≤ 2 * (C₁ + C₂) * T * Y ^ c := by
    have hnW1 : (n : ℝ) * W + 1 ≤ Y := by rw [hYdef]; linarith
    have hM2 : ((leafFs k' n F).length : ℝ) + 1 ≤ 2 * E₂ := by linarith
    have hSg0 : 0 ≤ logSpace c' n 1 W + 2 * g := by linarith
    have hstep1 : ((n : ℝ) * W + 1) * (((leafFs k' n F).length : ℝ) + 1) *
        (logSpace c' n 1 W + 2 * g) ≤ Y * (2 * E₂) * ((C₁ + C₂) * E * R) :=
      mul_le_mul (mul_le_mul hnW1 hM2 (by positivity) hY0.le) hSg hSg0
        (mul_nonneg hY0.le (by linarith))
    have hstep2 : Y * (2 * E₂) * ((C₁ + C₂) * E * R) = 2 * (C₁ + C₂) * (E₂ * E) * (R * Y) := by
      ring
    have h0 : 0 ≤ 2 * (C₁ + C₂) * Y ^ c := mul_nonneg (by linarith) hQ0
    have hstep3 : 2 * (C₁ + C₂) * (E₂ * E) * (R * Y) ≤ 2 * (C₁ + C₂) * T * Y ^ c := by
      rw [← hQR]
      calc 2 * (C₁ + C₂) * (E₂ * E) * Y ^ c = (2 * (C₁ + C₂) * Y ^ c) * (E₂ * E) := by ring
        _ ≤ (2 * (C₁ + C₂) * Y ^ c) * T := mul_le_mul_of_nonneg_left hEE h0
        _ = 2 * (C₁ + C₂) * T * Y ^ c := by ring
    exact le_trans hstep1 (le_trans (le_of_eq hstep2) hstep3)
  have hTot : ((leafFs k' n F).length : ℝ) * linBound c' n 1 W +
      ((n : ℝ) * W + 1) * (((leafFs k' n F).length : ℝ) + 1) * (logSpace c' n 1 W + 2 * g)
        ≤ c * T * Y ^ c := by
    have hcT : 0 ≤ (c - C₃ - 2 * C₁ - 2 * C₂) * (T * Y ^ c) :=
      mul_nonneg (by linarith) (mul_nonneg hT0.le hQ0)
    linarith [hA, hB, hcT]
  have hcost : (∑ a ∈ Finset.range (n * W + 1),
      ((gCost (n + 1) (betaFor 1 (n * W))
        (progSum ((leafFs k' n F).map fun G => A' n W G a)) : ℕ) : ℝ)) ≤
      RingCSPSpecSpaceLogW3.sBound c δ n W := by
    unfold RingCSPSpecSpaceLogW3.sBound
    rw [← hT, ← hYdef]
    exact le_trans hcostSum hTot
  have hspace : ∀ a : ℕ, a ≤ n * W →
      ((gSpace (n + 1) (betaFor 1 (n * W))
        (progSum ((leafFs k' n F).map fun G => A' n W G a)) : ℕ) : ℝ) ≤
        logSpace c n 1 W := by
    intro a ha
    have h1 : ((gSpace (n + 1) (betaFor 1 (n * W))
        (progSum ((leafFs k' n F).map fun G => A' n W G a)) : ℕ) : ℝ) =
        g * (rNumRegs (progSum ((leafFs k' n F).map fun G => A' n W G a)) : ℝ) := by
      unfold gSpace
      rw [hgdef]
      push_cast
      ring
    have h2 : (rNumRegs (progSum ((leafFs k' n F).map fun G => A' n W G a)) : ℝ) ≤
        (rmax ((leafFs k' n F).map fun G => A' n W G a) : ℝ) + 2 := by
      exact_mod_cast rNumRegs_progSum _
    have h3 := CorWideLin_rmax ((leafFs k' n F).map fun G => A' n W G a) g
      (logSpace c' n 1 W) hg1 hS0 (hsumS a ha)
    have h5 := mul_le_mul_of_nonneg_left h2 (by linarith : (0:ℝ) ≤ g)
    rw [h1, hlogc c]
    rw [hlogc c'] at h3
    have hXc' : X ^ c' ≤ X ^ c := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    have hX2c : X ^ (2:ℝ) ≤ X ^ c := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    have hXc0 : 0 ≤ X ^ c := Real.rpow_nonneg (by linarith) _
    have hA3 : c' * X ^ c' ≤ c' * X ^ c := mul_le_mul_of_nonneg_left hXc' hc'.le
    have hC3 : (c' + 3) * X ^ c ≤ c * X ^ c := mul_le_mul_of_nonneg_right (by linarith) hXc0
    linarith [hA3, hC3, hgX, hX2c, h5, h3]
  exact ⟨hcorr, hcost, hspace⟩

end RingCSP.SpaceLogW3
