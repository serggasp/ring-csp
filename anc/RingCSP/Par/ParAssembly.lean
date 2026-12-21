module

public import RingCSP.Par.Isolation
public import RingCSP.Par.DecodeEq
public import RingCSP.Par.Routes
public import RingCSP.Par.RShapeWidth
public import RingCSP.Par.RateS
public import RingCSP.Par.CostLemmas

@[expose] public section

namespace RingCSP.Par

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecWRate RingCSPSpecParity

private lemma two_rpow_mono {C C' r : ℝ} (hr : 0 ≤ r) (hC : 0 ≤ C) (hCC : C ≤ C') :
    C * (2 : ℝ) ^ (C * r) ≤ C' * (2 : ℝ) ^ (C' * r) := by
  have h2 : (2 : ℝ) ^ (C * r) ≤ (2 : ℝ) ^ (C' * r) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_right hCC hr)
  exact mul_le_mul hCC h2 (by positivity) (hC.trans hCC)

private lemma cost_shape (C : ℝ) (hC : 0 < C) : ∃ c : ℝ, 0 < c ∧ ∀ (n W : ℕ) (r len : ℝ),
    rateS n ≤ r → len ≤ ((pre n).length : ℝ) + C * (2 : ℝ) ^ (C * r) →
    ((Dp n W : ℝ) + 1) ^ 2 * (len + 1) ≤ tBound c r W := by
  obtain ⟨C9, hC9, h9⟩ := poly_le_rateS 9
  refine ⟨max (max (16 * (6 + C) * C9) (C9 + C)) 2, by positivity, ?_⟩
  intro n W r len hr hlen
  set c := max (max (16 * (6 + C) * C9) (C9 + C)) 2 with hc
  have hc1 : 16 * (6 + C) * C9 ≤ c := le_trans (le_max_left _ _) (le_max_left _ _)
  have hc2 : C9 + C ≤ c := le_trans (le_max_right _ _) (le_max_left _ _)
  have hc3 : (2 : ℝ) ≤ c := le_max_right _ _
  have hr0 : 0 ≤ r := (rateS_nonneg n).trans hr
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
  have hW1 : (1 : ℝ) ≤ (W : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) W; linarith
  have hpre : ((pre n).length : ℝ) + 1 ≤ 6 * ((n : ℝ) + 1) ^ 3 := by
    rw [length_pre]; unfold Bp; push_cast; nlinarith [sq_nonneg (n : ℝ), mul_nonneg hn0 (sq_nonneg (n : ℝ))]
  have hE : (1 : ℝ) ≤ (2 : ℝ) ^ (C * r) := Real.one_le_rpow (by norm_num) (by positivity)
  have p3 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 3 := one_le_pow₀ hn1
  have hX : len + 1 ≤ (6 + C) * ((n : ℝ) + 1) ^ 3 * (2 : ℝ) ^ (C * r) := by
    have a1 : 6 * ((n : ℝ) + 1) ^ 3 ≤ 6 * ((n : ℝ) + 1) ^ 3 * (2 : ℝ) ^ (C * r) := by
      nlinarith
    have a2 : C * (2 : ℝ) ^ (C * r) ≤ C * ((n : ℝ) + 1) ^ 3 * (2 : ℝ) ^ (C * r) := by
      have : 0 ≤ C * (2 : ℝ) ^ (C * r) := by positivity
      nlinarith
    nlinarith
  have hD : ((Dp n W : ℝ) + 1) ^ 2 ≤ 16 * ((n : ℝ) + 1) ^ 6 * ((W : ℝ) + 1) ^ 2 := by
    have h := Dp_succ_le n W
    have h0 : (0 : ℝ) ≤ (Dp n W : ℝ) + 1 := by positivity
    calc ((Dp n W : ℝ) + 1) ^ 2 ≤ (4 * ((n : ℝ) + 1) ^ 3 * ((W : ℝ) + 1)) ^ 2 :=
          pow_le_pow_left₀ h0 h 2
      _ = 16 * ((n : ℝ) + 1) ^ 6 * ((W : ℝ) + 1) ^ 2 := by ring
  have h9n := h9 n
  have hS : (2 : ℝ) ^ (C9 * rateS n) ≤ (2 : ℝ) ^ (C9 * r) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_left hr hC9.le)
  have hWc : ((W : ℝ) + 1) ^ 2 ≤ ((W : ℝ) + 1) ^ c := by
    have := Real.rpow_le_rpow_of_exponent_le hW1 hc3
    simpa using this
  have hEc : (2 : ℝ) ^ ((C9 + C) * r) ≤ (2 : ℝ) ^ (c * r) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_right hc2 hr0)
  unfold tBound
  calc ((Dp n W : ℝ) + 1) ^ 2 * (len + 1)
      ≤ ((Dp n W : ℝ) + 1) ^ 2 * ((6 + C) * ((n : ℝ) + 1) ^ 3 * (2 : ℝ) ^ (C * r)) :=
        mul_le_mul_of_nonneg_left hX (sq_nonneg _)
    _ ≤ 16 * ((n : ℝ) + 1) ^ 6 * ((W : ℝ) + 1) ^ 2 *
          ((6 + C) * ((n : ℝ) + 1) ^ 3 * (2 : ℝ) ^ (C * r)) :=
        mul_le_mul_of_nonneg_right hD (by positivity)
    _ = 16 * (6 + C) * ((n : ℝ) + 1) ^ 9 * (2 : ℝ) ^ (C * r) * ((W : ℝ) + 1) ^ 2 := by ring
    _ ≤ 16 * (6 + C) * (C9 * (2 : ℝ) ^ (C9 * r)) * (2 : ℝ) ^ (C * r) * ((W : ℝ) + 1) ^ 2 := by
        gcongr
        exact h9n.trans (mul_le_mul_of_nonneg_left hS hC9.le)
    _ = 16 * (6 + C) * C9 * (2 : ℝ) ^ ((C9 + C) * r) * ((W : ℝ) + 1) ^ 2 := by
        rw [add_mul, Real.rpow_add (by norm_num)]; ring
    _ ≤ c * (2 : ℝ) ^ (c * r) * ((W : ℝ) + 1) ^ c := by
        gcongr

theorem corParityIsolation_of (hW : ThmWeightedRate) (hS : ThmRcspSqrt) : CorParityIsolation := by
  intro k b hk hb
  obtain ⟨cW, hcW, AW, hAW⟩ := hW k hk
  obtain ⟨cS, hcS, AS, hAS⟩ := hS
  obtain ⟨Cw, hCw, hrw⟩ := rate_wr b cW hcW
  obtain ⟨c1, hc1, hcost1⟩ := cost_shape Cw hCw
  have hWR : ∀ {n : ℕ} (I : PInst n), I.IsKCNF k →
      WRComputesWithin AW (toWR I) 1 (wrBound cW (toWR I).size 1 + 2 * (toWR I).m) := by
    intro n I hI
    refine hAW (toWR I) 1 le_rfl hI ?_
    intro v
    simp [toWR]
    omega
  have hlenWR : ∀ {n : ℕ} (I : PInst n), I.IsKCNF k → I.N ≤ b * n →
      ((progWR AW I).length : ℝ) ≤ ((pre n).length : ℝ) + Cw * (2 : ℝ) ^ (Cw * rateLL n) := by
    intro n I hI hN
    rw [length_progWR]
    push_cast
    have h1 := (hWR I hI).1
    have hsize : (toWR I).size ≤ (b + 1) * n := by
      simp [WRInst.size, WRInst.totalWidth, toWR]
      change I.N + (Finset.univ : Finset (Fin n)).card ≤ _
      rw [Finset.card_fin]
      nlinarith
    have h2 := hrw n _ hsize
    have hm : (toWR I).m = n := rfl
    rw [hm] at h1
    linarith
  have hpre1 : ∀ (n : ℕ) (C r : ℝ), 0 < C → (1 : ℝ) ≤ ((pre n).length : ℝ) + C * (2 : ℝ) ^ (C * r) := by
    intro n C r hC
    rw [length_pre]
    push_cast
    have : 0 ≤ C * (2 : ℝ) ^ (C * r) := by positivity
    have : (0 : ℝ) ≤ (n : ℝ) * ((Bp n : ℝ) + 2) := by positivity
    linarith
  have hA0 : ∀ {n W : ℕ} (I : PInst n), [] ∈ I.F →
      parAlg AW AS n W I = [⟨Dp n W, Bp n, [.zero]⟩] := by
    intro n W I hne
    unfold parAlg
    simp [hne]
  have hval : ∀ {n W : ℕ} (I : PInst n) (w : Fin n → ℕ) (ω : Fin n → Fin (2 * n)),
      I.IsKCNF k → [] ∉ I.F →
      (parAlg AW AS n W I).output w ω = WithTop.map (fun i => i / Bp n)
        (ordT (∑ X : Finset (Fin n), (I.extCount X : PRing (Dp n W)) *
          tT (Dp n W) ^ eSum (eExp n w ω) X)) := by
    intro n W I w ω hI hne
    unfold parAlg
    simp only [hne, ite_false]
    split_ifs with h
    · rw [PAlg.output_singleton]
      unfold PProg.result
      dsimp only
      rw [progS_last AS I _ w ω (hAS (rShape I) h.1).2]
    · rw [PAlg.output_singleton]
      unfold PProg.result
      dsimp only
      rw [progWR_last AW I _ w ω (hWR I hI).2]
  refine ⟨c1, hc1, parAlg AW AS, ?_, ?_⟩
  · intro n W I 𝓕 w hI hN hw h𝓕
    by_cases hne : [] ∈ I.F
    · have hcnt : ∀ X, I.extCount X = 0 := by
        intro X
        unfold PInst.extCount
        simp only [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro φ _ hφ
        obtain ⟨l, hl, _⟩ := hφ.2 [] hne
        simp at hl
      have h𝓕e : 𝓕 = ∅ := by
        ext X
        simp [← h𝓕, hcnt]
      have hws : wStar 𝓕 w = ⊤ := by
        subst h𝓕e
        simp [wStar]
      have hout : ∀ ω, (parAlg AW AS n W I).output w ω = ⊤ := by
        intro ω
        rw [hA0 I hne, PAlg.output_singleton, result_zero_prog]
      refine ⟨fun ω => by rw [hws, hout ω], ?_, fun ω => ?_⟩
      · rw [prob_of_forall (fun ω => (hout ω).trans hws.symm)]
        norm_num
      · rw [hA0 I hne, PAlg.cost_singleton]
        refine (PProg.cost_le _ w ω).trans ?_
        refine hcost1 n W (rateLL n) _ (rateS_le_rateLL n) ?_
        simpa using hpre1 n Cw (rateLL n) hCw
    · have hge : ∀ ω, wStar 𝓕 w ≤ (parAlg AW AS n W I).output w ω := by
        intro ω
        rw [hval I w ω hI hne]
        exact decode_ge I 𝓕 h𝓕 w hw ω
      refine ⟨hge, ?_, fun ω => ?_⟩
      · rcases 𝓕.eq_empty_or_nonempty with h0 | hne𝓕
        · have hws : wStar 𝓕 w = ⊤ := by
            subst h0
            simp [wStar]
          rw [prob_of_forall (fun ω => le_antisymm (by rw [hws]; exact le_top)
            (hge ω))]
          norm_num
        · obtain ⟨X, hX, hXeq⟩ := Finset.exists_mem_eq_inf 𝓕 hne𝓕
            (fun X => ((wsum w X : ℕ) : WithTop ℕ))
          have hmin : (minFam 𝓕 w).Nonempty := by
            refine ⟨X, ?_⟩
            simp [minFam, hX, wStar, hXeq]
          refine (prob_isoUnique _ hmin).trans (prob_mono fun ω hiso => ?_)
          rw [hval I w ω hI hne]
          exact decode_eq I 𝓕 h𝓕 w hw ω hiso
      · unfold parAlg
        simp only [hne, ite_false]
        split_ifs with h
        · rw [PAlg.cost_singleton]
          refine (PProg.cost_le _ w ω).trans ?_
          refine hcost1 n W (rateLL n) _ (rateS_le_rateLL n) ?_
          have := h.2
          have h' : ((progS AS I).length : ℝ) ≤ (progWR AW I).length := by
            exact_mod_cast this.le
          exact h'.trans (hlenWR I hI hN)
        · rw [PAlg.cost_singleton]
          refine (PProg.cost_le _ w ω).trans ?_
          exact hcost1 n W (rateLL n) _ (rateS_le_rateLL n) (hlenWR I hI hN)
  · intro b'
    obtain ⟨Cs, hCs, hrs⟩ := rate_sqrt (k * b' + 1 + b) k (by omega) cS hcS
    obtain ⟨c2, hc2, hcost2⟩ := cost_shape (Cw + Cs) (by positivity)
    refine ⟨c2, hc2, ?_⟩
    intro n W I w ω hI hN hw hF
    have hr0 := rateS_nonneg n
    have hmonoW : Cw * (2 : ℝ) ^ (Cw * rateS n) ≤ (Cw + Cs) * (2 : ℝ) ^ ((Cw + Cs) * rateS n) :=
      two_rpow_mono hr0 hCw.le (by linarith)
    have hmonoS : Cs * (2 : ℝ) ^ (Cs * rateS n) ≤ (Cw + Cs) * (2 : ℝ) ^ ((Cw + Cs) * rateS n) :=
      two_rpow_mono hr0 hCs.le (by linarith)
    have hlenS : [] ∉ I.F → (rShape I).Reduced →
        ((progS AS I).length : ℝ) ≤ ((pre n).length : ℝ) + Cs * (2 : ℝ) ^ (Cs * rateS n) := by
      intro hne hred
      rw [length_progS]
      push_cast
      have h1 := (hAS (rShape I) hred).1
      have hN0 : 0 < I.N := by
        obtain ⟨hm, hsc, -, -⟩ := hred
        obtain ⟨x, -⟩ := hsc ⟨0, hm⟩
        exact Fin.pos x
      have hB := rShape_maxWidth_pos I hne hN0
      have hBk := rShape_maxWidth_le I k hI (by omega)
      have hL1 := rShape_totalWidth_ge I
      have hL2 := rShape_totalWidth_le I k hI
      have hLa : (rShape I).totalWidth ≤ ((k * b' + 1 + b : ℕ) : ℝ) * n := by
        refine hL2.trans ?_
        have hF' : (I.F.length : ℝ) ≤ (b' : ℝ) * n := by exact_mod_cast hF
        have hN' : (I.N : ℝ) ≤ (b : ℝ) * n := by exact_mod_cast hN
        have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        push_cast
        nlinarith
      have := hrs n _ _ hL1 hLa hB hBk
      linarith
    by_cases hne : [] ∈ I.F
    · rw [hA0 I hne, PAlg.cost_singleton]
      refine (PProg.cost_le _ w ω).trans ?_
      refine hcost2 n W (rateS n) _ le_rfl ?_
      simpa using hpre1 n (Cw + Cs) (rateS n) (by positivity)
    · unfold parAlg
      simp only [hne, ite_false]
      split_ifs with h
      · rw [PAlg.cost_singleton]
        refine (PProg.cost_le _ w ω).trans ?_
        refine hcost2 n W (rateS n) _ le_rfl ?_
        have := hlenS hne h.1
        dsimp only
        linarith
      · rw [PAlg.cost_singleton]
        refine (PProg.cost_le _ w ω).trans ?_
        refine hcost2 n W (rateS n) _ le_rfl ?_
        dsimp only
        by_cases hred : (rShape I).Reduced
        · have hle : (progWR AW I).length ≤ (progS AS I).length := by
            by_contra hlt
            exact h ⟨hred, by omega⟩
          have hle' : ((progWR AW I).length : ℝ) ≤ (progS AS I).length := by exact_mod_cast hle
          have := hlenS hne hred
          linarith
        · have hN0 : I.N = 0 := by
            by_contra hN0
            exact hred (rShape_reduced I hne (Nat.pos_of_ne_zero hN0))
          have hn : n = 0 := by
            rcases Nat.eq_zero_or_pos n with h0 | h0
            · exact h0
            · exact absurd (Fin.pos (I.xv ⟨0, h0⟩)) (by omega)
          have hrr : rateLL n = rateS n := by
            subst hn
            simp [rateLL, rateS]
          have := hlenWR I hI hN
          rw [hrr] at this
          linarith

end RingCSP.Par
