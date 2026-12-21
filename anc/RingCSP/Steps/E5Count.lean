module

public import RingCSP.Steps.E1MemH
public import RingCSP.Steps.E3Shift
public import RingCSP.Steps.E4BinomSum

@[expose] public section

namespace RingCSP.Steps

open Finset RingCSPSpecSteps RingCSPSpecCont RingCSP.Cont

/-- Private helper: the bounds `1 ≤ ℓ_c ≤ n` for `n ≥ 4`. -/
theorem FILE_ell_bounds (n : ℕ) (hn : 4 ≤ n) : 1 ≤ ellC n ∧ ellC n ≤ n := by
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : (2 : ℝ) ≤ Real.logb 2 n := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]
    rw [Real.rpow_two]
    nlinarith
  have hsq : (1 : ℝ) ≤ Real.logb 2 n ^ 2 := by nlinarith
  have hpos : (0 : ℝ) < (n : ℝ) / Real.logb 2 n ^ 2 :=
    div_pos (by linarith) (by positivity)
  constructor
  · unfold ellC
    exact Nat.ceil_pos.mpr hpos
  · unfold ellC
    apply Nat.ceil_le.mpr
    exact div_le_self (by linarith) hsq

open Classical in
theorem count_memW (G : Digraph) (hwf : G.WellFormed) (ω : ℕ → ℤ) (hω : SetInj G ω)
    (hn : 4 ≤ G.n) :
    ((((range G.arcs.length).powerset.filter fun S =>
        S.card ≤ ellC G.n ∧ memW G ω S).card : ℕ) : ℝ) < dC G.n ^ ellC G.n := by
  classical
  obtain ⟨hℓ1, hℓn⟩ := FILE_ell_bounds G.n hn
  set G' := reweight G (shiftW G ω) with hG'
  have hwf' : G'.WellFormed := reweight_wf G hwf _
  have hlen : G'.arcs.length = G.arcs.length := (reweight_n G _).2
  have hnG : G'.n = G.n := (reweight_n G _).1
  have hcard' : ∀ k S S', LinkElig G' k S → LinkElig G' k S' → S.card = S'.card :=
    fun k S S' h h' => linkElig_card G' hwf' k S S' h h'
  have hfil : ((range G.arcs.length).powerset.filter fun S =>
        S.card ≤ ellC G.n ∧ memW G ω S)
      = famLe G'.arcs.length (ellC G.n) (memH G') := by
    rw [hlen]
    unfold famLe
    refine Finset.filter_congr fun S _ => ?_
    have hM := memH_iff_memW G' hwf' (classInj_shift G ω hω) hcard' S
    have hW := memW_shift G hwf ω S
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, hM.2 (hW.1 h2)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, hW.2 (hM.1 h2)⟩
  rw [hfil]
  rw [show dC G.n = 4 * (3 * (G.n : ℝ) / (ellC G.n : ℝ)) ^ 2 from rfl]
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ellC G.n = ℓ := ⟨_, rfl⟩
  rw [hℓ] at hℓ1 hℓn ⊢
  have hsplit : (famLe G'.arcs.length ℓ (memH G')).card
      = ∑ j ∈ range (ℓ + 1), ((famLe G'.arcs.length ℓ (memH G')).filter
          fun S => S.card = j).card := by
    refine card_eq_sum_card_fiberwise (f := Finset.card) ?_
    intro S hS
    simp only [famLe, coe_filter, Set.mem_ofPred_eq] at hS
    simp only [coe_range, Set.mem_Iio]
    omega
  have hbound : (famLe G'.arcs.length ℓ (memH G')).card
      ≤ ∑ j ∈ range (ℓ + 1), 4 ^ j * (G.n.choose j) ^ 2 := by
    rw [hsplit]
    refine sum_le_sum fun j hj => ?_
    have hj' : j ≤ ℓ := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hfib : ((famLe G'.arcs.length ℓ (memH G')).filter fun S => S.card = j)
        = ((famLe G'.arcs.length j (memH G')).filter fun S => S.card = j) := by
      ext S
      simp only [famLe, mem_filter]
      constructor
      · rintro ⟨⟨h1, h2, h3⟩, h4⟩
        exact ⟨⟨h1, h4.le, h3⟩, h4⟩
      · rintro ⟨⟨h1, h2, h3⟩, h4⟩
        exact ⟨⟨h1, by omega, h3⟩, h4⟩
    rw [hfib]
    exact le_of_le_of_eq (card_memH_size_le G' hwf' j) (by rw [hnG])
  -- the binomial sum: `Σ 4^j C(n,j)^2 ≤ 4^ℓ S^2` with `S = Σ_{j≤ℓ} C(n,j)`
  have hnat : ∑ j ∈ range (ℓ + 1), 4 ^ j * (G.n.choose j) ^ 2
      ≤ 4 ^ ℓ * (∑ j ∈ range (ℓ + 1), G.n.choose j) ^ 2 := by
    calc ∑ j ∈ range (ℓ + 1), 4 ^ j * (G.n.choose j) ^ 2
        ≤ ∑ j ∈ range (ℓ + 1), 4 ^ ℓ * (G.n.choose j * ∑ i ∈ range (ℓ + 1), G.n.choose i) := by
          refine sum_le_sum fun j hj => ?_
          have hj' : j ≤ ℓ := Nat.lt_succ_iff.mp (mem_range.mp hj)
          have hC : G.n.choose j ≤ ∑ i ∈ range (ℓ + 1), G.n.choose i :=
            Finset.single_le_sum (f := fun i => G.n.choose i) (fun i _ => Nat.zero_le _) hj
          have h4 : 4 ^ j ≤ 4 ^ ℓ := Nat.pow_le_pow_right (by norm_num) hj'
          calc 4 ^ j * (G.n.choose j) ^ 2
              = 4 ^ j * (G.n.choose j * G.n.choose j) := by ring
            _ ≤ 4 ^ ℓ * (G.n.choose j * ∑ i ∈ range (ℓ + 1), G.n.choose i) :=
              Nat.mul_le_mul h4 (Nat.mul_le_mul_left _ hC)
      _ = 4 ^ ℓ * (∑ j ∈ range (ℓ + 1), G.n.choose j * ∑ i ∈ range (ℓ + 1), G.n.choose i) := by
          rw [← Finset.mul_sum]
      _ = 4 ^ ℓ * ((∑ j ∈ range (ℓ + 1), G.n.choose j) * ∑ i ∈ range (ℓ + 1), G.n.choose i) := by
          rw [← Finset.sum_mul]
      _ = 4 ^ ℓ * (∑ j ∈ range (ℓ + 1), G.n.choose j) ^ 2 := by ring
  have hR : ((famLe G'.arcs.length ℓ (memH G')).card : ℝ)
      ≤ 4 ^ ℓ * (((∑ j ∈ range (ℓ + 1), G.n.choose j : ℕ) : ℝ)) ^ 2 := by
    have hN := le_trans hbound hnat
    exact_mod_cast hN
  have hS := sum_choose_le G.n ℓ hℓ1 hℓn
  have hS0 : (0 : ℝ) ≤ ((∑ j ∈ range (ℓ + 1), G.n.choose j : ℕ) : ℝ) := Nat.cast_nonneg _
  have hsq := pow_le_pow_left₀ hS0 hS 2
  have hℓR : (0 : ℝ) < ℓ := by exact_mod_cast (show 0 < ℓ by omega)
  have hnR : (0 : ℝ) < G.n := by exact_mod_cast (show 0 < G.n by omega)
  have he : Real.exp 1 < 3 := by have := Real.exp_one_lt_d9; linarith
  have hx0 : (0 : ℝ) ≤ Real.exp 1 * G.n / ℓ := by positivity
  have hxy : Real.exp 1 * G.n / ℓ < 3 * G.n / ℓ := by
    rw [div_lt_div_iff_of_pos_right hℓR]
    nlinarith
  have hlt : (Real.exp 1 * G.n / ℓ) ^ 2 < (3 * G.n / ℓ) ^ 2 :=
    pow_lt_pow_left₀ hxy hx0 (by norm_num)
  have hid : (4 * (Real.exp 1 * G.n / ℓ) ^ 2) ^ ℓ
      = 4 ^ ℓ * ((Real.exp 1 * G.n / ℓ) ^ ℓ) ^ 2 := by
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm ℓ 2]
  have hlt2 : 4 * (Real.exp 1 * G.n / ℓ) ^ 2 < 4 * (3 * G.n / ℓ) ^ 2 := by
    linarith
  calc ((famLe G'.arcs.length ℓ (memH G')).card : ℝ)
      ≤ 4 ^ ℓ * (((∑ j ∈ range (ℓ + 1), G.n.choose j : ℕ) : ℝ)) ^ 2 := hR
    _ ≤ 4 ^ ℓ * ((Real.exp 1 * G.n / ℓ) ^ ℓ) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = (4 * (Real.exp 1 * G.n / ℓ) ^ 2) ^ ℓ := hid.symm
    _ < (4 * (3 * G.n / ℓ) ^ 2) ^ ℓ :=
        pow_lt_pow_left₀ hlt2 (by positivity) (by omega)

end RingCSP.Steps
