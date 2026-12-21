module

public import RingCSP.Main.UniformSched
public import RingCSP.Main.LeafTime
public import RingCSP.Main.Basics

@[expose] public section

namespace RingCSP.Main

open Groundwork RingCSP.Front UniformInK Algolean.Problems.SAT

private theorem uniformRate_floor (k : ℕ) (hk : 1 ≤ k) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ n : ℕ, ((n / 2 ^ schU k n : ℕ) : ℝ) ≤ ε * n + C := by
  set R : ℕ := ⌈1 / ε⌉₊ with hR
  set N : ℕ := 2 ^ (2 ^ (1000 * k * R)) with hN
  refine ⟨N, fun n => ?_⟩
  have hεn : 0 ≤ ε * n := by positivity
  rcases lt_or_ge n N with h | h
  · have h1 : ((n / 2 ^ schU k n : ℕ) : ℝ) ≤ n := by
      exact_mod_cast Nat.div_le_self _ _
    have h2 : (n : ℝ) ≤ N := by exact_mod_cast h.le
    linarith
  · have hl1 : 2 ^ (1000 * k * R) ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) h
    have hl2 : 1000 * k * R ≤ Nat.log 2 (Nat.log 2 n) := Nat.le_log_of_pow_le (by norm_num) hl1
    have hq : R ≤ Nat.log 2 (Nat.log 2 n) / (1000 * k) := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      calc R * (1000 * k) = 1000 * k * R := by ring
        _ ≤ _ := hl2
    have hs : R ≤ schU k n := le_trans hq (le_max_right _ _)
    have hpow : R ≤ 2 ^ schU k n :=
      le_trans (Nat.lt_two_pow_self).le (Nat.pow_le_pow_right (by norm_num) hs)
    have hRε : 1 / ε ≤ (R : ℝ) := Nat.le_ceil _
    have hpowR : (1 / ε) ≤ ((2 ^ schU k n : ℕ) : ℝ) := le_trans hRε (by exact_mod_cast hpow)
    have hpos : (0 : ℝ) < ((2 ^ schU k n : ℕ) : ℝ) := by positivity
    have h1 : ((n / 2 ^ schU k n : ℕ) : ℝ) ≤ (n : ℝ) / ((2 ^ schU k n : ℕ) : ℝ) :=
      Nat.cast_div_le
    have h2 : (n : ℝ) / ((2 ^ schU k n : ℕ) : ℝ) ≤ ε * n := by
      rw [div_le_iff₀ hpos]
      have : 1 ≤ ε * ((2 ^ schU k n : ℕ) : ℝ) := by
        rw [div_le_iff₀ hε] at hpowR; linarith
      have hn0 : (0 : ℝ) ≤ n := by positivity
      nlinarith
    have hN0 : (0 : ℝ) ≤ N := by positivity
    linarith

/-- `γ(n)^{122} ≤ K · ⌊log₂ n⌋` for a constant `K`. -/
private theorem uniformRate_gamma (k n : ℕ) (hl : 1 ≤ Nat.log 2 n) :
    (2 ^ betaU k (schU k n)) ^ 122 ≤
      (2 ^ (34 * k)) ^ 122 * 2 ^ (1000 * k * s0U k) * Nat.log 2 n := by
  set q := Nat.log 2 (Nat.log 2 n) / (1000 * k)
  have hb : betaU k (schU k n) = 34 * k + 8 * k * schU k n := by unfold betaU; ring
  rw [hb, pow_add, mul_pow, mul_assoc ((2 ^ (34 * k)) ^ 122) (2 ^ (1000 * k * s0U k))]
  apply Nat.mul_le_mul_left
  have hx : (2 ^ (8 * k * schU k n)) ^ 122 ≤ 2 ^ (1000 * k * schU k n) := by
    rw [← pow_mul]; apply Nat.pow_le_pow_right (by norm_num); nlinarith [Nat.zero_le (k * schU k n)]
  refine le_trans hx ?_
  have hs : schU k n ≤ s0U k + q := max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  have h1 : 2 ^ (1000 * k * schU k n) ≤ 2 ^ (1000 * k * s0U k) * 2 ^ (1000 * k * q) := by
    rw [← pow_add]; apply Nat.pow_le_pow_right (by norm_num)
    have := Nat.mul_le_mul_left (1000 * k) hs
    linarith
  refine le_trans h1 (Nat.mul_le_mul_left _ ?_)
  have h2 : 1000 * k * q ≤ Nat.log 2 (Nat.log 2 n) := by
    rw [mul_comm]; exact Nat.div_mul_le_self _ _
  exact le_trans (Nat.pow_le_pow_right (by norm_num) h2) (Nat.pow_log_le_self 2 (by omega))

private theorem uniformRate_leaf (k : ℕ) (hk : 1 ≤ k) (c : ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ n : ℕ, leafExp c k (2 ^ betaU k (schU k n) * n) ≤ ε * n + C := by
  set a : ℝ := |c| * k + 1 with ha
  have ha0 : 0 < a := by positivity
  set η : ℝ := ε / a with hη
  have hη0 : 0 < η := div_pos hε ha0
  set K : ℕ := (2 ^ (34 * k)) ^ 122 * 2 ^ (1000 * k * s0U k) with hK
  set T : ℝ := K / η ^ 122 with hT
  set N : ℕ := 2 ^ (⌈T⌉₊ + 1) with hN
  set G : ℕ := 2 ^ betaU k (s0U k)
  refine ⟨|c| * k * (G * (N + 1) * N), fun n => ?_⟩
  set γ : ℕ := 2 ^ betaU k (schU k n) with hγ
  set D : ℝ := Real.logb 2 (2 + ((γ * n : ℕ) : ℝ)) with hD
  have hD1 : 1 ≤ D := by
    rw [hD, Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
    simp only [Real.rpow_one]; have : (0:ℝ) ≤ ((γ * n : ℕ) : ℝ) := by positivity
    linarith
  have hDr : 1 ≤ D ^ ((1 : ℝ) / 61) := Real.one_le_rpow hD1 (by norm_num)
  have hDr0 : 0 < D ^ ((1 : ℝ) / 61) := by linarith
  have hnum : c * ((k : ℝ) * ((γ * n : ℕ) : ℝ)) ≤ |c| * k * ((γ : ℝ) * n) := by
    push_cast
    have : 0 ≤ (k : ℝ) * ((γ : ℝ) * n) := by positivity
    have := le_abs_self c
    nlinarith
  have hγ0 : (0 : ℝ) < γ := by positivity
  have hεn : 0 ≤ ε * n := by positivity
  unfold leafExp
  rw [← hD]
  rcases lt_or_ge n N with h | h
  · have hγle : γ ≤ G * (n + 1) := gammaU_le k n hk
    have hm : (γ : ℝ) * n ≤ G * (N + 1) * N := by
      have : γ * n ≤ G * (N + 1) * N := by
        calc γ * n ≤ G * (n + 1) * n := Nat.mul_le_mul_right _ hγle
          _ ≤ G * (N + 1) * N := by gcongr
      exact_mod_cast this
    have h1 : c * ((k : ℝ) * ((γ * n : ℕ) : ℝ)) / D ^ ((1 : ℝ) / 61) ≤ |c| * k * ((γ : ℝ) * n) := by
      rw [div_le_iff₀ hDr0]
      have : 0 ≤ |c| * k * ((γ : ℝ) * n) := by positivity
      nlinarith
    have h2 : |c| * k * ((γ : ℝ) * n) ≤ |c| * k * (G * (N + 1) * N) := by
      gcongr
    linarith
  · have hl : ⌈T⌉₊ + 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) h
    set ℓ := Nat.log 2 n with hℓ
    have hγK : γ ^ 122 ≤ K * ℓ := uniformRate_gamma k n (by omega)
    have hTℓ : T ≤ ℓ := le_trans (Nat.le_ceil T) (by exact_mod_cast (by omega : ⌈T⌉₊ ≤ ℓ))
    have hℓ0 : (0 : ℝ) ≤ ℓ := by positivity
    have hKℓ : (K : ℝ) ≤ η ^ 122 * ℓ := by
      rw [hT, div_le_iff₀ (by positivity)] at hTℓ; linarith
    have h122 : ((γ : ℝ) ^ 61) ^ 2 ≤ (η ^ 61 * ℓ) ^ 2 := by
      have e1 : ((γ : ℝ) ^ 61) ^ 2 = (γ : ℝ) ^ 122 := by ring
      have e2 : (η ^ 61 * (ℓ : ℝ)) ^ 2 = η ^ 122 * ℓ * ℓ := by ring
      rw [e1, e2]
      have : ((γ : ℝ)) ^ 122 ≤ K * ℓ := by exact_mod_cast hγK
      nlinarith
    have h61 : (γ : ℝ) ^ 61 ≤ η ^ 61 * ℓ :=
      (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp h122
    have hγη : (γ : ℝ) / η ≤ (ℓ : ℝ) ^ ((61 : ℝ)⁻¹) := by
      rw [Real.le_rpow_inv_iff_of_pos (by positivity) hℓ0 (by norm_num)]
      rw [show ((61 : ℝ)) = ((61 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_pow,
        div_le_iff₀ (by positivity)]
      linarith
    have hℓD : (ℓ : ℝ) ≤ D := by
      refine le_trans (by exact_mod_cast Real.natLog_le_logb n 2) ?_
      rw [hD]
      apply Real.logb_le_logb_of_le (by norm_num)
      · have h0 : 0 < n := lt_of_lt_of_le (by positivity) h
        positivity
      · push_cast
        have : (n : ℝ) ≤ γ * n := by
          have : (1 : ℝ) ≤ γ := by exact_mod_cast Nat.one_le_two_pow
          nlinarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
        linarith
    have hγD : (γ : ℝ) / η ≤ D ^ ((1 : ℝ) / 61) := by
      refine le_trans hγη ?_
      rw [one_div]
      exact Real.rpow_le_rpow hℓ0 hℓD (by norm_num)
    have hγD' : (γ : ℝ) ≤ η * D ^ ((1 : ℝ) / 61) := by
      rw [div_le_iff₀ hη0] at hγD; linarith
    have h1 : c * ((k : ℝ) * ((γ * n : ℕ) : ℝ)) / D ^ ((1 : ℝ) / 61) ≤ |c| * k * η * n := by
      rw [div_le_iff₀ hDr0]
      have hck : 0 ≤ |c| * k * (n : ℝ) := by positivity
      have : |c| * k * ((γ : ℝ) * n) ≤ |c| * k * (n : ℝ) * (η * D ^ ((1 : ℝ) / 61)) := by
        have := mul_le_mul_of_nonneg_left hγD' hck
        linarith
      linarith
    have h2 : |c| * k * η ≤ ε := by
      rw [hη, mul_div_assoc']
      rw [div_le_iff₀ ha0, ha]
      nlinarith [abs_nonneg c, (Nat.cast_nonneg k : (0:ℝ) ≤ k)]
    have h3 : |c| * k * η * n ≤ ε * n := by
      apply mul_le_mul_of_nonneg_right h2 (by positivity)
    have : 0 ≤ |c| * k * ((G : ℝ) * (N + 1) * N) := by positivity
    linarith

/-- **K07b.** The total exponent per `Stepped` step is `o(n)` under the uniform schedule. -/
theorem rateU (k : ℕ) (hk : 1 ≤ k) (c : ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ n : ℕ,
      ((n / 2 ^ schU k n : ℕ) : ℝ) + leafExp c k (2 ^ betaU k (schU k n) * n) ≤ ε * n + C := by
  obtain ⟨C₁, h₁⟩ := uniformRate_floor k hk (ε / 2) (by positivity)
  obtain ⟨C₂, h₂⟩ := uniformRate_leaf k hk c (ε / 2) (by positivity)
  refine ⟨C₁ + C₂, fun n => ?_⟩
  have := h₁ n
  have := h₂ n
  linarith

/-- **K07b. The time bound for the uniform schedule**, with the degree `d` chosen before `δ`. -/
theorem uniform_time (k : ℕ) (hk : 1 ≤ k) (C D : ℕ) : ∃ d : ℕ, ∀ δ : ℝ, 0 < δ → ∃ c : ℕ,
    ∀ (Γ : Type) [Inhabited Γ] [Fintype Γ] [DecidableEq Γ] [Nontrivial Γ]
      (F : RingCSPSpec.Formula), RingCSPSpec.IsKCNF k F →
      C * ((mainT k (schU k) F + 1) *
        (encLen F + 2 ^ betaU k (schU k (nVars F)) + schU k (nVars F) + 2) ^ D) ^ 2 ≤
        RingCSPSpec.timeBound Γ δ c d F := by
  obtain ⟨c₃, hc₃, hT⟩ := mainT_le
  refine ⟨2 * D, fun δ hδ => ?_⟩
  obtain ⟨C₁, hC₁⟩ := rateU k hk c₃ (δ / 4) (by positivity)
  set C₂ : ℝ := max (C₁ + c₃) 0 + 1 with hC₂
  set G : ℕ := 2 ^ betaU k (s0U k) with hG
  set K : ℕ := G + s0U k + 4 with hK
  refine ⟨⌈(C : ℝ) * 2 ^ (2 * C₂) * (K : ℝ) ^ (2 * D)⌉₊, ?_⟩
  intro Γ _ _ _ _ F hF
  set n := nVars F with hn
  set e := encLen F with he
  have hX : encLen F + 2 ^ betaU k (schU k (nVars F)) + schU k (nVars F) + 2 ≤ K * (e + 1) := by
    have h1 : 2 ^ betaU k (schU k n) ≤ G * (n + 1) := gammaU_le k n hk
    have h2 : schU k n ≤ s0U k + n := schU_le k n
    have h3 : n ≤ e := nVars_le_encLen F
    have h4 : G * (n + 1) ≤ G * (e + 1) := Nat.mul_le_mul_left _ (by omega)
    have h5 : K * (e + 1) = G * (e + 1) + s0U k * (e + 1) + 4 * (e + 1) := by rw [hK]; ring
    have h6 : s0U k ≤ s0U k * (e + 1) := Nat.le_mul_of_pos_right _ (by omega)
    show e + 2 ^ betaU k (schU k n) + schU k n + 2 ≤ K * (e + 1)
    omega
  -- the number of steps
  set E : ℝ := δ / 4 * n + C₂ - 1 with hE
  have hE0 : 0 ≤ E := by
    have : (0 : ℝ) ≤ δ / 4 * n := by positivity
    have : 0 ≤ max (C₁ + c₃) 0 := le_max_right _ _
    rw [hE, hC₂]; linarith
  have hTr : (mainT k (schU k) F : ℝ) + 1 ≤ 2 ^ (δ / 4 * n + C₂) := by
    have h1 := hT k (schU k) F hk (schU_ge k) hF
    have h2 := hC₁ n
    have h3 : (((nVars F / 2 ^ schU k (nVars F) : ℕ) : ℝ) +
        leafExp c₃ k (2 ^ betaU k (schU k (nVars F)) * nVars F) + c₃) ≤ E := by
      have : C₁ + c₃ ≤ max (C₁ + c₃) 0 := le_max_left _ _
      rw [hE, hC₂]; rw [← hn]; linarith
    have h4 : (2 : ℝ) ^ (((nVars F / 2 ^ schU k (nVars F) : ℕ) : ℝ) +
        leafExp c₃ k (2 ^ betaU k (schU k (nVars F)) * nVars F) + c₃) ≤ 2 ^ E :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) h3
    have h5 : (1 : ℝ) ≤ 2 ^ E := Real.one_le_rpow (by norm_num) hE0
    have h6 : δ / 4 * n + C₂ = E + 1 := by rw [hE]; ring
    rw [h6, Real.rpow_add_one (by norm_num)]
    linarith
  have hT0 : (0 : ℝ) ≤ (mainT k (schU k) F : ℝ) + 1 := by positivity
  have hsq : ((2 : ℝ) ^ (δ / 4 * n + C₂)) ^ 2 ≤ 2 ^ (2 * C₂) * ⌈(2 : ℝ) ^ (δ * n)⌉₊ := by
    have e1 : ((2 : ℝ) ^ (δ / 4 * n + C₂)) ^ 2 = 2 ^ (2 * C₂) * 2 ^ (δ / 2 * n) := by
      rw [sq, ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
      congr 1; ring
    rw [e1]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine le_trans ?_ (Nat.le_ceil _)
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have : (0 : ℝ) ≤ n := by positivity
    nlinarith
  have hXr : ((encLen F + 2 ^ betaU k (schU k (nVars F)) + schU k (nVars F) + 2 : ℕ) : ℝ) ^ D
      ≤ (K : ℝ) ^ D * ((8 * e + 1 : ℕ) : ℝ) ^ D := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    have : K * (e + 1) ≤ K * (8 * e + 1) := Nat.mul_le_mul_left _ (by omega)
    exact_mod_cast hX.trans this
  unfold RingCSPSpec.timeBound
  rw [RingCSP.Front.vars_card, RingCSP.Main.length_encodingOver, ← hn, ← he]
  have hgoal : ((C * ((mainT k (schU k) F + 1) *
      (encLen F + 2 ^ betaU k (schU k (nVars F)) + schU k (nVars F) + 2) ^ D) ^ 2 : ℕ) : ℝ) ≤
      ((⌈(C : ℝ) * 2 ^ (2 * C₂) * (K : ℝ) ^ (2 * D)⌉₊ * ⌈(2 : ℝ) ^ (δ * n)⌉₊ *
        (8 * e + 1) ^ (2 * D) : ℕ) : ℝ) := by
    push_cast
    set A : ℝ := ((encLen F : ℝ) + 2 ^ betaU k (schU k (nVars F)) + schU k (nVars F) + 2) ^ D
    have hA : A ≤ (K : ℝ) ^ D * ((8 * e + 1 : ℕ) : ℝ) ^ D := by
      simpa [A] using hXr
    have hA0 : 0 ≤ A := by positivity
    set B : ℝ := ((8 * e + 1 : ℕ) : ℝ) with hB
    have hB' : (8 * (e : ℝ) + 1) = B := by rw [hB]; push_cast; ring
    rw [hB']
    have hP : 0 ≤ (2 : ℝ) ^ (δ / 4 * n + C₂) := by positivity
    have hM : 0 ≤ (⌈(2 : ℝ) ^ (δ * n)⌉₊ : ℝ) := by positivity
    calc (C : ℝ) * (((mainT k (schU k) F : ℝ) + 1) * A) ^ 2
        = (C : ℝ) * ((mainT k (schU k) F : ℝ) + 1) ^ 2 * A ^ 2 := by ring
      _ ≤ (C : ℝ) * ((2 : ℝ) ^ (δ / 4 * n + C₂)) ^ 2 * ((K : ℝ) ^ D * B ^ D) ^ 2 := by
          gcongr
      _ ≤ (C : ℝ) * (2 ^ (2 * C₂) * ⌈(2 : ℝ) ^ (δ * n)⌉₊) * ((K : ℝ) ^ D * B ^ D) ^ 2 := by
          gcongr
      _ = ((C : ℝ) * 2 ^ (2 * C₂) * (K : ℝ) ^ (2 * D)) * ⌈(2 : ℝ) ^ (δ * n)⌉₊ * B ^ (2 * D) := by
          ring
      _ ≤ (⌈(C : ℝ) * 2 ^ (2 * C₂) * (K : ℝ) ^ (2 * D)⌉₊ : ℝ) * ⌈(2 : ℝ) ^ (δ * n)⌉₊ *
            B ^ (2 * D) := by
          gcongr
          exact Nat.le_ceil _
  exact_mod_cast hgoal

end RingCSP.Main
