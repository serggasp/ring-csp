module

public import RingCSP.Cont.YMDefs
public import RingCSP.Cont.TMRate
public import RingCSP.Cont.YSparse

@[expose] public section

namespace RingCSP.Cont.Y

open Finset RingCSPSpec RingCSPSpecUniform RingCSPSpecCont RingCSP.Cont RingCSP.Cont.TM RingCSP.Unif Groundwork

private lemma YR_rate_nonneg (n : ℕ) : 0 ≤ tspRate n := by unfold tspRate; positivity

private lemma YR_rate_double (n n' : ℕ) (hn : 1 ≤ n) (h1 : n ≤ n') (h2 : n' ≤ 2 * n) :
    tspRate n' ≤ 8 * tspRate n := by
  have hL := TRate.L_ge n
  have hLL := TRate.LL_ge n
  have hL' := TRate.L_ge n'
  have hLL' := TRate.LL_ge n'
  have h1r : (n : ℝ) ≤ n' := by exact_mod_cast h1
  have h2r : (n' : ℝ) ≤ 2 * n := by exact_mod_cast h2
  have hn0 : (0 : ℝ) ≤ n := by positivity
  set L := Real.logb 2 ((n : ℝ) + 4)
  set L' := Real.logb 2 ((n' : ℝ) + 4)
  have hLL'' : L ≤ L' := Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)
  have hL'up : L' ≤ L + 1 := by
    have : L' ≤ Real.logb 2 (2 * ((n : ℝ) + 4)) :=
      Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)
    rw [Real.logb_mul (by norm_num) (by linarith), Real.logb_self_eq_one (by norm_num)] at this
    linarith
  have hLLup : Real.logb 2 L' ≤ 2 * Real.logb 2 L := by
    have : Real.logb 2 L' ≤ Real.logb 2 (2 * L) :=
      Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)
    rw [Real.logb_mul (by norm_num) (by linarith), Real.logb_self_eq_one (by norm_num)] at this
    linarith
  have hs0 : 0 < Real.sqrt L := Real.sqrt_pos.2 (by linarith)
  have hss : Real.sqrt L ≤ Real.sqrt L' := Real.sqrt_le_sqrt hLL''
  unfold tspRate
  have hsq : Real.logb 2 L' ^ 2 ≤ 4 * Real.logb 2 L ^ 2 := by nlinarith
  calc (n' : ℝ) * Real.logb 2 L' ^ 2 / Real.sqrt L' ≤ (n' : ℝ) * Real.logb 2 L' ^ 2 / Real.sqrt L :=
        div_le_div_of_nonneg_left (by positivity) hs0 hss
    _ ≤ (2 * n) * (4 * Real.logb 2 L ^ 2) / Real.sqrt L := by
        apply div_le_div_of_nonneg_right _ hs0.le
        exact mul_le_mul h2r hsq (by positivity) (by positivity)
    _ = 8 * ((n : ℝ) * Real.logb 2 L ^ 2 / Real.sqrt L) := by ring

private lemma YR_rate_triple (n : ℕ) (hn : 1 ≤ n) : tspRate (3 * n) ≤ 64 * tspRate n := by
  have h1 := YR_rate_double (2 * n) (3 * n) (by omega) (by omega) (by omega)
  have h2 := YR_rate_double n (2 * n) hn (by omega) le_rfl
  linarith

private lemma YR_sum_le {α : Type} (l : List α) (f : α → ℕ) (M : ℝ)
    (h : ∀ x ∈ l, (f x : ℝ) ≤ M) : (((l.map f).sum : ℕ) : ℝ) ≤ l.length * M := by
  rw [Nat.cast_list_sum, List.map_map]
  have := List.sum_le_length_nsmul (l.map ((Nat.cast : ℕ → ℝ) ∘ f)) M (by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    exact h a ha)
  simpa [nsmul_eq_mul] using this

private lemma YR_arcs_le (G : Digraph) (hwf : G.WellFormed) : G.arcs.length ≤ G.n * G.n := by
  have h := hwf.2
  have e : (G.arcs.map fun a => (a.1, a.2.1)).length = G.arcs.length := by simp
  rw [← e, ← List.toFinset_card_of_nodup h]
  calc _ ≤ (range G.n ×ˢ range G.n).card := by
        apply Finset.card_le_card
        intro x hx
        simp only [List.mem_toFinset, List.mem_map] at hx
        obtain ⟨a, ha, rfl⟩ := hx
        simp only [Finset.mem_product, Finset.mem_range]
        exact ⟨(hwf.1 a ha).1, (hwf.1 a ha).2.1⟩
    _ = G.n * G.n := by simp

/-- No arcs on at most one vertex (no loops). -/
private lemma YR_arcs_nil (G : Digraph) (hwf : G.WellFormed) (hn : G.n ≤ 1) : G.arcs = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro a ha
  have := hwf.1 a ha
  omega

/-- The roots are vertices. -/
private lemma YR_root_lt (I : VDigraph) (hwf : I.WellFormed) {j : ℕ}
    (hj : j < (yRoots I).1.length) : (yRoots I).1.getD j 0 < I.G.n := by
  have hd := hwf.2.2.2
  unfold yRoots at hj ⊢
  split_ifs with h
  · simp only [h, ite_true, List.length_range] at hj ⊢
    rw [List.getD_eq_getElem _ _ (by simpa using hj)]
    simpa using hj
  · simp only [h, ite_false, List.length_singleton] at hj ⊢
    obtain rfl : j = 0 := by omega
    simp
    omega

private lemma YR_roots_len (I : VDigraph) : (yRoots I).1.length ≤ I.G.n + 1 := by
  unfold yRoots; split_ifs <;> simp

private lemma YR_arcs_real (a₀ : ℝ) (n A B : ℕ) (hn1 : 1 ≤ n) (hAB : A ≤ 4 * n + B)
    (hB : (B : ℝ) ≤ a₀ * n * Real.logb 2 (n + 4) ^ 2) :
    (A : ℝ) ≤ ((⌈a₀⌉₊ + 1 : ℕ) : ℝ) * ((3 * n : ℕ) : ℝ) *
      Real.logb 2 (((3 * n : ℕ) : ℝ) + 4) ^ 2 := by
  have h1 : (A : ℝ) ≤ 4 * n + B := by exact_mod_cast hAB
  have hL := TRate.L_ge n
  set L := Real.logb 2 ((n : ℝ) + 4)
  have hLL : L ≤ Real.logb 2 (((3 * n : ℕ) : ℝ) + 4) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) (by push_cast; linarith)
  set L' := Real.logb 2 (((3 * n : ℕ) : ℝ) + 4)
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have hc : a₀ ≤ (⌈a₀⌉₊ : ℝ) := Nat.le_ceil a₀
  have hc0 : (0 : ℝ) ≤ (⌈a₀⌉₊ : ℝ) := by positivity
  have hLsq : L ^ 2 ≤ L' ^ 2 := by nlinarith
  have hL2 : 4 ≤ L ^ 2 := by nlinarith
  have h4 : 4 * (n : ℝ) ≤ n * L ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left hL2 hn0]
  have h5 : a₀ * n * L ^ 2 ≤ (⌈a₀⌉₊ : ℝ) * n * L ^ 2 := by
    have : (0 : ℝ) ≤ n * L ^ 2 := by positivity
    nlinarith
  push_cast
  have h6 : ((⌈a₀⌉₊ : ℝ) + 1) * n * L ^ 2 ≤ ((⌈a₀⌉₊ : ℝ) + 1) * (3 * n) * L' ^ 2 := by
    have : (0 : ℝ) ≤ (⌈a₀⌉₊ : ℝ) + 1 := by positivity
    have : (n : ℝ) * L ^ 2 ≤ (3 * n) * L' ^ 2 := by nlinarith
    nlinarith
  nlinarith

set_option maxHeartbeats 800000 in
theorem yLam_le (c' : ℝ) (hc' : 0 < c') : ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ c : ℕ,
    ∀ (I : VDigraph) (mode : YMode), I.WellFormed →
      (yLam c' I mode : ℝ) ≤ c * (2 : ℝ) ^ (c₀ * tspRate I.G.n) := by
  obtain ⟨cT, hcT, kT, hT⟩ := tMinLam_le c' hc'
  obtain ⟨a₀, ha₀⟩ := hSize_le
  obtain ⟨c₁, hc₁, k, hk⟩ := tCountLam_le c' hc' (⌈a₀⌉₊ + 1)
  obtain ⟨aR, haR⟩ := hRate_le 3
  refine ⟨cT + max aR 0 + 64 * c₁, by positivity, kT + k + 37376, fun I mode hwf => ?_⟩
  have hGwf : I.G.WellFormed := hwf.1
  set G := I.G with hG
  set n := G.n with hn
  set m := G.arcs.length with hm
  set ℓ := hEll n with hℓ
  set d := hD n with hd
  have hτ := YR_rate_nonneg n
  set X := (2 : ℝ) ^ ((cT + max aR 0 + 64 * c₁) * tspRate n) with hX
  have hX1 : 1 ≤ X := Real.one_le_rpow (by norm_num) (by positivity)
  set P1 : ℕ := ((dfsList m ℓ (memH G)).length + 1) * (m + ℓ + d + 2) * (m + 2) ^ (2 * ℓ + 2)
    with hP1def
  set P2 : ℕ := ((contsSpec m ℓ d (memH G)).map fun K =>
      ((List.range ((yRoots I).1.length * m)).map fun idx =>
        tCountLam c' (padG (yDAt I mode K idx))).sum).sum with hP2def
  have hsplit : yLam c' I mode = P1 + P2 := rfl
  have hk0 : (0 : ℝ) ≤ k := by positivity
  have hkT0 : (0 : ℝ) ≤ kT := by positivity
  have hP1 : (P1 : ℝ) ≤ (kT + 37376) * X := by
    rcases le_or_gt n 1 with hn1 | hn2
    · have hm0 : m = 0 := by rw [hm, YR_arcs_nil G hGwf hn1]; rfl
      have hdc := memH_downClosed G hGwf
      have hN : (dfsList m ℓ (memH G)).length ≤ 1 := by
        rw [← List.toFinset_card_of_nodup (dfsList_nodup _ _ _), dfsList_toFinset _ _ _ hdc]
        calc (famLe m ℓ (memH G)).card ≤ ((range m).powerset).card :=
              Finset.card_le_card (Finset.filter_subset _ _)
          _ = 1 := by rw [hm0]; simp
      have hℓ2 : ℓ ≤ 2 := by
        have : n / hLog n ^ 2 ≤ n := Nat.div_le_self _ _
        simp only [hℓ, hEll]; omega
      have hd2 : d ≤ 288 := by
        have : n / ℓ ≤ n := Nat.div_le_self _ _
        have h3 : n / ℓ + 1 ≤ 2 := by omega
        simp only [hd, hD]
        have : (n / hEll n + 1) ^ 2 ≤ 2 ^ 2 := Nat.pow_le_pow_left h3 2
        omega
      have hb : P1 ≤ 37376 := by
        simp only [hP1def, hm0]
        have e1 : (0 + 2) ^ (2 * ℓ + 2) ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) (by omega)
        calc ((dfsList 0 ℓ (memH G)).length + 1) * (0 + ℓ + d + 2) * (0 + 2) ^ (2 * ℓ + 2)
            ≤ 2 * (2 + 288 + 2) * 2 ^ 6 := by
              rw [hm0] at hN
              gcongr <;> omega
          _ = 37376 := by norm_num
      have : (P1 : ℝ) ≤ 37376 := by exact_mod_cast hb
      nlinarith
    · have h1 : P1 ≤ tMinLam c' G := by
        simp only [hP1def, tMinLam]; exact Nat.le_add_right _ _
      have h2 := hT G hGwf hn2
      have h3 : (2 : ℝ) ^ (cT * tspRate n) ≤ X :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
          have : 0 ≤ max aR 0 := le_max_right _ _
          nlinarith)
      have h1' : (P1 : ℝ) ≤ tMinLam c' G := by exact_mod_cast h1
      nlinarith
  have hP2 : (P2 : ℝ) ≤ k * X := by
    rcases le_or_gt n 1 with hn1 | hn2
    · have hm0 : m = 0 := by rw [hm, YR_arcs_nil G hGwf hn1]; rfl
      have : P2 = 0 := by simp [hP2def, hm0]
      rw [this]; push_cast; positivity
    have hn1 : 1 ≤ n := by omega
    have hdc := memH_downClosed G hGwf
    obtain ⟨hℓ1, -⟩ := hEll_pos_le n hn1
    set E : ℝ := (2 : ℝ) ^ (c₁ * tspRate (3 * n)) with hE
    have hterm : ∀ K ∈ contsSpec m ℓ d (memH G), ∀ idx ∈ List.range ((yRoots I).1.length * m),
        (tCountLam c' (padG (yDAt I mode K idx)) : ℝ) ≤ k * E := by
      intro K hK idx hidx
      have hidx' := List.mem_range.1 hidx
      have hm0 : 0 < m := by
        rcases Nat.eq_zero_or_pos m with h | h
        · rw [h, Nat.mul_zero] at hidx'; omega
        · exact h
      have hj : idx / m < (yRoots I).1.length := by
        rw [Nat.div_lt_iff_lt_mul hm0]; exact hidx'
      have hr := YR_root_lt I hwf hj
      have hKc : K ∈ hConts G := by
        unfold hConts
        rw [← contsSpec_toFinset _ _ _ _ hdc hℓ1]
        exact List.mem_toFinset.2 hK
      have hKcard : K.card < 2 * ℓ * d := ((hConts_card G hGwf hn1).2 K hKc).1
      obtain ⟨hDwf, hDn, hDm, -⟩ := yD_wf I hwf mode ((yRoots I).1.getD (idx / m) 0) hr
        (yRoots I).2 (insert (idx % m) K)
      have hcard : (insert (idx % m) K).card ≤ 2 * ℓ * d + 1 :=
        (Finset.card_insert_le _ _).trans (by omega)
      have hD3 : (yDAt I mode K idx).n = 3 * n := hDn
      have hDm' : (yDAt I mode K idx).arcs.length ≤ 4 * n + (insert (idx % m) K).card := hDm
      have harcs : ((yDAt I mode K idx).arcs.length : ℝ) ≤
          ((⌈a₀⌉₊ + 1 : ℕ) : ℝ) * (yDAt I mode K idx).n *
            Real.logb 2 ((yDAt I mode K idx).n + 4) ^ 2 := by
        rw [hD3]
        exact YR_arcs_real a₀ n _ (2 * ℓ * d + 1) hn1 (hDm'.trans (by omega)) (ha₀ n hn1)
      have := hk (yDAt I mode K idx) hDwf (by rw [hD3]; omega) harcs
      rwa [hD3] at this
    have hsum : (P2 : ℝ) ≤ (contsSpec m ℓ d (memH G)).length *
        ((List.range ((yRoots I).1.length * m)).length * (k * E)) := by
      rw [hP2def]
      apply YR_sum_le
      intro K hK
      exact YR_sum_le _ _ _ (hterm K hK)
    rw [List.length_range] at hsum
    -- the number of terms
    have hcnt : (contsSpec m ℓ d (memH G)).length * ((yRoots I).1.length * m) ≤
        (n + 1) ^ (3 * ℓ) * d ^ (2 * ℓ) := by
      have hcs := contsSpec_length_le m ℓ d (memH G) hdc
      have hfam : (famLe m ℓ (memH G)).card < d ^ ℓ := famLe_memH_lt G hGwf hn1
      have hd1 : 1 ≤ d := by
        simp only [hd, hD]
        have : 1 ≤ (n / hEll n + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
        omega
      have e1 : (contsSpec m ℓ d (memH G)).length ≤ d ^ (2 * ℓ) :=
        hcs.trans (hfam.le.trans (Nat.pow_le_pow_right hd1 (show ℓ ≤ 2 * ℓ by omega)))
      have hmn := YR_arcs_le G hGwf
      have hR := YR_roots_len I
      have e2 : (yRoots I).1.length * m ≤ (n + 1) ^ (3 * ℓ) := by
        calc (yRoots I).1.length * m ≤ (n + 1) * (n * n) := Nat.mul_le_mul hR hmn
          _ ≤ (n + 1) ^ 3 := by ring_nf; nlinarith
          _ ≤ (n + 1) ^ (3 * ℓ) := Nat.pow_le_pow_right (by omega) (by omega)
      calc _ ≤ d ^ (2 * ℓ) * (n + 1) ^ (3 * ℓ) := Nat.mul_le_mul e1 e2
        _ = _ := by ring
    have hQ : (((n + 1) ^ (3 * ℓ) * d ^ (2 * ℓ) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (aR * tspRate n) := by
      push_cast
      have := haR n hn1
      exact this
    have hcnt' : ((contsSpec m ℓ d (memH G)).length : ℝ) * (((yRoots I).1.length * m : ℕ) : ℝ) ≤
        (2 : ℝ) ^ (aR * tspRate n) := by
      rw [← Nat.cast_mul]; exact (Nat.cast_le.2 hcnt).trans hQ
    have hE : E ≤ (2 : ℝ) ^ (64 * c₁ * tspRate n) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have := YR_rate_triple n hn1
      nlinarith
    have hRR : (2 : ℝ) ^ (aR * tspRate n) ≤ (2 : ℝ) ^ (max aR 0 * tspRate n) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hτ)
    have hXs : (2 : ℝ) ^ (max aR 0 * tspRate n) * (2 : ℝ) ^ (64 * c₁ * tspRate n) ≤ X := by
      rw [← Real.rpow_add (by norm_num)]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      nlinarith
    have hE0 : 0 ≤ E := by positivity
    have hA0 : (0 : ℝ) ≤ (2 : ℝ) ^ (max aR 0 * tspRate n) := by positivity
    calc (P2 : ℝ) ≤ ((contsSpec m ℓ d (memH G)).length : ℝ) *
          (((yRoots I).1.length * m : ℕ) : ℝ) * (k * E) := by rw [mul_assoc]; exact hsum
      _ ≤ (2 : ℝ) ^ (max aR 0 * tspRate n) * (k * (2 : ℝ) ^ (64 * c₁ * tspRate n)) := by
          gcongr
          exact hcnt'.trans hRR
      _ = k * ((2 : ℝ) ^ (max aR 0 * tspRate n) * (2 : ℝ) ^ (64 * c₁ * tspRate n)) := by ring
      _ ≤ k * X := mul_le_mul_of_nonneg_left hXs hk0
  rw [hsplit]
  push_cast
  nlinarith

end RingCSP.Cont.Y
