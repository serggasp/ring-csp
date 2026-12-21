module

public import RingCSP.TspRand.RDefs
public import RingCSP.TspRand.RCountLam
public import RingCSP.TspRand.RHRate
public import RingCSP.Cont.TMRate

@[expose] public section

namespace RingCSP.TspRand

open Finset RingCSPSpecCont RingCSP.Cont RingCSP.ContSp

private lemma RMinLam_sum_le {α : Type} (l : List α) (f : α → ℕ) (M : ℝ)
    (h : ∀ x ∈ l, (f x : ℝ) ≤ M) : (((l.map f).sum : ℕ) : ℝ) ≤ l.length * M := by
  rw [Nat.cast_list_sum, List.map_map]
  have := List.sum_le_length_nsmul (l.map ((Nat.cast : ℕ → ℝ) ∘ f)) M (by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    exact h a ha)
  simpa [nsmul_eq_mul] using this

private lemma RMinLam_restrict_len (G : Digraph) (A : Finset ℕ) :
    (restrictG G A).arcs.length ≤ A.card := by
  unfold restrictG
  simp only [List.length_map]
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  apply Finset.card_le_card
  intro x hx
  simp at hx
  exact hx.2

private lemma RMinLam_arcs_le (G : Digraph) (hwf : G.WellFormed) : G.arcs.length ≤ G.n * G.n := by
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

private lemma RMinLam_rate_nonneg (n : ℕ) : 0 ≤ RingCSPSpecTspRand.trRate n := by
  unfold RingCSPSpecTspRand.trRate
  have h1 : 1 ≤ Real.logb 2 ((n : ℝ) + 4) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
    have : (0 : ℝ) ≤ n := by positivity
    norm_num; linarith
  have h2 : 0 ≤ Real.logb 2 (Real.logb 2 ((n : ℝ) + 4)) :=
    Real.logb_nonneg (by norm_num) h1
  positivity

/-- **S12.** -/
theorem rMinLam_le (c' : ℝ) (hc' : 0 < c') : ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ c : ℕ,
    ∀ G : Digraph, G.WellFormed → 2 ≤ G.n →
      (rMinLam c' G : ℝ) ≤ c * (2 : ℝ) ^ (c₀ * RingCSPSpecTspRand.trRate G.n) := by
  obtain ⟨a₀, ha₀⟩ := hSize_le
  obtain ⟨c₁, hc₁, k, hk⟩ := rCountLam_le c' hc' (⌈a₀⌉₊ : ℝ) (by positivity)
  obtain ⟨aR, haR⟩ := hRate_le_tr 10
  refine ⟨max aR 0 + c₁, by positivity, k + 1, fun G hwf hn => ?_⟩
  have hn1 : 1 ≤ G.n := by omega
  have hm : G.arcs.length ≤ G.n * G.n := RMinLam_arcs_le G hwf
  obtain ⟨hℓ1, hℓn⟩ := hEll_pos_le G.n hn1
  have hdc := memH_downClosed G hwf
  have hfam := famLe_memH_lt G hwf hn1
  have hdfs : (dfsList G.arcs.length (hEll G.n) (memH G)).length =
      (famLe G.arcs.length (hEll G.n) (memH G)).card := by
    rw [← dfsList_toFinset _ _ _ hdc, List.toFinset_card_of_nodup (dfsList_nodup _ _ _)]
  have hcs := contsSpec_length_le G.arcs.length (hEll G.n) (hD G.n) (memH G) hdc
  have hd1 : 2 ≤ hD G.n := by
    unfold hD
    have : 1 ≤ (G.n / hEll G.n + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
    linarith
  have hR := haR G.n hn1
  set ℓ := hEll G.n
  set d := hD G.n
  set m := G.arcs.length
  set n := G.n
  set N := (dfsList m ℓ (memH G)).length
  set Q : ℕ := (n + 1) ^ (10 * ℓ) * d ^ (2 * ℓ) with hQ
  have hQR : (Q : ℝ) ≤ (2 : ℝ) ^ (aR * RingCSPSpecTspRand.trRate n) := by
    rw [hQ]; push_cast; exact hR
  have hn1' : 1 ≤ n + 1 := by omega
  -- part 1
  have hP1 : (N + 1) * (m + ℓ + d + 2) * (m + 2) ^ (2 * ℓ + 2) ≤ Q := by
    have e1 : N + 1 ≤ d ^ ℓ := by omega
    have e2 : m + ℓ + d + 2 ≤ (n + 1) ^ 2 * d := by
      have : m + ℓ + 2 ≤ (n + 1) ^ 2 := by nlinarith
      have h2 : 2 ≤ (n + 1) ^ 2 := by nlinarith
      nlinarith
    have e3 : (m + 2) ^ (2 * ℓ + 2) ≤ (n + 1) ^ (4 * ℓ + 4) := by
      have : m + 2 ≤ (n + 1) ^ 2 := by nlinarith
      calc (m + 2) ^ (2 * ℓ + 2) ≤ ((n + 1) ^ 2) ^ (2 * ℓ + 2) := Nat.pow_le_pow_left this _
        _ = (n + 1) ^ (4 * ℓ + 4) := by rw [← pow_mul]; ring_nf
    calc (N + 1) * (m + ℓ + d + 2) * (m + 2) ^ (2 * ℓ + 2)
        ≤ d ^ ℓ * ((n + 1) ^ 2 * d) * (n + 1) ^ (4 * ℓ + 4) := by gcongr
      _ = (n + 1) ^ (4 * ℓ + 6) * d ^ (ℓ + 1) := by ring
      _ ≤ (n + 1) ^ (10 * ℓ) * d ^ (2 * ℓ) := by
        gcongr <;> omega
  -- part 2
  have hlen2 : (contsSpec m ℓ d (memH G)).length * m ≤ Q := by
    have e1 : (contsSpec m ℓ d (memH G)).length ≤ d ^ (2 * ℓ) :=
      le_trans hcs (le_trans hfam.le (Nat.pow_le_pow_right (by omega) (by omega)))
    have e2 : m ≤ (n + 1) ^ (10 * ℓ) := by
      calc m ≤ (n + 1) ^ 2 := by nlinarith
        _ ≤ _ := Nat.pow_le_pow_right hn1' (by omega)
    calc _ ≤ d ^ (2 * ℓ) * (n + 1) ^ (10 * ℓ) := Nat.mul_le_mul e1 e2
      _ = Q := by rw [hQ]; ring
  set E : ℝ := (2 : ℝ) ^ (c₁ * RingCSPSpecTspRand.trRate n)
  have hE1 : 1 ≤ E := Real.one_le_rpow (by norm_num) (mul_nonneg hc₁.le (RMinLam_rate_nonneg _))
  have hterm : ∀ K ∈ contsSpec m ℓ d (memH G), ∀ i ∈ List.range m,
      (rCountLam c' (restrictG G (insert i K)) : ℝ) ≤ k * E := by
    intro K hK i _
    have hKc : K ∈ hConts G := by
      unfold hConts
      rw [← contsSpec_toFinset _ _ _ _ hdc hℓ1]
      exact List.mem_toFinset.2 hK
    have hKcard := ((hConts_card G hwf hn1).2 K hKc).1
    have hlen : (restrictG G (insert i K)).arcs.length ≤ 2 * ℓ * d + 1 := by
      have h1 := RMinLam_restrict_len G (insert i K)
      have h2 := Finset.card_insert_le i K
      have h3 : K.card + 1 ≤ 2 * ℓ * d + 1 := Nat.add_le_add_right hKcard.le 1
      exact h1.trans (h2.trans h3)
    have harcs : ((restrictG G (insert i K)).arcs.length : ℝ) ≤
        (⌈a₀⌉₊ : ℕ) * (restrictG G (insert i K)).n *
          Real.logb 2 ((restrictG G (insert i K)).n + 4) ^ 2 := by
      have h1 : ((restrictG G (insert i K)).arcs.length : ℝ) ≤ ((2 * ℓ * d + 1 : ℕ) : ℝ) := by
        exact_mod_cast hlen
      refine h1.trans ((ha₀ n hn1).trans ?_)
      show a₀ * n * Real.logb 2 ((n : ℝ) + 4) ^ 2 ≤
        (⌈a₀⌉₊ : ℕ) * n * Real.logb 2 ((n : ℝ) + 4) ^ 2
      have : (0 : ℝ) ≤ n * Real.logb 2 ((n : ℝ) + 4) ^ 2 := by positivity
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right (Nat.le_ceil a₀) this
    replace harcs := harcs.trans (le_add_of_nonneg_right zero_le_one)
    exact hk (restrictG G (insert i K)) (restrictG_wellFormed G hwf _).1 hn harcs
  have hpart2 : ((((contsSpec m ℓ d (memH G)).map fun K =>
      ((List.range m).map fun i => rCountLam c' (restrictG G (insert i K))).sum).sum : ℕ) : ℝ)
      ≤ (contsSpec m ℓ d (memH G)).length * ((List.range m).length * (k * E)) := by
    apply RMinLam_sum_le
    intro K hK
    exact RMinLam_sum_le _ _ _ (hterm K hK)
  rw [List.length_range] at hpart2
  have hp1r : (((N + 1) * (m + ℓ + d + 2) * (m + 2) ^ (2 * ℓ + 2) : ℕ) : ℝ) ≤ Q := by
    exact_mod_cast hP1
  have hl2r : ((contsSpec m ℓ d (memH G)).length : ℝ) * m ≤ Q := by exact_mod_cast hlen2
  have hRR : (2 : ℝ) ^ (aR * RingCSPSpecTspRand.trRate n) ≤ (2 : ℝ) ^ (max aR 0 * RingCSPSpecTspRand.trRate n) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (RMinLam_rate_nonneg _))
  have hsplit : (2 : ℝ) ^ ((max aR 0 + c₁) * RingCSPSpecTspRand.trRate n) = (2 : ℝ) ^ (max aR 0 * RingCSPSpecTspRand.trRate n) * E := by
    rw [add_mul, Real.rpow_add (by norm_num)]
  have htm : (rMinLam c' G : ℝ) = (((N + 1) * (m + ℓ + d + 2) * (m + 2) ^ (2 * ℓ + 2) : ℕ) : ℝ) +
      ((((contsSpec m ℓ d (memH G)).map fun K =>
      ((List.range m).map fun i => rCountLam c' (restrictG G (insert i K))).sum).sum : ℕ) : ℝ) := by
    unfold rMinLam; rw [Nat.cast_add]
  rw [htm, hsplit]
  push_cast
  have hk0 : (0 : ℝ) ≤ k := by positivity
  have hX0 : (0 : ℝ) ≤ (2 : ℝ) ^ (max aR 0 * RingCSPSpecTspRand.trRate n) := by positivity
  have hQ0 : (0 : ℝ) ≤ Q := by positivity
  have h2 : ((contsSpec m ℓ d (memH G)).length : ℝ) * (m * (k * E)) ≤ Q * (k * E) := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hl2r (by positivity)
  have hQX : (Q : ℝ) ≤ (2 : ℝ) ^ (max aR 0 * RingCSPSpecTspRand.trRate n) := hQR.trans hRR
  have h3 : (Q : ℝ) * (k * E) ≤ (2 : ℝ) ^ (max aR 0 * RingCSPSpecTspRand.trRate n) * (k * E) :=
    mul_le_mul_of_nonneg_right hQX (by positivity)
  have h4 : (Q : ℝ) ≤ (2 : ℝ) ^ (max aR 0 * RingCSPSpecTspRand.trRate n) * E := by nlinarith
  have hp1' : ((N : ℝ) + 1) * (m + ℓ + d + 2) * (m + 2) ^ (2 * ℓ + 2) ≤ Q := by exact_mod_cast hP1
  have hp2' := hpart2
  push_cast at hp2'
  nlinarith

end RingCSP.TspRand
