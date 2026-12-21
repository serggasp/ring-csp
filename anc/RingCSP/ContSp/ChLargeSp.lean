module

public import RingCSP.Chrom.LargeRuns

@[expose] public section

namespace RingCSP.ContSp

open RingCSPSpec RingCSPSpecUniform RingCSPSpecValue RingCSPSpecChrom RingCSP.Value RingCSP.Chrom RingCSP.Unif Groundwork

private theorem ChS0_size_nat (x : ℕ) : size x ≤ x + 1 := by
  rw [size_nat]
  have : Nat.size x ≤ x := Nat.size_le.2 (Nat.lt_two_pow_self)
  omega

private theorem ChS0_size_list {α : Type} [HasSize α] (l : List α) (k : ℕ)
    (h : ∀ x ∈ l, size x ≤ k) : size l ≤ l.length * (k + 1) + 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := h a (by simp)
    have hl := ih (fun x hx => h x (by simp [hx]))
    simp only [size_list, List.map_cons, List.sum_cons, List.length_cons] at hl ⊢
    nlinarith

private theorem ChS0_mem_endpts {E : List (ℕ × ℕ)} {x : ℕ} (hx : x ∈ endpts E) :
    ∃ e ∈ E, x = e.1 ∨ x = e.2 := by
  simp only [endpts, List.mem_dedup, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
    or_false] at hx
  exact hx

private theorem ChS0_length_endpts (E : List (ℕ × ℕ)) :
    (endpts E).length ≤ 2 * E.length := by
  unfold endpts
  refine (List.dedup_sublist _).length_le.trans ?_
  induction E with
  | nil => simp
  | cons a E ih => simp only [List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil] at ih ⊢; omega

/-- A power `q^k` with `q ≤ 2m + 1`, `k ≤ 2m` has size `≤ 4m² + 2m + 2`: its bit length is at most
`(2m+1)·2m + 1`. -/
private theorem ChS0_size_pow (q k m : ℕ) (hq : q ≤ 2 * m + 1) (hk : k ≤ 2 * m) :
    size (q ^ k) ≤ 4 * m * m + 2 * m + 2 := by
  have hq' : q < 2 ^ (2 * m + 1) := lt_of_le_of_lt hq Nat.lt_two_pow_self
  have h1 : q ^ k ≤ (2 ^ (2 * m + 1)) ^ k := Nat.pow_le_pow_left hq'.le k
  have h2 : (2 ^ (2 * m + 1)) ^ k ≤ (2 ^ (2 * m + 1)) ^ (2 * m) :=
    Nat.pow_le_pow_right (by positivity) hk
  have h3 : (2 ^ (2 * m + 1)) ^ (2 * m) = 2 ^ ((2 * m + 1) * (2 * m)) :=
    (pow_mul 2 (2 * m + 1) (2 * m)).symm
  have h4 : q ^ k < 2 ^ ((2 * m + 1) * (2 * m) + 1) := by
    calc q ^ k ≤ 2 ^ ((2 * m + 1) * (2 * m)) := h1.trans (h2.trans h3.le)
      _ < 2 ^ ((2 * m + 1) * (2 * m) + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have h5 : Nat.size (q ^ k) ≤ (2 * m + 1) * (2 * m) + 1 := Nat.size_le.2 h4
  have h6 : (2 * m + 1) * (2 * m) = 4 * m * m + 2 * m := by ring
  rw [size_nat]
  rw [h6] at h5
  linarith

/-- The arithmetic of the space bound: every part is `≤ 4(m+2)²` or `≤ 8(m+2)²`, so the
maximum is `≤ (m+2)^9`. -/
private theorem ChS0_arith (m a b c d : ℕ) (ha : a ≤ 4 * (m + 2) ^ 2)
    (hb : b ≤ 8 * (m + 2) ^ 2) (hc : c ≤ b) (hd : d ≤ 4 * (m + 2) ^ 2) :
    max (a + b) (4 * (c + d) + 8) + 1 ≤ (m + 2) ^ 9 := by
  have hY : 2 ≤ m + 2 := by omega
  have h7 : 128 ≤ (m + 2) ^ 7 := le_trans (by norm_num) (Nat.pow_le_pow_left hY 7)
  have hX1 : 1 ≤ (m + 2) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have key : max (a + b) (4 * (c + d) + 8) + 1 ≤ 128 * (m + 2) ^ 2 := by
    generalize (m + 2) ^ 2 = X at ha hb hd hX1 ⊢
    rw [Nat.add_one_le_iff, max_lt_iff]
    constructor <;> omega
  have h9 : (m + 2) ^ 9 = (m + 2) ^ 2 * (m + 2) ^ 7 := by ring
  rw [h9]
  have := Nat.mul_le_mul_left ((m + 2) ^ 2) h7
  linarith

set_option maxHeartbeats 800000 in
/-- **Ch-S0.** `large_runs` with polynomial space. -/
theorem large_runs_sp : ∃ e : ℕ, ∀ (g : CG) (q : ℕ), CGOK g → g.1 ≤ 2 * g.2.length → 1 ≤ q →
    q ≤ 2 * g.2.length + 1 →
    ∃ t Sz : ℕ, t ≤ (q ^ (2 * g.2.length / q) * (g.2.length + 2)) ^ e ∧
      Sz ≤ (g.2.length + 2) ^ e ∧ largeM.Runs (g, q) t Sz (colAns g q) := by
  refine ⟨9, ?_⟩
  intro g q hg hn hq1 hq2
  set m := g.2.length with hm
  obtain ⟨s, t1, ht1, hR1, hs1, hinv, hcol, hdeg, hlenV, hlenE, hsz⟩ := coreM_runs g hg q
  have hR2 := bruteM_runs s
  have hval : (List.range (s.1 ^ s.2.1.length)).any (bruteOK s) = colAns g q := by
    rw [Bool.eq_iff_iff, brute_iff s hinv (hs1 ▸ hq1), hcol, stCol_init g hg q hq1,
      colAns_eq_true]
  rw [hval] at hR2
  have hR := Stepped.bind_runs (M := coreM) (N := Stepped.mapIn Prod.snd bruteM) hR1
    (Stepped.mapIn_runs (f := Prod.snd) (a := ((g, q), s)) hR2)
  -- the core's size
  have hq2' : q ≤ 2 * m + 1 := hq2
  have hszq : size q ≤ 2 * m + 2 := (ChS0_size_nat q).trans (by omega)
  have hszE : size g.2 ≤ m * (4 * m + 1) + 1 := by
    refine (ChS0_size_list g.2 (4 * m) fun e he => ?_).trans (by rw [← hm])
    obtain ⟨h1, h2, -⟩ := hg e he
    rw [size_prod]
    have := ChS0_size_nat e.1
    have := ChS0_size_nat e.2
    omega
  have hszV : size (endpts g.2) ≤ 2 * m * (2 * m + 1) + 1 := by
    refine (ChS0_size_list (endpts g.2) (2 * m) fun x hx => ?_).trans ?_
    · obtain ⟨e, he, hx⟩ := ChS0_mem_endpts hx
      obtain ⟨h1, h2, -⟩ := hg e he
      have := ChS0_size_nat x
      omega
    · have := ChS0_length_endpts g.2
      rw [← hm] at this
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ this) _
  have hszI : size ((q, endpts g.2, g.2) : CoreSt) ≤ 2 * m + 2 + (2 * m * (2 * m + 1) + 1)
      + (m * (4 * m + 1) + 1) := by
    simp only [size_prod]
    omega
  have hszG : size (g, q) ≤ 2 * m + 1 + (m * (4 * m + 1) + 1) + (2 * m + 2) := by
    simp only [size_prod]
    have := ChS0_size_nat g.1
    omega
  -- the number of colourings
  have hcard : q * s.2.1.length ≤ 2 * m := by
    have := card_core s hinv (by rw [hs1]; exact hdeg)
    rw [hs1] at this
    omega
  have hn' : s.2.1.length ≤ 2 * m / q := by
    rw [Nat.le_div_iff_mul_le hq1, mul_comm]
    exact hcard
  have hlen2 : s.2.1.length ≤ 2 * m := hn'.trans (Nat.div_le_self _ _)
  set P := q ^ (2 * m / q) with hPdef
  have hP : s.1 ^ s.2.1.length ≤ P := by
    rw [hs1]
    exact Nat.pow_le_pow_right hq1 hn'
  have hP1 : 1 ≤ P := Nat.one_le_pow _ _ hq1
  have hN : size (s.1 ^ s.2.1.length) ≤ 4 * m * m + 2 * m + 2 := by
    rw [hs1]
    exact ChS0_size_pow q _ m hq2' hlen2
  have hlenV := ChS0_length_endpts g.2
  rw [← hm] at hlenV
  -- the final bounds (time)
  have hB : 128 * ((m + 2) ^ 2 * P) ≤ (P * (m + 2)) ^ 9 := by
    have h2 : 2 ≤ P * (m + 2) := by nlinarith
    have h7 : 2 ^ 7 ≤ (P * (m + 2)) ^ 7 := Nat.pow_le_pow_left h2 7
    have hPP : (m + 2) ^ 2 * P ≤ (P * (m + 2)) ^ 2 := by
      have hPP2 : P ≤ P ^ 2 := by nlinarith
      calc (m + 2) ^ 2 * P ≤ (m + 2) ^ 2 * P ^ 2 := Nat.mul_le_mul_left _ hPP2
        _ = (P * (m + 2)) ^ 2 := by ring
    calc 128 * ((m + 2) ^ 2 * P) ≤ (P * (m + 2)) ^ 7 * (P * (m + 2)) ^ 2 :=
          Nat.mul_le_mul (by simpa using h7) hPP
      _ = (P * (m + 2)) ^ 9 := by ring
  have hM : 4 ≤ (m + 2) ^ 2 := by nlinarith
  -- the space bounds, polynomial in m
  have hA : size (g, q) ≤ 4 * (m + 2) ^ 2 := hszG.trans (by nlinarith)
  have hBs : size ((q, endpts g.2, g.2) : CoreSt) ≤ 8 * (m + 2) ^ 2 :=
    hszI.trans (by nlinarith)
  have hD : size (s.1 ^ s.2.1.length) ≤ 4 * (m + 2) ^ 2 := hN.trans (by nlinarith)
  refine ⟨_, _, ?_, ?_, hR⟩
  · refine le_trans ?_ hB
    have : t1 ≤ 2 * m + 1 := by omega
    nlinarith
  · exact ChS0_arith m _ _ _ _ hA hBs hsz hD

end RingCSP.ContSp
