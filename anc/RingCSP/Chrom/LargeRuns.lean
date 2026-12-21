module

public import RingCSP.Chrom.ChDefs
public import RingCSP.Chrom.CoreSem
public import RingCSP.Chrom.CoreCount
public import RingCSP.Chrom.CoreRuns
public import RingCSP.Chrom.BruteSem
public import RingCSP.Chrom.BruteRuns
public import RingCSP.Chrom.CompactWF

@[expose] public section

namespace RingCSP.Chrom

open RingCSPSpec RingCSPSpecUniform RingCSPSpecValue RingCSPSpecChrom RingCSP.Value RingCSP.Unif Groundwork

private theorem LargeRuns_size_nat (x : ℕ) : size x ≤ x + 1 := by
  rw [size_nat]
  have : Nat.size x ≤ x := Nat.size_le.2 (Nat.lt_two_pow_self)
  omega

private theorem LargeRuns_size_list {α : Type} [HasSize α] (l : List α) (k : ℕ)
    (h : ∀ x ∈ l, size x ≤ k) : size l ≤ l.length * (k + 1) + 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := h a (by simp)
    have hl := ih (fun x hx => h x (by simp [hx]))
    simp only [size_list, List.map_cons, List.sum_cons, List.length_cons] at hl ⊢
    nlinarith

private theorem LargeRuns_mem_endpts {E : List (ℕ × ℕ)} {x : ℕ} (hx : x ∈ endpts E) :
    ∃ e ∈ E, x = e.1 ∨ x = e.2 := by
  simp only [endpts, List.mem_dedup, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
    or_false] at hx
  exact hx

private theorem LargeRuns_length_endpts (E : List (ℕ × ℕ)) :
    (endpts E).length ≤ 2 * E.length := by
  unfold endpts
  refine (List.dedup_sublist _).length_le.trans ?_
  induction E with
  | nil => simp
  | cons a E ih => simp only [List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil] at ih ⊢; omega

private theorem LargeRuns_arith (m P X a b c d : ℕ) (hX1 : (m + 2) ^ 2 ≤ X) (hX2 : P ≤ X)
    (ha : a ≤ 2 * m + 1 + (m * (4 * m + 1) + 1) + (2 * m + 2))
    (hb : b ≤ 2 * m + 2 + (2 * m * (2 * m + 1) + 1) + (m * (4 * m + 1) + 1))
    (hc : c ≤ b) (hd : d ≤ P + 1) : max (a + b) (4 * (c + d) + 8) + 1 ≤ 128 * X := by
  have hsq : (m + 2) ^ 2 = m * m + 4 * m + 4 := by ring
  rw [Nat.add_one_le_iff, max_lt_iff]
  constructor <;> nlinarith

/-- **H15.** -/
theorem large_runs : ∃ e : ℕ, ∀ (g : CG) (q : ℕ), CGOK g → g.1 ≤ 2 * g.2.length → 1 ≤ q →
    q ≤ 2 * g.2.length + 1 →
    ∃ t Sz : ℕ, t ≤ (q ^ (2 * g.2.length / q) * (g.2.length + 2)) ^ e ∧
      Sz ≤ (q ^ (2 * g.2.length / q) * (g.2.length + 2)) ^ e ∧
      largeM.Runs (g, q) t Sz (colAns g q) := by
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
  have hszq : size q ≤ 2 * m + 2 := (LargeRuns_size_nat q).trans (by omega)
  have hszE : size g.2 ≤ m * (4 * m + 1) + 1 := by
    refine (LargeRuns_size_list g.2 (4 * m) fun e he => ?_).trans (by rw [← hm])
    obtain ⟨h1, h2, -⟩ := hg e he
    rw [size_prod]
    have := LargeRuns_size_nat e.1
    have := LargeRuns_size_nat e.2
    omega
  have hszV : size (endpts g.2) ≤ 2 * m * (2 * m + 1) + 1 := by
    refine (LargeRuns_size_list (endpts g.2) (2 * m) fun x hx => ?_).trans ?_
    · obtain ⟨e, he, hx⟩ := LargeRuns_mem_endpts hx
      obtain ⟨h1, h2, -⟩ := hg e he
      have := LargeRuns_size_nat x
      omega
    · have := LargeRuns_length_endpts g.2
      rw [← hm] at this
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ this) _
  have hszI : size ((q, endpts g.2, g.2) : CoreSt) ≤ 2 * m + 2 + (2 * m * (2 * m + 1) + 1)
      + (m * (4 * m + 1) + 1) := by
    simp only [size_prod]
    omega
  have hszG : size (g, q) ≤ 2 * m + 1 + (m * (4 * m + 1) + 1) + (2 * m + 2) := by
    simp only [size_prod]
    have := LargeRuns_size_nat g.1
    omega
  -- the number of colourings
  have hcard : q * s.2.1.length ≤ 2 * m := by
    have := card_core s hinv (by rw [hs1]; exact hdeg)
    rw [hs1] at this
    omega
  have hn' : s.2.1.length ≤ 2 * m / q := by
    rw [Nat.le_div_iff_mul_le hq1, mul_comm]
    exact hcard
  set P := q ^ (2 * m / q) with hPdef
  have hP : s.1 ^ s.2.1.length ≤ P := by
    rw [hs1]
    exact Nat.pow_le_pow_right hq1 hn'
  have hP1 : 1 ≤ P := Nat.one_le_pow _ _ hq1
  have hszP : size (s.1 ^ s.2.1.length) ≤ P + 1 := (LargeRuns_size_nat _).trans (by omega)
  have hlenV := LargeRuns_length_endpts g.2
  rw [← hm] at hlenV
  -- the final bounds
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
  refine ⟨_, _, ?_, ?_, hR⟩
  · refine le_trans ?_ hB
    have : t1 ≤ 2 * m + 1 := by omega
    nlinarith
  · refine le_trans ?_ hB
    have hX1 : (m + 2) ^ 2 ≤ (m + 2) ^ 2 * P := Nat.le_mul_of_pos_right _ hP1
    have hX2 : P ≤ (m + 2) ^ 2 * P := Nat.le_mul_of_pos_left _ (by positivity)
    have hsq : (m + 2) ^ 2 = m * m + 4 * m + 4 := by ring
    generalize size (g, q) = a at hszG ⊢
    generalize size ((q, endpts g.2, g.2) : CoreSt) = b at hszI hsz ⊢
    generalize size s = c at hsz ⊢
    generalize size (s.1 ^ s.2.1.length) = d at hszP ⊢
    generalize (m + 2) ^ 2 * P = X at hX1 hX2 ⊢
    exact LargeRuns_arith m P X a b c d hX1 hX2 hszG hszI hsz hszP

end RingCSP.Chrom
