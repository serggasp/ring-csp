module

public import RingCSP.Zamir.ZInstSets
public import RingCSP.Cont.SCParams

@[expose] public section

namespace RingCSP.Zamir

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecCont RingCSPSpecZamir RingCSP.Cont RingCSP.Cont.SC

/-- Every element of `zAll` is the set and weight of an index of the instance. -/
theorem ZInstWF_index (t : LECT) (r r' : List ℕ) (x : List ℕ × ℕ) (hx : x ∈ zAll t r r') :
    ∃ j < (zInst t r r').m, (zInst t r r').setOf j = x.1.toFinset ∧
      (zInst t r r').wtOf j = x.2 := by
  obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hx
  have hlen : j < (zAll t r r').length := hj
  refine ⟨j, by rw [zInst_m]; exact hlen, ?_, ?_⟩
  · unfold SCInst.setOf
    have hs : (zInst t r r').sets = (zAll t r r').map Prod.fst := rfl
    rw [hs, List.getD_eq_getElem _ _ (by simpa using hlen), List.getElem_map, hget]
  · unfold SCInst.wtOf
    have hw : (zInst t r r').wt = (zAll t r r').map Prod.snd := rfl
    rw [hw, List.getD_eq_getElem _ _ (by simpa using hlen), List.getElem_map, hget]

/-- Every element of a set of the instance is below `n`. -/
theorem ZInstWF_lt (t : LECT) (r r' : List ℕ) (hlen : (zEs r).length = zBm (zm t)) (j : ℕ)
    (hj : j < (zInst t r r').m) (u : ℕ) (hu : u ∈ (zInst t r r').setOf j) :
    u < (zInst t r r').n := by
  rw [zInst_n]
  have hN : zN t r = zR t (zEs r) + zm t + zS4 t (zEs r) + zPad := rfl
  rw [hN]
  rcases zInst_cases t r r' j hj with ⟨i, hi, p, _, _, hset, _⟩ | ⟨a, ha, l, hl, hset, _⟩ |
    ⟨k, hk, hset, _⟩
  · rw [hset] at hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    obtain ⟨h1, h2⟩ := zHash_lt t r r' hlen (Nat.pair (zEdge t i).1 p.1)
    obtain ⟨h3, h4⟩ := zHash_lt t r r' hlen (Nat.pair (zEdge t i).2.1 p.1)
    rcases hu with rfl | rfl | rfl <;> omega
  · rw [hset] at hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl <;> omega
  · rw [hset] at hu
    simp only [Finset.mem_singleton] at hu
    subst hu
    omega

/-- The instance is well formed. -/
theorem ZInstWF_wf (t : LECT) (hwf : (toLEC t).WellFormed) (r : List ℕ)
    (hlen : (zEs r).length = zBm (zm t)) (r' : List ℕ) : (zInst t r r').WellFormed := by
  refine ⟨?_, ?_, ?_⟩
  · show ((zAll t r r').map Prod.snd).length = ((zAll t r r').map Prod.fst).length
    rw [List.length_map, List.length_map]
  · intro F hF u hu
    have hF' : F ∈ (zAll t r r').map Prod.fst := hF
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hF'
    obtain ⟨j, hj, hset, -⟩ := ZInstWF_index t r r' x hx
    apply ZInstWF_lt t r r' hlen j hj u
    rw [hset]
    exact List.mem_toFinset.mpr hu
  · intro w hw
    have hw' : w ∈ (zAll t r r').map Prod.snd := hw
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw'
    obtain ⟨j, hj, -, hwt⟩ := ZInstWF_index t r r' x hx
    rw [zInst_W, ← hwt]
    rcases zInst_cases t r r' j hj with ⟨i, hi, p, hp, -, -, hwt'⟩ | ⟨_, _, _, _, -, hwt'⟩ |
      ⟨_, _, -, hwt'⟩
    · rw [hwt']
      have hi' : i < t.2.2.length := hi
      have he : zEdge t i ∈ t.2.2 := by
        unfold zEdge
        rw [List.getD_eq_getElem _ _ hi']
        exact List.getElem_mem hi'
      have hpw : p.2 ≤ zW t := (hwf (zEdge t i) he).2.2.2 p hp
      omega
    · rw [hwt']; omega
    · rw [hwt']; omega

/-- The cardinality of each set is at most `3`. -/
theorem ZInstWF_card (t : LECT) (r r' : List ℕ) :
    ∀ i < (zInst t r r').m, ((zInst t r r').setOf i).card ≤ 3 := by
  intro i hi
  rcases zInst_cases t r r' i hi with ⟨_, _, _, _, _, hset, _⟩ | ⟨_, _, _, _, hset, _⟩ |
    ⟨_, _, hset, _⟩
  · rw [hset]; exact Finset.card_le_three
  · rw [hset]; exact Finset.card_le_two.trans (by norm_num)
  · rw [hset, Finset.card_singleton]; norm_num

/-- The instances are well formed, `k = 3`, `κ ≤ 1/3`, and the parameters of `scAnswer` fit. -/
theorem zInst_wf (t : LECT) (hwf : (toLEC t).WellFormed) (r : List ℕ)
    (hlen : (zEs r).length = zBm (zm t)) (r' : List ℕ) :
    (zInst t r r').WellFormed ∧ 2 ^ 81 ≤ (zInst t r r').n ∧ zm t + 4 ≤ (zInst t r r').n ∧
      (∀ i < (zInst t r r').m, ((zInst t r r').setOf i).card ≤ 3) ∧
      ((3 : ℕ) : ℝ) / Real.sqrt (Real.logb 2 ((zInst t r r').n : ℝ)) ≤ 1 / 3 ∧
      1 ≤ scL (zInst t r r').n ∧ 2 * scK (zInst t r r') * scL (zInst t r r').n ≤ (zInst t r r').n := by
  have hPad : zPad = 2 ^ 81 := rfl
  have hN : (zInst t r r').n = zR t (zEs r) + zm t + zS4 t (zEs r) + zPad := zInst_n t r r'
  have hN2 : 2 ^ 81 ≤ (zInst t r r').n := by
    rw [hN, ← hPad]; omega
  have hpad4 : 4 ≤ zPad := by rw [hPad]; norm_num
  have h4 : zm t + 4 ≤ (zInst t r r').n := by
    rw [hN]; omega
  have hcard := ZInstWF_card t r r'
  have hκ : ((3 : ℕ) : ℝ) / Real.sqrt (Real.logb 2 ((zInst t r r').n : ℝ)) ≤ 1 / 3 := by
    have hn0 : 0 < (zInst t r r').n := lt_of_lt_of_le (by norm_num) hN2
    have hnR : (0 : ℝ) < ((zInst t r r').n : ℝ) := by exact_mod_cast hn0
    have hL : (81 : ℝ) ≤ Real.logb 2 ((zInst t r r').n : ℝ) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) hnR,
        show (81 : ℝ) = ((81 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact_mod_cast hN2
    have h81 : Real.sqrt 81 = 9 := by
      rw [show (81 : ℝ) = 9 ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    have hs9 : (9 : ℝ) ≤ Real.sqrt (Real.logb 2 ((zInst t r r').n : ℝ)) := by
      rw [← h81]
      exact Real.sqrt_le_sqrt hL
    have hpos : 0 < Real.sqrt (Real.logb 2 ((zInst t r r').n : ℝ)) := by linarith
    rw [div_le_iff₀ hpos]
    push_cast
    linarith
  have hn2 : 2 ≤ (zInst t r r').n := by omega
  obtain ⟨hL1, hL2⟩ := scL_facts (zInst t r r').n 3 hn2 (by norm_num) hκ
  have hK := (scK_le (zInst t r r') 3 (by norm_num) hcard).1
  refine ⟨ZInstWF_wf t hwf r hlen r', hN2, h4, hcard, hκ, hL1, ?_⟩
  calc 2 * scK (zInst t r r') * scL (zInst t r r').n ≤ 2 * 3 * scL (zInst t r r').n :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 2 hK) le_rfl
    _ ≤ (zInst t r r').n := hL2

end RingCSP.Zamir
