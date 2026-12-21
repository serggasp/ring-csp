module

public import RingCSP.Zamir.ZInstSets

@[expose] public section

namespace RingCSP.Zamir

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecCont RingCSPSpecZamir RingCSP.Cont RingCSP.Cont.SC

/-- Every cover has weight at least `base = Mw (m + R − K)`. -/
theorem zInst_weight_ge (t : LECT) (r r' : List ℕ) (hlen : (zEs r).length = zBm (zm t))
    (S : Finset ℕ) (hS : (zInst t r r').IsCover S) : zBase t r ≤ (zInst t r r').weight S := by
  classical
  -- the positions `R + i` (`i < m`) and `R + m + l` (`l < S4`) form the interval `U`
  set U : Finset ℕ := Finset.Ico (zR t (zEs r)) (zR t (zEs r) + (zm t + zS4 t (zEs r))) with hU
  have hUcard : U.card = zm t + zS4 t (zEs r) := by
    rw [hU, Nat.card_Ico]; omega
  -- every position of `U` is covered by a set of `S`
  have hUcov : U ⊆ S.biUnion (fun j => (zInst t r r').setOf j ∩ U) := by
    intro u hu
    have h1 : u ∈ S.biUnion (zInst t r r').setOf := by
      rw [hS.2, zInst_n, Finset.mem_range]
      rw [hU, Finset.mem_Ico] at hu
      unfold zN
      omega
    obtain ⟨j, hjS, huj⟩ := Finset.mem_biUnion.mp h1
    exact Finset.mem_biUnion.mpr ⟨j, hjS, Finset.mem_inter.mpr ⟨huj, hu⟩⟩
  -- each set `j` of the instance meets `U` in at most one position, with cost at least `Mw`
  have hterm : ∀ j, j < (zInst t r r').m →
      zMw t * ((zInst t r r').setOf j ∩ U).card ≤ (zInst t r r').wtOf j := by
    intro j hj
    rcases zInst_cases t r r' j hj with
      ⟨i, hi, p, hp, hne, hset, hwt⟩ | ⟨a, ha, l, hl, hset, hwt⟩ | ⟨k, hk, hset, hwt⟩
    · have hh1 := zHash_lt t r r' hlen (Nat.pair (zEdge t i).1 p.1)
      have hh2 := zHash_lt t r r' hlen (Nat.pair (zEdge t i).2.1 p.1)
      have hcard : ((zInst t r r').setOf j ∩ U).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro x hx y hy
        simp only [Finset.mem_inter, hset, Finset.mem_insert, Finset.mem_singleton, hU,
          Finset.mem_Ico] at hx hy
        omega
      have h1 : zMw t * ((zInst t r r').setOf j ∩ U).card ≤ zMw t := by
        have := Nat.mul_le_mul_left (zMw t) hcard
        rwa [mul_one] at this
      rw [hwt]
      omega
    · have hcard : ((zInst t r r').setOf j ∩ U).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro x hx y hy
        simp only [Finset.mem_inter, hset, Finset.mem_insert, Finset.mem_singleton, hU,
          Finset.mem_Ico] at hx hy
        omega
      have h1 : zMw t * ((zInst t r r').setOf j ∩ U).card ≤ zMw t := by
        have := Nat.mul_le_mul_left (zMw t) hcard
        rwa [mul_one] at this
      rw [hwt]
      exact h1
    · have hempty : (zInst t r r').setOf j ∩ U = ∅ := by
        ext x
        simp only [Finset.mem_inter, hset, Finset.mem_singleton, hU, Finset.mem_Ico]
        constructor
        · rintro ⟨h1, h2, h3⟩
          exfalso
          omega
        · intro h
          simp at h
      rw [hempty, Finset.card_empty, mul_zero]
      exact Nat.zero_le _
  -- double counting: `|U| ≤ Σ_{j ∈ S} |setOf j ∩ U|`
  have hcount : U.card ≤ ∑ j ∈ S, ((zInst t r r').setOf j ∩ U).card := by
    calc U.card ≤ (S.biUnion (fun j => (zInst t r r').setOf j ∩ U)).card :=
          Finset.card_le_card hUcov
      _ ≤ ∑ j ∈ S, ((zInst t r r').setOf j ∩ U).card := Finset.card_biUnion_le
  have hmul : zMw t * U.card ≤ ∑ j ∈ S, zMw t * ((zInst t r r').setOf j ∩ U).card := by
    rw [← Finset.mul_sum]
    exact Nat.mul_le_mul_left _ hcount
  have hsum : ∑ j ∈ S, zMw t * ((zInst t r r').setOf j ∩ U).card ≤ (zInst t r r').weight S := by
    unfold SCInst.weight
    apply Finset.sum_le_sum
    intro j hjS
    exact hterm j (hS.1 j hjS)
  unfold zBase
  rw [← hUcard]
  exact le_trans hmul hsum

end RingCSP.Zamir
