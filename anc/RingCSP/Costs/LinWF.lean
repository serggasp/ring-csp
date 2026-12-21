module

public import RingCSP.Costs.CostDefs

@[expose] public section

namespace RingCSP.Costs

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecGroup3 RingCSPSpecCosts

theorem LinWF_getD_le (W : ℕ) (row : List ℕ) (hr : ∀ x ∈ row, x ≤ W) (i : ℕ) :
    row.getD i 0 ≤ W := by
  by_cases h : i < row.length
  · rw [List.getD_eq_getElem _ _ h]
    exact hr _ (List.getElem_mem h)
  · rw [List.getD_eq_default _ _ (by omega)]
    exact Nat.zero_le _

theorem LinWF_single_coeff (s : ℕ) (l : List ℕ) (W : ℕ) (e : Fin s →₀ ℕ) :
    |(PVal.poly s [(l, (1 : ℤ))]).coeff e| ≤ (2 : ℤ) ^ W := by
  unfold PVal.poly
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    MvPolynomial.coeff_monomial]
  have h1 : (1 : ℤ) ≤ 2 ^ W := one_le_pow₀ (by norm_num)
  split_ifs
  · simpa using h1
  · simp only [abs_zero]
    positivity

theorem LinWF_mem_C (s : ℕ) (I : LInst) (c : PConstr) (hc : c ∈ (toPInst s I).C) :
    ∃ i < I.n, c.scope = [i] ∧ c.table = [[(List.replicate s 0, 1)], [(colL s I.a i, 1)]] := by
  simp only [toPInst, linCons, List.mem_map, List.mem_range] at hc
  obtain ⟨c', ⟨i, hi, rfl⟩, rfl⟩ := hc
  exact ⟨i, hi, rfl, rfl⟩

theorem toPInst_wellFormed (s : ℕ) (I : LInst) (hI : I.WellFormed s) :
    (toPInst s I).WellFormed s := by
  obtain ⟨hF, ha, hrows⟩ := hI
  refine ⟨hF, ?_⟩
  intro c hc
  obtain ⟨i, hi, hs, ht⟩ := LinWF_mem_C s I c hc
  rw [hs, ht]
  refine ⟨?_, by simp, by simp, ?_⟩
  · intro x hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact hi
  · intro p hp
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl
    · refine ⟨?_, fun e => LinWF_single_coeff s _ I.W e⟩
      intro tm htm
      simp only [List.mem_singleton] at htm
      subst htm
      refine ⟨by simp, fun e he => ?_⟩
      have h0 : e = 0 := List.eq_of_mem_replicate he
      omega
    · refine ⟨?_, fun e => LinWF_single_coeff s _ I.W e⟩
      intro tm htm
      simp only [List.mem_singleton] at htm
      subst htm
      refine ⟨by simp [colL], fun e he => ?_⟩
      simp only [colL, List.mem_map, List.mem_range] at he
      obtain ⟨j, hj, rfl⟩ := he
      have hjmem : I.a.getD j [] ∈ I.a := by
        rw [List.getD_eq_getElem _ _ (by omega)]
        exact List.getElem_mem _
      obtain ⟨hlen, hle⟩ := hrows _ hjmem
      exact LinWF_getD_le I.W _ hle i

theorem toPInst_totalWidth (s : ℕ) (I : LInst) : (toPInst s I).totalWidth = I.n := by
  simp [PInst.totalWidth, toPInst, linCons, List.map_map, Function.comp_def]

theorem toPInst_width (s : ℕ) (I : LInst) : ∀ cc ∈ (toPInst s I).C, cc.scope.length ≤ 1 := by
  intro cc hcc
  obtain ⟨i, _, hs, _⟩ := LinWF_mem_C s I cc hcc
  rw [hs]
  simp

theorem toPInst_deg (s : ℕ) (I : LInst) : (toPInst s I).deg = I.n * I.W := by
  simp [PInst.deg, toPInst, linCons]

end RingCSP.Costs
