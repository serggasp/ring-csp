module

public import RingCSP.Cont.SCDefs
public import RingCSP.Cont.WLex

@[expose] public section

namespace RingCSP.Cont.SC

open Finset RingCSPSpecCont RingCSP.Cont

/-- `(n + t)^n ≤ 3^t n^n` (from `1 + x ≤ eˣ` and `e < 3`). -/
private theorem add_pow_le_three (n t : ℕ) : (n + t) ^ n ≤ 3 ^ t * n ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using Nat.one_le_pow t 3 (by norm_num)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have key : ((n : ℝ) + t) ^ n ≤ 3 ^ t * (n : ℝ) ^ n := by
    have h1 : (n : ℝ) + t = n * (1 + t / n) := by field_simp
    rw [h1, mul_pow, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    calc (1 + (t : ℝ) / n) ^ n ≤ Real.exp (t / n) ^ n := by
          gcongr
          linarith [Real.add_one_le_exp ((t : ℝ) / n)]
      _ = Real.exp t := by
          rw [← Real.exp_nat_mul]
          congr 1
          field_simp
      _ = Real.exp 1 ^ t := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ 3 ^ t := by
          gcongr
          have := Real.exp_one_lt_d9
          linarith
  exact_mod_cast key

/-- `Σ_{s ≤ t} C(n, s) · t^t n^{n−t} ≤ (n + t)^n` for `t ≤ n`. -/
private theorem sum_choose_mul_le (n t : ℕ) (ht : t ≤ n) :
    (∑ s ∈ range (t + 1), n.choose s) * (t ^ t * n ^ (n - t)) ≤ (n + t) ^ n := by
  rw [add_comm n t, add_pow, sum_mul]
  calc ∑ s ∈ range (t + 1), n.choose s * (t ^ t * n ^ (n - t))
      ≤ ∑ s ∈ range (t + 1), t ^ s * n ^ (n - s) * n.choose s := by
        refine sum_le_sum fun s hs => ?_
        have hs : s ≤ t := Nat.lt_succ_iff.mp (mem_range.mp hs)
        rw [mul_comm (n.choose s)]
        refine Nat.mul_le_mul_right _ ?_
        have e1 : t ^ t = t ^ s * t ^ (t - s) := by rw [← pow_add]; congr 1; omega
        have e2 : n ^ (n - s) = n ^ (t - s) * n ^ (n - t) := by rw [← pow_add]; congr 1; omega
        rw [e1, e2, mul_assoc]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ht _))
    _ ≤ ∑ s ∈ range (n + 1), t ^ s * n ^ (n - s) * n.choose s := by
        refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => Nat.zero_le _
        exact range_subset_range.mpr (by omega)

/-- The number of subsets of `range n` of size `≤ t`. -/
private theorem card_small_subsets (n t : ℕ) :
    ((range n).powerset.filter fun X => X.card ≤ t).card = ∑ s ∈ range (t + 1), n.choose s := by
  rw [card_eq_sum_card_fiberwise (f := Finset.card) (t := range (t + 1))]
  · refine sum_congr rfl fun s hs => ?_
    have hs : s ≤ t := Nat.lt_succ_iff.mp (mem_range.mp hs)
    rw [show n.choose s = ((range n).powersetCard s).card by simp]
    congr 1
    ext X
    simp only [mem_filter, mem_powerset, mem_powersetCard]
    constructor
    · rintro ⟨⟨h1, -⟩, h2⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, h2 ▸ hs⟩, h2⟩
  · intro X hX
    simp only [coe_filter, mem_powerset, Set.mem_ofPred_eq] at hX
    simpa [Nat.lt_succ_iff] using hX.2

theorem famLe_memSC_card_lt (I : SCInst) (k : ℕ) (hwf : I.WellFormed) (hk1 : 1 ≤ k)
    (hk : ∀ i < I.m, (I.setOf i).card ≤ k) (hℓ : 1 ≤ scL I.n) (h2 : 2 * k * scL I.n ≤ I.n) :
    (famLe I.m (scL I.n) (memSC I)).card < scD I.n k ^ scL I.n := by
  set n := I.n with hn
  set ℓ := scL I.n with hℓdef
  set t := k * ℓ with htdef
  have ht1 : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have htn : 2 * t ≤ n := by rw [htdef, ← mul_assoc]; exact h2
  have hnpos : 0 < n := by omega
  -- step 1: members are determined by their unions
  have hcard : (famLe I.m ℓ (memSC I)).card ≤
      ((range n).powerset.filter fun X => X.card ≤ t).card := by
    refine card_le_card_of_injOn (unionOf I) ?_ ?_
    · intro S hS
      simp only [famLe, coe_filter, mem_powerset, Set.mem_ofPred_eq] at hS
      obtain ⟨hSm, hSl, -⟩ := hS
      simp only [coe_filter, mem_powerset, Set.mem_ofPred_eq]
      constructor
      · intro x hx
        simp only [unionOf, mem_biUnion] at hx
        obtain ⟨i, hi, hx⟩ := hx
        have him : i < I.m := mem_range.mp (hSm hi)
        simp only [SCInst.setOf, List.mem_toFinset] at hx
        rw [List.getD_eq_getElem _ _ him] at hx
        exact mem_range.mpr (hwf.2.1 _ (List.getElem_mem _) x hx)
      · calc (unionOf I S).card ≤ ∑ i ∈ S, (I.setOf i).card := card_biUnion_le
          _ ≤ ∑ _i ∈ S, k := sum_le_sum fun i hi => hk i (mem_range.mp (hSm hi))
          _ = S.card * k := by rw [sum_const, smul_eq_mul]
          _ ≤ ℓ * k := Nat.mul_le_mul_right _ hSl
          _ = t := by rw [htdef, mul_comm]
    · intro S hS T hT hST
      simp only [famLe, coe_filter, mem_powerset, Set.mem_ofPred_eq] at hS hT
      obtain ⟨hSm, -, hSmem⟩ := hS
      obtain ⟨hTm, -, hTmem⟩ := hT
      simp only [memSC, decide_eq_true_eq] at hSmem hTmem
      have h1 := hSmem.2 T (mem_powerset.mpr hTm) hST.symm
      have h2 := hTmem.2 S (mem_powerset.mpr hSm) hST
      exact lexWt_inj _ _ _ le_rfl S T hSm hTm (le_antisymm h1 h2)
  rw [card_small_subsets] at hcard
  -- step 2: the binomial estimate
  set q := 6 * n / t with hq
  have hdl : scD I.n k ^ ℓ = (q + 1) ^ t := by
    rw [scD, ← pow_mul, htdef]
  rw [hdl]
  refine lt_of_le_of_lt hcard ?_
  have hlt : 3 * n < (q + 1) * t := by
    have h6 : 6 * n < t * (q + 1) := Nat.lt_mul_div_succ (6 * n) (show 0 < t by omega)
    rw [mul_comm t] at h6
    omega
  have hpos : 0 < t ^ t * n ^ (n - t) := by positivity
  refine lt_of_mul_lt_mul_right (a := t ^ t * n ^ (n - t)) ?_ (Nat.zero_le _)
  calc (∑ s ∈ range (t + 1), n.choose s) * (t ^ t * n ^ (n - t)) ≤ (n + t) ^ n :=
        sum_choose_mul_le n t (by omega)
    _ ≤ 3 ^ t * n ^ n := add_pow_le_three n t
    _ = (3 * n) ^ t * n ^ (n - t) := by
        rw [mul_pow, mul_assoc, ← pow_add]; congr 2; omega
    _ < ((q + 1) * t) ^ t * n ^ (n - t) :=
        Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left hlt (by omega)) (by positivity)
    _ = (q + 1) ^ t * (t ^ t * n ^ (n - t)) := by rw [mul_pow, mul_assoc]

end RingCSP.Cont.SC
