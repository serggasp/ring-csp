module

public import RingCSP.Sparse2.PSDefs
public import RingCSP.Sparse2.PSExchange
public import RingCSP.Sparse2.PPRec
public import RingCSP.Sparse2.LLen
public import RingCSP.Cont.KDefs

@[expose] public section

namespace RingCSP.Sparse2

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecSpace2 RingCSPSpecSparsify RingCSPSpecSparsify2 RingCSP.ContSp RingCSP.WFree RingCSP.Cont

theorem PSCount_down (D : PSD) (hi : ℕ) : DownClosed (piSets (psI D)).length (psMem D hi) := by
  intro S T _ hTS hS
  unfold psMem at hS ⊢
  rw [decide_eq_true_eq] at hS ⊢
  intro T' hT' hc
  exact hS T' (Finset.powerset_mono.mpr hTS hT') hc

private theorem PSCount_card_le (D : PSD) (hok : PSDOK D) (hi : ℕ) :
    (famLe (piSets (psI D)).length (psRho D) (psMem D hi)).card ≤
      (lopListC (psLc D)).length * 2 ^ psRho D := by
  have hctx := (PSExchange_ok D hok hi).2
  have hsub : famLe (piSets (psI D)).length (psRho D) (psMem D hi) ⊆
      (psQs D hi).toFinset.biUnion (fun Q => Q.toFinset.powerset) := by
    intro T hT
    simp only [famLe, Finset.mem_filter, Finset.mem_powerset] at hT
    obtain ⟨_, hc, hm⟩ := hT
    unfold psMem at hm
    rw [decide_eq_true_eq] at hm
    obtain ⟨Q, hQ, hTQ⟩ := hm T (Finset.mem_powerset.mpr (le_refl _)) hc
    simp only [Finset.mem_biUnion, List.mem_toFinset, Finset.mem_powerset]
    exact ⟨Q, hQ, hTQ⟩
  have hQc : ∀ Q ∈ (psQs D hi).toFinset, (Q.toFinset.powerset).card = 2 ^ psRho D := by
    intro Q hQ
    rw [List.mem_toFinset] at hQ
    unfold psQs at hQ
    obtain ⟨g, _, hg⟩ := List.mem_filterMap.mp hQ
    have := ((PPRec_spec (psPpCtx D hi) (psRho D) hctx g).2 Q hg).2.2.1
    rw [Finset.card_powerset, this]
  calc (famLe (piSets (psI D)).length (psRho D) (psMem D hi)).card
      ≤ ((psQs D hi).toFinset.biUnion (fun Q => Q.toFinset.powerset)).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ Q ∈ (psQs D hi).toFinset, (Q.toFinset.powerset).card := Finset.card_biUnion_le
    _ = ∑ _Q ∈ (psQs D hi).toFinset, 2 ^ psRho D := Finset.sum_congr rfl hQc
    _ = (psQs D hi).toFinset.card * 2 ^ psRho D := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (psQs D hi).length * 2 ^ psRho D :=
        Nat.mul_le_mul_right _ (List.toFinset_card_le _)
    _ ≤ (lopListC (psLc D)).length * 2 ^ psRho D := by
        apply Nat.mul_le_mul_right
        unfold psQs
        exact List.length_filterMap_le _ _

theorem PSCount_lt (D : PSD) (hok : PSDOK D)
    (hρ : Real.logb 2 ((psDd D : ℝ) * psJ D) ≤ psRho D) (hi : ℕ) :
    (famLe (piSets (psI D)).length (psRho D) (psMem D hi)).card <
      psDN (psDd D) (psJ D) (psRho D) ^ psRho D := by
  have hlc := (PSExchange_ok D hok hi).1
  have hL := LLen_le (psLc D) hlc
  have hcard := PSCount_card_le D hok hi
  obtain ⟨_, hd, hr, hj, _⟩ := hok
  set d := psDd D
  set j := psJ D
  set ρ := psRho D
  set L := (lopListC (psLc D)).length
  set q := (48 * j + ρ - 1) / ρ with hqdef
  have hq : 48 * j ≤ q * ρ := by
    have h1 := Nat.div_add_mod (48 * j + ρ - 1) ρ
    have h2 := Nat.mod_lt (48 * j + ρ - 1) (by omega : 0 < ρ)
    rw [Nat.mul_comm] at h1
    generalize q * ρ = t at h1 ⊢
    generalize (48 * j + ρ - 1) % ρ = r at h1 h2
    omega
  have hN : lcN (psLc D) = (d * j) ^ 2 := rfl
  have hA : lcA (psLc D) = d * ρ := rfl
  have hC : lcC (psLc D) = d * (j - ρ) := rfl
  rw [hN, hA, hC] at hL
  -- real facts
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hrR : (1 : ℝ) ≤ ρ := by exact_mod_cast hr
  have hjρ : ((j - ρ : ℕ) : ℝ) ≤ j := by exact_mod_cast Nat.sub_le j ρ
  have hqR : 48 * (j : ℝ) ≤ q * ρ := by exact_mod_cast hq
  have hx2 : (2 : ℝ) ≤ d * j := by
    have : 2 ≤ d * j := by nlinarith
    exact_mod_cast this
  have hpow : (d : ℝ) * j ≤ 2 ^ ρ := by
    have hpos : (0 : ℝ) < d * j := by linarith
    have := (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) hpos).mp hρ
    rwa [Real.rpow_natCast] at this
  have hq0 : (0 : ℝ) < q := by
    have hj0 : (0 : ℝ) < j := by
      have : 0 < j := by omega
      exact_mod_cast this
    have : (0 : ℝ) < q * ρ := by linarith
    by_contra h
    have h' : (q : ℝ) ≤ 0 := not_lt.mp h
    have : (q : ℝ) * ρ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h' (by linarith)
    linarith
  -- the base of the exponent
  have hbase : 16 * Real.exp 1 * ((d * (j - ρ) : ℕ) : ℝ) / ((d * ρ : ℕ) : ℝ) ≤ q := by
    push_cast
    have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hdρ : (0 : ℝ) < d * ρ := by positivity
    rw [div_le_iff₀ hdρ]
    have hjs : (0 : ℝ) ≤ ((j - ρ : ℕ) : ℝ) := Nat.cast_nonneg _
    have he0 : 0 < Real.exp 1 := Real.exp_pos 1
    calc 16 * Real.exp 1 * ((d : ℝ) * ((j - ρ : ℕ) : ℝ))
        ≤ 16 * 3 * ((d : ℝ) * j) := by
          apply mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left hjρ (by linarith))
            (by positivity) (by norm_num)
      _ = d * (48 * j) := by ring
      _ ≤ d * (q * ρ) := mul_le_mul_of_nonneg_left hqR (by linarith)
      _ = q * (d * ρ) := by ring
  have hbase0 : 0 ≤ 16 * Real.exp 1 * ((d * (j - ρ) : ℕ) : ℝ) / ((d * ρ : ℕ) : ℝ) := by
    positivity
  have hX : (16 * Real.exp 1 * ((d * (j - ρ) : ℕ) : ℝ) / ((d * ρ : ℕ) : ℝ)) ^ (d * ρ) ≤
      (q : ℝ) ^ (d * ρ) := pow_le_pow_left₀ hbase0 hbase _
  -- the polynomial factor
  have hpoly : (2 : ℝ) ^ ρ * (16 * (((d * j) ^ 2 : ℕ) : ℝ) ^ 4) < 2 ^ (14 * ρ) := by
    push_cast
    set x : ℝ := d * j
    have h13 : x ^ 13 ≤ ((2 : ℝ) ^ ρ) ^ 13 := pow_le_pow_left₀ (by linarith) hpow _
    have hx8 : 0 < x ^ 8 := by positivity
    have hx5 : (32 : ℝ) ≤ x ^ 5 := by
      calc (32 : ℝ) = 2 ^ 5 := by norm_num
        _ ≤ x ^ 5 := pow_le_pow_left₀ (by norm_num) hx2 _
    have e1 : (2 : ℝ) ^ (14 * ρ) = 2 ^ ρ * ((2 : ℝ) ^ ρ) ^ 13 := by
      rw [← pow_mul, ← pow_add]; ring_nf
    rw [e1]
    have h2ρ : (0 : ℝ) < 2 ^ ρ := by positivity
    apply mul_lt_mul_of_pos_left _ h2ρ
    have : 16 * (x ^ 2) ^ 4 < x ^ 13 := by
      have : x ^ 13 = x ^ 8 * x ^ 5 := by ring
      rw [this, ← pow_mul]
      norm_num
      nlinarith
    linarith
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have hfin : (L : ℝ) * 2 ^ ρ < (psDN d j ρ : ℝ) ^ ρ := by
    have eD : (psDN d j ρ : ℝ) ^ ρ = 2 ^ (14 * ρ) * (q : ℝ) ^ (d * ρ) := by
      unfold psDN
      rw [← hqdef]
      rw [pow_mul (2 : ℝ) 14 ρ, pow_mul (q : ℝ) d ρ, ← mul_pow]
      push_cast
      ring
    rw [eD]
    have hqp : (0 : ℝ) < (q : ℝ) ^ (d * ρ) := pow_pos hq0 _
    calc (L : ℝ) * 2 ^ ρ
        ≤ 16 * (((d * j) ^ 2 : ℕ) : ℝ) ^ 4 *
            (16 * Real.exp 1 * ((d * (j - ρ) : ℕ) : ℝ) / ((d * ρ : ℕ) : ℝ)) ^ (d * ρ) * 2 ^ ρ :=
          mul_le_mul_of_nonneg_right hL (by positivity)
      _ ≤ 16 * (((d * j) ^ 2 : ℕ) : ℝ) ^ 4 * (q : ℝ) ^ (d * ρ) * 2 ^ ρ := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left hX (by positivity)
      _ = (2 ^ ρ * (16 * (((d * j) ^ 2 : ℕ) : ℝ) ^ 4)) * (q : ℝ) ^ (d * ρ) := by ring
      _ < 2 ^ (14 * ρ) * (q : ℝ) ^ (d * ρ) := mul_lt_mul_of_pos_right hpoly hqp
  have hcR : ((famLe (piSets (psI D)).length ρ (psMem D hi)).card : ℝ) ≤ (L : ℝ) * 2 ^ ρ := by
    exact_mod_cast hcard
  exact_mod_cast lt_of_le_of_lt hcR hfin

end RingCSP.Sparse2
