module

public import RingCSP.SpaceLogW.GalOrth

@[expose] public section

namespace RingCSP.SpaceLogW

open RingCSPSpecSpaceLogW

/-- **M4** helper: for `e, j < r`, `r ∣ r − e + j` iff `j = e`. -/
theorem LemSpaceW_dvd_iff (r e j : ℕ) (he : e < r) (hj : j < r) :
    r ∣ r - e + j ↔ j = e := by
  constructor
  · rintro ⟨k, hk⟩
    have hk2 : k < 2 := by
      by_contra h
      push_neg at h
      have h2 : r * 2 ≤ r * k := Nat.mul_le_mul_left r h
      omega
    interval_cases k
    · omega
    · omega
  · rintro rfl
    exact ⟨1, by omega⟩

/-- **M4** helper: `q^β − 1` is coprime to `q`. -/
theorem LemSpaceW_coprime (q β : ℕ) (hq : q.Prime) (hβ : 1 ≤ β) :
    Nat.Coprime (q ^ β - 1) q := by
  rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hq]
  intro hd
  have hqd : q ∣ q ^ β := dvd_pow_self q (by omega)
  have h1 : q ∣ q ^ β - (q ^ β - 1) := Nat.dvd_sub hqd hd
  have hpos : 1 ≤ q ^ β := Nat.one_le_pow _ _ hq.pos
  have h2 : q ^ β - (q ^ β - 1) = 1 := by omega
  rw [h2] at h1
  exact hq.one_lt.ne' (Nat.dvd_one.1 h1)

/-- **M4.** Paper `lem:space-w`, every `β`. -/
theorem lemSpaceW : LemSpaceW := by
  intro q ν β hq hν hβ f hf
  refine ⟨galRing_isUnit_natCast q ν f _ (LemSpaceW_coprime q β hq hβ),
    galRing_injective q ν β f hq hβ hf, card_teichSet q ν β f hq hν hβ hf, ?_⟩
  intro P hP e he
  have hsum : ∀ y ∈ teichSet q ν β f,
      y ^ (q ^ β - 1 - e) * Polynomial.aeval y P
        = ∑ j ∈ Finset.range (q ^ β - 1), P.coeff j • y ^ (q ^ β - 1 - e + j) := by
    intro y _
    rw [Polynomial.aeval_eq_sum_range' hP, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_smul_comm, pow_add]
  have hterm : ∀ j ∈ Finset.range (q ^ β - 1),
      ∑ y ∈ teichSet q ν β f, P.coeff j • y ^ (q ^ β - 1 - e + j)
        = if j = e then P.coeff j • ((q ^ β - 1 : ℕ) : GalRing q ν f) else 0 := by
    intro j hj
    have hj' : j < q ^ β - 1 := Finset.mem_range.1 hj
    rw [← Finset.smul_sum, teich_orth q ν β f hq hν hβ hf]
    by_cases h : j = e
    · rw [if_pos ((LemSpaceW_dvd_iff _ _ _ he hj').2 h), if_pos h]
    · rw [if_neg (fun hd => h ((LemSpaceW_dvd_iff _ _ _ he hj').1 hd)), if_neg h, smul_zero]
  rw [Finset.sum_congr rfl hsum, Finset.sum_comm, Finset.sum_congr rfl hterm,
    Finset.sum_ite_eq', if_pos (Finset.mem_range.2 he), zsmul_eq_mul, mul_comm]

end RingCSP.SpaceLogW
