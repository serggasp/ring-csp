module

public import RingCSP.Par.DecodeGe

@[expose] public section

namespace RingCSP.Par

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecWRate RingCSPSpecParity

theorem decode_eq {n W : ℕ} (I : PInst n) (𝓕 : Finset (Finset (Fin n)))
    (h𝓕 : ∀ X, Odd (I.extCount X) ↔ X ∈ 𝓕) (w : Fin n → ℕ) (hw : ∀ v, w v ≤ W)
    (ω : Fin n → Fin (2 * n)) (hiso : IsoUnique (minFam 𝓕 w) ω) :
    WithTop.map (fun i => i / Bp n) (ordT (∑ X : Finset (Fin n), (I.extCount X : PRing (Dp n W)) *
        tT (Dp n W) ^ eSum (eExp n w ω) X)) = wStar 𝓕 w := by
  classical
  have hBpos : 0 < Bp n := by unfold Bp; omega
  obtain ⟨X₀, hX₀m, hX₀u⟩ := hiso
  have hX₀𝓕 : X₀ ∈ 𝓕 := (Finset.mem_filter.mp hX₀m).1
  have hX₀w : ((wsum w X₀ : ℕ) : WithTop ℕ) = wStar 𝓕 w := (Finset.mem_filter.mp hX₀m).2
  have hbound : ∀ X : Finset (Fin n), osum ω X < Bp n := by
    intro X
    unfold osum Bp
    have h1 : ∑ v ∈ X, (ω v : ℕ) ≤ ∑ _v ∈ X, 2 * n :=
      Finset.sum_le_sum fun v _ => by have := (ω v).isLt; omega
    rw [Finset.sum_const, smul_eq_mul] at h1
    have h2 : X.card ≤ n := by
      simpa using Finset.card_le_univ X
    nlinarith
  have hsplit : ∀ X : Finset (Fin n), eSum (eExp n w ω) X = Bp n * wsum w X + osum ω X := by
    intro X
    unfold eSum eExp wsum osum
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  have hwsum_le : ∀ X : Finset (Fin n), wsum w X ≤ n * W := by
    intro X
    unfold wsum
    calc ∑ v ∈ X, w v ≤ ∑ _v ∈ X, W := Finset.sum_le_sum fun v _ => hw v
      _ = X.card * W := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ n * W := by
        gcongr
        simpa using Finset.card_le_univ X
  -- every member of 𝓕 other than X₀ has strictly larger exponent than X₀
  have hgt : ∀ X ∈ 𝓕, X ≠ X₀ → eSum (eExp n w ω) X₀ < eSum (eExp n w ω) X := by
    intro X hX hne
    rw [hsplit, hsplit]
    rcases Nat.lt_or_ge (wsum w X₀) (wsum w X) with hlt | hge
    · have h1 : Bp n * (wsum w X₀ + 1) ≤ Bp n * wsum w X := Nat.mul_le_mul_left _ hlt
      rw [mul_add, mul_one] at h1
      have := hbound X₀
      linarith
    · have hle : wsum w X₀ ≤ wsum w X := by
        have hXle : wStar 𝓕 w ≤ ((wsum w X : ℕ) : WithTop ℕ) := Finset.inf_le hX
        rw [← hX₀w] at hXle
        exact WithTop.coe_le_coe.mp hXle
      have heq : wsum w X = wsum w X₀ := le_antisymm hge hle
      have hXmin : X ∈ minFam 𝓕 w := Finset.mem_filter.mpr ⟨hX, by rw [heq]; exact hX₀w⟩
      have := hX₀u X hXmin hne
      rw [heq]
      linarith
  have hD : eSum (eExp n w ω) X₀ ≤ Dp n W := by
    rw [hsplit]
    have h1 := hwsum_le X₀
    have h2 := hbound X₀
    have h3 : Bp n * wsum w X₀ ≤ Bp n * (n * W) := Nat.mul_le_mul_left _ h1
    unfold Dp
    rw [mul_add, mul_one]
    linarith
  have hkey_ge : ∀ X ∈ 𝓕, eSum (eExp n w ω) X₀ ≤ eSum (eExp n w ω) X := by
    intro X hX
    by_cases hne : X = X₀
    · rw [hne]
    · exact (hgt X hX hne).le
  set z : PRing (Dp n W) := ∑ X : Finset (Fin n), (I.extCount X : PRing (Dp n W)) *
    tT (Dp n W) ^ eSum (eExp n w ω) X with hz_def
  have hcoef_sum : ∀ j ≤ Dp n W, coefT z j = ∑ X ∈ Finset.univ.filter
      (fun X => eSum (eExp n w ω) X = j), ((I.extCount X : ℕ) : ZMod (2 ^ 1)) := by
    intro j hj
    rw [hz_def]
    exact coefT_sum (Dp n W) Finset.univ (fun X => I.extCount X)
      (fun X => eSum (eExp n w ω) X) hj
  -- even counts outside 𝓕
  have heven : ∀ X, X ∉ 𝓕 → ((I.extCount X : ℕ) : ZMod (2 ^ 1)) = 0 := by
    intro X hnot
    have hev : ¬ Odd (I.extCount X) := fun ho => hnot ((h𝓕 X).1 ho)
    rw [Nat.not_odd_iff_even] at hev
    obtain ⟨m, hm⟩ := hev
    rw [hm]
    push_cast
    show ((m : ZMod 2) + m) = 0
    rw [← two_mul]
    have : (2 : ZMod 2) = 0 := rfl
    rw [this, zero_mul]
  have hzero : ∀ j < eSum (eExp n w ω) X₀, coefT z j = 0 := by
    intro j hj
    rw [hcoef_sum j (by omega)]
    apply Finset.sum_eq_zero
    intro X hX
    obtain ⟨-, hXj⟩ := Finset.mem_filter.mp hX
    apply heven
    intro hX𝓕
    have := hkey_ge X hX𝓕
    omega
  have hcoef : coefT z (eSum (eExp n w ω) X₀) ≠ 0 := by
    rw [hcoef_sum _ hD]
    have hmem : X₀ ∈ Finset.univ.filter
        (fun X => eSum (eExp n w ω) X = eSum (eExp n w ω) X₀) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    rw [← Finset.add_sum_erase _ _ hmem]
    have hrest : ∑ X ∈ (Finset.univ.filter
        (fun X => eSum (eExp n w ω) X = eSum (eExp n w ω) X₀)).erase X₀,
        ((I.extCount X : ℕ) : ZMod (2 ^ 1)) = 0 := by
      apply Finset.sum_eq_zero
      intro X hX
      obtain ⟨hne, hXm⟩ := Finset.mem_erase.mp hX
      obtain ⟨-, hXj⟩ := Finset.mem_filter.mp hXm
      apply heven
      intro hX𝓕
      have := hgt X hX𝓕 hne
      omega
    rw [hrest, add_zero]
    have hodd : ((I.extCount X₀ : ℕ) : ZMod (2 ^ 1)) = 1 :=
      (ZMod.natCast_eq_one_iff_odd).mpr ((h𝓕 X₀).2 hX₀𝓕)
    rw [hodd]
    exact one_ne_zero
  have hz : ordT z = ((eSum (eExp n w ω) X₀ : ℕ) : WithTop ℕ) := by
    apply le_antisymm
    · exact ordT_le z hD hcoef
    · induction hzz : ordT z using WithTop.recTopCoe with
      | top => exact le_top
      | coe j =>
        have hj := ordT_eq_coe hzz
        apply WithTop.coe_le_coe.mpr
        by_contra hlt
        push_neg at hlt
        exact hj.2.1 (hzero j hlt)
  rw [hz]
  show (((eSum (eExp n w ω) X₀ / Bp n : ℕ)) : WithTop ℕ) = wStar 𝓕 w
  rw [← hX₀w]
  congr 1
  rw [hsplit, Nat.mul_add_div hBpos, Nat.div_eq_of_lt (hbound X₀), add_zero]

end RingCSP.Par
