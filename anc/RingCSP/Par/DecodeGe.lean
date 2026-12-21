module

public import RingCSP.Par.CoefT
public import RingCSP.Par.OrdT

@[expose] public section

namespace RingCSP.Par

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecWRate RingCSPSpecParity

theorem decode_ge {n W : ℕ} (I : PInst n) (𝓕 : Finset (Finset (Fin n)))
    (h𝓕 : ∀ X, Odd (I.extCount X) ↔ X ∈ 𝓕) (w : Fin n → ℕ) (hw : ∀ v, w v ≤ W)
    (ω : Fin n → Fin (2 * n)) :
    wStar 𝓕 w ≤ WithTop.map (fun i => i / Bp n) (ordT (∑ X : Finset (Fin n), (I.extCount X : PRing (Dp n W)) *
        tT (Dp n W) ^ eSum (eExp n w ω) X)) := by
  classical
  have hBpos : 0 < Bp n := by unfold Bp; omega
  induction hz : ordT (∑ X : Finset (Fin n), (I.extCount X : PRing (Dp n W)) *
      tT (Dp n W) ^ eSum (eExp n w ω) X) using WithTop.recTopCoe with
  | top => exact le_top
  | coe i =>
    obtain ⟨hiD, hne, -⟩ := ordT_eq_coe hz
    obtain ⟨X, hX𝓕, hXi⟩ : ∃ X ∈ 𝓕, eSum (eExp n w ω) X = i := by
      by_contra hno
      apply hne
      rw [coefT_sum (Dp n W) Finset.univ (fun X => I.extCount X)
        (fun X => eSum (eExp n w ω) X) hiD]
      apply Finset.sum_eq_zero
      intro X hX
      rw [Finset.mem_filter] at hX
      have hodd : ¬ Odd (I.extCount X) := fun ho =>
        hno ⟨X, (h𝓕 X).1 ho, hX.2⟩
      rw [Nat.not_odd_iff_even] at hodd
      obtain ⟨m, hm⟩ := hodd
      rw [hm]
      push_cast
      show ((m : ZMod 2) + m) = 0
      rw [← two_mul]
      have : (2 : ZMod 2) = 0 := rfl
      rw [this, zero_mul]
    have hsplit : eSum (eExp n w ω) X = Bp n * wsum w X + osum ω X := by
      unfold eSum eExp wsum osum
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    have hω : osum ω X < Bp n := by
      unfold osum Bp
      have h1 : ∑ v ∈ X, (ω v : ℕ) ≤ ∑ _v ∈ X, 2 * n :=
        Finset.sum_le_sum fun v _ => by have := (ω v).isLt; omega
      rw [Finset.sum_const, smul_eq_mul] at h1
      have h2 : X.card ≤ n := by
        simpa using Finset.card_le_univ X
      nlinarith
    have hdiv : i / Bp n = wsum w X := by
      rw [← hXi, hsplit, Nat.mul_add_div hBpos, Nat.div_eq_of_lt hω, add_zero]
    show wStar 𝓕 w ≤ ((i / Bp n : ℕ) : WithTop ℕ)
    rw [hdiv]
    exact Finset.inf_le hX𝓕

end RingCSP.Par
