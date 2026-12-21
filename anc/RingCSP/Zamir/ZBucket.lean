module

public import RingCSP.Zamir.ZMulColl

@[expose] public section

namespace RingCSP.Zamir

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecCont RingCSPSpecZamir RingCSP.Cont RingCSP.Cont.SC

/-- Unit helper: a product of two indicators summed over `range B` is the indicator of equality. -/
theorem ZBucket_ind (B u v : ℕ) (hu : u < B) (hv : v < B) :
    ∑ i ∈ Finset.range B, (if u = i then 1 else 0) * (if v = i then 1 else 0)
      = if u = v then 1 else 0 := by
  by_cases h : u = v
  · subst h
    simp [Finset.mem_range, hu]
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro i _
    by_cases h1 : u = i
    · subst h1
      simp [Ne.symm h]
    · simp [h1]

/-- Unit helper: the squared bucket loads, as a double sum over pairs. -/
theorem ZBucket_load (p B b : ℕ) (hB : 1 ≤ B) (Y : Finset ℕ) :
    ∑ i ∈ Finset.range B, ((Y.filter fun y => mulHash p B b y = i).card) ^ 2 =
      Y.card + ∑ x ∈ Y, ∑ y ∈ Y,
        (if x ≠ y ∧ mulHash p B b x = mulHash p B b y then 1 else 0) := by
  have hlt : ∀ y, mulHash p B b y < B := fun y => mulHash_lt p B b y hB
  have step : ∑ i ∈ Finset.range B, ((Y.filter fun y => mulHash p B b y = i).card) ^ 2 =
      ∑ i ∈ Finset.range B, ∑ x ∈ Y, ∑ y ∈ Y,
        (if mulHash p B b x = i then 1 else 0) * (if mulHash p B b y = i then 1 else 0) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.card_filter, sq, Finset.sum_mul_sum]
  have inner : ∀ x ∈ Y, ∑ i ∈ Finset.range B, ∑ y ∈ Y,
      (if mulHash p B b x = i then 1 else 0) * (if mulHash p B b y = i then 1 else 0)
        = ∑ y ∈ Y, if mulHash p B b x = mulHash p B b y then 1 else 0 := by
    intro x _
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => ZBucket_ind B _ _ (hlt x) (hlt y)
  have pair : ∀ x ∈ Y, ∀ y ∈ Y, (if mulHash p B b x = mulHash p B b y then 1 else 0)
      = (if x = y then 1 else 0) +
        (if x ≠ y ∧ mulHash p B b x = mulHash p B b y then 1 else 0) := by
    intro x _ y _
    by_cases h : x = y
    · subst h; simp
    · simp [h]
  rw [step, Finset.sum_comm]
  rw [Finset.sum_congr rfl fun x hx => inner x hx]
  rw [Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => pair x hx y hy]
  simp only [Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_congr rfl fun x hx => by rw [Finset.sum_ite_eq, if_pos hx]]
  simp

/-- Unit helper: summed over `b ∈ Ico 1 p`, the collision counts are at most
`t (t − 1) · 2 ⌊(p−1)/B⌋`. -/
theorem ZBucket_sum (p : ℕ) (hp : p.Prime) (B : ℕ) (hB : 1 ≤ B) (Y : Finset ℕ)
    (hY : ∀ y ∈ Y, y < p) :
    ∑ b ∈ Finset.Ico 1 p, ∑ x ∈ Y, ∑ y ∈ Y,
        (if x ≠ y ∧ mulHash p B b x = mulHash p B b y then 1 else 0)
      ≤ Y.card * (Y.card - 1) * (2 * ((p - 1) / B)) := by
  have h1 : ∀ x ∈ Y, ∀ y ∈ Y,
      (∑ b ∈ Finset.Ico 1 p, if x ≠ y ∧ mulHash p B b x = mulHash p B b y then 1 else 0)
        ≤ if x ≠ y then 2 * ((p - 1) / B) else 0 := by
    intro x hx y hy
    by_cases hxy : x = y
    · subst hxy; simp
    · have hxy' : x ≠ y := hxy
      rw [if_pos hxy']
      simp only [hxy', ne_eq, not_false_eq_true, true_and]
      rw [← Finset.card_filter]
      exact mulHash_coll_card p hp B hB x y (hY x hx) (hY y hy) hxy
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl fun x _ => Finset.sum_comm]
  calc _ ≤ ∑ x ∈ Y, ∑ y ∈ Y, (if x ≠ y then 2 * ((p - 1) / B) else 0) :=
        Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => h1 x hx y hy
    _ = ∑ x ∈ Y, (Y.card - 1) * (2 * ((p - 1) / B)) := by
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [← Finset.sum_erase_add Y _ hx, if_neg (by simp)]
        rw [Finset.sum_congr rfl (fun y hy => if_pos (Finset.ne_of_mem_erase hy).symm)]
        simp [Finset.card_erase_of_mem hx]
    _ = Y.card * (Y.card - 1) * (2 * ((p - 1) / B)) := by
        rw [Finset.sum_const, smul_eq_mul, mul_assoc]

/-- Bucketing (the averaging step): some multiplier has
`B Σ_i load_i² ≤ B |Y| + 2 |Y| (|Y| − 1)`. -/
theorem mulHash_bucket_exists (p : ℕ) (hp : p.Prime) (B : ℕ) (hB : 1 ≤ B) (Y : Finset ℕ)
    (hY : ∀ y ∈ Y, y < p) :
    ∃ b, 1 ≤ b ∧ b < p ∧
      B * ∑ i ∈ Finset.range B, ((Y.filter fun y => mulHash p B b y = i).card) ^ 2 ≤
        B * Y.card + 2 * Y.card * (Y.card - 1) := by
  have hsum := ZBucket_sum p hp B hB Y hY
  have hex : ∃ b ∈ Finset.Ico 1 p, B * (∑ x ∈ Y, ∑ y ∈ Y,
      (if x ≠ y ∧ mulHash p B b x = mulHash p B b y then 1 else 0))
        ≤ 2 * (Y.card * (Y.card - 1)) := by
    by_contra hcon
    push_neg at hcon
    have hne : (Finset.Ico 1 p).Nonempty := Finset.nonempty_Ico.mpr (by have := hp.two_le; omega)
    have hlt : (p - 1) * (2 * (Y.card * (Y.card - 1))) < B * ∑ b ∈ Finset.Ico 1 p,
        (∑ x ∈ Y, ∑ y ∈ Y, (if x ≠ y ∧ mulHash p B b x = mulHash p B b y then 1 else 0)) := by
      rw [Finset.mul_sum]
      have := Finset.sum_lt_sum_of_nonempty hne
        (fun b hb => hcon b hb : ∀ b ∈ Finset.Ico 1 p,
          2 * (Y.card * (Y.card - 1)) < B * (∑ x ∈ Y, ∑ y ∈ Y,
            (if x ≠ y ∧ mulHash p B b x = mulHash p B b y then 1 else 0)))
      simpa [Finset.sum_const, Nat.card_Ico, smul_eq_mul] using this
    have hq : B * ((p - 1) / B) ≤ p - 1 := Nat.mul_div_le (p - 1) B
    have h2 : B * ∑ b ∈ Finset.Ico 1 p, (∑ x ∈ Y, ∑ y ∈ Y,
        (if x ≠ y ∧ mulHash p B b x = mulHash p B b y then 1 else 0))
          ≤ B * (Y.card * (Y.card - 1) * (2 * ((p - 1) / B))) := Nat.mul_le_mul_left B hsum
    have h4 : (Y.card * (Y.card - 1) * 2) * (B * ((p - 1) / B))
        ≤ (Y.card * (Y.card - 1) * 2) * (p - 1) := Nat.mul_le_mul_left _ hq
    have h6 : B * ∑ b ∈ Finset.Ico 1 p, (∑ x ∈ Y, ∑ y ∈ Y,
        (if x ≠ y ∧ mulHash p B b x = mulHash p B b y then 1 else 0))
          ≤ (p - 1) * (2 * (Y.card * (Y.card - 1))) := by
      calc _ ≤ B * (Y.card * (Y.card - 1) * (2 * ((p - 1) / B))) := h2
        _ = (Y.card * (Y.card - 1) * 2) * (B * ((p - 1) / B)) := by ring
        _ ≤ (Y.card * (Y.card - 1) * 2) * (p - 1) := h4
        _ = (p - 1) * (2 * (Y.card * (Y.card - 1))) := by ring
    exact absurd hlt (not_lt.mpr h6)
  obtain ⟨b, hb, hbS⟩ := hex
  rw [Finset.mem_Ico] at hb
  refine ⟨b, hb.1, hb.2, ?_⟩
  rw [ZBucket_load p B b hB Y, mul_add]
  have h2 : 2 * Y.card * (Y.card - 1) = 2 * (Y.card * (Y.card - 1)) := by ring
  rw [h2]
  linarith

end RingCSP.Zamir
