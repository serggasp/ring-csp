module

public import RingCSP.Zamir.ZDefs

@[expose] public section

namespace RingCSP.Zamir

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecCont RingCSPSpecZamir RingCSP.Cont RingCSP.Cont.SC

/-- Unit helper: a multiplier in `[1, p)` gives two distinct products mod `p`. -/
theorem ZMulColl_ne (p : ℕ) (hp : p.Prime) (y y' : ℕ) (hy : y < p) (hy' : y' < p) (hne : y ≠ y')
    (b : ℕ) (hb : b ∈ Finset.Ico 1 p) : b * y % p ≠ b * y' % p := by
  have := Fact.mk hp
  rw [Finset.mem_Ico] at hb
  intro h
  have h1 := (ZMod.natCast_eq_natCast_iff' _ _ _).mpr h
  push_cast at h1
  have hb0 : (b : ZMod p) ≠ 0 := by
    intro h0
    have h2 := (ZMod.natCast_eq_natCast_iff' b 0 p).mp (by rw [Nat.cast_zero, h0])
    rw [Nat.zero_mod, Nat.mod_eq_of_lt hb.2] at h2
    omega
  have hyy : (y : ZMod p) ≠ y' := by
    intro h0
    have h2 := (ZMod.natCast_eq_natCast_iff' y y' p).mp h0
    rw [Nat.mod_eq_of_lt hy, Nat.mod_eq_of_lt hy'] at h2
    exact hne h2
  exact hyy (mul_left_cancel₀ hb0 h1)

/-- Unit helper: equal remainders and equal quotients give equal numbers. -/
theorem ZMulColl_eq_of (R a a' : ℕ) (h : a % R = a' % R) (hd : a / R = a' / R) : a = a' := by
  have h1 := Nat.div_add_mod a R
  have h2 := Nat.div_add_mod a' R
  rw [hd, h] at h1
  exact h1.symm.trans h2

/-- Unit helper: the integer difference is `R` times the difference of the quotients. -/
theorem ZMulColl_diff (R a a' : ℕ) (h : a % R = a' % R) :
    (a : ℤ) - (a' : ℤ) = (R : ℤ) * (((a / R : ℕ) : ℤ) - ((a' / R : ℕ) : ℤ)) := by
  have h1 : (R : ℤ) * ((a / R : ℕ) : ℤ) + ((a % R : ℕ) : ℤ) = (a : ℤ) := by
    exact_mod_cast Nat.div_add_mod a R
  have h2 : (R : ℤ) * ((a' / R : ℕ) : ℤ) + ((a' % R : ℕ) : ℤ) = (a' : ℤ) := by
    exact_mod_cast Nat.div_add_mod a' R
  rw [h] at h1
  linear_combination h2 - h1

/-- Unit helper: a difference of two quotients bounded by `M` lies in `[-M, M]`. -/
theorem ZMulColl_rng (A A' M : ℕ) (h : A ≤ M) (h' : A' ≤ M) :
    -(M : ℤ) ≤ (A : ℤ) - (A' : ℤ) ∧ (A : ℤ) - (A' : ℤ) ≤ M := by
  constructor <;> omega

/-- Unit helper: an integer difference of naturals that is zero means equality. -/
theorem ZMulColl_int0 (A A' : ℕ) (h : (A : ℤ) - (A' : ℤ) = 0) : A = A' := by
  omega

/-- Unit helper: the value of the interval minus zero has `2 M` elements. -/
theorem ZMulColl_card (M : ℕ) : ((Finset.Icc (-(M : ℤ)) (M : ℤ)).erase 0).card = 2 * M := by
  rw [Finset.card_erase_of_mem (Finset.mem_Icc.mpr ⟨by simp, by simp⟩), Int.card_Icc]
  omega

theorem mulHash_lt (p R b y : ℕ) (hR : 1 ≤ R) : mulHash p R b y < R := by
  unfold mulHash
  rw [Nat.max_eq_left hR]
  exact Nat.mod_lt _ (by omega)

/-- At most `2 ⌊(p−1)/R⌋` multipliers `b ∈ [1, p)` make two distinct residues collide. -/
theorem mulHash_coll_card (p : ℕ) (hp : p.Prime) (R : ℕ) (hR : 1 ≤ R) (y y' : ℕ) (hy : y < p)
    (hy' : y' < p) (hne : y ≠ y') :
    ((Finset.Ico 1 p).filter fun b => mulHash p R b y = mulHash p R b y').card ≤
      2 * ((p - 1) / R) := by
  have := Fact.mk hp
  have hmp : max p 1 = p := Nat.max_eq_left hp.one_lt.le
  have hmR : max R 1 = R := Nat.max_eq_left hR
  have hmh : ∀ b, mulHash p R b y = b * y % p % R := fun b => by
    unfold mulHash; rw [hmp, hmR]
  have hmh' : ∀ b, mulHash p R b y' = b * y' % p % R := fun b => by
    unfold mulHash; rw [hmp, hmR]
  have hu : ∀ c z : ℕ, (((c * z % p : ℕ) : ℤ) : ZMod p) = (c : ZMod p) * (z : ZMod p) := by
    intro c z
    rw [Int.cast_natCast, ZMod.natCast_mod, Nat.cast_mul]
  rw [← ZMulColl_card ((p - 1) / R)]
  refine Finset.card_le_card_of_injOn
    (fun b => (((b * y % p) / R : ℕ) : ℤ) - (((b * y' % p) / R : ℕ) : ℤ)) ?_ ?_
  · intro b hb
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hb
    obtain ⟨⟨hb1, hbp⟩, hcoll⟩ := hb
    rw [hmh, hmh'] at hcoll
    have hA : b * y % p / R ≤ (p - 1) / R :=
      Nat.div_le_div_right (Nat.le_sub_one_of_lt (Nat.mod_lt _ hp.pos))
    have hA' : b * y' % p / R ≤ (p - 1) / R :=
      Nat.div_le_div_right (Nat.le_sub_one_of_lt (Nat.mod_lt _ hp.pos))
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_Icc.mpr (ZMulColl_rng _ _ _ hA hA')⟩
    intro h0
    have h0' : (((b * y % p) / R : ℕ) : ℤ) - (((b * y' % p) / R : ℕ) : ℤ) = 0 := h0
    have hq := ZMulColl_int0 _ _ h0'
    exact ZMulColl_ne p hp y y' hy hy' hne b (Finset.mem_Ico.mpr ⟨hb1, hbp⟩)
      (ZMulColl_eq_of R _ _ hcoll hq)
  · intro b hb b' hb' hfb
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hb hb'
    obtain ⟨⟨hb1, hbp⟩, hc⟩ := hb
    obtain ⟨⟨hb1', hbp'⟩, hc'⟩ := hb'
    rw [hmh, hmh'] at hc hc'
    have hfb' : (((b * y % p) / R : ℕ) : ℤ) - (((b * y' % p) / R : ℕ) : ℤ)
        = (((b' * y % p) / R : ℕ) : ℤ) - (((b' * y' % p) / R : ℕ) : ℤ) := hfb
    have hD : ((b * y % p : ℕ) : ℤ) - ((b * y' % p : ℕ) : ℤ)
        = ((b' * y % p : ℕ) : ℤ) - ((b' * y' % p : ℕ) : ℤ) := by
      rw [ZMulColl_diff R _ _ hc, ZMulColl_diff R _ _ hc', hfb']
    have hZ := congrArg (Int.cast : ℤ → ZMod p) hD
    simp only [Int.cast_sub, hu] at hZ
    have hprod : ((b : ZMod p) - (b' : ZMod p)) * ((y : ZMod p) - (y' : ZMod p)) = 0 := by
      linear_combination hZ
    have hyy : (y : ZMod p) - (y' : ZMod p) ≠ 0 := by
      refine sub_ne_zero.mpr (fun h0 => hne ?_)
      have h2 := (ZMod.natCast_eq_natCast_iff' y y' p).mp h0
      rwa [Nat.mod_eq_of_lt hy, Nat.mod_eq_of_lt hy'] at h2
    have hbb : (b : ZMod p) = (b' : ZMod p) :=
      sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hyy)
    have h3 := (ZMod.natCast_eq_natCast_iff' b b' p).mp hbb
    rwa [Nat.mod_eq_of_lt hbp, Nat.mod_eq_of_lt hbp'] at h3

end RingCSP.Zamir
