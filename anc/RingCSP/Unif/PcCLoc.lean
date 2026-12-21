module

public import RingCSP.Unif.PcCDefs

@[expose] public section

namespace RingCSP.Unif

open RingCSP.Rcsp RingCSP.Rcsp.Pc MvPolynomial

/-- **PC15.** A ring with `1/k` (`k ≤ 4h+1`) mapping injectively to `ℚ` and to `ZMod M`. -/
theorem common_ring (c1 lam : ℕ) :
    ∃ (R : Type) (_ : CommRing R) (invR : ℕ → R) (ψ₁ : R →+* ℚ) (ψ₂ : R →+* ZMod (MC c1 lam)),
      Function.Injective ψ₁ ∧ ∀ k, 1 ≤ k → k ≤ 4 * hchC lam + 1 →
        ψ₁ (invR k) = (k : ℚ)⁻¹ ∧ ψ₂ (invR k) = ((invMod c1 lam k : ℕ) : ZMod (MC c1 lam)) := by
  classical
  set D : ℕ := DC lam with hD
  set N : ℕ := NC c1 lam with hN
  set M : ℕ := MC c1 lam with hM
  have hDpos : 0 < D := Nat.factorial_pos _
  have hNpos : 1 ≤ N := by simp [hN, NC]
  have hMD : M = D ^ N + 1 := rfl
  let R := Localization.Away (D : ℤ)
  have hu1 : IsUnit ((Int.castRingHom ℚ) (D : ℤ)) := by
    simp only [eq_intCast, Int.cast_natCast, isUnit_iff_ne_zero]
    exact_mod_cast hDpos.ne'
  -- inverse of D in ZMod M
  have hinv2 : ((D : ℕ) : ZMod M) * ((M - D ^ (N - 1) : ℕ) : ZMod M) = 1 := by
    have hle : D ^ (N - 1) ≤ M := by
      rw [hMD]
      have : D ^ (N - 1) ≤ D ^ N := Nat.pow_le_pow_right hDpos (Nat.sub_le _ _)
      omega
    rw [Nat.cast_sub hle, ZMod.natCast_self, zero_sub, mul_neg, Nat.cast_pow, ← pow_succ',
      Nat.sub_add_cancel hNpos]
    have h0 : ((D ^ N + 1 : ℕ) : ZMod M) = 0 := by rw [← hMD]; exact ZMod.natCast_self M
    push_cast at h0 ⊢
    linear_combination -h0
  have hu2 : IsUnit ((Int.castRingHom (ZMod M)) (D : ℤ)) := by
    simp only [eq_intCast, Int.cast_natCast]
    exact ⟨⟨_, _, hinv2, by rw [mul_comm]; exact hinv2⟩, rfl⟩
  let ψ₁ : R →+* ℚ := IsLocalization.Away.lift (D : ℤ) hu1
  let ψ₂ : R →+* ZMod M := IsLocalization.Away.lift (D : ℤ) hu2
  let invR : ℕ → R := fun k =>
    algebraMap ℤ R ((D / k : ℕ) : ℤ) * IsLocalization.Away.invSelf (D : ℤ)
  have key : ∀ {S : Type} [CommRing S] (g : ℤ →+* S) (hg : IsUnit (g (D : ℤ))) (c : S),
      g (D : ℤ) * c = 1 → IsLocalization.Away.lift (D : ℤ) hg (IsLocalization.Away.invSelf (D : ℤ)
        : Localization.Away (D : ℤ)) = c := by
    intro S _ g hg c hc
    have h1 := congrArg (IsLocalization.Away.lift (D : ℤ) hg)
      (IsLocalization.Away.mul_invSelf (D : ℤ) (S := Localization.Away (D : ℤ)))
    rw [map_mul, map_one, IsLocalization.Away.lift_eq] at h1
    set b := IsLocalization.Away.lift (D : ℤ) hg (IsLocalization.Away.invSelf (D : ℤ)
        : Localization.Away (D : ℤ))
    calc b = b * (g (D : ℤ) * c) := by rw [hc, mul_one]
      _ = (g (D : ℤ) * b) * c := by ring
      _ = c := by rw [h1, one_mul]
  refine ⟨R, inferInstance, invR, ψ₁, ψ₂, ?_, ?_⟩
  · -- injectivity
    have hinjA : Function.Injective (algebraMap ℤ R) := by
      apply IsLocalization.injective (M := Submonoid.powers (D : ℤ))
      apply powers_le_nonZeroDivisors_of_noZeroDivisors
      exact_mod_cast hDpos.ne'
    change Function.Injective (IsLocalization.lift (M := Submonoid.powers (D : ℤ)) (S := R) _)
    rw [IsLocalization.lift_injective_iff]
    intro x y
    rw [hinjA.eq_iff]
    simp only [eq_intCast, Int.cast_inj]
  · intro k hk1 hk2
    have hkD : k ∣ D := Nat.dvd_factorial hk1 hk2
    constructor
    · simp only [invR, ψ₁, map_mul, IsLocalization.Away.lift_eq]
      rw [key (Int.castRingHom ℚ) hu1 ((D : ℚ)⁻¹)]
      · simp only [eq_intCast, Int.cast_natCast]
        rw [Nat.cast_div hkD (by exact_mod_cast (by omega : k ≠ 0))]
        have : (D : ℚ) ≠ 0 := by exact_mod_cast hDpos.ne'
        field_simp
      · simp only [eq_intCast, Int.cast_natCast]
        exact mul_inv_cancel₀ (by exact_mod_cast hDpos.ne')
    · simp only [invR, ψ₂, map_mul, IsLocalization.Away.lift_eq]
      rw [key (Int.castRingHom (ZMod M)) hu2 ((M - D ^ (N - 1) : ℕ) : ZMod M)]
      · simp only [eq_intCast, Int.cast_natCast, invMod, ZMod.natCast_mod, Nat.cast_mul]
        rfl
      · simpa only [eq_intCast, Int.cast_natCast] using hinv2

end RingCSP.Unif
