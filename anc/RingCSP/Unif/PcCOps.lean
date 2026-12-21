module

public import RingCSP.Unif.PcCDefs

@[expose] public section

namespace RingCSP.Unif

open RingCSP.Rcsp RingCSP.Rcsp.Pc MvPolynomial

/-- **PC03.** A ring homomorphism preserves the operations. -/
theorem ringOps_hom {R S : Type} [CommRing R] [CommRing S] (ψ : R →+* S) (invR : ℕ → R)
    (invS : ℕ → S) (K : ℕ) (h : ∀ k, 1 ≤ k → k ≤ K → ψ (invR k) = invS k) :
    (ringOps R invR).Hom (ringOps S invS) ψ K := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact map_zero ψ
  · exact map_one ψ
  · intro a b
    exact map_add ψ a b
  · intro a b
    exact map_mul ψ a b
  · intro a
    exact map_neg ψ a
  · intro k
    exact map_natCast ψ k
  · intro k hk1 hkK
    exact h k hk1 hkK

/-- **PC03.** `ZMod.val` maps the ring operations of `ZMod M` to the residue operations. -/
theorem val_hom (M : ℕ) [NeZero M] (invZ : ℕ → ZMod M) (invN : ℕ → ℕ) (K : ℕ)
    (h : ∀ k, 1 ≤ k → k ≤ K → (invZ k).val = invN k) :
    (ringOps (ZMod M) invZ).Hom (modOps M invN) ZMod.val K := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [ringOps, modOps]
  · simp [ringOps, modOps, ZMod.val_one_eq_one_mod]
  · intro a b
    simp only [ringOps, modOps]
    exact ZMod.val_add a b
  · intro a b
    simp only [ringOps, modOps]
    exact ZMod.val_mul a b
  · intro a
    simp only [ringOps, modOps]
    rw [ZMod.neg_val]
    by_cases ha : a = 0
    · subst ha
      simp
    · have hlt := ZMod.val_lt a
      have hpos : 0 < a.val := Nat.pos_of_ne_zero (fun h0 => ha ((ZMod.val_eq_zero a).mp h0))
      simp only [ha, ↓reduceIte, Nat.mod_eq_of_lt hlt]
      rw [Nat.mod_eq_of_lt (by omega : M - a.val < M)]
  · intro k
    simp [ringOps, modOps, ZMod.val_natCast]
  · intro k hk1 hkK
    exact h k hk1 hkK

end RingCSP.Unif
