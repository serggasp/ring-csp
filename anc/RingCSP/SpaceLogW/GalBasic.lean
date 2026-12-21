module

public import RingCSP.SpecSpaceLogW

@[expose] public section

namespace RingCSP.SpaceLogW

open RingCSPSpecSpaceLogW

/-- **M1.** `ℤ/q^ν → 𝔾` is injective (the paper: "because `f` is monic"). -/
theorem galRing_injective (q ν β : ℕ) (f : Polynomial ℤ) (hq : q.Prime) (hβ : 1 ≤ β)
    (hf : IsGaloisModulus q β f) :
    Function.Injective (algebraMap (ZMod (q ^ ν)) (GalRing q ν f)) := by
  rcases Nat.eq_zero_or_pos ν with rfl | hν
  · have : Subsingleton (ZMod (q ^ 0)) := by
      rw [pow_zero]
      infer_instance
    intro a b _
    exact Subsingleton.elim a b
  have : Fact (1 < q ^ ν) := ⟨Nat.one_lt_pow (by omega) hq.one_lt⟩
  have hmon : (f.map (Int.castRingHom (ZMod (q ^ ν)))).Monic := hf.1.map _
  have hdeg : (f.map (Int.castRingHom (ZMod (q ^ ν)))).natDegree = β := by
    rw [hf.1.natDegree_map, hf.2.1]
  rw [injective_iff_map_eq_zero]
  intro a ha
  have h1 : AdjoinRoot.mk (f.map (Int.castRingHom (ZMod (q ^ ν)))) (Polynomial.C a) = 0 := ha
  have h2 := AdjoinRoot.mk_eq_zero.1 h1
  by_contra hne
  have hC : Polynomial.C a ≠ 0 := Polynomial.C_ne_zero.2 hne
  exact hmon.not_dvd_of_natDegree_lt hC (by rw [Polynomial.natDegree_C, hdeg]; omega) h2

/-- **M1.** A natural number coprime to `q` is a unit of `𝔾`. -/
theorem galRing_isUnit_natCast (q ν : ℕ) (f : Polynomial ℤ) (k : ℕ) (hk : Nat.Coprime k q) :
    IsUnit ((k : ℕ) : GalRing q ν f) := by
  have hu : IsUnit (k : ZMod (q ^ ν)) := by
    rw [← ZMod.coe_unitOfCoprime k (Nat.Coprime.pow_right ν hk)]
    exact Units.isUnit _
  rw [← map_natCast (algebraMap (ZMod (q ^ ν)) (GalRing q ν f)) k]
  exact hu.map _

/-- **M1.** `q^ν = 0` in `𝔾`. -/
theorem galRing_pow_eq_zero (q ν : ℕ) (f : Polynomial ℤ) : ((q : GalRing q ν f)) ^ ν = 0 := by
  rw [← map_natCast (algebraMap (ZMod (q ^ ν)) (GalRing q ν f)) q, ← map_pow, ← Nat.cast_pow,
    ZMod.natCast_self, map_zero]

/-- **M1.** `𝔾` is nontrivial. -/
theorem galRing_nontrivial (q ν β : ℕ) (f : Polynomial ℤ) (hq : q.Prime) (hν : 1 ≤ ν) (hβ : 1 ≤ β) (hf : IsGaloisModulus q β f) :
    Nontrivial (GalRing q ν f) := by
  have : Fact (1 < q ^ ν) := ⟨Nat.one_lt_pow (by omega) hq.one_lt⟩
  exact Function.Injective.nontrivial (galRing_injective q ν β f hq hβ hf)

end RingCSP.SpaceLogW
