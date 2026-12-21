module

public import RingCSP.SpecSpaceLogW
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.PrimitiveElement

@[expose] public section

namespace RingCSP.SpaceLogW

open RingCSPSpecSpaceLogW

/-- **M5.** The modulus of `lem:space-w` exists, with coefficients in `{0, …, q − 1}`. -/
theorem existsGaloisModulus : ExistsGaloisModulus := by
  intro q β hq hβ
  have : Fact q.Prime := ⟨hq⟩
  -- an irreducible monic polynomial of degree `β` over `ZMod q`
  obtain ⟨α, hα⟩ := Field.exists_primitive_element_of_finite_top (ZMod q) (GaloisField q β)
  set g : Polynomial (ZMod q) := minpoly (ZMod q) α with hg
  have hint : IsIntegral (ZMod q) α := IsIntegral.of_finite (ZMod q) α
  have hgm : g.Monic := minpoly.monic hint
  have hgi : Irreducible g := minpoly.irreducible hint
  have hgd : g.natDegree = β := by
    rw [hg, (Field.primitive_element_iff_minpoly_natDegree_eq (ZMod q) α).1 hα]
    exact GaloisField.finrank q (by omega)
  -- the lift with coefficients in `[0, q)`
  let f : Polynomial ℤ := ∑ i ∈ Finset.range (β + 1),
      Polynomial.C ((g.coeff i).val : ℤ) * Polynomial.X ^ i
  have hz : ∀ i, β < i → g.coeff i = 0 := fun i hi =>
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hcoeff' : ∀ i, f.coeff i = ((g.coeff i).val : ℤ) := by
    intro i
    simp only [f, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb; rw [ite_eq_right_iff]; intro h; exact absurd h.symm hb
    · intro hi; rw [Finset.mem_range] at hi; rw [hz i (by omega)]; simp
  have hmap : f.map (Int.castRingHom (ZMod q)) = g := by
    ext i
    rw [Polynomial.coeff_map, hcoeff']
    simp
  have hfd : f.natDegree = β := by
    apply le_antisymm
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro i hi
      rw [hcoeff']
      have : g.coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt
        (by rw [hgd]; exact_mod_cast hi)
      simp [this]
    · apply Polynomial.le_natDegree_of_ne_zero
      rw [hcoeff', ← hgd, hgm.coeff_natDegree, ZMod.val_one]
      norm_num
  have hfm : f.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hfd, hcoeff', ← hgd, hgm.coeff_natDegree,
      ZMod.val_one]
    norm_num
  refine ⟨f, ⟨hfm, hfd, ?_⟩, fun i => ?_⟩
  · rw [hmap]; exact hgi
  · rw [hcoeff']
    exact ⟨by positivity, by exact_mod_cast ZMod.val_lt (g.coeff i)⟩

end RingCSP.SpaceLogW
