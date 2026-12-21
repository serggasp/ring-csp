module

public import RingCSP.Sparse2.LDefs
public import RingCSP.Sparse2.LIrr
public import RingCSP.Sparse2.LCand

@[expose] public section

namespace RingCSP.Sparse2

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecSpace2 RingCSPSpecSparsify RingCSPSpecSparsify2 RingCSP.ContSp RingCSP.WFree

theorem LExists_irr (μ : ℕ) (hμ : 1 ≤ μ) :
    ∃ p : Polynomial (ZMod 2), p.Monic ∧ p.natDegree = μ ∧ Irreducible p := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hfin : Module.finrank (ZMod 2) (GaloisField 2 μ) = μ :=
    GaloisField.finrank 2 (by omega)
  obtain ⟨α, hα⟩ := Field.exists_primitive_element_of_finite_top (ZMod 2) (GaloisField 2 μ)
  have hint : IsIntegral (ZMod 2) α := IsIntegral.of_finite (ZMod 2) α
  refine ⟨minpoly (ZMod 2) α, minpoly.monic hint, ?_, minpoly.irreducible hint⟩
  exact ((Field.primitive_element_iff_minpoly_natDegree_eq (ZMod 2) α).mp hα).trans hfin

theorem LExists_field (μ : ℕ) (hμ : 1 ≤ μ) :
    (fieldOf μ).length = μ ∧ irrTest (fieldOf μ) = true ∧ Irreducible (polyOf (fieldOf μ)) := by
  obtain ⟨p, hpm, hpd, hpi⟩ := LExists_irr μ hμ
  obtain ⟨t, ht, hpt⟩ := LCand_monic p hpm
  rw [hpd] at ht hpt
  have hlen : (candOf μ t).length = μ := LCand_length μ t ht
  have htest : irrTest (candOf μ t) = true := by
    rw [LIrr_iff (candOf μ t) (by omega), hpt]
    exact hpi
  have hsome : ((List.range (2 ^ μ)).find? fun t => irrTest (candOf μ t)).isSome = true :=
    List.find?_isSome.mpr ⟨t, List.mem_range.mpr ht, htest⟩
  obtain ⟨t0, h0⟩ := Option.isSome_iff_exists.mp hsome
  have hfirst : firstIrr μ = t0 := by
    unfold firstIrr
    rw [h0]
    rfl
  have ht0 : t0 < 2 ^ μ := List.mem_range.mp (List.mem_of_find?_eq_some h0)
  have htest0 : irrTest (candOf μ t0) = true := by
    have h := List.find?_some h0
    simpa using h
  have hlen0 : (candOf μ t0).length = μ := LCand_length μ t0 ht0
  have hfl : fieldOf μ = candOf μ t0 := by
    unfold fieldOf
    rw [hfirst]
  rw [hfl]
  refine ⟨hlen0, htest0, ?_⟩
  exact (LIrr_iff (candOf μ t0) (by omega)).mp htest0

end RingCSP.Sparse2
