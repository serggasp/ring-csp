module

public import RingCSP.Rcsp.PiecesDefs
public import RingCSP.Rcsp.PcB2Basis

@[expose] public section

namespace RingCSP.Rcsp.Pc

open MvPolynomial

private theorem PcB3Coord_cond (E : ℕ) :
    (LinearIndependent ℚ fun ν : Nat.Partition E => eP ν) ∧
      Submodule.span ℚ (Set.range fun ν : Nat.Partition E => eP ν) = VE E :=
  ebasis_cond E

private theorem PcB3Coord_mem_span (E : ℕ) (v : V) :
    wcomp E v ∈ Submodule.span ℚ (Set.range fun ν : Nat.Partition E => eP ν) := by
  rw [(PcB3Coord_cond E).2, VE, mem_weightedHomogeneousSubmodule]
  exact weightedHomogeneousComponent_isWeightedHomogeneous E v

private theorem PcB3Coord_apply (E : ℕ) (ν : Nat.Partition E) (v : V) :
    coordE E ν v = (Module.Basis.span (PcB3Coord_cond E).1).repr
      ⟨wcomp E v, PcB3Coord_mem_span E v⟩ ν := by
  unfold coordE
  rw [dif_pos (ebasis_cond E)]
  rfl

private theorem PcB3Coord_wcomp_wcomp (E : ℕ) (v : V) :
    wcomp E (wcomp E v) = wcomp E v := by
  have hm : wcomp E v ∈ VE E := by
    rw [VE, mem_weightedHomogeneousSubmodule]
    exact weightedHomogeneousComponent_isWeightedHomogeneous E v
  exact (weightedHomogeneousComponent_of_mem hm).trans (if_pos rfl)

private theorem PcB3Coord_repr_congr (E : ℕ) (ν : Nat.Partition E) (x y : V)
    (hx : x ∈ Submodule.span ℚ (Set.range fun ν : Nat.Partition E => eP ν))
    (hy : y ∈ Submodule.span ℚ (Set.range fun ν : Nat.Partition E => eP ν)) (h : x = y) :
    (Module.Basis.span (PcB3Coord_cond E).1).repr ⟨x, hx⟩ ν =
      (Module.Basis.span (PcB3Coord_cond E).1).repr ⟨y, hy⟩ ν := by
  subst h
  rfl

theorem coordE_eP (E : ℕ) (ν ρ : Nat.Partition E) :
    coordE E ν (eP ρ) = if ρ = ν then 1 else 0 := by
  have hρE : eP ρ ∈ VE E := by
    have := eM_mem_VE ρ.parts
    rw [ρ.parts_sum] at this
    exact this
  have hw : wcomp E (eP ρ) = eP ρ := by
    unfold wcomp
    rw [weightedHomogeneousComponent_of_mem hρE, if_pos rfl]
  rw [PcB3Coord_apply]
  have hsub : (⟨wcomp E (eP ρ), PcB3Coord_mem_span E (eP ρ)⟩ :
      Submodule.span ℚ (Set.range fun ν : Nat.Partition E => eP ν)) =
      Module.Basis.span (PcB3Coord_cond E).1 ρ := by
    apply Subtype.ext
    rw [Module.Basis.span_apply]
    exact hw
  rw [hsub, Module.Basis.repr_self, Finsupp.single_apply]

theorem coordE_expand (E : ℕ) (v : V) (hv : v ∈ VE E) :
    v = ∑ ν : Nat.Partition E, coordE E ν v • eP ν := by
  have hwc : wcomp E v = v := by
    unfold wcomp
    rw [weightedHomogeneousComponent_of_mem hv, if_pos rfl]
  have key := (Module.Basis.span (PcB3Coord_cond E).1).sum_repr
    ⟨wcomp E v, PcB3Coord_mem_span E v⟩
  have key2 := congrArg Subtype.val key
  simp only [Submodule.coe_sum, Submodule.coe_smul, Module.Basis.span_apply] at key2
  conv_lhs => rw [← hwc]
  simp only [PcB3Coord_apply]
  exact key2.symm

theorem coordE_wcomp (E : ℕ) (ν : Nat.Partition E) (v : V) :
    coordE E ν (wcomp E v) = coordE E ν v := by
  rw [PcB3Coord_apply, PcB3Coord_apply]
  exact PcB3Coord_repr_congr E ν _ _ _ _ (PcB3Coord_wcomp_wcomp E v)

theorem toZ_eq {q : ℚ} (h : ∃ z : ℤ, q = z) : (toZ q : ℚ) = q := by
  obtain ⟨z, rfl⟩ := h
  unfold toZ
  rw [Rat.num_intCast]

end RingCSP.Rcsp.Pc
