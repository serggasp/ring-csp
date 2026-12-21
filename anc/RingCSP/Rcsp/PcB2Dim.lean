module

public import RingCSP.Rcsp.PiecesDefs
public import RingCSP.Rcsp.PcN1Homog

@[expose] public section

namespace RingCSP.Rcsp.Pc

open MvPolynomial

private theorem PcB2Dim_pos {E : ℕ} (ν : Nat.Partition E) : PosParts ν.parts :=
  fun _ hp => ν.parts_pos hp

private theorem PcB2Dim_tpow_eq {E : ℕ} (ν : Nat.Partition E) :
    tpowM ν.parts = monomial (monoOf ν.parts) 1 :=
  tpowM_eq_monomial _ (PcB2Dim_pos ν)

theorem VE_eq_span_tpowM (E : ℕ) :
    VE E = Submodule.span ℚ (Set.range fun ν : Nat.Partition E => tpowM ν.parts) := by
  apply le_antisymm
  · intro f hf
    rw [MvPolynomial.as_sum f]
    refine Submodule.sum_mem _ fun m hm => ?_
    have hmE : mwt m = E := (mem_VE_iff E f).1 hf m hm
    obtain ⟨h1, h2, h3⟩ := monomial_one_eq_tpowM m
    have : monomial m (f.coeff m) = f.coeff m • monomial m (1 : ℚ) := by
      rw [smul_monomial, smul_eq_mul, mul_one]
    rw [this]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    refine ⟨⟨Multiset.map (· + 1) (Finsupp.toMultiset m), fun hp => h2 _ hp, by rw [h3, hmE]⟩, ?_⟩
    exact h1.symm
  · rw [Submodule.span_le]
    rintro _ ⟨ν, rfl⟩
    have := tpowM_mem_VE ν.parts (PcB2Dim_pos ν)
    rwa [ν.parts_sum] at this

theorem finrank_VE (E : ℕ) : Module.finrank ℚ (VE E) = pcount E := by
  have hli : LinearIndependent ℚ (fun ν : Nat.Partition E => tpowM ν.parts) := by
    have hinj : Function.Injective fun ν : Nat.Partition E => monoOf ν.parts := by
      intro a b hab
      exact Nat.Partition.ext (monoOf_inj _ _ (PcB2Dim_pos a) (PcB2Dim_pos b) hab)
    have := (basisMonomials ℕ ℚ).linearIndependent.comp _ hinj
    convert this using 1
    funext ν
    simp [PcB2Dim_tpow_eq, coe_basisMonomials]
  rw [VE_eq_span_tpowM, finrank_span_eq_card hli, pcount]

end RingCSP.Rcsp.Pc
