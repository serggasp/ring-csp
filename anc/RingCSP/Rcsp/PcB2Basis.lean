module

public import RingCSP.Rcsp.PiecesDefs
public import RingCSP.Rcsp.PcB1Tri
public import RingCSP.Rcsp.PcB2Dim

@[expose] public section

namespace RingCSP.Rcsp.Pc

open MvPolynomial

private theorem PcB2Basis_degree_le (m : ℕ →₀ ℕ) : Finsupp.degree m ≤ mwt m := by
  rw [mwt, Finsupp.degree_eq_weight_one, Finsupp.weight_apply, Finsupp.weight_apply]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [smul_eq_mul, wt]
  nlinarith

private theorem PcB2Basis_card (m : ℕ →₀ ℕ) :
    Multiset.card (Multiset.map (· + 1) (Finsupp.toMultiset m)) = Finsupp.degree m := by
  rw [Multiset.card_map, Finsupp.card_toMultiset, Finsupp.degree_apply]
  rfl

private theorem PcB2Basis_monoOf (m : ℕ →₀ ℕ) :
    monoOf (Multiset.map (· + 1) (Finsupp.toMultiset m)) = m := by
  rw [monoOf, Multiset.map_map]
  have : ((· - 1) ∘ (· + 1) : ℕ → ℕ) = id := by funext x; simp
  rw [this, Multiset.map_id]
  exact Finsupp.toMultiset_toFinsupp m

private theorem PcB2Basis_mono_mem (E : ℕ) :
    ∀ k : ℕ, ∀ m : ℕ →₀ ℕ, mwt m = E → E - Finsupp.degree m = k →
      monomial m (1 : ℚ) ∈ Submodule.span ℚ (Set.range fun ν : Nat.Partition E => eP ν) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro m hm hk
  obtain ⟨_, hpos, hsum⟩ := monomial_one_eq_tpowM m
  let ρ : Nat.Partition E :=
    { parts := Multiset.map (· + 1) (Finsupp.toMultiset m)
      parts_pos := fun hp => hpos _ hp
      parts_sum := hsum.trans hm }
  have hρm : monoOf ρ.parts = m := PcB2Basis_monoOf m
  have hcard : ρ.parts.card = Finsupp.degree m := PcB2Basis_card m
  set S := Submodule.span ℚ (Set.range fun ν : Nat.Partition E => eP ν)
  have hc : (eP ρ).coeff m ≠ 0 := by
    rw [← hρm, coeff_eP_diag]
    refine Multiset.prod_ne_zero fun h0 => ?_
    obtain ⟨p, hp, hp0⟩ := Multiset.mem_map.1 h0
    have h1 : 1 ≤ p := ρ.parts_pos hp
    have : (p : ℚ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
    exact (div_ne_zero (pow_ne_zero _ (by norm_num)) this) hp0
  have hmem : m ∈ (eP ρ).support := mem_support_iff.2 hc
  have hVE : eP ρ ∈ VE E := by
    have := eM_mem_VE ρ.parts
    rw [ρ.parts_sum] at this
    exact this
  have hrest : ∀ n ∈ (eP ρ).support.erase m, monomial n (1 : ℚ) ∈ S := by
    intro n hn
    have hne := Finset.ne_of_mem_erase hn
    have hns := Finset.mem_of_mem_erase hn
    have hnE : mwt n = E := (mem_VE_iff E _).1 hVE n hns
    rcases coeff_eP_support ρ n (mem_support_iff.1 hns) with h | h
    · exact absurd (h.trans hρm) hne
    · rw [hcard] at h
      have := PcB2Basis_degree_le n
      exact ih (E - Finsupp.degree n) (by omega) n hnE rfl
  have hexp : eP ρ = (eP ρ).coeff m • monomial m (1 : ℚ) +
      ∑ n ∈ (eP ρ).support.erase m, (eP ρ).coeff n • monomial n (1 : ℚ) := by
    rw [Finset.add_sum_erase _ (fun n => (eP ρ).coeff n • monomial n (1 : ℚ)) hmem]
    conv_lhs => rw [MvPolynomial.as_sum (eP ρ)]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [smul_monomial, smul_eq_mul, mul_one]
  have heq : monomial m (1 : ℚ) = ((eP ρ).coeff m)⁻¹ •
      (eP ρ - ∑ n ∈ (eP ρ).support.erase m, (eP ρ).coeff n • monomial n (1 : ℚ)) := by
    have h2 : eP ρ - ∑ n ∈ (eP ρ).support.erase m, (eP ρ).coeff n • monomial n (1 : ℚ) =
        (eP ρ).coeff m • monomial m (1 : ℚ) := sub_eq_iff_eq_add.2 hexp
    rw [h2, smul_smul, inv_mul_cancel₀ hc, one_smul]
  rw [heq]
  refine Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.subset_span ⟨ρ, rfl⟩) ?_)
  exact Submodule.sum_mem _ fun n hn => Submodule.smul_mem _ _ (hrest n hn)

private theorem PcB2Basis_span (E : ℕ) :
    Submodule.span ℚ (Set.range fun ν : Nat.Partition E => eP ν) = VE E := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨ν, rfl⟩
    have := eM_mem_VE ν.parts
    rw [ν.parts_sum] at this
    exact this
  · rw [VE_eq_span_tpowM, Submodule.span_le]
    rintro _ ⟨ν, rfl⟩
    show tpowM ν.parts ∈ _
    rw [tpowM_eq_monomial _ (fun _ hp => ν.parts_pos hp)]
    have hw : mwt (monoOf ν.parts) = E := by
      rw [mwt_monoOf _ (fun _ hp => ν.parts_pos hp), ν.parts_sum]
    exact PcB2Basis_mono_mem E _ _ hw rfl

theorem ebasis_cond (E : ℕ) : EBasisCond E := by
  have hspan := PcB2Basis_span E
  have hmemE : ∀ ν : Nat.Partition E, eP ν ∈ VE E := fun ν =>
    hspan ▸ Submodule.subset_span ⟨ν, rfl⟩
  refine ⟨?_, hspan⟩
  let f : Nat.Partition E → VE E := fun ν => ⟨eP ν, hmemE ν⟩
  have htop : ⊤ ≤ Submodule.span ℚ (Set.range f) := by
    rintro ⟨x, hx⟩ _
    rw [← hspan] at hx
    have h1 : Set.range (fun ν : Nat.Partition E => eP ν) = (VE E).subtype '' Set.range f := by
      rw [← Set.range_comp]; rfl
    rw [h1, ← Submodule.map_span] at hx
    obtain ⟨y, hy, hyx⟩ := hx
    have : y = ⟨x, by rw [← hyx]; exact y.2⟩ := Subtype.ext hyx
    rw [← this]; exact hy
  have hli : LinearIndependent ℚ f :=
    linearIndependent_of_top_le_span_of_card_eq_finrank htop
      (by rw [finrank_VE]; rfl)
  exact hli.map' (VE E).subtype (Submodule.ker_subtype _)

end RingCSP.Rcsp.Pc
