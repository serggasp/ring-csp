module

public import RingCSP.Sparse3.HParams
public import RingCSP.Sparse3.HGPartP
public import RingCSP.Sparse3.HGCntLen

@[expose] public section

namespace RingCSP.Sparse3

open Finset RingCSPSpecSparsify RingCSP.Sparse

variable {V : Type} [Fintype V] [DecidableEq V]

theorem HGThm_main (k s : ℕ) (hk : 2 ≤ k) (hs : 1 ≤ s)
    (R₁ : QueryRule (VP V k)) (hR₁ : IsCSRule k (hsPr k s) R₁) (R₂ : QueryRule V)
    (hR₂ : IsDegRule (hsDl k s) R₂) (H : Hyp V) (hH : ∀ E ∈ H, E.Nonempty ∧ E.card ≤ k)
    (pl : List (Finset (VP V k) × Finset V))
    (hpl : HsEnum k (hsPr k s) (hsDl k s) R₁ R₂ H pl) :
    ((pl.map (hsEntry k R₁ R₂ H)).length : ℝ) ≤ (2 : ℝ) ^ (((Fintype.card V : ℝ) + k) / s) ∧
    (∀ x ∈ pl.map (hsEntry k R₁ R₂ H),
      (∀ E ∈ x.2, E.Nonempty ∧ E.card ≤ k ∧ Disjoint E x.1) ∧
      (x.2.card : ℝ) ≤ hsGamma k (1 / (s : ℝ)) * ((Fintype.card V : ℝ) + k) ∧
      ∀ v, deg x.2 v ≤ hsDelta k (1 / (s : ℝ))) ∧
    (∀ I : Finset V,
      IsIndep H I ↔ ∃ x ∈ pl.map (hsEntry k R₁ R₂ H), x.1 ⊆ I ∧ IsIndep x.2 (I \ x.1)) ∧
    (∀ (I : Finset V) (i j : ℕ) (hi : i < (pl.map (hsEntry k R₁ R₂ H)).length)
        (hj : j < (pl.map (hsEntry k R₁ R₂ H)).length),
      (pl.map (hsEntry k R₁ R₂ H))[i].1 ⊆ I →
      IsIndep (pl.map (hsEntry k R₁ R₂ H))[i].2 (I \ (pl.map (hsEntry k R₁ R₂ H))[i].1) →
      (pl.map (hsEntry k R₁ R₂ H))[j].1 ⊆ I →
      IsIndep (pl.map (hsEntry k R₁ R₂ H))[j].2 (I \ (pl.map (hsEntry k R₁ R₂ H))[j].1) →
      i = j) := by
  obtain ⟨hp0, hp, -, hθ0, hθ2, hbin, hpθ, hγ, hΔ1, hΔε, hΔle⟩ := HParams_all k s hk hs
  have hs' : (0 : ℝ) < s := by
    have : (1 : ℝ) ≤ s := by exact_mod_cast hs
    linarith
  have hε0 : (0 : ℝ) < 1 / (s : ℝ) := one_div_pos.mpr hs'
  have hpart := HGPartP_part k (hsPr k s) (hsDl k s) hk hp0 hp hΔ1 R₁ hR₁ R₂ hR₂ H hH pl hpl
  have hlen := HGCntLen_len k (hsPr k s) (hsDl k s) (1 / (s : ℝ)) (hsTheta (1 / (s : ℝ)))
    hk hp0 hp hε0 hθ0 hθ2 hbin hpθ hΔε R₁ hR₁ R₂ H hH pl hpl
  refine ⟨?_, ?_, hpart.1, hpart.2⟩
  · rw [List.length_map]
    refine hlen.trans (le_of_eq ?_)
    congr 1
    ring
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    obtain ⟨h1, h2⟩ := HGPartP_shape k (hsPr k s) (hsDl k s) hk hp0 hp hΔ1 R₁ hR₁ R₂ hR₂ H hH
      a ((hpl.2 a).mp ha)
    have h3 := HGCntLen_edges k (hsPr k s) (hsDl k s) (hsGamma k (1 / (s : ℝ))) hk hp0 hp hΔ1
      hγ R₁ hR₁ R₂ hR₂ H hH a ((hpl.2 a).mp ha)
    exact ⟨h1, h3, fun v => (h2 v).trans hΔle⟩

end RingCSP.Sparse3
