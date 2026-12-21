module

public import RingCSP.Rcsp.PiecesDefs
public import RingCSP.Rcsp.PcN1Mono

@[expose] public section

namespace RingCSP.Rcsp.Pc

open MvPolynomial

private lemma PcD0Perp_dOp_X (j : ℕ) : dOp (X j) = pd j := by
  simp [dOp, dAlg]

theorem perp_t (k : ℕ) (hk : 1 ≤ k) : perp (t k) = nab k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have ht : t (j + 1) = X j := by simp [t]
  rw [ht]
  simp only [perp, AlgHom.comp_apply]
  simp only [scaleK, aeval_X]
  rw [map_smul, PcD0Perp_dOp_X]
  simp [nab]

theorem perp_mul_apply (f g v : V) : perp (f * g) v = perp f (perp g v) := by
  rw [map_mul, Module.End.mul_apply]

private lemma PcD0Perp_perp_mul_comm (f g : V) : perp f * perp g = perp g * perp f := by
  have hc : ∀ h : V, perp h = ((dAlg (scaleK h) : DAlg) : Module.End ℚ V) := fun h => rfl
  rw [hc f, hc g, ← Subalgebra.coe_mul, ← Subalgebra.coe_mul]
  exact congrArg Subtype.val ((isMulCommutative_iff.1 DAlg.isMulCommutative) _ _)

theorem perp_comm (f g v : V) : perp f (perp g v) = perp g (perp f v) := by
  have := congrArg (fun F : Module.End ℚ V => F v) (PcD0Perp_perp_mul_comm f g)
  simpa [Module.End.mul_apply] using this

private lemma PcD0Perp_mwt_single (i : ℕ) : mwt (Finsupp.single i 1) = i + 1 := by
  unfold mwt
  rw [Finsupp.weight_single, one_smul]
  rfl

private lemma PcD0Perp_mwt_sub (β : ℕ →₀ ℕ) (i : ℕ) (h : 1 ≤ β i) :
    mwt (β - Finsupp.single i 1) + (i + 1) = mwt β := by
  have hle : Finsupp.single i 1 ≤ β := Finsupp.single_le_iff.2 h
  have heq : β - Finsupp.single i 1 + Finsupp.single i 1 = β := tsub_add_cancel_of_le hle
  rw [← PcD0Perp_mwt_single i]
  unfold mwt
  rw [← map_add, heq]

private lemma PcD0Perp_mwt_eq_sum (β : ℕ →₀ ℕ) :
    mwt β = ∑ i ∈ β.support, β i * (i + 1) := by
  unfold mwt
  rw [Finsupp.weight_apply]
  simp [Finsupp.sum, wt, smul_eq_mul]

private lemma PcD0Perp_pd_monomial (i n : ℕ) (β : ℕ →₀ ℕ) (c : ℚ) (hβ : mwt β = n) :
    pd i (monomial β c) ∈ VE (n - (i + 1)) ∧ (n < i + 1 → pd i (monomial β c) = 0) := by
  have hpd : pd i (monomial β c) = monomial (β - Finsupp.single i 1) (c * β i) := by
    show pderiv i (monomial β c) = _
    rw [pderiv_monomial]
  rw [hpd]
  by_cases h : 1 ≤ β i
  · have hw := PcD0Perp_mwt_sub β i h
    constructor
    · rw [mem_VE_iff]
      intro m hm
      have hm' := Finset.mem_singleton.1 (support_monomial_subset hm)
      rw [hm']
      omega
    · intro hlt
      exact absurd hlt (by omega)
  · have h0 : β i = 0 := by omega
    refine ⟨by simp [h0], fun _ => by simp [h0]⟩

private lemma PcD0Perp_pd_mem (i n : ℕ) (g : V) (hg : g ∈ VE n) :
    pd i g ∈ VE (n - (i + 1)) ∧ (n < i + 1 → pd i g = 0) := by
  have hsum : pd i g = ∑ β ∈ g.support, pd i (monomial β (g.coeff β)) := by
    conv_lhs => rw [as_sum g]
    exact map_sum (pd i) _ _
  rw [mem_VE_iff] at hg
  constructor
  · rw [hsum]
    exact Submodule.sum_mem _ fun β hβ => (PcD0Perp_pd_monomial i n β _ (hg β hβ)).1
  · intro hlt
    rw [hsum]
    exact Finset.sum_eq_zero fun β hβ => (PcD0Perp_pd_monomial i n β _ (hg β hβ)).2 hlt

private lemma PcD0Perp_perpX (i : ℕ) : perp (X i) = ((i + 1 : ℕ) : ℚ) • pd i := by
  have h := perp_t (i + 1) (by omega)
  have ht : t (i + 1) = X i := by simp [t]
  rw [ht] at h
  rw [h]
  simp [nab]

private lemma PcD0Perp_perpX_mem (i n : ℕ) (g : V) (hg : g ∈ VE n) :
    perp (X i) g ∈ VE (n - (i + 1)) ∧ (n < i + 1 → perp (X i) g = 0) := by
  rw [PcD0Perp_perpX, LinearMap.smul_apply]
  obtain ⟨h1, h2⟩ := PcD0Perp_pd_mem i n g hg
  refine ⟨Submodule.smul_mem _ _ h1, fun hl => ?_⟩
  rw [h2 hl, smul_zero]

private lemma PcD0Perp_powX (i k : ℕ) (n : ℕ) (g : V) (hg : g ∈ VE n) :
    (perp (X i) ^ k) g ∈ VE (n - k * (i + 1)) ∧
      (n < k * (i + 1) → (perp (X i) ^ k) g = 0) := by
  induction k generalizing n g with
  | zero => exact ⟨by simpa using hg, fun h => absurd h (by simp)⟩
  | succ k ih =>
    have h1 := PcD0Perp_perpX_mem i n g hg
    have hm : (k + 1) * (i + 1) = k * (i + 1) + (i + 1) := by ring
    rw [pow_succ, Module.End.mul_apply]
    by_cases hlt : n < i + 1
    · rw [h1.2 hlt, map_zero]
      exact ⟨zero_mem _, fun _ => rfl⟩
    · push_neg at hlt
      have h2 := ih (n - (i + 1)) _ h1.1
      constructor
      · have e : n - (k + 1) * (i + 1) = n - (i + 1) - k * (i + 1) := by
          rw [hm, Nat.sub_sub]
          congr 1
          ring
        rw [e]
        exact h2.1
      · intro hl
        apply h2.2
        rw [hm] at hl
        generalize k * (i + 1) = q at hl ⊢
        omega

private lemma PcD0Perp_mono (β : ℕ →₀ ℕ) :
    ∀ (n : ℕ) (g : V), g ∈ VE n →
      perp (monomial β 1) g ∈ VE (n - mwt β) ∧ (n < mwt β → perp (monomial β 1) g = 0) := by
  refine Finsupp.induction β ?_ ?_
  · intro n g hg
    have h1 : monomial (0 : ℕ →₀ ℕ) (1 : ℚ) = 1 := by simp
    have hw : mwt (0 : ℕ →₀ ℕ) = 0 := by simp [mwt]
    rw [h1, hw, map_one, Module.End.one_apply, Nat.sub_zero]
    exact ⟨hg, fun h => absurd h (by simp)⟩
  · intro a b f _ha _hb ih n g hg
    have hmon : monomial (Finsupp.single a b + f) (1 : ℚ) = X a ^ b * monomial f 1 := by
      rw [X_pow_eq_monomial, monomial_mul_monomial, one_mul]
    have hw : mwt (Finsupp.single a b + f) = b * (a + 1) + mwt f := by
      unfold mwt
      rw [map_add, Finsupp.weight_single, smul_eq_mul]
      rfl
    rw [hmon, hw, map_mul, Module.End.mul_apply, map_pow]
    obtain ⟨hm, hz⟩ := ih n g hg
    by_cases hlt : n < mwt f
    · rw [hz hlt, map_zero]
      exact ⟨zero_mem _, fun _ => rfl⟩
    · push_neg at hlt
      obtain ⟨hm2, hz2⟩ := PcD0Perp_powX a b (n - mwt f) _ hm
      constructor
      · have eq : n - (b * (a + 1) + mwt f) = n - mwt f - b * (a + 1) := by
          rw [Nat.sub_sub, Nat.add_comm (b * (a + 1))]
        rw [eq]
        exact hm2
      · intro hl
        apply hz2
        generalize b * (a + 1) = p at hl ⊢
        generalize mwt f = q at hl hlt ⊢
        omega

private lemma PcD0Perp_mono_c (β : ℕ →₀ ℕ) (c : ℚ) (n : ℕ) (g : V) (hg : g ∈ VE n) :
    perp (monomial β c) g ∈ VE (n - mwt β) ∧ (n < mwt β → perp (monomial β c) g = 0) := by
  have hc : monomial β c = c • monomial β (1 : ℚ) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hc, map_smul, LinearMap.smul_apply]
  obtain ⟨h1, h2⟩ := PcD0Perp_mono β n g hg
  exact ⟨Submodule.smul_mem _ _ h1, fun hl => by rw [h2 hl, smul_zero]⟩

private lemma PcD0Perp_sum (f g : V) :
    perp f g = ∑ β ∈ f.support, perp (monomial β (f.coeff β)) g := by
  conv_lhs => rw [as_sum f]
  rw [map_sum, LinearMap.sum_apply]

theorem perp_mem_VE {f g : V} {m n : ℕ} (hf : f ∈ VE m) (hg : g ∈ VE n) :
    perp f g ∈ VE (n - m) := by
  rw [mem_VE_iff] at hf
  rw [PcD0Perp_sum]
  refine Submodule.sum_mem _ fun β hβ => ?_
  have h := (PcD0Perp_mono_c β (f.coeff β) n g hg).1
  rw [hf β hβ] at h
  exact h

theorem perp_eq_zero_of_lt {f g : V} {m n : ℕ} (hf : f ∈ VE m) (hg : g ∈ VE n) (h : n < m) :
    perp f g = 0 := by
  rw [mem_VE_iff] at hf
  rw [PcD0Perp_sum]
  refine Finset.sum_eq_zero fun β hβ => ?_
  exact (PcD0Perp_mono_c β (f.coeff β) n g hg).2 (by rw [hf β hβ]; exact h)

end RingCSP.Rcsp.Pc
