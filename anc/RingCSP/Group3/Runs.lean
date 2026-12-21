module

public import RingCSP.Group3.Decode
public import RingCSP.Group3.Parse
public import RingCSP.Group3.TranslCount
public import RingCSP.Group3.TranslShape
public import RingCSP.Group3.WalkRun
public import RingCSP.Group3.WalkConst

@[expose] public section

namespace RingCSP.Group3

open Groundwork RingCSPSpecGroup3 RingCSPSpecUniform RingCSP.Front RingCSP.Main

/-- **Group3-14.** For `r ≥ 1`, `d ≥ 2`, `δ > 0` there is a precision `s₀` such that `g3M` (with
`b = ⌈log₂ d⌉` bits per variable) outputs `natWord numSol` on `encNats I.nats` within `T` steps,
`T + 1 ≤ 2^{δ n/2 + K}`, with states of size polynomial in the input length. -/
theorem g3M_runs (r d : ℕ) (hr : 1 ≤ r) (hd : 2 ≤ d) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (s₀ c e : ℕ) (K : ℝ), ∀ I : CSPInst, I.WellFormed → (∀ x ∈ I.dom, x ≤ d) →
      (∀ cc ∈ I.C, cc.scope.length ≤ r) →
      ∃ T : ℕ, (g3M (Nat.clog 2 d) r s₀).Runs (encNats I.nats) T
          (c * ((encNats I.nats).length + 1) ^ e) (RingCSPSpec.natWord I.numSol) ∧
        (T : ℝ) + 1 ≤ 2 ^ (δ / 2 * I.n + K) := by
  set b := Nat.clog 2 d with hbdef
  have hb : 1 ≤ b := Nat.succ_le_of_lt (Nat.clog_pos (by norm_num) (by omega))
  have hdb : d ≤ 2 ^ b := Nat.le_pow_clog (by norm_num) d
  have hk : 1 ≤ b * r := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  obtain ⟨s₀, hs₀, K, hK⟩ := walk_const_time (b * r) b hk hb (δ / 2) (by positivity)
  obtain ⟨c₁, d₁, hW⟩ := walkT_runsR (b * r) hk
  set γ := 2 ^ UniformInK.betaU (b * r) s₀ with hγ
  set G := b + 2 ^ (b * (r + 1)) + γ + s₀ + 2 with hG
  refine ⟨s₀, c₁ * G ^ d₁ + 3, d₁, max K 1, ?_⟩
  intro I hI hdom hsc
  set w := encNats I.nats with hw
  set L := w.length with hL
  set ψ := psiOf b r I with hψdef
  have hdom' : ∀ x ∈ I.dom, x ≤ 2 ^ b := fun x hx => (hdom x hx).trans hdb
  have hin : g3In b r w = (b * I.n, ψ) := by
    unfold g3In
    rw [hw, decNats_encNats, parseCT_nats I hI]
    exact Prod.ext (transl_fst b r I hI) rfl
  have hval := numSat_transl b r hb I hI hdom' hsc
  have hp1 : 1 ≤ (L + 1) ^ d₁ := Nat.one_le_pow _ _ (by omega)
  have hexp1 : (1 : ℝ) ≤ δ / 2 * I.n + max K 1 := by
    have : (0 : ℝ) ≤ δ / 2 * I.n := by positivity
    have : (1 : ℝ) ≤ max K 1 := le_max_right _ _
    linarith
  unfold g3M
  cases hany : ψ.any List.isEmpty with
  | true =>
    have hsel : g3Sel b r s₀ w = .inl 0 := by
      unfold g3Sel; rw [hin]; simp only [hany]; rfl
    obtain ⟨cl, hcl, hcle⟩ := List.any_eq_true.mp hany
    have hnil : cl = [] := List.isEmpty_iff.mp hcle
    subst hnil
    have h0 : I.numSol = 0 := by
      rw [← hval]; exact numSat_of_nil_mem _ _ hcl
    refine ⟨1, ?_, ?_⟩
    · rw [h0]
      refine Stepped.mapOut_runs ?_
      refine (Stepped.branch_runs_inl hsel (Stepped.ofFun_runs id 0)).mono le_rfl ?_
      have h0' : size (0 : ℕ) = 1 := rfl
      simp only [id, h0', max_self]
      calc 1 + 1 + 1 ≤ (c₁ * G ^ d₁ + 3) * 1 := by omega
        _ ≤ _ := Nat.mul_le_mul le_rfl hp1
    · have : (2 : ℝ) ^ (1 : ℝ) ≤ 2 ^ (δ / 2 * I.n + max K 1) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp1
      norm_num at this ⊢
      linarith
  | false =>
    have hsel : g3Sel b r s₀ w = .inr (spIn s₀ (b * I.n) ψ) := by
      unfold g3Sel; rw [hin]; simp only [hany]; rfl
    have hψ : ∀ cl ∈ ψ, cl ≠ [] ∧ cl.length ≤ b * r ∧ ∀ l ∈ cl, l.1 < b * I.n := by
      intro cl hcl
      obtain ⟨h1, h2⟩ := transl_clauses b r hr I hI hsc cl hcl
      refine ⟨?_, h1, h2⟩
      rintro rfl
      have := List.any_eq_false.mp hany [] hcl
      simp at this
    have hrun := hW s₀ (b * I.n) ψ hs₀ hψ
    refine ⟨walkTR (b * r) s₀ (b * I.n) ψ, ?_, ?_⟩
    · rw [← hval]
      refine Stepped.mapOut_runs ?_
      refine (Stepped.branch_runs_inr hsel hrun).mono le_rfl ?_
      have hn : I.n ≤ L := n_le_length I hI
      have hlen : ψ.length ≤ 2 ^ (b * (r + 1)) * (L + 1) := transl_length_le b r I hI
      have hX : b * I.n + ψ.length + γ + s₀ + 2 ≤ G * (L + 1) := by
        have e1 : b * I.n ≤ b * (L + 1) := Nat.mul_le_mul le_rfl (by omega)
        have e2 : γ + s₀ + 2 ≤ (γ + s₀ + 2) * (L + 1) := Nat.le_mul_of_pos_right _ (by omega)
        rw [hG]
        nlinarith
      have hX' : (b * I.n + ψ.length + γ + s₀ + 2) ^ d₁ ≤ G ^ d₁ * (L + 1) ^ d₁ := by
        rw [← mul_pow]; exact Nat.pow_le_pow_left hX _
      calc c₁ * (b * I.n + ψ.length + γ + s₀ + 2) ^ d₁ + 1
          ≤ c₁ * (G ^ d₁ * (L + 1) ^ d₁) + 1 * (L + 1) ^ d₁ := by
            have := Nat.mul_le_mul_left c₁ hX'
            omega
        _ ≤ (c₁ * G ^ d₁ + 3) * (L + 1) ^ d₁ := by nlinarith
    · have h1 := hK I.n ψ hψ
      have h2 : (2 : ℝ) ^ (δ / 2 * I.n + K) ≤ 2 ^ (δ / 2 * I.n + max K 1) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [le_max_left K 1])
      linarith

end RingCSP.Group3
