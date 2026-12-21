module

public import RingCSP.Group3.G3Defs
public import RingCSP.Main.LeafTime

@[expose] public section

namespace RingCSP.Group3

open Groundwork RingCSP.Front RingCSP.Main UniformInK

private theorem WalkTime_foldr (l : List ℕ) (B : ℝ) (hB : 0 ≤ B) (h : ∀ x ∈ l, (x : ℝ) ≤ B) :
    ((l.foldr max 0 : ℕ) : ℝ) ≤ B := by
  induction l with
  | nil => simpa using hB
  | cons x l ih =>
    simp only [List.foldr_cons, Nat.cast_max]
    exact max_le (h x List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

private theorem WalkTime_leafExp_nonneg (c : ℝ) (hc : 0 ≤ c) (k m : ℕ) : 0 ≤ leafExp c k m := by
  unfold leafExp
  apply div_nonneg (by positivity)
  apply Real.rpow_nonneg
  apply Real.logb_nonneg (by norm_num)
  have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  linarith

/-- The largest leaf measure of the walk on an arbitrary `ψ` (copy of `tLeaf_le`). -/
private theorem WalkTime_tLeafR_le : ∃ c : ℝ, 0 < c ∧ ∀ (k s n : ℕ) (ψ : RCNF), 1 ≤ k →
    s0U k ≤ s → (∀ cl ∈ ψ, cl ≠ [] ∧ cl.length ≤ k ∧ ∀ l ∈ cl, l.1 < n) →
    (tLeafR k s n ψ : ℝ) ≤ 2 ^ (leafExp c k (2 ^ betaU k s * n) + c) := by
  obtain ⟨c₀, hc₀, hrate⟩ := RingCSP.Alg.tsz_leafRoot_rate_k
  obtain ⟨N, hN, hnil⟩ : ∃ N : ℕ, N = 2 ^ 52 ∧
      RingCSP.Alg.tsz (RingCSP.Alg.leafRoot []) ≤ 2 ^ N := ⟨_, rfl, RingCSP.Alg.tsz_leafRoot_nil⟩
  refine ⟨max c₀ (N + 1), lt_max_of_lt_left hc₀, ?_⟩
  intro k s n ψ hk hs hψ
  set c : ℝ := max c₀ (N + 1) with hc
  have hcc₀ : c₀ ≤ c := le_max_left _ _
  have hcN : (N : ℝ) + 1 ≤ c := le_max_right _ _
  have hc0 : 0 ≤ c := hc₀.le.trans hcc₀
  set m := 2 ^ betaU k s * n with hm
  obtain ⟨-, hleaf, -⟩ := spLeaves_spec k s n hk hs ψ hψ
  have hE0 := WalkTime_leafExp_nonneg c hc0 k m
  unfold tLeafR
  apply WalkTime_foldr _ _ (by positivity)
  intro x hx
  rw [List.mem_map] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  obtain ⟨-, -, hWF, hcl, hlen⟩ := hleaf y hy
  by_cases hG : leafC y = []
  · rw [hG]
    calc ((2 * RingCSP.Alg.tsz (RingCSP.Alg.leafRoot []) : ℕ) : ℝ) ≤ ((2 * 2 ^ N : ℕ) : ℝ) := by
          exact_mod_cast Nat.mul_le_mul_left 2 hnil
      _ = (2 : ℝ) ^ ((N : ℝ) + 1) := by
          rw [Real.rpow_add (by norm_num), Real.rpow_natCast]; push_cast; ring
      _ ≤ 2 ^ (leafExp c k m + c) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  · have hw : ∀ cl ∈ leafC y, cl.length ≤ k := by
      intro cl hcl'
      simp only [leafC, RCNF.compress, List.mem_map] at hcl'
      obtain ⟨cl, hcl'', rfl⟩ := hcl'
      rw [List.length_map]; exact (hcl cl hcl'').2
    have hne : ∀ cl ∈ leafC y, cl ≠ [] := by
      intro cl hcl' h
      rw [h, leafC, RCNF.nil_mem_compress_iff] at hcl'
      exact (hcl [] hcl').1 rfl
    have hr := hrate k (leafG y).occ.length (leafC y) hk hw (RCNF.compress_WF _)
      (RCNF.compress_covers _) hne hG
    set L := RingCSP.Alg.totalLen (leafC y).scopes with hL
    have hLm : (L : ℝ) ≤ (k : ℝ) * m := by
      have h1 := RCNF.totalLen_le (leafC y) k hw
      rw [leafC, RCNF.compress_length] at h1
      have h2 : L ≤ k * m := h1.trans (Nat.mul_le_mul_left k hlen)
      exact_mod_cast h2
    have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
    have hmono := rate_mono (k : ℝ) hkpos (Nat.cast_nonneg L) hLm
    rw [mul_div_cancel_left₀ _ hkpos.ne'] at hmono
    have hX : c₀ * (L : ℝ) / (Real.logb 2 (2 + (L : ℝ) / k)) ^ ((1 : ℝ) / 61) ≤
        c * ((k : ℝ) * m) / (Real.logb 2 (2 + (m : ℝ))) ^ ((1 : ℝ) / 61) := by
      rw [mul_div_assoc, mul_div_assoc]
      have h3 : 0 ≤ (k : ℝ) * m / (Real.logb 2 (2 + (m : ℝ))) ^ ((1 : ℝ) / 61) := by
        apply div_nonneg (by positivity)
        apply Real.rpow_nonneg
        apply Real.logb_nonneg (by norm_num)
        have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        linarith
      calc c₀ * ((L : ℝ) / _) ≤ c₀ * ((k : ℝ) * m / _) :=
            mul_le_mul_of_nonneg_left hmono hc₀.le
        _ ≤ c * ((k : ℝ) * m / _) := mul_le_mul_of_nonneg_right hcc₀ h3
    push_cast
    calc (2 : ℝ) * (RingCSP.Alg.tsz (RingCSP.Alg.leafRoot (leafC y)) : ℝ)
        ≤ 2 * (2 : ℝ) ^ (c₀ * (L : ℝ) / (Real.logb 2 (2 + (L : ℝ) / k)) ^ ((1 : ℝ) / 61)) := by
          linarith
      _ = (2 : ℝ) ^ (1 + c₀ * (L : ℝ) / (Real.logb 2 (2 + (L : ℝ) / k)) ^ ((1 : ℝ) / 61)) := by
          rw [Real.rpow_add (by norm_num), Real.rpow_one]
      _ ≤ 2 ^ (leafExp c k m + c) := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          unfold leafExp
          have : (1 : ℝ) ≤ c := by have := Nat.cast_nonneg (α := ℝ) N; linarith
          linarith

/-- **Group3-10.** The steps of the walk on `ψ`. -/
theorem walkTR_le : ∃ c : ℝ, 0 < c ∧ ∀ (k s n : ℕ) (ψ : RCNF), 1 ≤ k → s0U k ≤ s →
    (∀ cl ∈ ψ, cl ≠ [] ∧ cl.length ≤ k ∧ ∀ l ∈ cl, l.1 < n) →
    (walkTR k s n ψ : ℝ) ≤ 2 ^ (((n / 2 ^ s : ℕ) : ℝ) + leafExp c k (2 ^ betaU k s * n) + c) := by
  obtain ⟨c₁, hc₁, htl⟩ := WalkTime_tLeafR_le
  refine ⟨c₁ + 5, by linarith, ?_⟩
  intro k s n ψ hk hs hψ
  set m := 2 ^ betaU k s * n with hm
  set q : ℝ := ((n / 2 ^ s : ℕ) : ℝ) with hq
  have hq0 : 0 ≤ q := Nat.cast_nonneg _
  have hE0 := WalkTime_leafExp_nonneg c₁ hc₁.le k m
  have hE1 : leafExp c₁ k m ≤ leafExp (c₁ + 5) k m := by
    unfold leafExp
    apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg (Real.logb_nonneg (by norm_num) (by
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith)) _)
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  obtain ⟨hlen, -, -⟩ := spLeaves_spec k s n hk hs ψ hψ
  have hlen' : ((spLeaves k s n ψ).length : ℝ) ≤ (2 : ℝ) ^ (q + 1) := by
    have h1 : ((spLeaves k s n ψ).length : ℝ) ≤ ((2 ^ (n / 2 ^ s + 1) : ℕ) : ℝ) := by
      exact_mod_cast hlen
    refine h1.trans (le_of_eq ?_)
    rw [hq, ← Nat.cast_one (R := ℝ), ← Nat.cast_add, Real.rpow_natCast]
    push_cast; rfl
  have ht := htl k s n ψ hk hs hψ
  have hP : (1 : ℝ) ≤ (2 : ℝ) ^ (q + 1) := Real.one_le_rpow (by norm_num) (by linarith)
  have hX : (1 : ℝ) ≤ (2 : ℝ) ^ (leafExp c₁ k m + c₁) :=
    Real.one_le_rpow (by norm_num) (by linarith)
  have hsplit : (2 : ℝ) ^ (q + leafExp c₁ k m + (c₁ + 5)) =
      (2 : ℝ) ^ (q + 1) * (2 : ℝ) ^ (leafExp c₁ k m + c₁) * 16 := by
    rw [show q + leafExp c₁ k m + (c₁ + 5) = (q + 1) + (leafExp c₁ k m + c₁) + 4 by ring,
      Real.rpow_add (by norm_num), Real.rpow_add (by norm_num)]
    norm_num
  have hmono : (2 : ℝ) ^ (q + leafExp c₁ k m + (c₁ + 5)) ≤
      (2 : ℝ) ^ (q + leafExp (c₁ + 5) k m + (c₁ + 5)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  refine le_trans ?_ hmono
  rw [hsplit]
  unfold walkTR
  push_cast
  set P := (2 : ℝ) ^ (q + 1)
  set X := (2 : ℝ) ^ (leafExp c₁ k m + c₁)
  set ℓ := ((spLeaves k s n ψ).length : ℝ)
  set T := ((tLeafR k s n ψ : ℕ) : ℝ)
  have hℓ0 : 0 ≤ ℓ := Nat.cast_nonneg _
  have hT0 : 0 ≤ T := Nat.cast_nonneg _
  have h1 : ℓ * (T + 4) ≤ P * (X + 4) :=
    mul_le_mul hlen' (by linarith) (by linarith) (by linarith)
  have hP0 : 0 ≤ P := by linarith
  have h2 : P * (X + 4) ≤ P * (X * 16) := mul_le_mul_of_nonneg_left (by linarith) hP0
  nlinarith

end RingCSP.Group3
