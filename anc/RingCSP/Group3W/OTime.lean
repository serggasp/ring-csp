module

public import RingCSP.Group3W.OCount
public import RingCSP.Group3W.OBinom
public import RingCSP.Group3W.WalkConst

@[expose] public section

namespace RingCSP.Group3W

open Groundwork RingCSP.Front RingCSP.Main UniformInK

private theorem OTime_foldr_le (l : List ℕ) (b : ℝ) (hb : 0 ≤ b) (h : ∀ x ∈ l, (x : ℝ) ≤ b) :
    ((l.foldr max 0 : ℕ) : ℝ) ≤ b := by
  induction l with
  | nil => simpa using hb
  | cons a t ih =>
    simp only [List.foldr_cons, Nat.cast_max]
    exact max_le (h a (by simp)) (ih fun x hx => h x (by simp [hx]))

/-- **Constant parameters for `cor:wide`.** For every `ε > 0` there are an inner width
`k' ≥ k` and a precision `s₀` such that the outer walk takes `2^{ε p + O(1)}` steps whenever
`n + 1 ≤ p`, `|Ct| ≤ p` and at most `c₀ p` clauses have more than `k` literals. -/
theorem walkTO_const (k : ℕ) (hk : 1 ≤ k) (c₀ : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ k' : ℕ, k ≤ k' ∧ ∃ s₀ : ℕ, s0U k' ≤ s₀ ∧ ∃ K : ℝ, ∀ (n p : ℕ) (F Ct : RCNF),
      n + 1 ≤ p → Ct.length ≤ p → (F.filter fun cl => decide (k < cl.length)).length ≤ c₀ * p →
      (∀ cl ∈ F, ∀ l ∈ cl, l.1 < n) → CtOK k' (n + 1) Ct →
      (walkTO k' s₀ n F Ct : ℝ) + 2 ≤ 2 ^ (ε * p + K) := by
  obtain ⟨k₀, hk₀, hB⟩ := oBinom c₀ (ε / 2) (by positivity)
  set k' := max k k₀ with hk'def
  have hkk' : k ≤ k' := le_max_left _ _
  have hk'1 : 1 ≤ k' := le_trans hk hkk'
  obtain ⟨s₀, hs₀, K₁, hW⟩ := walkTW_const k' hk'1 (ε / 2) (by positivity)
  refine ⟨k', hkk', s₀, hs₀, max K₁ 0 + 3, ?_⟩
  intro n p F Ct hnp hCt hF hFv hCtOK
  set K₂ := max K₁ 0
  have hK₂ : 0 ≤ K₂ := le_max_right _ _
  have hp0 : (0 : ℝ) ≤ ε / 2 * p := by positivity
  set B : ℝ := 2 ^ (ε / 2 * (p : ℝ)) with hBdef
  set T : ℝ := 2 ^ (ε / 2 * (p : ℝ) + K₂) with hTdef
  have hB1 : 1 ≤ B := Real.one_le_rpow (by norm_num) hp0
  have hT1 : 1 ≤ T := Real.one_le_rpow (by norm_num) (by linarith)
  -- count of leaves
  have hm' : (F.filter fun cl => decide (k' < cl.length)).length ≤ c₀ * p := by
    refine le_trans ?_ hF
    apply List.Sublist.length_le
    apply List.monotone_filter_right
    intro cl hcl
    simp only [decide_eq_true_eq] at hcl ⊢
    omega
  have hL : ((oLeaves k' n F).length : ℝ) ≤ B := by
    have h1 := (oLeaves_spec k' n hk'1 F hFv).1
    have h2 := hB k' (le_max_right _ _) _ n p hm' (by omega)
    exact le_trans (by exact_mod_cast h1) h2
  -- leaf time
  have htl : ((tLeafO k' s₀ n F Ct : ℕ) : ℝ) ≤ T := by
    unfold tLeafO
    apply OTime_foldr_le _ _ (by linarith)
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    split_ifs with hE
    · simpa using hT1
    · have hok := oLeafF_ok k' n hk'1 F hFv y hy
      have hψ : ∀ cl ∈ oLeafF y, cl ≠ [] ∧ cl.length ≤ k' ∧ ∀ l ∈ cl, l.1 < n + 1 := by
        intro cl hcl
        refine ⟨?_, (hok.2.1 cl hcl).1, fun l hl => by have := (hok.2.1 cl hcl).2 l hl; omega⟩
        intro hnil
        apply hE
        rw [List.any_eq_true]
        exact ⟨cl, hcl, by simp [hnil]⟩
      have h := hW (n + 1) p (oLeafF y) Ct hnp hCt hψ hCtOK
      have h2 : (2 : ℝ) ^ (ε / 2 * p + K₁) ≤ T :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [le_max_left K₁ 0])
      linarith
  have hfin : (2 : ℝ) ^ (ε * p + (K₂ + 3)) = B * T * 8 := by
    rw [hBdef, hTdef, ← Real.rpow_add (by norm_num)]
    have : ε * p + (K₂ + 3) = (ε / 2 * p + (ε / 2 * p + K₂)) + 3 := by ring
    rw [this, Real.rpow_add (by norm_num)]
    norm_num
  rw [hfin]
  unfold walkTO
  push_cast
  have hL0 : (0 : ℝ) ≤ ((oLeaves k' n F).length : ℝ) := by positivity
  have ht0 : (0 : ℝ) ≤ ((tLeafO k' s₀ n F Ct : ℕ) : ℝ) := by positivity
  have : ((oLeaves k' n F).length : ℝ) * ((tLeafO k' s₀ n F Ct : ℕ) + 2) ≤ B * (T + 2) :=
    mul_le_mul hL (by linarith) (by linarith) (by linarith)
  nlinarith [mul_le_mul hB1 hT1 (by norm_num) (by linarith)]

end RingCSP.Group3W
