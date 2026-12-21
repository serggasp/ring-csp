module

public import RingCSP.Group3W.LeafRate
public import RingCSP.Group3W.ItemShape
public import RingCSP.Group3W.WMachDefs

@[expose] public section

namespace RingCSP.Group3W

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

/-- **The steps of the weighted walk.** -/
theorem walkTW_le : ∃ c : ℝ, 0 < c ∧ ∀ (k s n : ℕ) (ψ Ct : RCNF), 1 ≤ k → s0U k ≤ s →
    (∀ cl ∈ ψ, cl ≠ [] ∧ cl.length ≤ k ∧ ∀ l ∈ cl, l.1 < n) → CtOK k n Ct →
    (walkTW k s n ψ Ct : ℝ) ≤
      2 ^ (((n / 2 ^ s : ℕ) : ℝ) + leafExp c k (2 ^ betaU k s * n + Ct.length) + c) := by
  obtain ⟨c₀, hc₀, hitems⟩ := tsz_leafRoot_items
  refine ⟨c₀ + 5, by linarith, ?_⟩
  intro k s n ψ Ct hk hs hψ hCt
  set m := 2 ^ betaU k s * n + Ct.length with hm
  set q : ℝ := ((n / 2 ^ s : ℕ) : ℝ) with hq
  have hq0 : 0 ≤ q := Nat.cast_nonneg _
  have hE0 := WalkTime_leafExp_nonneg c₀ hc₀.le k m
  have hE1 : leafExp c₀ k m ≤ leafExp (c₀ + 5) k m := by
    unfold leafExp
    apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg (Real.logb_nonneg (by norm_num) (by
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith)) _)
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  obtain ⟨hlen, hleaf, -⟩ := spLeaves_spec k s n hk hs ψ hψ
  have hlen' : ((spLeaves k s n ψ).length : ℝ) ≤ (2 : ℝ) ^ (q + 1) := by
    have h1 : ((spLeaves k s n ψ).length : ℝ) ≤ ((2 ^ (n / 2 ^ s + 1) : ℕ) : ℝ) := by
      exact_mod_cast hlen
    refine h1.trans (le_of_eq ?_)
    rw [hq, ← Nat.cast_one (R := ℝ), ← Nat.cast_add, Real.rpow_natCast]
    push_cast; rfl
  have ht : (tLeafW k s n ψ Ct : ℝ) ≤ (2 : ℝ) ^ (leafExp c₀ k m + 1) := by
    unfold tLeafW
    apply WalkTime_foldr _ _ (by positivity)
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨-, -, hWF, hcl, hlen⟩ := hleaf y hy
    obtain ⟨h1, h2, h3, h4, h5⟩ := wLeafH_ok k n (leafG y) Ct hWF hcl hCt
    have hr := hitems k n _ hk h1 h2 h3 h4
    have hle : (wLeafH k (leafG y) Ct).length ≤ m := by rw [h5, hm]; omega
    have hmono := leafExp_mono c₀ hc₀.le k hk hle
    push_cast
    calc (2 : ℝ) * (Alg.tsz (Alg.leafRoot (wLeafH k (leafG y) Ct)) : ℝ)
        ≤ 2 * (2 : ℝ) ^ leafExp c₀ k (wLeafH k (leafG y) Ct).length := by linarith
      _ ≤ 2 * (2 : ℝ) ^ leafExp c₀ k m := by
          have := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num) hmono
          linarith
      _ = (2 : ℝ) ^ (leafExp c₀ k m + 1) := by
          rw [Real.rpow_add (by norm_num), Real.rpow_one]; ring
  have hP : (1 : ℝ) ≤ (2 : ℝ) ^ (q + 1) := Real.one_le_rpow (by norm_num) (by linarith)
  have hX : (1 : ℝ) ≤ (2 : ℝ) ^ (leafExp c₀ k m + 1) :=
    Real.one_le_rpow (by norm_num) (by linarith)
  have hsplit : (2 : ℝ) ^ (q + leafExp c₀ k m + (c₀ + 5)) =
      (2 : ℝ) ^ (q + 1) * (2 : ℝ) ^ (leafExp c₀ k m + 1) * (2 : ℝ) ^ (c₀ + 3) := by
    rw [show q + leafExp c₀ k m + (c₀ + 5) = (q + 1) + (leafExp c₀ k m + 1) + (c₀ + 3) by ring,
      Real.rpow_add (by norm_num), Real.rpow_add (by norm_num)]
  have hc3 : (4 : ℝ) ≤ (2 : ℝ) ^ (c₀ + 3) := by
    have : (2 : ℝ) ^ ((2 : ℝ)) ≤ (2 : ℝ) ^ (c₀ + 3) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    norm_num at this; linarith
  have hmono : (2 : ℝ) ^ (q + leafExp c₀ k m + (c₀ + 5)) ≤
      (2 : ℝ) ^ (q + leafExp (c₀ + 5) k m + (c₀ + 5)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  refine le_trans ?_ hmono
  rw [hsplit]
  unfold walkTW
  push_cast
  set P := (2 : ℝ) ^ (q + 1)
  set X := (2 : ℝ) ^ (leafExp c₀ k m + 1)
  set Y := (2 : ℝ) ^ (c₀ + 3)
  set ℓ := ((spLeaves k s n ψ).length : ℝ)
  set T := ((tLeafW k s n ψ Ct : ℕ) : ℝ)
  have hℓ0 : 0 ≤ ℓ := Nat.cast_nonneg _
  have hT0 : 0 ≤ T := Nat.cast_nonneg _
  have h1 : ℓ * (T + 2) ≤ P * (X + 2) :=
    mul_le_mul hlen' (by linarith) (by linarith) (by linarith)
  have hP0 : 0 ≤ P := by linarith
  have h2 : P * (X + 2) ≤ P * (X * Y) := mul_le_mul_of_nonneg_left (by nlinarith) hP0
  nlinarith

end RingCSP.Group3W
