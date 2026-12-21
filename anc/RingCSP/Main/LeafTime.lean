module

public import RingCSP.Main.Sparsify
public import RingCSP.Alg.SizeRate
public import RingCSP.Front.Compress

@[expose] public section

namespace RingCSP.Main

open Groundwork UniformInK RingCSP.Front

/-- **K03.** The rate exponent is nondecreasing in the total width. -/
theorem rate_mono (k : ℝ) (hk : 0 < k) {L₁ L₂ : ℝ} (h0 : 0 ≤ L₁) (h : L₁ ≤ L₂) :
    L₁ / (Real.logb 2 (2 + L₁ / k)) ^ ((1 : ℝ) / 61) ≤
      L₂ / (Real.logb 2 (2 + L₂ / k)) ^ ((1 : ℝ) / 61) := by
  set a : ℝ := (1 : ℝ) / 61 with ha
  have hy1 : 2 ≤ 2 + L₁ / k := by have := div_nonneg h0 hk.le; linarith
  have hy2 : 2 ≤ 2 + L₂ / k := by have := div_nonneg (h0.trans h) hk.le; linarith
  have hg : ∀ y : ℝ, 2 ≤ y → 1 ≤ Real.logb 2 y := fun y hy => by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]; simpa using hy
  have hG1 := hg _ hy1
  have hG2 := hg _ hy2
  set G₁ := Real.logb 2 (2 + L₁ / k)
  set G₂ := Real.logb 2 (2 + L₂ / k)
  have hP1 : 0 < G₁ ^ a := Real.rpow_pos_of_pos (by linarith) a
  have hP2 : 0 < G₂ ^ a := Real.rpow_pos_of_pos (by linarith) a
  rw [div_le_div_iff₀ hP1 hP2]
  rcases h0.eq_or_lt with h1 | h1
  · rw [← h1, zero_mul]; exact mul_nonneg (h0.trans h) hP1.le
  set r := L₂ / L₁ with hr
  have hr1 : 1 ≤ r := by rw [hr, le_div_iff₀ h1]; linarith
  have hrL : L₂ = r * L₁ := by rw [hr]; field_simp
  set t := Real.logb 2 r with ht
  have ht0 : 0 ≤ t := Real.logb_nonneg (by norm_num) hr1
  -- G₂ ≤ G₁ + t
  have hG : G₂ ≤ G₁ + t := by
    have h2 : 2 + L₂ / k ≤ r * (2 + L₁ / k) := by
      rw [hrL, mul_add, mul_div_assoc]; nlinarith
    calc G₂ ≤ Real.logb 2 (r * (2 + L₁ / k)) :=
          Real.logb_le_logb_of_le (by norm_num) (by linarith) h2
      _ = t + G₁ := Real.logb_mul (by positivity) (by linarith)
      _ = G₁ + t := add_comm _ _
  have hat : a * t ≤ r - 1 := by
    have hl := Real.log_le_sub_one_of_pos (show 0 < r by linarith)
    have hl2 := Real.log_two_gt_d9
    rw [ht, Real.logb, ha, div_mul_div_comm, one_mul, div_le_iff₀ (by positivity)]
    nlinarith [Real.log_nonneg hr1]
  have hB : (1 + t) ^ a ≤ 1 + a * t :=
    rpow_one_add_le_one_add_mul_self (by linarith) (by norm_num [ha]) (by norm_num [ha])
  have hG' : G₂ ^ a ≤ G₁ ^ a * (1 + t) ^ a := by
    rw [← Real.mul_rpow (by linarith) (by linarith)]
    exact Real.rpow_le_rpow (by linarith) (by nlinarith) (by norm_num [ha])
  have hA : 0 ≤ (1 + t) ^ a := Real.rpow_nonneg (by linarith) a
  calc L₁ * G₂ ^ a ≤ L₁ * (G₁ ^ a * (1 + a * t)) := by
        apply mul_le_mul_of_nonneg_left _ h0
        exact hG'.trans (mul_le_mul_of_nonneg_left hB hP1.le)
    _ ≤ L₂ * G₁ ^ a := by
        rw [hrL]
        have := mul_le_mul_of_nonneg_left (show 1 + a * t ≤ r by linarith)
          (mul_nonneg h0 hP1.le)
        linarith

private theorem LeafTime_foldr (l : List ℕ) (B : ℝ) (hB : 0 ≤ B) (h : ∀ x ∈ l, (x : ℝ) ≤ B) :
    ((l.foldr max 0 : ℕ) : ℝ) ≤ B := by
  induction l with
  | nil => simpa using hB
  | cons x l ih =>
    simp only [List.foldr_cons, Nat.cast_max]
    exact max_le (h x List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

private theorem LeafTime_leafExp_nonneg (c : ℝ) (hc : 0 ≤ c) (k m : ℕ) : 0 ≤ leafExp c k m := by
  unfold leafExp
  apply div_nonneg (by positivity)
  apply Real.rpow_nonneg
  apply Real.logb_nonneg (by norm_num)
  have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  linarith

/-- **K03.** The largest leaf measure. -/
theorem tLeaf_le : ∃ c : ℝ, 0 < c ∧ ∀ (k : ℕ) (sch : ℕ → ℕ) (F : RingCSPSpec.Formula), 1 ≤ k →
    (∀ n, s0U k ≤ sch n) → RingCSPSpec.IsKCNF k F → hasEmpty F = false →
    (tLeaf k sch F : ℝ) ≤ 2 ^ (leafExp c k (2 ^ betaU k (sch (nVars F)) * nVars F) + c) := by
  obtain ⟨c₀, hc₀, hrate⟩ := RingCSP.Alg.tsz_leafRoot_rate_k
  obtain ⟨N, hN, hnil⟩ : ∃ N : ℕ, N = 2 ^ 52 ∧
      RingCSP.Alg.tsz (RingCSP.Alg.leafRoot []) ≤ 2 ^ N := ⟨_, rfl, RingCSP.Alg.tsz_leafRoot_nil⟩
  refine ⟨max c₀ (N + 1), lt_max_of_lt_left hc₀, ?_⟩
  intro k sch F hk hsch hF hE
  set c : ℝ := max c₀ (N + 1) with hc
  have hcc₀ : c₀ ≤ c := le_max_left _ _
  have hcN : (N : ℝ) + 1 ≤ c := le_max_right _ _
  have hc0 : 0 ≤ c := hc₀.le.trans hcc₀
  set n := nVars F with hn
  set s := sch n with hs
  set m := 2 ^ betaU k s * n with hm
  have hψ : ∀ cl ∈ ren F, cl ≠ [] ∧ cl.length ≤ k ∧ ∀ l ∈ cl, l.1 < n := by
    intro cl hcl
    refine ⟨?_, ren_isKCNF k F hF cl hcl, fun l hl => ren_WF F cl hcl l hl⟩
    rintro rfl
    rw [nil_mem_ren_iff, hE] at hcl
    exact Bool.false_ne_true hcl
  obtain ⟨-, hleaf, -⟩ := spLeaves_spec k s n hk (hsch n) (ren F) hψ
  have hE0 := LeafTime_leafExp_nonneg c hc0 k m
  unfold tLeaf
  apply LeafTime_foldr _ _ (by positivity)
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

/-- **K03.** The number of steps. -/
theorem mainT_le : ∃ c : ℝ, 0 < c ∧ ∀ (k : ℕ) (sch : ℕ → ℕ) (F : RingCSPSpec.Formula), 1 ≤ k →
    (∀ n, s0U k ≤ sch n) → RingCSPSpec.IsKCNF k F →
    (mainT k sch F : ℝ) ≤ 2 ^ (((nVars F / 2 ^ sch (nVars F) : ℕ) : ℝ) +
      leafExp c k (2 ^ betaU k (sch (nVars F)) * nVars F) + c) := by
  obtain ⟨c₁, hc₁, htl⟩ := tLeaf_le
  refine ⟨c₁ + 5, by linarith, ?_⟩
  intro k sch F hk hsch hF
  set n := nVars F with hn
  set s := sch n with hs
  set m := 2 ^ betaU k s * n with hm
  set q : ℝ := ((n / 2 ^ s : ℕ) : ℝ) with hq
  have hq0 : 0 ≤ q := Nat.cast_nonneg _
  have hE0 := LeafTime_leafExp_nonneg c₁ hc₁.le k m
  have hE1 : leafExp c₁ k m ≤ leafExp (c₁ + 5) k m := by
    unfold leafExp
    apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg (Real.logb_nonneg (by norm_num) (by
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith)) _)
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  cases hE : hasEmpty F
  · have hψ : ∀ cl ∈ ren F, cl ≠ [] ∧ cl.length ≤ k ∧ ∀ l ∈ cl, l.1 < n := by
      intro cl hcl
      refine ⟨?_, ren_isKCNF k F hF cl hcl, fun l hl => ren_WF F cl hcl l hl⟩
      rintro rfl
      rw [nil_mem_ren_iff, hE] at hcl
      exact Bool.false_ne_true hcl
    obtain ⟨hlen, -, -⟩ := spLeaves_spec k s n hk (hsch n) (ren F) hψ
    have hlen' : ((lvs k sch F).length : ℝ) ≤ (2 : ℝ) ^ (q + 1) := by
      have h1 : ((lvs k sch F).length : ℝ) ≤ ((2 ^ (n / 2 ^ s + 1) : ℕ) : ℝ) := by
        exact_mod_cast hlen
      refine h1.trans (le_of_eq ?_)
      rw [hq, ← Nat.cast_one (R := ℝ), ← Nat.cast_add, Real.rpow_natCast]
      push_cast; rfl
    have ht := htl k sch F hk hsch hF hE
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
    unfold mainT
    rw [hE]
    simp only [Bool.cond_false]
    push_cast
    set P := (2 : ℝ) ^ (q + 1)
    set X := (2 : ℝ) ^ (leafExp c₁ k m + c₁)
    set ℓ := ((lvs k sch F).length : ℝ)
    set T := ((tLeaf k sch F : ℕ) : ℝ)
    have hℓ0 : 0 ≤ ℓ := Nat.cast_nonneg _
    have hT0 : 0 ≤ T := Nat.cast_nonneg _
    have h1 : ℓ * (T + 4) ≤ P * (X + 4) :=
      mul_le_mul hlen' (by linarith) (by linarith) (by linarith)
    nlinarith
  · unfold mainT
    rw [hE]
    simp only [Bool.cond_true, Nat.cast_one]
    exact Real.one_le_rpow (by norm_num) (by linarith)

end RingCSP.Main
