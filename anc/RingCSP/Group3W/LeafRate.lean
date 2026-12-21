module

public import RingCSP.Group3W.WTreeDefs
public import RingCSP.Alg.SizeRate
public import RingCSP.Main.LeafTime

@[expose] public section

namespace RingCSP.Group3W

open RingCSP.Front RingCSP.Alg RingCSP.Main

private theorem LeafRate_maxLen_le (sc : List (List ℕ)) (k : ℕ) (h : ∀ s ∈ sc, s.length ≤ k) :
    maxLen sc ≤ k := by
  unfold maxLen
  induction sc with
  | nil => simp
  | cons s t ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact max_le (h s (by simp)) (ih fun x hx => h x (by simp [hx]))

private theorem LeafRate_totalLen_le (sc : List (List ℕ)) (k : ℕ) (h : ∀ s ∈ sc, s.length ≤ k) :
    totalLen sc ≤ k * sc.length := by
  unfold totalLen
  induction sc with
  | nil => simp
  | cons s t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have := h s (by simp)
    have := ih fun x hx => h x (by simp [hx])
    nlinarith

theorem leafExp_mono (c : ℝ) (hc : 0 ≤ c) (k : ℕ) (hk : 1 ≤ k) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    leafExp c k m₁ ≤ leafExp c k m₂ := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hm : (k : ℝ) * m₁ ≤ (k : ℝ) * m₂ := by
    apply mul_le_mul_of_nonneg_left (by exact_mod_cast h) hk'.le
  have := rate_mono (k : ℝ) hk' (by positivity) hm
  unfold leafExp
  have e : ∀ m : ℕ, (k : ℝ) * m / k = m := fun m => by field_simp
  rw [e, e] at this
  have := mul_le_mul_of_nonneg_left this hc
  simpa only [mul_div_assoc] using this

/-- **The tree size of a leaf instance** with `|H|` items of `≤ k` distinct variables. -/
theorem tsz_leafRoot_items : ∃ c : ℝ, 0 < c ∧ ∀ (k n : ℕ) (H : RCNF), 1 ≤ k → H.WF n →
    H.Covers n → (∀ cl ∈ H, cl ≠ [] ∧ (cl.map Prod.fst).dedup.length ≤ k) → H ≠ [] →
    (tsz (leafRoot H) : ℝ) ≤ 2 ^ leafExp c k H.length := by
  obtain ⟨c, hc, hrate⟩ := tsz_leafRoot_rate
  refine ⟨c, hc, fun k n H hk hwf hcov hcl hne => ?_⟩
  refine (hrate n H hwf hcov (fun cl h => (hcl cl h).1) hne).trans ?_
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hsc : ∀ s ∈ H.scopes, s.length ≤ k := by
    intro s hs
    simp only [RCNF.scopes, List.mem_map] at hs
    obtain ⟨cl, hcl', rfl⟩ := hs
    exact (hcl cl hcl').2
  have hBk := LeafRate_maxLen_le _ k hsc
  have hLk := LeafRate_totalLen_le _ k hsc
  have hlen : H.scopes.length = H.length := by simp [RCNF.scopes]
  rw [hlen] at hLk
  have hL := one_le_totalLen H (fun cl h => (hcl cl h).1) hne
  have hB := one_le_maxLen H (fun cl h => (hcl cl h).1) hne
  unfold leafExp
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  generalize totalLen H.scopes = L at *
  generalize maxLen H.scopes = B at *
  have hLr : (0:ℝ) ≤ L := Nat.cast_nonneg _
  have hBr : (1:ℝ) ≤ B := by exact_mod_cast hB
  have hBkr : (B:ℝ) ≤ k := by exact_mod_cast hBk
  have hLkr : (L:ℝ) ≤ k * H.length := by exact_mod_cast hLk
  have hdiv : (L:ℝ) / k ≤ (L:ℝ) / B := div_le_div_of_nonneg_left hLr (by linarith) hBkr
  have hΛ1 : 1 ≤ Real.logb 2 (2 + (L : ℝ) / (k : ℝ)) := by
    rw [Real.le_logb_iff_rpow_le one_lt_two (by positivity), Real.rpow_one]
    have : 0 ≤ (L : ℝ) / k := by positivity
    linarith
  have hΛ : Real.logb 2 (2 + (L : ℝ) / (k : ℝ)) ≤ Real.logb 2 (2 + (L : ℝ) / (B : ℝ)) :=
    (Real.logb_le_logb one_lt_two (by positivity) (by positivity)).2 (by linarith)
  have hR : (Real.logb 2 (2 + (L : ℝ) / (k : ℝ))) ^ ((1 : ℝ) / 61) ≤
      (Real.logb 2 (2 + (L : ℝ) / (B : ℝ))) ^ ((1 : ℝ) / 61) :=
    Real.rpow_le_rpow (by linarith) hΛ (by norm_num)
  have hRpos : 0 < (Real.logb 2 (2 + (L : ℝ) / (k : ℝ))) ^ ((1 : ℝ) / 61) :=
    Real.rpow_pos_of_pos (by linarith) _
  have step1 : c * (L : ℝ) / (Real.logb 2 (2 + (L : ℝ) / (B : ℝ))) ^ ((1 : ℝ) / 61) ≤
      c * (L : ℝ) / (Real.logb 2 (2 + (L : ℝ) / (k : ℝ))) ^ ((1 : ℝ) / 61) :=
    div_le_div_of_nonneg_left (by positivity) hRpos hR
  refine step1.trans ?_
  have := rate_mono (k : ℝ) hk' hLr hLkr
  have := mul_le_mul_of_nonneg_left this hc.le
  have e : ((k : ℝ) * H.length) / k = H.length := by field_simp
  rw [e] at this
  simpa only [mul_div_assoc] using this

end RingCSP.Group3W
