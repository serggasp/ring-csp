module

public import RingCSP.Group3W.OWalkRun
public import RingCSP.Group3W.OValue
public import RingCSP.Group3W.OTime
public import RingCSP.Group3W.Parse
public import RingCSP.Group3W.PrepSem
public import RingCSP.Group3W.PrepOK
public import RingCSP.Group3W.PrepSize
public import RingCSP.Group3W.FinalVal
public import RingCSP.Group3.Decode

@[expose] public section

namespace RingCSP.Group3W

open Groundwork RingCSPSpecGroup3 RingCSPSpecUniform RingCSP.Front RingCSP.Main

private theorem WideRuns_size_rep (n : ℕ) : size (List.replicate n ()) = 2 * n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ((List.replicate (n + 1) ()).map fun x => size x + 1).sum + 1 = _
    change ((List.replicate n ()).map fun x => size x + 1).sum + 1 = _ at ih
    simp only [List.replicate_succ, List.map_cons, List.sum_cons] at ih ⊢
    change 1 + 1 + _ + 1 = _
    omega

private theorem WideRuns_size_pow2 (m : ℕ) : size (2 ^ m : ℕ) = m + 2 := by
  change (2 ^ m).size + 1 = _
  rw [Nat.size_pow]

private theorem WideRuns_choose_sum (D r : ℕ) :
    ∑ j ∈ Finset.range r, D.choose j ≤ 2 ^ D := by
  calc ∑ j ∈ Finset.range r, D.choose j ≤ ∑ j ∈ Finset.range (D + 1 + r), D.choose j :=
        Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr (by omega))
    _ = 2 ^ D := by
        rw [Finset.sum_range_add, Nat.sum_range_choose]
        rw [Finset.sum_eq_zero (fun i _ => Nat.choose_eq_zero_of_lt (by omega)), add_zero]

/-- **The machine for `cor:wide` computes `Z_C(F)`** for constraints of width `≤ k` and at most
`c₀ (n + L)` clauses longer than `k`, within `2^{(δ/2)(n + L) + K}` steps and polynomial space. -/
theorem wdM_runs (k : ℕ) (hk : 1 ≤ k) (c₀ : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (k' s₀ c e : ℕ) (K : ℝ), ∀ I : WInst, I.WellFormed →
      (∀ cc ∈ I.C, cc.scope.length ≤ k) →
      (I.F.filter fun cl => k < cl.length).length ≤ c₀ * (I.n + I.totalWidth) →
      ∃ T : ℕ, (wdM k' s₀).Runs (encNats I.nats) T (c * ((encNats I.nats).length + 1) ^ e)
          (intWord I.Z) ∧
        (T : ℝ) + 1 ≤ 2 ^ (δ / 2 * ((I.n + I.totalWidth : ℕ) : ℝ) + K) := by
  obtain ⟨k', hkk', s₀, hs₀, K, hK⟩ := walkTO_const k hk c₀ (δ / 2) (by positivity)
  have hk' : 1 ≤ k' := by omega
  obtain ⟨c₁, d₁, hW⟩ := oWalk_runs k' hk'
  obtain ⟨c₂, e₂, hP⟩ := prep_size
  set γ := 2 ^ UniformInK.betaU k' s₀ with hγ
  set G := 5 * c₂ + γ + s₀ + 30 with hG
  refine ⟨k', s₀, 3 * G + c₁ * G ^ d₁ + 5, (e₂ + 1) * (d₁ + 1), max (K + δ / 2 + 1) 1, ?_⟩
  intro I hI hCk hlong
  set w := encNats I.nats with hw
  set L := w.length with hL
  set n := I.n with hn
  set Ct := ctOf n (toWT I).2.2 with hCt
  set M : ℕ := 2 ^ (2 * L + 2) with hM
  set X : OX := (List.replicate (n + 1) (), (Ct, M)) with hX
  set R := (L + 1) ^ (e₂ + 1) with hR
  have hR1 : 1 ≤ R := Nat.one_le_pow _ _ (by omega)
  have hLR : L + 1 ≤ R := by
    rw [hR]; calc L + 1 = (L + 1) ^ 1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  have hPR : n + I.F.length + I.totalWidth + size I.F + size Ct ≤ c₂ * R := by
    refine (hP I hI).trans (Nat.mul_le_mul le_rfl ?_)
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hRe : R ^ (d₁ + 1) = (L + 1) ^ ((e₂ + 1) * (d₁ + 1)) := by rw [hR, ← pow_mul]
  have hparse : parseW (RingCSP.Group3.decNats w) = toWT I := by
    rw [hw, RingCSP.Group3.decNats_encNats, parseW_nats I hI]
  have hin : wdInOf w = (I.F, X) := by
    unfold wdInOf wInOf; rw [hparse]; rfl
  have hF : ∀ cl ∈ I.F, ∀ l ∈ cl, l.1 < n := fun cl hcl l hl => hI.1 cl hcl l hl
  obtain ⟨hC, hClen⟩ := ctOf_ok k' hk' I hI (fun c hc => (hCk c hc).trans hkk')
  have hM0 : 0 < M := by positivity
  have hrun := hW s₀ n I.F Ct M hs₀ hF hM0
  set v := ((oLeaves k' n I.F).map fun y => oLeafV k' s₀ (y, X)).sum with hv
  have hval : oFin ((I.F, X), v) = I.Z := by
    have : NeZero M := ⟨hM0.ne'⟩
    change liftZ M v = I.Z
    refine liftZ_eq M v I.Z hM0 ?_ ?_
    · have := Z_bound I
      rw [hM]; push_cast; exact this
    · rw [wZ_eq I hI]
      exact oValue_sum k' s₀ n hk' hs₀ I.F Ct M hM0 hF hC
  have hvsz : size v ≤ size (Ct, M) + 2 * n + I.F.length + 4 := by
    have hX2 : M < 2 ^ size (Ct, M) := by
      have := Nat.lt_size_self M
      have h2 : size (Ct, M) = size Ct + size M := rfl
      have h3 : size M = M.size + 1 := rfl
      calc M < 2 ^ M.size := this
        _ ≤ 2 ^ size (Ct, M) := Nat.pow_le_pow_right (by norm_num) (by omega)
    obtain ⟨hlen, -, -⟩ := oLeaves_spec k' n hk' I.F hF
    have hD : (I.F.filter fun cl => decide (k' < cl.length)).length + n / k' ≤ I.F.length + n := by
      have := List.length_filter_le (fun cl : List (ℕ × Bool) => decide (k' < cl.length)) I.F
      have := Nat.div_le_self n k'
      omega
    have hOL : (oLeaves k' n I.F).length ≤ 2 ^ (I.F.length + n) :=
      (hlen.trans (WideRuns_choose_sum _ _)).trans (Nat.pow_le_pow_right (by norm_num) hD)
    have hleaf : ∀ y ∈ oLeaves k' n I.F, oLeafV k' s₀ (y, X) ≤ 2 ^ (n + 2) * 2 ^ size (Ct, M) := by
      intro y hy
      obtain ⟨-, hok, -⟩ := oLeafF_ok k' n hk' I.F hF y hy
      unfold oLeafV
      split_ifs with hE
      · exact Nat.zero_le _
      · have hψ : ∀ cl ∈ oLeafF (y, X).1, cl ≠ [] ∧ cl.length ≤ k' ∧
            ∀ l ∈ cl, l.1 < (y, X).2.1.length := by
          intro cl hcl
          refine ⟨?_, (hok cl hcl).1, fun l hl => ?_⟩
          · rintro rfl
            exact hE (List.any_eq_true.mpr ⟨[], hcl, rfl⟩)
          · have := (hok cl hcl).2 l hl
            simp only [hX, List.length_replicate]; omega
        obtain ⟨hl2, -, -⟩ := spLeaves_spec k' s₀ (y, X).2.1.length hk' hs₀ _ hψ
        have hle := List.sum_le_length_nsmul ((spLeaves k' s₀ (y, X).2.1.length (oLeafF (y, X).1)).map
            fun z => ((cgZ (wLeafH k' (leafG z) (y, X).2.2.1) : ZMod (y, X).2.2.2).val))
          (2 ^ size (Ct, M))
          (by
            intro x hx
            obtain ⟨z, -, rfl⟩ := List.mem_map.1 hx
            have : NeZero (y, X).2.2.2 := ⟨hM0.ne'⟩
            exact ((ZMod.val_lt _).trans hX2).le)
        rw [List.length_map, smul_eq_mul] at hle
        have h1 : (spLeaves k' s₀ (y, X).2.1.length (oLeafF (y, X).1)).length ≤ 2 ^ (n + 2) := by
          refine hl2.trans (Nat.pow_le_pow_right (by norm_num) ?_)
          simp only [hX, List.length_replicate]
          have := Nat.div_le_self (n + 1) (2 ^ s₀); omega
        exact hle.trans (Nat.mul_le_mul h1 le_rfl)
    have hle := List.sum_le_length_nsmul ((oLeaves k' n I.F).map fun y => oLeafV k' s₀ (y, X))
      (2 ^ (n + 2) * 2 ^ size (Ct, M))
      (by
        intro x hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        exact hleaf y hy)
    rw [List.length_map, smul_eq_mul, ← hv] at hle
    have h2 : v < 2 ^ (size (Ct, M) + 2 * n + I.F.length + 3) := by
      calc v ≤ 2 ^ (I.F.length + n) * (2 ^ (n + 2) * 2 ^ size (Ct, M)) :=
            hle.trans (Nat.mul_le_mul hOL le_rfl)
        _ < 2 ^ (size (Ct, M) + 2 * n + I.F.length + 3) := by
          rw [← pow_add, ← pow_add]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
    have := Nat.size_le.mpr h2
    change v.size + 1 ≤ _
    omega
  refine ⟨walkTO k' s₀ n I.F Ct + 1 + 1, ?_, ?_⟩
  · rw [← hval]
    unfold wdM oCount
    refine Stepped.mapOut_runs (Stepped.mapIn_runs ?_)
    rw [hin]
    refine (Stepped.bind_runs hrun (Stepped.ofFun_runs oFin _)).mono le_rfl ?_
    rw [hval, ← hRe]
    have hsM : size M = 2 * L + 2 + 2 := WideRuns_size_pow2 _
    have hsX : size (Ct, M) = size Ct + (2 * L + 4) := by
      change size Ct + size M = _; omega
    have hsa : size (I.F, X) = size I.F + (2 * (n + 1) + 1) + (size Ct + (2 * L + 4)) := by
      change size I.F + (size (List.replicate (n + 1) ()) + size (Ct, M)) = _
      rw [hsX, WideRuns_size_rep]; ring
    have hsav : size ((I.F, X), v) = size (I.F, X) + size v := rfl
    have hsZ : size I.Z ≤ 2 * L + 3 := by
      have h1 := Z_bound I
      rw [← hw, ← hL] at h1
      have h2 : I.Z.natAbs < 2 ^ (2 * L + 2) := by
        have h3 : ((I.Z.natAbs : ℕ) : ℤ) < ((2 ^ (2 * L + 2) : ℕ) : ℤ) := by
          push_cast; linarith [abs_nonneg I.Z]
        exact_mod_cast h3
      have := Nat.size_le.mpr h2
      change I.Z.natAbs.size + 1 ≤ _
      omega
    have hγR : γ ≤ γ * R := Nat.le_mul_of_pos_right _ hR1
    have hsR : s₀ ≤ s₀ * R := Nat.le_mul_of_pos_right _ hR1
    have hGR : G * R = 5 * (c₂ * R) + γ * R + s₀ * R + 30 * R := by rw [hG]; ring
    have hY : n + I.F.length + size I.F + size (Ct, M) + γ + s₀ + 2 ≤ G * R := by omega
    have hYp : (n + I.F.length + size I.F + size (Ct, M) + γ + s₀ + 2) ^ d₁ ≤ G ^ d₁ * R ^ d₁ := by
      rw [← mul_pow]; exact Nat.pow_le_pow_left hY _
    have hRd : R ^ d₁ ≤ R ^ (d₁ + 1) := Nat.pow_le_pow_right hR1 (by omega)
    have hRR : R ≤ R ^ (d₁ + 1) := by
      calc R = R ^ 1 := (pow_one _).symm
        _ ≤ _ := Nat.pow_le_pow_right hR1 (by omega)
    have hc1 : c₁ * (n + I.F.length + size I.F + size (Ct, M) + γ + s₀ + 2) ^ d₁ ≤
        c₁ * G ^ d₁ * R ^ (d₁ + 1) := by
      rw [mul_assoc]; exact Nat.mul_le_mul le_rfl (hYp.trans (Nat.mul_le_mul le_rfl hRd))
    have hG1 : G * R ≤ G * R ^ (d₁ + 1) := Nat.mul_le_mul le_rfl hRR
    have hfin : (3 * G + c₁ * G ^ d₁ + 5) * R ^ (d₁ + 1) =
        3 * (G * R ^ (d₁ + 1)) + c₁ * G ^ d₁ * R ^ (d₁ + 1) + 5 * R ^ (d₁ + 1) := by ring
    rw [hfin, hsav, hsa, ← hγ]
    rw [hsX] at hvsz
    have h1R : 1 ≤ R ^ (d₁ + 1) := Nat.one_le_pow _ _ (by omega)
    omega
  · have hp : n + 1 ≤ n + 1 + I.totalWidth := by omega
    have h1 := hK n (n + 1 + I.totalWidth) I.F Ct hp (le_trans hClen (by omega))
      (hlong.trans (Nat.mul_le_mul le_rfl (by omega))) hF hC
    have hc : ((n + 1 + I.totalWidth : ℕ) : ℝ) = ((I.n + I.totalWidth : ℕ) : ℝ) + 1 := by
      push_cast; ring
    rw [hc] at h1
    generalize ((I.n + I.totalWidth : ℕ) : ℝ) = y at h1 ⊢
    have h2 : (2 : ℝ) ^ (δ / 2 * (y + 1) + K + 1) = 2 ^ (δ / 2 * (y + 1) + K) * 2 := by
      rw [Real.rpow_add (by norm_num), Real.rpow_one]
    have h3 : δ / 2 * (y + 1) + K + 1 ≤ δ / 2 * y + max (K + δ / 2 + 1) 1 := by
      have := le_max_left (K + δ / 2 + 1) 1
      linarith
    have h4 : (2 : ℝ) ^ (δ / 2 * (y + 1) + K + 1) ≤ 2 ^ (δ / 2 * y + max (K + δ / 2 + 1) 1) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) h3
    have h5 : ((walkTO k' s₀ n I.F Ct + 1 + 1 : ℕ) : ℝ) =
        (walkTO k' s₀ n I.F Ct : ℝ) + 2 := by push_cast; ring
    rw [h5]
    linarith

end RingCSP.Group3W
