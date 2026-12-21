module

public import RingCSP.Group3W.Parse
public import RingCSP.Group3W.PrepSem
public import RingCSP.Group3W.PrepOK
public import RingCSP.Group3W.PrepSize
public import RingCSP.Group3W.FinalVal
public import RingCSP.Group3W.ValueSum
public import RingCSP.Group3W.WalkRun
public import RingCSP.Group3W.WalkConst
public import RingCSP.Group3.Decode

@[expose] public section

namespace RingCSP.Group3W

open Groundwork RingCSPSpecGroup3 RingCSPSpecUniform RingCSP.Front RingCSP.Main

private theorem Runs_size_rep (n : ℕ) : size (List.replicate n ()) = 2 * n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ((List.replicate (n + 1) ()).map fun x => size x + 1).sum + 1 = _
    change ((List.replicate n ()).map fun x => size x + 1).sum + 1 = _ at ih
    simp only [List.replicate_succ, List.map_cons, List.sum_cons] at ih ⊢
    change 1 + 1 + _ + 1 = _
    omega

private theorem Runs_size_pow2 (m : ℕ) : size (2 ^ m : ℕ) = m + 2 := by
  change (2 ^ m).size + 1 = _
  rw [Nat.size_pow]

private theorem Runs_Z_nil (I : WInst) (h : [] ∈ I.F) : I.Z = 0 := by
  unfold WInst.Z
  apply Finset.sum_eq_zero
  intro φ _
  split_ifs with hs
  · obtain ⟨l, hl, -⟩ := hs [] h
    simp at hl
  · rfl

/-- **The weighted machine computes `Z_C(F)`** for `k`-CNF formulas and constraints of width
`≤ k`, within `2^{(δ/2)(n + L) + K}` steps (`L` the total width) and polynomial space. -/
theorem wM_runs (k : ℕ) (hk : 1 ≤ k) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (s₀ c e : ℕ) (K : ℝ), ∀ I : WInst, I.WellFormed → (∀ cl ∈ I.F, cl.length ≤ k) →
      (∀ cc ∈ I.C, cc.scope.length ≤ k) →
      ∃ T : ℕ, (wM k s₀).Runs (encNats I.nats) T (c * ((encNats I.nats).length + 1) ^ e)
          (intWord I.Z) ∧
        (T : ℝ) + 1 ≤ 2 ^ (δ / 2 * ((I.n + I.totalWidth : ℕ) : ℝ) + K) := by
  obtain ⟨s₀, hs₀, K, hK⟩ := walkTW_const k hk (δ / 2) (by positivity)
  obtain ⟨c₁, d₁, hW⟩ := wWalk_runs k hk
  obtain ⟨c₂, e₂, hP⟩ := prep_size
  set γ := 2 ^ UniformInK.betaU k s₀ with hγ
  set τs := size (PaddedDescent.tauOf s₀) with hτs
  set G := 3 * c₂ + τs + γ + s₀ + 20 with hG
  refine ⟨s₀, 3 * G + c₁ * G ^ d₁ + 5, (e₂ + 1) * (d₁ + 1), max (K + δ / 2 + 1) 1, ?_⟩
  intro I hI hFk hCk
  set w := encNats I.nats with hw
  set L := w.length with hL
  set Ct := ctOf I.n (toWT I).2.2 with hCt
  set M : ℕ := 2 ^ (2 * L + 2) with hM
  set R := (L + 1) ^ (e₂ + 1) with hR
  have hR1 : 1 ≤ R := Nat.one_le_pow _ _ (by omega)
  have hLR : L + 1 ≤ R := by
    rw [hR]; calc L + 1 = (L + 1) ^ 1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  have hPR : I.n + I.F.length + I.totalWidth + size I.F + size Ct ≤ c₂ * R := by
    refine (hP I hI).trans (Nat.mul_le_mul le_rfl ?_)
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hRe : R ^ (d₁ + 1) = (L + 1) ^ ((e₂ + 1) * (d₁ + 1)) := by rw [hR, ← pow_mul]
  have hparse : parseW (RingCSP.Group3.decNats w) = toWT I := by
    rw [hw, RingCSP.Group3.decNats_encNats, parseW_nats I hI]
  have hin : wInOf s₀ w = (spIn s₀ (I.n + 1) I.F, (Ct, M)) := by
    unfold wInOf; rw [hparse]; rfl
  have hexp1 : (1 : ℝ) ≤ δ / 2 * ((I.n + I.totalWidth : ℕ) : ℝ) + max (K + δ / 2 + 1) 1 := by
    have : (0 : ℝ) ≤ δ / 2 * ((I.n + I.totalWidth : ℕ) : ℝ) := by positivity
    have : (1 : ℝ) ≤ max (K + δ / 2 + 1) 1 := le_max_right _ _
    linarith
  unfold wM
  cases hany : I.F.any List.isEmpty with
  | true =>
    have hsel : wSel s₀ w = .inl 0 := by
      unfold wSel; rw [hparse]; simp only [toWT, hany]; rfl
    obtain ⟨cl, hcl, hcle⟩ := List.any_eq_true.mp hany
    have hnil : cl = [] := List.isEmpty_iff.mp hcle
    subst hnil
    have h0 : I.Z = 0 := Runs_Z_nil I hcl
    refine ⟨1, ?_, ?_⟩
    · rw [h0]
      refine Stepped.mapOut_runs ?_
      refine (Stepped.branch_runs_inl hsel (Stepped.ofFun_runs id 0)).mono le_rfl ?_
      have h0' : size (0 : ℤ) = 1 := rfl
      simp only [id, h0', max_self]
      have : 1 ≤ (L + 1) ^ ((e₂ + 1) * (d₁ + 1)) := Nat.one_le_pow _ _ (by omega)
      calc 1 + 1 + 1 ≤ (3 * G + c₁ * G ^ d₁ + 5) * 1 := by omega
        _ ≤ _ := Nat.mul_le_mul le_rfl this
    · have : (2 : ℝ) ^ (1 : ℝ) ≤ 2 ^ (δ / 2 * ((I.n + I.totalWidth : ℕ) : ℝ) + max (K + δ / 2 + 1) 1) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp1
      norm_num at this ⊢
      linarith
  | false =>
    have hsel : wSel s₀ w = .inr (spIn s₀ (I.n + 1) I.F, (Ct, M)) := by
      rw [← hin]; unfold wSel; rw [hparse]; simp only [toWT, hany]; rfl
    have hψ : ∀ cl ∈ I.F, cl ≠ [] ∧ cl.length ≤ k ∧ ∀ l ∈ cl, l.1 < I.n + 1 := by
      intro cl hcl
      refine ⟨?_, hFk cl hcl, fun l hl => Nat.lt_succ_of_lt (hI.1 cl hcl l hl)⟩
      rintro rfl
      have := List.any_eq_false.mp hany [] hcl
      simp at this
    obtain ⟨hCok, hClen⟩ := ctOf_ok k hk I hI hCk
    have hM0 : 0 < M := by positivity
    have hrun := hW s₀ (I.n + 1) I.F (Ct, M) hs₀ hψ hM0
    set v := ((spLeaves k s₀ (I.n + 1) I.F).map fun y =>
      ((cgZ (wLeafH k (leafG y) Ct) : ZMod M).val)).sum with hv
    have hval : wFin ((spIn s₀ (I.n + 1) I.F, (Ct, M)), v) = I.Z := by
      have : NeZero M := ⟨hM0.ne'⟩
      change liftZ M v = I.Z
      refine liftZ_eq M v I.Z hM0 ?_ ?_
      · have := Z_bound I
        rw [hM]; push_cast; exact this
      · have hsum := wValue_sum k s₀ (I.n + 1) hk hs₀ I.F Ct hψ hCok
        rw [← wZ_eq I hI] at hsum
        rw [hv, Nat.cast_list_sum, List.map_map, ← hsum, Int.cast_list_sum, List.map_map]
        congr 1
        refine List.map_congr_left fun y _ => ?_
        simp only [Function.comp_apply, ZMod.natCast_zmod_val]
    have hvsz : size v ≤ size (Ct, M) + I.n + 4 := by
      have : NeZero M := ⟨hM0.ne'⟩
      have hX2 : M < 2 ^ size (Ct, M) := by
        have := Nat.lt_size_self M
        have h2 : size (Ct, M) = size Ct + size M := rfl
        have h3 : size M = M.size + 1 := rfl
        calc M < 2 ^ M.size := this
          _ ≤ 2 ^ size (Ct, M) := Nat.pow_le_pow_right (by norm_num) (by omega)
      obtain ⟨hlen, -, -⟩ := spLeaves_spec k s₀ (I.n + 1) hk hs₀ I.F hψ
      have hle := List.sum_le_length_nsmul ((spLeaves k s₀ (I.n + 1) I.F).map fun y =>
          ((cgZ (wLeafH k (leafG y) Ct) : ZMod M).val)) (2 ^ size (Ct, M))
        (by
          intro x hx
          obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
          exact ((ZMod.val_lt _).trans hX2).le)
      rw [List.length_map, smul_eq_mul, ← hv] at hle
      have h1 : (spLeaves k s₀ (I.n + 1) I.F).length ≤ 2 ^ (I.n + 2) :=
        hlen.trans (Nat.pow_le_pow_right (by norm_num)
          (by have := Nat.div_le_self (I.n + 1) (2 ^ s₀); omega))
      have h2 : v < 2 ^ (size (Ct, M) + I.n + 3) := by
        calc v ≤ 2 ^ (I.n + 2) * 2 ^ size (Ct, M) := hle.trans (Nat.mul_le_mul h1 le_rfl)
          _ < 2 ^ (size (Ct, M) + I.n + 3) := by
            rw [← pow_add]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
      have := Nat.size_le.mpr h2
      change v.size + 1 ≤ _
      omega
    refine ⟨walkTW k s₀ (I.n + 1) I.F Ct + 1 + 1, ?_, ?_⟩
    · rw [← hval]
      refine Stepped.mapOut_runs ?_
      refine (Stepped.branch_runs_inr hsel (Stepped.bind_runs hrun (Stepped.ofFun_runs wFin _))).mono le_rfl ?_
      rw [hval, ← hRe]
      have hsM : size M = 2 * L + 2 + 2 := Runs_size_pow2 _
      have hsX : size (Ct, M) = size Ct + (2 * L + 4) := by
        change size Ct + size M = _; omega
      have hsa : size (spIn s₀ (I.n + 1) I.F, Ct, M) =
          τs + (2 * (I.n + 1) + 1) + size I.F + (size Ct + (2 * L + 4)) := by
        rw [← hsX, ← Runs_size_rep]; rfl
      have hsav : size ((spIn s₀ (I.n + 1) I.F, Ct, M), v) =
          size (spIn s₀ (I.n + 1) I.F, Ct, M) + size v := rfl
      have hsZ : size I.Z ≤ 2 * L + 3 := by
        have h1 := Z_bound I
        rw [← hL] at h1
        have h2 : I.Z.natAbs < 2 ^ (2 * L + 2) := by
          have h3 : ((I.Z.natAbs : ℕ) : ℤ) < ((2 ^ (2 * L + 2) : ℕ) : ℤ) := by
            push_cast; linarith [abs_nonneg I.Z]
          exact_mod_cast h3
        have := Nat.size_le.mpr h2
        change I.Z.natAbs.size + 1 ≤ _
        omega
      have hτ : τs ≤ τs * R := Nat.le_mul_of_pos_right _ hR1
      have hγR : γ ≤ γ * R := Nat.le_mul_of_pos_right _ hR1
      have hsR : s₀ ≤ s₀ * R := Nat.le_mul_of_pos_right _ hR1
      have hGR : G * R = 3 * (c₂ * R) + τs * R + γ * R + s₀ * R + 20 * R := by rw [hG]; ring
      have hY : I.n + 1 + I.F.length + size (Ct, M) + γ + s₀ + 2 ≤ G * R := by omega
      have hYp : (I.n + 1 + I.F.length + size (Ct, M) + γ + s₀ + 2) ^ d₁ ≤ G ^ d₁ * R ^ d₁ := by
        rw [← mul_pow]; exact Nat.pow_le_pow_left hY _
      have hRd : R ^ d₁ ≤ R ^ (d₁ + 1) := Nat.pow_le_pow_right hR1 (by omega)
      have hRR : R ≤ R ^ (d₁ + 1) := by
        calc R = R ^ 1 := (pow_one _).symm
          _ ≤ _ := Nat.pow_le_pow_right hR1 (by omega)
      have hc1 : c₁ * (I.n + 1 + I.F.length + size (Ct, M) + γ + s₀ + 2) ^ d₁ ≤
          c₁ * G ^ d₁ * R ^ (d₁ + 1) := by
        rw [mul_assoc]; exact Nat.mul_le_mul le_rfl (hYp.trans (Nat.mul_le_mul le_rfl hRd))
      have hG1 : G * R ≤ G * R ^ (d₁ + 1) := Nat.mul_le_mul le_rfl hRR
      have hfin : (3 * G + c₁ * G ^ d₁ + 5) * R ^ (d₁ + 1) =
          3 * (G * R ^ (d₁ + 1)) + c₁ * G ^ d₁ * R ^ (d₁ + 1) + 5 * R ^ (d₁ + 1) := by ring
      rw [hfin, hsav, hsa, ← hγ]
      rw [hsa] at hsav
      rw [hsX] at hvsz
      have h1R : 1 ≤ R ^ (d₁ + 1) := Nat.one_le_pow _ _ (by omega)
      omega
    · have h1 := hK (I.n + 1) (I.n + 1 + I.totalWidth) I.F Ct (by omega)
        (le_trans hClen (by omega)) hψ hCok
      have hc : ((I.n + 1 + I.totalWidth : ℕ) : ℝ) = ((I.n + I.totalWidth : ℕ) : ℝ) + 1 := by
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
      have h5 : ((walkTW k s₀ (I.n + 1) I.F Ct + 1 + 1 : ℕ) : ℝ) =
          (walkTW k s₀ (I.n + 1) I.F Ct : ℝ) + 2 := by push_cast; ring
      rw [h5]
      linarith

end RingCSP.Group3W
