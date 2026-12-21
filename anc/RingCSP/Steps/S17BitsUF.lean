module

public import RingCSP.Steps.BitsDefs
public import RingCSP.Steps.S15BitsCoord
public import RingCSP.Unif.PcUBits
public import RingCSP.Unif.PcCSize
public import RingCSP.Rcsp.PcBt2Vop

@[expose] public section

namespace RingCSP.Steps

open Finset MvPolynomial RingCSPSpecSteps RingCSP.Rcsp RingCSP.Rcsp.Pc RingCSP.Unif

/-! ### Copies of private helpers of `PcUBits` -/

private theorem S17_WtLe_of_mem {f : V} {E W : ℕ} (hf : f ∈ VE E) (hEW : E ≤ W) :
    WtLe f W := by
  intro m hm
  rw [(mem_VE_iff E f).mp hf m hm]
  exact hEW

private theorem S17_WtLe_abr (a : V) (h i : ℕ) : WtLe (abr a h i) h := by
  classical
  intro m hm
  by_contra hlt'
  have hlt := not_le.mp hlt'
  apply (mem_support_iff.mp hm)
  unfold abr
  rw [MvPolynomial.coeff_sum]
  apply Finset.sum_eq_zero
  intro h' hh'
  rw [MvPolynomial.coeff_smul, wcomp, coeff_weightedHomogeneousComponent]
  have : Finsupp.weight wt m ≠ h' := by
    have := Finset.mem_range.mp hh'
    unfold mwt at hlt
    omega
  simp [this]

private theorem S17_vop_mem (a : V) (r : ℤ) (E : ℕ) (f : V) (hf : f ∈ VE E) :
    vop a r f ∈ VE ((E : ℤ) + r).toNat := by
  by_cases hr : 0 ≤ (E : ℤ) + r
  · exact vop_mem_VE a r E f hf hr
  · rw [vop_eq_zero a r E f hf (by omega)]
    exact Submodule.zero_mem _

private theorem S17_eP_mem {E : ℕ} (σ : Nat.Partition E) : eP σ ∈ VE E := by
  have := eM_mem_VE σ.parts
  rwa [σ.parts_sum] at this

private theorem S17_s (lam θ : ℕ) (hθ : θ < 4 * hch lam + 1) :
    -(2 * (hch lam : ℤ)) ≤ sθ lam θ ∧ sθ lam θ ≤ 2 * (hch lam : ℤ) := by
  unfold sθ; omega

private theorem S17_toZ {v : V} (hv : v ∈ Lam) (E : ℕ) (ν : Nat.Partition E) (M : ℕ)
    (h : |coordE E ν v| ≤ (2 : ℚ) ^ M) : |toZ (coordE E ν v)| ≤ (2 : ℤ) ^ M := by
  have h1 := toZ_coordE hv E ν
  have h2 : |((toZ (coordE E ν v) : ℤ) : ℚ)| ≤ (2 : ℚ) ^ M := by rw [h1]; exact h
  exact_mod_cast h2

private theorem S17_muU (lam x : ℕ) : ∃ x', muP lam x' = muU lam x := by
  refine ⟨(Fintype.equivFin _ (muU lam x)).val, ?_⟩
  unfold muP
  have h := (Fintype.equivFin (Nat.Partition (hch lam)) (muU lam x)).isLt
  have : (⟨(Fintype.equivFin _ (muU lam x)).val % Fintype.card (Nat.Partition (hch lam)),
      Nat.mod_lt _ Fintype.card_pos⟩ : Fin _) = Fintype.equivFin _ (muU lam x) := by
    ext; exact Nat.mod_eq_of_lt h
  rw [this, Equiv.symm_apply_apply]

private theorem S17_ax (lam x : ℕ) : ∃ x', axU lam x = ax lam x' ∧ bvU lam x = bv lam x' := by
  obtain ⟨x', hx'⟩ := S17_muU lam x
  exact ⟨x', by unfold axU ax fx; rw [hx'], by unfold bvU bv; rw [hx']⟩

private theorem S17_rowL_fst (h : ℕ) (s : ℤ) (ℓ : ℕ) (hℓ : ℓ < (rowL h s).length) :
    ((rowL h s).getD ℓ (0, [])).1 ≤ 2 * h := by
  rw [List.getD_eq_getElem _ _ hℓ]
  have := ((mem_rowL h s _).mp (List.getElem_mem hℓ)).1
  omega

private theorem S17_colL_fst (h : ℕ) (s : ℤ) (ℓ : ℕ) (hℓ : ℓ < (colL h s).length) :
    ((colL h s).getD ℓ (0, [])).1 ≤ 2 * h := by
  rw [List.getD_eq_getElem _ _ hℓ]
  have := ((mem_colL h s _).mp (List.getElem_mem hℓ)).1
  omega

/-! ### The common bound -/

/-- `2^{(N+1)^{cc}} K^N 8^N 2^{(N+1)^{cd}}` with `K = (2N+2)^3 4^N`. -/
private noncomputable def S17_Bd (cc cd N : ℕ) : ℚ :=
  2 ^ ((N + 1) ^ cc) * ((((2 * N + 2) ^ 3 * 4 ^ N : ℕ) : ℚ) ^ N * (8 ^ N * 2 ^ ((N + 1) ^ cd)))

private theorem S17_coord {cc : ℕ} (hcc : ∀ (E : ℕ) (ν : Nat.Partition E) (v : V), v ∈ VE E →
      |coordE E ν v| ≤ 2 ^ ((E + 1) ^ cc) * l1 v)
    {E N : ℕ} (h : E ≤ N) (ν : Nat.Partition E) (v : V) :
    |coordE E ν v| ≤ 2 ^ ((N + 1) ^ cc) * l1 v := by
  have hw : wcomp E v ∈ VE E := by
    unfold wcomp VE
    rw [mem_weightedHomogeneousSubmodule]
    exact weightedHomogeneousComponent_isWeightedHomogeneous E v
  rw [← coordE_wcomp]
  refine (hcc E ν _ hw).trans ?_
  have h1 : (2 : ℚ) ^ ((E + 1) ^ cc) ≤ 2 ^ ((N + 1) ^ cc) :=
    pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_left (by omega) _)
  exact mul_le_mul h1 (l1_wcomp_le E v) (l1_nonneg _) (by positivity)

private theorem S17_l1_abr {cd : ℕ} (hcd : ∀ (E : ℕ) (ν : Nat.Partition E),
      l1 (dualF E ν) ≤ 2 ^ ((E + 1) ^ cd)) (lam x i : ℕ) :
    l1 (abr (ax lam x) (hch lam) i) ≤
      8 ^ (4 * hch lam) * 2 ^ ((4 * hch lam + 1) ^ cd) := by
  have h1 := l1_abr_le (ax lam x) (hch lam) i
  have h2 : l1 (ax lam x) ≤ 2 ^ hch lam * l1 (fx lam x) :=
    l1_Phi_le _ _ (S17_WtLe_of_mem (fx_mem_VE lam x) le_rfl)
  have h3 : l1 (fx lam x) ≤ 2 ^ ((4 * hch lam + 1) ^ cd) :=
    (hcd _ _).trans (pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_left (by omega) _))
  have h4 : (4 : ℚ) ^ hch lam * 2 ^ hch lam ≤ 8 ^ (4 * hch lam) := by
    rw [← mul_pow]; norm_num
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  calc l1 (abr (ax lam x) (hch lam) i)
      ≤ 4 ^ hch lam * (2 ^ hch lam * 2 ^ ((4 * hch lam + 1) ^ cd)) := by
        refine h1.trans ?_
        gcongr
        exact h2.trans (by gcongr)
    _ = (4 ^ hch lam * 2 ^ hch lam) * 2 ^ ((4 * hch lam + 1) ^ cd) := by ring
    _ ≤ _ := by gcongr

/-- Values `coord_σ (a_x⟨i⟩[r] f)`. -/
private theorem S17_valA {cc cd : ℕ}
    (hcc : ∀ (E : ℕ) (ν : Nat.Partition E) (v : V), v ∈ VE E →
      |coordE E ν v| ≤ 2 ^ ((E + 1) ^ cc) * l1 v)
    (hcd : ∀ (E : ℕ) (ν : Nat.Partition E), l1 (dualF E ν) ≤ 2 ^ ((E + 1) ^ cd))
    (lam x i : ℕ) (r : ℤ) (E E' : ℕ) (f : V) (hf : f ∈ VE E') (hf1 : l1 f ≤ 1)
    (hE : E ≤ 4 * hch lam) (hE' : E' ≤ 4 * hch lam) (hr : (E' : ℤ) + r ≤ (4 * hch lam : ℕ))
    (σ : Nat.Partition E) :
    |coordE E σ (vop (abr (ax lam x) (hch lam) i) r f)| ≤ S17_Bd cc cd (4 * hch lam) := by
  refine (S17_coord hcc hE σ _).trans ?_
  have h := l1_vop_le (abr (ax lam x) (hch lam) i) (4 * hch lam) E' r f
    (fun m hm => (S17_WtLe_abr _ _ _ m hm).trans (by omega)) hf hE' hr
  have hA := S17_l1_abr hcd lam x i
  have h0 := l1_nonneg f
  have h0' := l1_nonneg (abr (ax lam x) (hch lam) i)
  unfold S17_Bd
  gcongr
  refine h.trans ?_
  calc _ ≤ (((2 * (4 * hch lam) + 2) ^ 3 * 4 ^ (4 * hch lam) : ℕ) : ℚ) ^ (4 * hch lam) *
        (8 ^ (4 * hch lam) * 2 ^ ((4 * hch lam + 1) ^ cd)) * 1 := by gcongr
    _ = _ := by ring

/-- Values `coord_σ (b_v[r] f)`. -/
private theorem S17_valB {cc cd : ℕ}
    (hcc : ∀ (E : ℕ) (ν : Nat.Partition E) (v : V), v ∈ VE E →
      |coordE E ν v| ≤ 2 ^ ((E + 1) ^ cc) * l1 v)
    (lam v : ℕ) (r : ℤ) (E E' : ℕ) (f : V) (hf : f ∈ VE E') (hf1 : l1 f ≤ 1)
    (hE : E ≤ 4 * hch lam) (hE' : E' ≤ 4 * hch lam) (hr : (E' : ℤ) + r ≤ (4 * hch lam : ℕ))
    (σ : Nat.Partition E) :
    |coordE E σ (vop (bv lam v) r f)| ≤ S17_Bd cc cd (4 * hch lam) := by
  refine (S17_coord hcc hE σ _).trans ?_
  have h := l1_vop_le (bv lam v) (4 * hch lam) E' r f
    (S17_WtLe_of_mem (bv_mem_VE lam v) (by omega)) hf hE' hr
  have hb : l1 (bv lam v) ≤ 1 := l1_eM_le _
  have h0 := l1_nonneg f
  have h0' := l1_nonneg (bv lam v)
  have h8 : (1 : ℚ) ≤ 8 ^ (4 * hch lam) * 2 ^ ((4 * hch lam + 1) ^ cd) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))
  unfold S17_Bd
  gcongr
  refine h.trans ?_
  calc _ ≤ (((2 * (4 * hch lam) + 2) ^ 3 * 4 ^ (4 * hch lam) : ℕ) : ℚ) ^ (4 * hch lam) * 1 * 1 := by
        gcongr
    _ ≤ _ := by rw [mul_one, mul_one]; exact le_mul_of_one_le_right (by positivity) h8

/-! ### Arithmetic -/

private theorem S17_Bd_le (cc cd N : ℕ) :
    S17_Bd cc cd N ≤ (2 : ℚ) ^ (10 * (N + 1) ^ (max cc (max cd 2))) := by
  set D := max cc (max cd 2)
  have hN1 : 1 ≤ N + 1 := by omega
  have hK : (2 * N + 2) ^ 3 * 4 ^ N ≤ 2 ^ (5 * (N + 1)) := by
    have h2 : 2 * N + 2 ≤ 2 ^ (N + 1) := by
      have := (Nat.lt_two_pow_self (n := N)); rw [pow_succ]; omega
    calc (2 * N + 2) ^ 3 * 4 ^ N ≤ (2 ^ (N + 1)) ^ 3 * (2 ^ 2) ^ (N + 1) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left h2 3)
            (by norm_num; exact Nat.pow_le_pow_right (by norm_num) (by omega))
      _ = 2 ^ (5 * (N + 1)) := by rw [← pow_mul, ← pow_mul, ← pow_add]; ring_nf
  have hnat : 2 ^ ((N + 1) ^ cc) * (((2 * N + 2) ^ 3 * 4 ^ N) ^ N * (8 ^ N * 2 ^ ((N + 1) ^ cd)))
      ≤ 2 ^ (10 * (N + 1) ^ D) := by
    have e1 : (N + 1) ^ cc ≤ (N + 1) ^ D := Nat.pow_le_pow_right hN1 (le_max_left _ _)
    have e2 : (N + 1) ^ cd ≤ (N + 1) ^ D :=
      Nat.pow_le_pow_right hN1 ((le_max_left _ _).trans (le_max_right _ _))
    have e3 : (N + 1) ^ 2 ≤ (N + 1) ^ D :=
      Nat.pow_le_pow_right hN1 ((le_max_right _ _).trans (le_max_right _ _))
    have e4 : N + 1 ≤ (N + 1) ^ 2 := by nlinarith
    calc _ ≤ 2 ^ ((N + 1) ^ cc) * ((2 ^ (5 * (N + 1))) ^ (N + 1) * ((2 ^ 3) ^ (N + 1) *
          2 ^ ((N + 1) ^ cd))) := by
          refine Nat.mul_le_mul le_rfl (Nat.mul_le_mul ?_ (Nat.mul_le_mul ?_ le_rfl))
          · calc ((2 * N + 2) ^ 3 * 4 ^ N) ^ N ≤ (2 ^ (5 * (N + 1))) ^ N := Nat.pow_le_pow_left hK _
              _ ≤ _ := Nat.pow_le_pow_right (Nat.two_pow_pos _) (by omega)
          · norm_num
            exact Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 2 ^ ((N + 1) ^ cc + (5 * (N + 1) * (N + 1) + (3 * (N + 1) + (N + 1) ^ cd))) := by
          simp only [← pow_mul, ← pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  have : S17_Bd cc cd N = ((2 ^ ((N + 1) ^ cc) * (((2 * N + 2) ^ 3 * 4 ^ N) ^ N *
      (8 ^ N * 2 ^ ((N + 1) ^ cd))) : ℕ) : ℚ) := by
    unfold S17_Bd; push_cast; ring
  rw [this]
  exact_mod_cast hnat

private theorem S17_exp (Ch D lam : ℕ) (hl : 1 ≤ lam) (hh : hch lam ≤ Ch * (lam + 1) ^ 2) :
    10 * (4 * hch lam + 1) ^ D ≤ (lam + 1) ^ ((4 * Ch + 3) * D + 4) := by
  have hl2 : 2 ≤ lam + 1 := by omega
  have hk : 4 * Ch + 1 ≤ (lam + 1) ^ (4 * Ch + 1) :=
    (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hl2 _)
  have hsq : 1 ≤ (lam + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hN : 4 * hch lam + 1 ≤ (lam + 1) ^ (4 * Ch + 3) := by
    calc 4 * hch lam + 1 ≤ (4 * Ch + 1) * (lam + 1) ^ 2 := by nlinarith
      _ ≤ (lam + 1) ^ (4 * Ch + 1) * (lam + 1) ^ 2 := Nat.mul_le_mul_right _ hk
      _ = _ := by rw [← pow_add]
  have h16 : 10 ≤ (lam + 1) ^ 4 :=
    le_trans (by norm_num) (Nat.pow_le_pow_left hl2 4)
  calc 10 * (4 * hch lam + 1) ^ D ≤ (lam + 1) ^ 4 * ((lam + 1) ^ (4 * Ch + 3)) ^ D :=
        Nat.mul_le_mul h16 (Nat.pow_le_pow_left hN _)
    _ = _ := by rw [← pow_mul, ← pow_add]; ring_nf

theorem bitsU_F : ∃ c₁ : ℕ, ∀ lam : ℕ, 1 ≤ lam → ∀ θ : ℕ, θ < 4 * hch lam + 1 →
    ∀ a b ℓ : ℕ,
      |frU lam θ a b ℓ| ≤ (2 : ℤ) ^ ((lam + 1) ^ c₁) ∧ |hrU lam θ a b ℓ| ≤ (2 : ℤ) ^ ((lam + 1) ^ c₁) ∧
      |fcU lam θ a b ℓ| ≤ (2 : ℤ) ^ ((lam + 1) ^ c₁) ∧ |hcU lam θ a b ℓ| ≤ (2 : ℤ) ^ ((lam + 1) ^ c₁) := by
  obtain ⟨cc, hcc⟩ := bits_coordE
  obtain ⟨cd, hcd⟩ := bits_dualF
  obtain ⟨Ch, hCh⟩ := hch_le
  set D := max cc (max cd 2)
  refine ⟨(4 * Ch + 3) * D + 4, fun lam hl θ hθ a b ℓ => ?_⟩
  have hB : S17_Bd cc cd (4 * hch lam) ≤ (2 : ℚ) ^ ((lam + 1) ^ ((4 * Ch + 3) * D + 4)) :=
    (S17_Bd_le cc cd _).trans
      (pow_le_pow_right₀ (by norm_num) (S17_exp Ch D lam hl (hCh lam hl)))
  obtain ⟨hs1, hs2⟩ := S17_s lam θ hθ
  have h0 : |(0 : ℤ)| ≤ (2 : ℤ) ^ ((lam + 1) ^ ((4 * Ch + 3) * D + 4)) := by
    rw [abs_zero]; positivity
  obtain ⟨a', ha1, ha2⟩ := S17_ax lam a
  obtain ⟨b', hb1, hb2⟩ := S17_ax lam b
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold frU
    split_ifs with hℓ
    · have hi := S17_rowL_fst _ _ _ hℓ.1
      generalize (rowL (hch lam) (sθ lam θ)).getD ℓ (0, []) = p at hi ⊢
      obtain ⟨i, σ⟩ := p
      dsimp only at hi ⊢
      rw [ha1, hb2, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact S17_toZ (claim1 (abr_mem_Lam (ax_mem_Lam lam a') _ _) _ (bv_mem_Lam lam b'))
        _ _ _ ((S17_valA hcc hcd lam a' i _ _ _ _ (bv_mem_VE lam b') (l1_eM_le _)
          (by omega) (by omega) (by push_cast; omega) _).trans hB)
    · exact h0
  · unfold hrU
    split_ifs with hℓ
    · have hi := S17_rowL_fst _ _ _ hℓ.1
      generalize (rowL (hch lam) (sθ lam θ)).getD ℓ (0, []) = p at hi ⊢
      obtain ⟨i, σ⟩ := p
      dsimp only at hi ⊢
      rw [hb2]
      exact S17_toZ (claim1 (bv_mem_Lam lam b') _ (eM_mem_Lam _))
        _ _ _ ((S17_valB (cd := cd) hcc lam b' _ _ _ _ (S17_eP_mem _) (l1_eM_le _)
          (by omega) (by omega) (by push_cast; omega) _).trans hB)
    · exact h0
  · unfold fcU
    split_ifs with hℓ
    · have hi := S17_colL_fst _ _ _ hℓ.1
      generalize (colL (hch lam) (sθ lam θ)).getD ℓ (0, []) = p at hi ⊢
      obtain ⟨i, σ⟩ := p
      dsimp only at hi ⊢
      rw [ha1, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact S17_toZ (claim1 (abr_mem_Lam (ax_mem_Lam lam a') _ _) _ (eM_mem_Lam _))
        _ _ _ ((S17_valA hcc hcd lam a' i _ _ _ _ (S17_eP_mem _) (l1_eM_le _)
          (by omega) (by omega) (by push_cast; omega) _).trans hB)
    · exact h0
  · unfold hcU
    split_ifs with hℓ
    · have hi := S17_colL_fst _ _ _ hℓ.1
      generalize (colL (hch lam) (sθ lam θ)).getD ℓ (0, []) = p at hi ⊢
      obtain ⟨i, σ⟩ := p
      dsimp only at hi ⊢
      rw [ha2, hb2]
      exact S17_toZ (claim1 (bv_mem_Lam lam b') _ (bv_mem_Lam lam a'))
        _ _ _ ((S17_valB (cd := cd) hcc lam b' _ _ _ _ (bv_mem_VE lam a') (l1_eM_le _)
          (by omega) (by omega) (by push_cast; omega) _).trans hB)
    · exact h0

end RingCSP.Steps
