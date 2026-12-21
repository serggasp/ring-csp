module

public import RingCSP.Rcsp.PiecesDefs
public import RingCSP.Rcsp.PcC2Omega
public import RingCSP.Rcsp.PcN3LamH

@[expose] public section

namespace RingCSP.Rcsp.Pc

open MvPolynomial Finset

private theorem PcC2Phi_vand (M j l : ℕ) :
    ∑ a ∈ range (M + 1), a.choose j * (M - a).choose l = (M + 1).choose (j + l + 1) := by
  induction M generalizing l with
  | zero => cases j <;> cases l <;> simp [Nat.choose_eq_zero_of_lt]
  | succ M ih =>
    cases l with
    | zero =>
      rw [sum_range_succ]
      have := ih 0
      simp only [Nat.choose_zero_right, mul_one] at this ⊢
      rw [this, Nat.choose_succ_succ (M + 1) j]
      ring
    | succ l =>
      rw [sum_range_succ, Nat.sub_self, Nat.choose_zero_succ, mul_zero, add_zero]
      have h : ∀ a ∈ range (M + 1), a.choose j * (M + 1 - a).choose (l + 1) =
          a.choose j * (M - a).choose l + a.choose j * (M - a).choose (l + 1) := by
        intro a ha
        rw [mem_range] at ha
        rw [show M + 1 - a = (M - a) + 1 by omega, Nat.choose_succ_succ]
        ring
      rw [sum_congr rfl h, sum_add_distrib, ih l, ih (l + 1),
        show j + (l + 1) + 1 = (j + l + 1) + 1 by ring, Nat.choose_succ_succ (M + 1)]

private noncomputable def PcC2Phi_D (M l : ℕ) : ℚ :=
  if M = 0 then (if l = 0 then 1 else 0) else if l = 0 then 0 else ((M - 1).choose (l - 1) : ℚ)

private theorem PcC2Phi_vandD (N j l : ℕ) :
    ∑ k ∈ range (N + 1), ((k + 1).choose (j + 1) : ℚ) * PcC2Phi_D (N - k) l
      = ((N + 1).choose (j + l + 1) : ℚ) := by
  cases l with
  | zero =>
    rw [sum_range_succ, sum_eq_zero]
    · simp [PcC2Phi_D]
    · intro k hk
      rw [mem_range] at hk
      simp [PcC2Phi_D, show N - k ≠ 0 by omega]
  | succ l =>
    rw [sum_range_succ]
    have h : ∀ k ∈ range N, ((k + 1).choose (j + 1) : ℚ) * PcC2Phi_D (N - k) (l + 1)
        = (((k + 1).choose (j + 1) * (N - (k + 1)).choose l : ℕ) : ℚ) := by
      intro k hk
      rw [mem_range] at hk
      simp only [PcC2Phi_D, show N - k ≠ 0 by omega, Nat.add_one_ne_zero, ite_false,
        Nat.add_sub_cancel, show N - k - 1 = N - (k + 1) by omega]
      push_cast
      rfl
    rw [sum_congr rfl h]
    have := PcC2Phi_vand N (j + 1) l
    rw [sum_range_succ'] at this
    simp only [Nat.choose_zero_succ, zero_mul, add_zero] at this
    simp only [Nat.sub_self, PcC2Phi_D, ite_true, Nat.add_one_ne_zero, ite_false, mul_zero,
      add_zero]
    rw [← Nat.cast_sum, this, show j + 1 + l + 1 = j + (l + 1) + 1 by ring]

private theorem PcC2Phi_rec (m : ℕ) :
    (m : ℚ) • hN m = ∑ i ∈ range m, t (i + 1) * hN (m - 1 - i) := by
  cases m with
  | zero => simp
  | succ m =>
    rw [hN_succ, smul_smul, Nat.cast_add_one, mul_inv_cancel₀ (by positivity), one_smul,
      Fin.sum_univ_eq_sum_range (fun k => t (k + 1) * hN (m - k)) (m + 1)]
    simp

private theorem PcC2Phi_t (k N : ℕ) (hk : k ≤ N) :
    PhiP (t (k + 1)) = ∑ j ∈ range (N + 1), ((k + 1).choose (j + 1) : ℚ) • t (j + 1) := by
  have h1 : PhiP (t (k + 1)) = ∑ j ∈ Icc 1 (k + 1), ((k + 1).choose j : ℚ) • t j := by
    simp [PhiP, t]
  rw [h1, ← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel]
  rw [← sum_subset (range_subset_range.mpr (by omega : k + 1 ≤ N + 1))]
  · exact sum_congr rfl fun j _ => by rw [add_comm 1 j]
  · intro j _ hj
    rw [mem_range] at hj
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_smul]

private theorem PcC2Phi_reidx (F : ℕ → ℕ → V) (N : ℕ) :
    ∑ m ∈ range (N + 2), ((N + 1).choose m : ℚ) • ∑ i ∈ range m, F i (m - 1 - i)
      = ∑ j ∈ range (N + 1), ∑ l ∈ range (N + 1), ((N + 1).choose (j + l + 1) : ℚ) • F j l := by
  simp_rw [smul_sum]
  rw [sum_comm' (t' := range (N + 1)) (s' := fun i => Ico (i + 1) (N + 2))]
  · refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    rw [sum_Ico_eq_sum_range, ← sum_subset (range_subset_range.mpr (by omega : N + 2 - (j + 1) ≤ N + 1))]
    · refine sum_congr rfl fun l _ => ?_
      rw [show j + 1 + l - 1 - j = l by omega, show j + 1 + l = j + l + 1 by ring]
    · intro l _ hl
      rw [mem_range] at hl
      rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_smul]
  · intro m i
    simp only [mem_range, mem_Ico]
    omega

private theorem PcC2Phi_Dzero (M l : ℕ) (h : M < l) : PcC2Phi_D M l = 0 := by
  unfold PcC2Phi_D
  split_ifs <;> first | rfl | omega | (rw [Nat.choose_eq_zero_of_lt (by omega)]; simp)

private theorem PcC2Phi_ext (M N : ℕ) (hM : M ≤ N) (f : ℕ → V) :
    ∑ l ∈ range (M + 1), PcC2Phi_D M l • f l = ∑ l ∈ range (N + 1), PcC2Phi_D M l • f l := by
  apply sum_subset (range_subset_range.mpr (by omega))
  intro l _ hl
  rw [mem_range] at hl
  rw [PcC2Phi_Dzero M l (by omega), zero_smul]

private theorem PcC2Phi_top (N m : ℕ) :
    ((N + 1 : ℚ) * PcC2Phi_D (N + 1) m) = ((N + 1).choose m : ℚ) * m := by
  cases m with
  | zero => simp [PcC2Phi_D]
  | succ m =>
    simp only [PcC2Phi_D, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
    exact_mod_cast Nat.add_one_mul_choose_eq N m

private theorem PcC2Phi_main (M : ℕ) :
    PhiP (hN M) = ∑ l ∈ range (M + 1), PcC2Phi_D M l • hN l := by
  induction M using Nat.strong_induction_on with
  | _ M ih =>
    cases M with
    | zero => simp [PcC2Phi_D, hN_zero]
    | succ N =>
      apply smul_right_injective V (show ((N : ℚ) + 1) ≠ 0 by positivity)
      simp only
      -- left side
      have hL : ((N : ℚ) + 1) • PhiP (hN (N + 1)) = ∑ j ∈ range (N + 1), ∑ l ∈ range (N + 1),
          ((N + 1).choose (j + l + 1) : ℚ) • (t (j + 1) * hN l) := by
        rw [← map_smul, ← Nat.cast_add_one, PcC2Phi_rec, map_sum]
        have : ∀ k ∈ range (N + 1), PhiP (t (k + 1) * hN (N + 1 - 1 - k)) =
            ∑ j ∈ range (N + 1), ∑ l ∈ range (N + 1),
              (((k + 1).choose (j + 1) : ℚ) * PcC2Phi_D (N - k) l) • (t (j + 1) * hN l) := by
          intro k hk
          rw [mem_range] at hk
          rw [map_mul, Nat.add_sub_cancel, ih (N - k) (by omega), PcC2Phi_t k N (by omega),
            PcC2Phi_ext (N - k) N (by omega), sum_mul_sum]
          refine sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
          rw [smul_mul_smul_comm]
        rw [sum_congr rfl this, sum_comm]
        refine sum_congr rfl fun j _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun l _ => ?_
        rw [← sum_smul, PcC2Phi_vandD]
      rw [hL, smul_sum]
      have : ∀ m ∈ range (N + 1 + 1), ((N : ℚ) + 1) • (PcC2Phi_D (N + 1) m • hN m) =
          ((N + 1).choose m : ℚ) • ∑ i ∈ range m, t (i + 1) * hN (m - 1 - i) := by
        intro m _
        rw [smul_smul, PcC2Phi_top, mul_smul, PcC2Phi_rec]
      rw [sum_congr rfl this, PcC2Phi_reidx (fun j l => t (j + 1) * hN l) N]

theorem PhiP_hN (n : ℕ) (hn : 1 ≤ n) :
    PhiP (hN n) = ∑ m ∈ Finset.Icc 1 n, ((n - 1).choose (m - 1) : ℚ) • hN m := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  rw [PcC2Phi_main, sum_range_succ', ← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
  simp only [PcC2Phi_D, Nat.add_one_ne_zero, ite_false, ite_true, zero_smul, add_zero,
    Nat.add_sub_cancel]
  refine sum_congr rfl fun l _ => ?_
  rw [add_comm 1 l, Nat.add_sub_cancel]

private theorem PcC2Phi_PhiP_hN_mem (n : ℕ) : PhiP (hN n) ∈ Lam := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [hN_zero, map_one]; exact one_mem_Lam
  rw [PhiP_hN n hn]
  refine Submodule.sum_mem _ fun m _ => ?_
  rw [Nat.cast_smul_eq_nsmul ℚ]
  exact nsmul_mem (hN_mem_Lam m) _

theorem PhiP_Lam {f : V} (hf : f ∈ Lam) : PhiP f ∈ Lam := by
  rw [Lam_eq_span_hM] at hf
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s, rfl⟩ := hx
    simp only [hM, map_multiset_prod, Multiset.map_map]
    induction s using Multiset.induction_on with
    | empty => simpa using one_mem_Lam
    | cons a s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons]
      exact Lam_mul (PcC2Phi_PhiP_hN_mem a) ih
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [map_zsmul]; exact Submodule.smul_mem _ a hx

theorem Phi_Lam {f : V} (hf : f ∈ Lam) : Phi f ∈ Lam := by
  rw [Phi_eq_comp, AlgHom.comp_apply]
  exact PhiP_Lam (omegaI_Lam hf)

end RingCSP.Rcsp.Pc
