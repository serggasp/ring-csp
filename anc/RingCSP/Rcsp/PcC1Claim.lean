module

public import RingCSP.Rcsp.PiecesDefs
public import RingCSP.Rcsp.PcC1Sym
public import RingCSP.Rcsp.PcC1Ode
public import RingCSP.Rcsp.PcO1Vop
public import RingCSP.Rcsp.PcN3LamH
public import RingCSP.Rcsp.PcB3Lam

@[expose] public section

namespace RingCSP.Rcsp.Pc

open MvPolynomial

private theorem PcC1Claim_hN_mem (n E T : ℕ) :
    ∃ y ∈ LamHat, Yhat E T (hN n) - y ∈ Jtr E T := by
  refine ⟨_, ?_, Yhat_hN n E T⟩
  refine Submodule.sum_mem _ fun n1 _ => Submodule.sum_mem _ fun n2 _ =>
    Submodule.sum_mem _ fun p1 _ => Submodule.sum_mem _ fun p2 _ =>
    Submodule.sum_mem _ fun m _ => ?_
  have hx : mulSym (hN n1 * eN n2) * perpSym (hN p1 * eN p2) ∈ LamHat :=
    Submodule.subset_span ⟨_, Lam_mul (hN_mem_Lam n1) (eN_mem_Lam n2), _,
      Lam_mul (hN_mem_Lam p1) (eN_mem_Lam p2), rfl⟩
  have hc : ((n1.choose m : ℚ) * (-1 : ℚ) ^ (n2 + p2) *
      ((-1 : ℚ) ^ (n - m) * ((p2 + (n - m) - 1).choose (n - m) : ℚ))) =
      (((n1.choose m : ℤ) * (-1 : ℤ) ^ (n2 + p2) *
      ((-1 : ℤ) ^ (n - m) * ((p2 + (n - m) - 1).choose (n - m) : ℤ)) : ℤ) : ℚ) := by
    push_cast; ring
  rw [hc, Int.cast_smul_eq_zsmul]
  exact Submodule.smul_mem _ _ hx

theorem Yhat_hM_mem (s : Multiset ℕ) (E T : ℕ) :
    ∃ y ∈ LamHat, Yhat E T (hM s) - y ∈ Jtr E T := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨1, one_mem_LamHat, by simp [hM]⟩
  | cons a s ih =>
    obtain ⟨y2, hy2, hj2⟩ := ih
    obtain ⟨y1, hy1, hj1⟩ := PcC1Claim_hN_mem a E T
    refine ⟨y1 * y2, LamHat_mul hy1 hy2, ?_⟩
    have hh : hM (a ::ₘ s) = hN a * hM s := by simp [hM]
    rw [hh, map_mul]
    have : Yhat E T (hN a) * Yhat E T (hM s) - y1 * y2 =
        (Yhat E T (hN a) - y1) * Yhat E T (hM s) + y1 * (Yhat E T (hM s) - y2) := by ring
    rw [this]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hj1) (Ideal.mul_mem_left _ _ hj2)

private theorem PcC1Claim_hM_VE (s : Multiset ℕ) (r : ℤ) (E : ℕ) {f : V} (hf : f ∈ Lam)
    (hfE : f ∈ VE E) : vop (hM s) r f ∈ Lam := by
  by_cases hr : (E : ℤ) + r < 0
  · rw [vop_eq_zero _ r E f hfE hr]; exact Submodule.zero_mem _
  set T := ((E : ℤ) + r).toNat
  have hT : (E : ℤ) + r ≤ T := Int.self_le_toNat _
  rw [vop_trunc (hM s) r E E T f hfE le_rfl hT]
  obtain ⟨y, hy, hj⟩ := Yhat_hM_mem s E T
  have : Yhat E T (hM s) = y + (Yhat E T (hM s) - y) := by ring
  rw [this, map_add, map_add, LinearMap.add_apply, Nord_scomp_Jtr E T r hT hj hfE, add_zero]
  exact Nord_LamHat (scomp_LamHat r hy) hf

private theorem PcC1Claim_VE {a : V} (ha : a ∈ Lam) (r : ℤ) (E : ℕ) {f : V} (hf : f ∈ Lam)
    (hfE : f ∈ VE E) : vop a r f ∈ Lam := by
  rw [Lam_eq_span_hM] at ha
  induction ha using Submodule.span_induction with
  | mem x hx => obtain ⟨s, rfl⟩ := hx; exact PcC1Claim_hM_VE s r E hf hfE
  | zero =>
    have : vop 0 r = 0 := by simpa using vop_smul 0 0 r
    rw [this]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [vop_add, LinearMap.add_apply]; exact Submodule.add_mem _ hx hy
  | smul z x _ hx =>
    rw [← Int.cast_smul_eq_zsmul ℚ, vop_smul, LinearMap.smul_apply, Int.cast_smul_eq_zsmul]
    exact Submodule.smul_mem _ _ hx

theorem claim1 {a : V} (ha : a ∈ Lam) (r : ℤ) {f : V} (hf : f ∈ Lam) : vop a r f ∈ Lam := by
  unfold Lam at hf
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s, rfl⟩ := hx
    exact PcC1Claim_VE ha r s.sum (eM_mem_Lam s) (eM_mem_VE s)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul z x _ hx =>
    rw [← Int.cast_smul_eq_zsmul ℚ, LinearMap.map_smul, Int.cast_smul_eq_zsmul]
    exact Submodule.smul_mem _ _ hx

end RingCSP.Rcsp.Pc
