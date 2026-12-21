module

public import RingCSP.Rcsp.PiecesDefs
public import RingCSP.Rcsp.PcN3Lam
public import RingCSP.Rcsp.PcN3LamH

@[expose] public section

namespace RingCSP.Rcsp.Pc

open MvPolynomial

private theorem PcC2Omega_omegaI_t (k : ℕ) :
    omegaI (t (k + 1)) = ((-1 : ℚ) ^ k) • t (k + 1) := by
  simp [t, omegaI]

theorem omegaI_hN (n : ℕ) : omegaI (hN n) = eN n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp [hN_zero, eN_zero]
    | succ n =>
      rw [hN_succ, eN_succ, map_smul, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, PcC2Omega_omegaI_t, ih (n - k) (by omega), smul_mul_assoc]

theorem omegaI_eN (n : ℕ) : omegaI (eN n) = hN n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp [hN_zero, eN_zero]
    | succ n =>
      rw [eN_succ, hN_succ, map_smul, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, map_mul, PcC2Omega_omegaI_t, ih (n - k) (by omega), smul_mul_assoc,
        smul_smul, ← mul_pow]
      norm_num

private theorem PcC2Omega_omegaI_eM (s : Multiset ℕ) : omegaI (eM s) = hM s := by
  simp only [eM, hM, map_multiset_prod, Multiset.map_map, Function.comp_def, omegaI_eN]

theorem omegaI_Lam {f : V} (hf : f ∈ Lam) : omegaI f ∈ Lam := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s, rfl⟩ := hx
    rw [PcC2Omega_omegaI_eM]
    exact hM_mem_Lam s
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [map_zsmul]; exact Submodule.smul_mem _ a hx

theorem Phi_eq_comp : Phi = PhiP.comp omegaI := by
  apply MvPolynomial.algHom_ext
  intro i
  simp [Phi, PhiP, omegaI]

end RingCSP.Rcsp.Pc
