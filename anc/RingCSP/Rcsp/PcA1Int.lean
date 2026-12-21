module

public import RingCSP.Rcsp.PiecesDefs
public import RingCSP.Rcsp.PcA1Mem
public import RingCSP.Rcsp.PcA0Choice
public import RingCSP.Rcsp.PcC1Claim
public import RingCSP.Rcsp.PcD6Dual
public import RingCSP.Rcsp.PcB3Lam

@[expose] public section

namespace RingCSP.Rcsp.Pc

open MvPolynomial

private theorem PcA1Int_int_smul {v : V} (hv : v ∈ Lam) (z : ℤ) : (z : ℚ) • v ∈ Lam := by
  rw [Int.cast_smul_eq_zsmul ℚ]
  exact Submodule.smul_mem _ z hv

theorem hall_fx_bv (lam x v : ℕ) (hx : x < 2 ^ lam) (hv : v < 2 ^ lam) :
    hall (fx lam x) (bv lam v) = if x = v then 1 else 0 := by
  unfold fx bv
  rw [hall_dualF]
  by_cases hxv : x = v
  · subst hxv
    simp
  · have hne : muP lam x ≠ muP lam v := fun h => hxv (muP_inj lam x v hx hv h)
    simp [hne, hxv]

theorem Qs_mem_Lam {a b f : V} (ha : a ∈ Lam) (hb : b ∈ Lam) (hf : f ∈ Lam) (h : ℕ) (s : ℤ) :
    Qs a b h s f ∈ Lam := by
  unfold Qs
  rw [LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [LinearMap.smul_apply, LinearMap.comp_apply]
  have hcast : ((-1 : ℚ) ^ i) = (((-1 : ℤ) ^ i : ℤ) : ℚ) := by push_cast; rfl
  rw [hcast]
  exact PcA1Int_int_smul (claim1 (abr_mem_Lam ha h i) _ (claim1 hb _ hf)) _

theorem toZ_coordE {v : V} (hv : v ∈ Lam) (E : ℕ) (ν : Nat.Partition E) :
    (toZ (coordE E ν v) : ℚ) = coordE E ν v := by
  exact toZ_eq (coordE_int E ν hv)

end RingCSP.Rcsp.Pc
