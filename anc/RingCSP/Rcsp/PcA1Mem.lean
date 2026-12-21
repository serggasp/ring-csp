module

public import RingCSP.Rcsp.PiecesDefs
public import RingCSP.Rcsp.PcD6Dual
public import RingCSP.Rcsp.PcC2Phi
public import RingCSP.Rcsp.PcT1Lemma10
public import RingCSP.Rcsp.PcN1Homog
public import RingCSP.Rcsp.PcN3Lam
public import RingCSP.Rcsp.PcB3Lam

@[expose] public section

namespace RingCSP.Rcsp.Pc

open MvPolynomial

theorem fx_mem_Lam (lam x : ℕ) : fx lam x ∈ Lam :=
  dualF_mem_Lam _ _

theorem fx_mem_VE (lam x : ℕ) : fx lam x ∈ VE (hch lam) :=
  dualF_mem_VE _ _

theorem ax_mem_Lam (lam x : ℕ) : ax lam x ∈ Lam :=
  Phi_Lam (fx_mem_Lam lam x)

theorem ax_WtLe (lam x : ℕ) : WtLe (ax lam x) (hch lam) :=
  Phi_WtLe _ _ (fx_mem_VE lam x)

theorem bv_mem_Lam (lam v : ℕ) : bv lam v ∈ Lam :=
  eM_mem_Lam _

theorem bv_mem_VE (lam v : ℕ) : bv lam v ∈ VE (hch lam) := by
  have h := eM_mem_VE (muP lam v).parts
  rw [Nat.Partition.parts_sum] at h
  exact h

private theorem A1aMem_natCast_smul (n : ℕ) (v : V) : (n : ℚ) • v = (n : ℤ) • v := by
  rw [Nat.cast_smul_eq_nsmul ℚ]
  simp only [natCast_zsmul]

theorem abr_mem_Lam {a : V} (ha : a ∈ Lam) (h i : ℕ) : abr a h i ∈ Lam := by
  unfold abr
  refine Submodule.sum_mem _ fun h' _ => ?_
  rw [A1aMem_natCast_smul]
  exact Submodule.smul_mem _ _ (wcomp_mem_Lam h' ha)

end RingCSP.Rcsp.Pc
