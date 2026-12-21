module

public import RingCSP.A3.A3Defs
public import RingCSP.Rcsp.PcA3Row
public import RingCSP.Rcsp.PcA3Col

@[expose] public section

namespace RingCSP.A3

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecA3 Algolean.Algorithms
open RingCSP.Rcsp RingCSP.Rcsp.Pc

theorem Apc_row_exact (lam θ x y u v : ℕ) (hx : x < 2 ^ lam) (hy : y < 2 ^ lam)
    (hu : u < 2 ^ lam) (hv : v < 2 ^ lam) :
    Apc lam θ x y u v = ∑ ℓ ∈ Finset.range (Fintype.card (RowIdx (hch lam) (sθ lam θ))),
      frP lam θ x y ℓ * hrP lam θ u v ℓ := by
  have hc : Fintype.card (RowIdx (hch lam) (sθ lam θ)) ≤ 2 ^ crP lam θ :=
    Nat.le_pow_clog (by norm_num) _
  rw [RingCSP.Rcsp.Pc.Apc_row lam θ x y u v hx hy hu hv]
  refine (Finset.sum_subset (Finset.range_subset_range.2 hc) fun ℓ _ hℓ => ?_).symm
  have hℓ' : ¬ ℓ < Fintype.card (RowIdx (hch lam) (sθ lam θ)) := by simpa using hℓ
  have hf : frP lam θ x y ℓ = 0 := by
    unfold frP
    rw [dif_neg hℓ']
  rw [hf, zero_mul]

theorem Apc_col_exact (lam θ x y u v : ℕ) (hx : x < 2 ^ lam) (hy : y < 2 ^ lam)
    (hu : u < 2 ^ lam) (hv : v < 2 ^ lam) :
    Apc lam θ x y u v = ∑ ℓ ∈ Finset.range (Fintype.card (ColIdx (hch lam) (sθ lam θ))),
      fcP lam θ x u ℓ * hcP lam θ y v ℓ := by
  have hc : Fintype.card (ColIdx (hch lam) (sθ lam θ)) ≤ 2 ^ ccP lam θ :=
    Nat.le_pow_clog (by norm_num) _
  rw [RingCSP.Rcsp.Pc.Apc_col lam θ x y u v hx hy hu hv]
  refine (Finset.sum_subset (Finset.range_subset_range.2 hc) fun ℓ _ hℓ => ?_).symm
  have hℓ' : ¬ ℓ < Fintype.card (ColIdx (hch lam) (sθ lam θ)) := by simpa using hℓ
  have hf : fcP lam θ x u ℓ = 0 := by
    unfold fcP
    rw [dif_neg hℓ']
  rw [hf, zero_mul]

end RingCSP.A3
