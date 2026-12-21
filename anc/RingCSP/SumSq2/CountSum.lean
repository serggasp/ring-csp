module

public import RingCSP.A3.A3Defs
public import RingCSP.Rcsp.PcA4Card

@[expose] public section

namespace RingCSP.SumSq2

open RingCSPSpecA3 RingCSP.A3 RingCSP.Rcsp RingCSP.Rcsp.Pc

/-- `Σ_{θ ≤ 4h} min(R^row_θ, R^col_θ) ≤ 2(2h+1) Σ_{j ≤ 2h} p(j)`, `h = h(λ)`. -/
theorem sum_kPc_le_sum_pcount (lam : ℕ) :
    ∑ θ ∈ Finset.range (4 * hch lam + 1), kPc lam θ ≤
      2 * (2 * hch lam + 1) * ∑ j ∈ Finset.range (2 * hch lam + 1), Fintype.card (Nat.Partition j) := by
  set h := hch lam with hh
  -- pointwise: `kPc λ θ ≤ (2h+1) p(min θ (4h−θ))` for `θ ≤ 4h`
  have CountSum_pt : ∀ θ ∈ Finset.range (4 * h + 1),
      kPc lam θ ≤ (2 * h + 1) * pcount (min θ (4 * h - θ)) := by
    intro θ hθ
    have hθ' : θ ≤ 4 * h := by have := Finset.mem_range.mp hθ; omega
    have hs1 : -(2 * (h : ℤ)) ≤ sθ lam θ := by unfold sθ; omega
    have hs2 : sθ lam θ ≤ 2 * (h : ℤ) := by unfold sθ; omega
    have hR := card_RowIdx_le h (sθ lam θ) hs1 hs2
    have hC := card_ColIdx_le h (sθ lam θ) hs1 hs2
    have e1 : (2 * (h : ℤ) + sθ lam θ).toNat = θ := by unfold sθ; omega
    have e2 : (2 * (h : ℤ) - sθ lam θ).toNat = 4 * h - θ := by unfold sθ; omega
    rw [e1] at hR
    rw [e2] at hC
    unfold kPc
    rcases le_total θ (2 * h) with hle | hle
    · have hm : min θ (4 * h - θ) = θ := by omega
      rw [hm]
      exact le_trans (min_le_left _ _) hR
    · have hm : min θ (4 * h - θ) = 4 * h - θ := by omega
      rw [hm]
      exact le_trans (min_le_right _ _) hC
  -- the sum of `p(min θ (4h−θ))` over `θ ≤ 4h` is at most `2 Σ_{j ≤ 2h} p(j)`
  have CountSum_sum : ∑ θ ∈ Finset.range (4 * h + 1), pcount (min θ (4 * h - θ)) ≤
      2 * ∑ j ∈ Finset.range (2 * h + 1), pcount j := by
    rw [show 4 * h + 1 = (2 * h + 1) + 2 * h by ring, Finset.sum_range_add]
    have h1 : ∑ θ ∈ Finset.range (2 * h + 1), pcount (min θ (4 * h - θ)) =
        ∑ θ ∈ Finset.range (2 * h + 1), pcount θ :=
      Finset.sum_congr rfl (fun θ hθ => by
        congr 1
        have := Finset.mem_range.mp hθ
        omega)
    have h2 : ∑ x ∈ Finset.range (2 * h), pcount (min (2 * h + 1 + x) (4 * h - (2 * h + 1 + x))) =
        ∑ j ∈ Finset.range (2 * h), pcount j := by
      calc ∑ x ∈ Finset.range (2 * h), pcount (min (2 * h + 1 + x) (4 * h - (2 * h + 1 + x)))
          = ∑ x ∈ Finset.range (2 * h), pcount (2 * h - 1 - x) :=
            Finset.sum_congr rfl (fun x hx => by
              congr 1
              have := Finset.mem_range.mp hx
              omega)
        _ = ∑ j ∈ Finset.range (2 * h), pcount j := Finset.sum_range_reflect pcount (2 * h)
    have h3 : ∑ j ∈ Finset.range (2 * h), pcount j ≤ ∑ j ∈ Finset.range (2 * h + 1), pcount j := by
      rw [Finset.sum_range_succ]
      omega
    rw [h1, h2]
    have h4 : ∑ θ ∈ Finset.range (2 * h + 1), pcount θ = ∑ j ∈ Finset.range (2 * h + 1), pcount j :=
      rfl
    omega
  calc ∑ θ ∈ Finset.range (4 * h + 1), kPc lam θ
      ≤ ∑ θ ∈ Finset.range (4 * h + 1), (2 * h + 1) * pcount (min θ (4 * h - θ)) :=
        Finset.sum_le_sum CountSum_pt
    _ = (2 * h + 1) * ∑ θ ∈ Finset.range (4 * h + 1), pcount (min θ (4 * h - θ)) := by
        rw [Finset.mul_sum]
    _ ≤ (2 * h + 1) * (2 * ∑ j ∈ Finset.range (2 * h + 1), pcount j) :=
        Nat.mul_le_mul le_rfl CountSum_sum
    _ = 2 * (2 * h + 1) * ∑ j ∈ Finset.range (2 * h + 1), Fintype.card (Nat.Partition j) := by
        unfold pcount
        ring

end RingCSP.SumSq2
