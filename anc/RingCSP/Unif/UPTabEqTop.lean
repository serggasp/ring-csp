module

public import RingCSP.Unif.UPTabDefs
public import RingCSP.Unif.UPTabParts
public import RingCSP.Unif.UPTabEqTab
public import RingCSP.Unif.PcCSize

@[expose] public section

namespace RingCSP.Unif

open RingCSP.Rcsp RingCSP.Rcsp.Pc

/-- **P10f.** -/
theorem piecesTabQ_eq (c1 : ℕ) : ∃ cQ cq : ℕ, 1 ≤ cq ∧ ∀ (pad : List Unit) (lam : ℕ),
    2 ^ (cq * lam) ≤ pad.length → piecesTabQ c1 cQ pad lam = piecesTab c1 lam := by
  obtain ⟨cH, hcH⟩ := hchC_le
  refine ⟨16 * cH + 16 * hchC 0 + 32, c1 + 1, by omega, fun pad lam hpad => ?_⟩
  have hlt : lam < pad.length := by
    have h1 : lam < 2 ^ lam := Nat.lt_two_pow_self
    have h2 : 2 ^ lam ≤ 2 ^ ((c1 + 1) * lam) :=
      Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_left _ (by omega))
    omega
  have hlog : (c1 + 1) * lam ≤ Nat.log 2 pad.length :=
    Nat.le_log_of_pow_le (by norm_num) hpad
  have hmin : min lam pad.length = lam := min_eq_left hlt.le
  have hQ : QQ (16 * cH + 16 * hchC 0 + 32) pad lam = (16 * cH + 16 * hchC 0 + 32) * (lam + 1) ^ 2 := by
    unfold QQ
    apply min_eq_left
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_left
    nlinarith
  have hN : NQ c1 pad lam = NC c1 lam := by
    unfold NQ NC
    rw [min_eq_left (by nlinarith)]
  have hbound : 16 * hchC lam + 16 ≤ (16 * cH + 16 * hchC 0 + 32) * (lam + 1) ^ 2 := by
    rcases Nat.eq_zero_or_pos lam with h0 | hpos
    · subst h0; simp; omega
    · have := hcH lam hpos
      have hsq : 1 ≤ (lam + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
      have hsq2 : lam ^ 2 ≤ (lam + 1) ^ 2 := Nat.pow_le_pow_left (by omega) _
      nlinarith
  have hh : hchQ (ptab ((16 * cH + 16 * hchC 0 + 32) * (lam + 1) ^ 2)) lam = hchC lam :=
    hchQ_ptab lam (by omega)
  unfold piecesTabQ
  simp only [hmin, hQ, hN, hh]
  rw [tabOfOpsQ_ptab _ _ lam hbound]
  rfl

end RingCSP.Unif
