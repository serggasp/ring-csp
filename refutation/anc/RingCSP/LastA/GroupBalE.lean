module

public import RingCSP.SpecLastA
public import RingCSP.A3.GroupBalI

@[expose] public section

namespace RingCSP.LastA

open RingCSPSpec RingCSP.Rcsp Finset

theorem grouping_bal {ι : Type} [Fintype ι] [DecidableEq ι] (K : ℕ) (hK : 1 ≤ K)
    (hg2 : 2 ≤ Fintype.card ι) (hdvd : K ∣ Fintype.card ι) (w : ι → ι → ℝ)
    (hsymm : ∀ a b, w a b = w b a) (hnn : ∀ a b, 0 ≤ w a b) (hdiag : ∀ a, w a a = 0)
    (ζ P : ℝ) (hζ0 : 0 < ζ) (hζ1 : ζ ≤ 1) (hP0 : 0 < P)
    (hHoeff : (K : ℝ) * Real.log (2 * Fintype.card ι * K) ≤ 2 * ζ ^ 2 * Fintype.card ι)
    (hP : ∀ a, ∑ b ∈ univ.erase a, w a b ≤ P)
    (hR : ∀ a b, a ≠ b → w a b ≤ P / Fintype.card ι) :
    ∃ π : ι → Fin K,
      (∀ A, (univ.filter fun a => π a = A).card = Fintype.card ι / K) ∧
      ∀ A A', ∑ a, ∑ b ∈ univ.erase a, (if π a = A ∧ π b = A' then w a b else 0) ≤
        ((∑ a, ∑ b ∈ univ.erase a, w a b) + 2 * ζ * Fintype.card ι * P) / (K : ℝ) ^ 2 := by
  have hw' : ∀ a b, w a b ≤ P / Fintype.card ι := by
    intro a b
    by_cases hab : a = b
    · subst hab
      rw [hdiag a]
      exact div_nonneg hP0.le (Nat.cast_nonneg _)
    · exact hR a b hab
  have hPsum : ∀ a, ∑ b, w a b ≤ P := by
    intro a
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), hdiag a, zero_add]
    exact hP a
  obtain ⟨π, hcard, hbound⟩ := RingCSP.A3.lem_grouping_balanced_w ι K w ζ P hg2 hK hdvd hζ0
    hζ1 hP0 hHoeff hsymm hnn hdiag hPsum hw'
  have e1 : ∀ a, ∑ b ∈ univ.erase a, w a b = ∑ b, w a b := by
    intro a
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), hdiag a, zero_add]
  have e2 : ∑ a, ∑ b ∈ univ.erase a, w a b = ∑ a, ∑ b, w a b :=
    Finset.sum_congr rfl (fun a _ => e1 a)
  have e3 : ∀ A A', ∑ a, ∑ b ∈ univ.erase a, (if π a = A ∧ π b = A' then w a b else 0) =
      ∑ a, ∑ b, (if π a = A ∧ π b = A' then w a b else 0) := by
    intro A A'
    refine Finset.sum_congr rfl (fun a _ => ?_)
    have hz : (if π a = A ∧ π a = A' then w a a else 0) = 0 := by
      rw [hdiag a]
      simp
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), hz, zero_add]
  refine ⟨π, hcard, fun A A' => ?_⟩
  rw [e3 A A', e2]
  exact hbound A A'

end RingCSP.LastA
