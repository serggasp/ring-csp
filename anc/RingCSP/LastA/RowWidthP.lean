module

public import RingCSP.SpecLastA
public import RingCSP.Rcsp.SqrtWidths

@[expose] public section

namespace RingCSP.LastA

open RingCSPSpec RingCSP.Rcsp Finset

theorem two_mul_card_filter_lt (g : ℕ) :
    2 * (univ.filter (fun p : Fin g × Fin g => p.1 < p.2)).card = g * (g - 1) := by
  have hsw : (univ.filter (fun p : Fin g × Fin g => p.1 < p.2)).card =
      (univ.filter (fun p : Fin g × Fin g => p.2 < p.1)).card := by
    apply Finset.card_nbij' Prod.swap Prod.swap
    · intro p hp
      simpa [Finset.mem_filter] using hp
    · intro p hp
      simpa [Finset.mem_filter] using hp
    · intro p _
      simp
    · intro p _
      simp
  have hunion : (univ.filter (fun p : Fin g × Fin g => p.1 < p.2)).card +
      (univ.filter (fun p : Fin g × Fin g => p.2 < p.1)).card =
        (univ : Finset (Fin g)).offDiag.card := by
    have hdisj : Disjoint (univ.filter (fun p : Fin g × Fin g => p.1 < p.2))
        (univ.filter (fun p : Fin g × Fin g => p.2 < p.1)) :=
      Finset.disjoint_filter.2 fun p _ h1 h2 => lt_asymm h1 h2
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_offDiag]
    constructor
    · rintro (h | h)
      · exact h.ne
      · exact h.ne'
    · intro h
      exact lt_or_gt_of_ne h
  simp only [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin] at hunion
  rw [Nat.mul_sub_one]
  omega

/-- A real logarithm bound `log₂ x ≤ k` from `x ≤ 2^k`. -/
private theorem B2_logb_le_pow (x k : ℕ) (hx : 1 ≤ x) (h : x ≤ 2 ^ k) :
    Real.logb 2 (x : ℝ) ≤ k := by
  have hx' : (0 : ℝ) < x := by exact_mod_cast hx
  have h' : (x : ℝ) ≤ 2 ^ k := by exact_mod_cast h
  calc Real.logb 2 (x : ℝ) ≤ Real.logb 2 ((2 : ℝ) ^ k) :=
        (Real.logb_le_logb (by norm_num) hx' (by positivity)).2 h'
    _ = k := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; ring

theorem logb_card_lineD_le_sq {g : ℕ} {d : Sym2 (Grid.Cell g) → ℕ}
    (hd : ∀ e : Sym2 (Grid.Cell g), ¬ e.IsDiag → 0 < d e) (o : Bool) (r : Grid.Rect g → ℕ)
    (Lf Rf : Grid.Rect g → ℕ → ℕ → ℕ → ℤ) {lam : ℕ}
    (hdle : ∀ E, ¬ E.IsDiag → d E ≤ 2 ^ lam) (hr1 : ∀ q, 1 ≤ r q) (hr : ∀ q, r q ≤ 4 ^ lam)
    (A B : Fin g) (hAB : A ≠ B) :
    Real.logb 2 (Fintype.card (((Grid.expGI hd o r Lf Rf).merge (Grid.rowMap o)).D s(A, B))) ≤
      (g : ℝ) ^ 2 * lam := by
  have h1 := Grid.logb_card_lineD_le hd o r Lf Rf hdle hr1 A B hAB
  have h4 : (4 : ℕ) ^ lam = 2 ^ (2 * lam) := by rw [pow_mul]; norm_num
  have hq : ∀ q, Real.logb 2 (r q) ≤ 2 * (lam : ℝ) := by
    intro q
    have := B2_logb_le_pow (r q) (2 * lam) (hr1 q) ((hr q).trans h4.le)
    push_cast at this
    exact this
  have h2 : ∑ q ∈ Grid.linesRects o A B, Real.logb 2 (r q) ≤
      ∑ q ∈ Grid.linesRects o A B, (2 * (lam : ℝ)) := Finset.sum_le_sum fun q _ => hq q
  rw [Finset.sum_const, nsmul_eq_mul] at h2
  have hkey : 2 * (Grid.linesRects o A B).card + g ≤ g * g := by
    have h3 := Grid.card_linesRects_le_filter o A B
    have h5 := two_mul_card_filter_lt g
    rw [Nat.mul_sub_one] at h5
    have h6 : g ≤ g * g := Nat.le_mul_self g
    omega
  have hR : 2 * ((Grid.linesRects o A B).card : ℝ) + (g : ℝ) ≤ (g : ℝ) * g := by
    exact_mod_cast hkey
  have hL : (0 : ℝ) ≤ lam := Nat.cast_nonneg lam
  have hfin : (g : ℝ) * lam + ((Grid.linesRects o A B).card : ℝ) * (2 * lam) ≤
      (g : ℝ) ^ 2 * lam := by
    nlinarith [mul_le_mul_of_nonneg_right hR hL]
  linarith [h1, h2, hfin]

theorem sum_logb_card_lineD_le_cube {g : ℕ} {d : Sym2 (Grid.Cell g) → ℕ}
    (hd : ∀ e : Sym2 (Grid.Cell g), ¬ e.IsDiag → 0 < d e) (o : Bool) (r : Grid.Rect g → ℕ)
    (Lf Rf : Grid.Rect g → ℕ → ℕ → ℕ → ℤ) {lam : ℕ}
    (hdle : ∀ E, ¬ E.IsDiag → d E ≤ 2 ^ lam) (hr1 : ∀ q, 1 ≤ r q) (hr : ∀ q, r q ≤ 4 ^ lam)
    (A : Fin g) :
    ∑ B ∈ univ.erase A,
        Real.logb 2 (Fintype.card (((Grid.expGI hd o r Lf Rf).merge (Grid.rowMap o)).D s(A, B))) ≤
      (g : ℝ) ^ 3 * lam :=
  Grid.sum_logb_card_lineD_le hd o r Lf Rf hdle hr1 hr A

end RingCSP.LastA
