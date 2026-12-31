module

public import RingCSP.Rcsp.GridWidths
public import RingCSP.Rcsp.GridInner

@[expose] public section

namespace RingCSP.Rcsp.Grid

open Finset

variable {g : ℕ} {d : Sym2 (Cell g) → ℕ} (hd : ∀ e : Sym2 (Cell g), ¬ e.IsDiag → 0 < d e)
  (o : Bool) (r : Rect g → ℕ) (Lf Rf : Rect g → ℕ → ℕ → ℕ → ℤ) {lam : ℕ}

private theorem sqrtW_logb_le (x k : ℕ) (hx : 1 ≤ x) (h : x ≤ 2 ^ k) :
    Real.logb 2 (x : ℝ) ≤ k := by
  have hx' : (0 : ℝ) < x := by exact_mod_cast hx
  have h' : (x : ℝ) ≤ 2 ^ k := by exact_mod_cast h
  calc Real.logb 2 (x : ℝ) ≤ Real.logb 2 ((2 : ℝ) ^ k) :=
        (Real.logb_le_logb (by norm_num) hx' (by positivity)).2 h'
    _ = k := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; ring

private theorem sqrtW_two_mul_card_filter_le :
    2 * (univ.filter (fun p : Fin g × Fin g => p.1 < p.2)).card ≤ g * g := by
  have h1 := Finset.card_filter_add_card_filter_not
    (s := (univ : Finset (Fin g × Fin g))) (fun p : Fin g × Fin g => p.1 < p.2)
  have h2 : (univ.filter (fun p : Fin g × Fin g => p.1 < p.2)).card ≤
      (univ.filter (fun p : Fin g × Fin g => ¬ p.1 < p.2)).card := by
    refine Finset.card_le_card_of_injOn Prod.swap ?_ ?_
    · intro p hp
      rw [Finset.mem_coe, Finset.mem_filter] at hp ⊢
      exact ⟨Finset.mem_univ _, not_lt.2 hp.2.le⟩
    · intro p _ p' _ h
      exact Prod.swap_injective h
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at h1
  omega

private theorem sqrtW_card_pair_filter (a b : Fin g) (hab : a < b) :
    (univ.filter (fun p : Fin g × Fin g => (a, b) = (min p.1 p.2, max p.1 p.2))).card = 2 := by
  have hne : (a, b) ≠ (b, a) := by
    intro h
    have := congrArg Prod.fst h
    exact (ne_of_lt hab) this
  rw [← Finset.card_pair hne]
  congr 1
  ext ⟨A, B⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, Prod.mk.injEq, Prod.mk.injEq]
  rcases le_total A B with h | h
  · rw [min_eq_left h, max_eq_right h]
    constructor
    · intro hh; exact Or.inl ⟨hh.1.symm, hh.2.symm⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1.symm, h2.symm⟩
      · exfalso; subst h1; subst h2; exact absurd hab (not_lt.2 h)
  · rw [min_eq_right h, max_eq_left h]
    constructor
    · intro hh; exact Or.inr ⟨hh.2.symm, hh.1.symm⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exfalso; subst h1; subst h2; exact absurd hab (not_lt.2 h)
      · exact ⟨h2.symm, h1.symm⟩

private theorem sqrtW_sum_lines (o : Bool) (q : Rect g) (c : ℝ) :
    ∑ A : Fin g, ∑ B : Fin g,
      (if (if o then (q.i, q.i') else (q.j, q.j')) = (min A B, max A B) then c else 0) = 2 * c := by
  rw [← Fintype.sum_prod_type']
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  cases o
  · have := sqrtW_card_pair_filter q.j q.j' q.2.2
    simp only [Rect.j, Rect.j', Bool.false_eq_true, ite_false] at this ⊢
    congr 1; exact_mod_cast this
  · have := sqrtW_card_pair_filter q.i q.i' q.2.1
    simp only [Rect.i, Rect.i', ite_true] at this ⊢
    congr 1; exact_mod_cast this

theorem logb_card_lineD_le_two (hdle : ∀ E, ¬ E.IsDiag → d E ≤ 2 ^ lam) (hr1 : ∀ q, 1 ≤ r q)
    (hr : ∀ q, r q ≤ 4 ^ lam) (A B : Fin g) (hAB : A ≠ B) :
    Real.logb 2 (Fintype.card (((expGI hd o r Lf Rf).merge (rowMap o)).D s(A, B))) ≤
      2 * (g : ℝ) ^ 2 * lam := by
  have h1 := logb_card_lineD_le hd o r Lf Rf hdle hr1 A B hAB
  have h4 : (4 : ℕ) ^ lam = 2 ^ (2 * lam) := by rw [pow_mul]; norm_num
  have hq : ∀ q, Real.logb 2 (r q) ≤ 2 * (lam : ℝ) := by
    intro q
    have := sqrtW_logb_le (r q) (2 * lam) (hr1 q) ((hr q).trans h4.le)
    push_cast at this
    exact this
  have h2 : ∑ q ∈ linesRects o A B, Real.logb 2 (r q) ≤
      ∑ q ∈ linesRects o A B, (2 * (lam : ℝ)) := Finset.sum_le_sum fun q _ => hq q
  rw [Finset.sum_const, nsmul_eq_mul] at h2
  have hc : 2 * ((linesRects o A B).card : ℝ) ≤ (g : ℝ) * g := by
    have h3 := card_linesRects_le_filter o A B
    have h5 := sqrtW_two_mul_card_filter_le (g := g)
    have : 2 * (linesRects o A B).card ≤ g * g := by omega
    exact_mod_cast this
  have hgg : (g : ℝ) ≤ (g : ℝ) * g := by
    have : g ≤ g * g := Nat.le_mul_self g
    exact_mod_cast this
  have hL : (0 : ℝ) ≤ lam := Nat.cast_nonneg lam
  have hA : (((linesRects o A B).card : ℝ)) * (2 * lam) ≤ (g : ℝ) * g * lam := by
    nlinarith [hc, hL]
  have hB : (g : ℝ) * lam ≤ (g : ℝ) ^ 2 * lam := by
    have : (g : ℝ) * lam ≤ ((g : ℝ) * g) * lam := mul_le_mul_of_nonneg_right hgg hL
    nlinarith [this]
  nlinarith [h1, h2, hA, hB]

theorem sum_sum_logb_card_lineD_le (hdle : ∀ E, ¬ E.IsDiag → d E ≤ 2 ^ lam)
    (hr1 : ∀ q, 1 ≤ r q) :
    ∑ A, ∑ B ∈ univ.erase A,
        Real.logb 2 (Fintype.card (((expGI hd o r Lf Rf).merge (rowMap o)).D s(A, B))) ≤
      (g : ℝ) ^ 3 * lam + 2 * ∑ q, Real.logb 2 (r q) := by
  have hstep : ∀ A : Fin g,
      ∑ B ∈ univ.erase A,
        Real.logb 2 (Fintype.card (((expGI hd o r Lf Rf).merge (rowMap o)).D s(A, B))) ≤
      ∑ B ∈ univ.erase A, ((g : ℝ) * lam + ∑ q ∈ linesRects o A B, Real.logb 2 (r q)) :=
    fun A => Finset.sum_le_sum fun B hB =>
      logb_card_lineD_le hd o r Lf Rf hdle hr1 A B (Finset.ne_of_mem_erase hB).symm
  have hnn : ∀ q, 0 ≤ Real.logb 2 (r q) := fun q =>
    Real.logb_nonneg (by norm_num) (by exact_mod_cast hr1 q)
  have hext : ∀ A : Fin g, ∑ B ∈ univ.erase A, ∑ q ∈ linesRects o A B, Real.logb 2 (r q) ≤
      ∑ B, ∑ q ∈ linesRects o A B, Real.logb 2 (r q) := fun A =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      (fun B _ _ => Finset.sum_nonneg fun q _ => hnn q)
  have hcount : ∑ A : Fin g, ∑ B : Fin g, ∑ q ∈ linesRects o A B, Real.logb 2 (r q) =
      2 * ∑ q, Real.logb 2 (r q) := by
    have e1 : ∀ A B : Fin g, ∑ q ∈ linesRects o A B, Real.logb 2 (r q) =
        ∑ q : Rect g, (if (if o then (q.i, q.i') else (q.j, q.j')) = (min A B, max A B)
          then Real.logb 2 (r q) else 0) := by
      intro A B
      unfold linesRects
      rw [Finset.sum_filter]
    simp only [e1]
    calc ∑ A : Fin g, ∑ B : Fin g, ∑ q : Rect g,
          (if (if o then (q.i, q.i') else (q.j, q.j')) = (min A B, max A B)
            then Real.logb 2 (r q) else 0)
        = ∑ A : Fin g, ∑ q : Rect g, ∑ B : Fin g,
          (if (if o then (q.i, q.i') else (q.j, q.j')) = (min A B, max A B)
            then Real.logb 2 (r q) else 0) :=
          Finset.sum_congr rfl fun A _ => Finset.sum_comm
      _ = ∑ q : Rect g, ∑ A : Fin g, ∑ B : Fin g,
          (if (if o then (q.i, q.i') else (q.j, q.j')) = (min A B, max A B)
            then Real.logb 2 (r q) else 0) := Finset.sum_comm
      _ = ∑ q : Rect g, 2 * Real.logb 2 (r q) :=
          Finset.sum_congr rfl fun q _ => sqrtW_sum_lines o q _
      _ = 2 * ∑ q, Real.logb 2 (r q) := by rw [Finset.mul_sum]
  have hP1 : ∑ A : Fin g, ∑ B ∈ univ.erase A, (g : ℝ) * lam ≤ (g : ℝ) ^ 3 * lam := by
    simp only [Finset.sum_const, nsmul_eq_mul]
    have hc : ∀ A : Fin g, ((univ.erase A).card : ℝ) ≤ g := fun A => by
      exact_mod_cast (Finset.card_erase_le).trans (by simp)
    have hL : (0 : ℝ) ≤ (g : ℝ) * lam := mul_nonneg (Nat.cast_nonneg g) (Nat.cast_nonneg lam)
    calc ∑ A : Fin g, ((univ.erase A).card : ℝ) * ((g : ℝ) * lam)
        ≤ ∑ A : Fin g, (g : ℝ) * ((g : ℝ) * lam) :=
          Finset.sum_le_sum fun A _ => mul_le_mul_of_nonneg_right (hc A) hL
      _ = (g : ℝ) ^ 3 * lam := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hP2 : ∑ A : Fin g, ∑ B ∈ univ.erase A, ∑ q ∈ linesRects o A B, Real.logb 2 (r q) ≤
      2 * ∑ q, Real.logb 2 (r q) :=
    (Finset.sum_le_sum fun A _ => hext A).trans hcount.le
  calc ∑ A, ∑ B ∈ univ.erase A,
        Real.logb 2 (Fintype.card (((expGI hd o r Lf Rf).merge (rowMap o)).D s(A, B)))
      ≤ ∑ A, ∑ B ∈ univ.erase A, ((g : ℝ) * lam + ∑ q ∈ linesRects o A B, Real.logb 2 (r q)) :=
        Finset.sum_le_sum fun A _ => hstep A
    _ = (∑ A : Fin g, ∑ B ∈ univ.erase A, (g : ℝ) * lam) +
          ∑ A : Fin g, ∑ B ∈ univ.erase A, ∑ q ∈ linesRects o A B, Real.logb 2 (r q) := by
        simp only [Finset.sum_add_distrib]
    _ ≤ (g : ℝ) ^ 3 * lam + 2 * ∑ q, Real.logb 2 (r q) := add_le_add hP1 hP2

theorem card_rect_le : (Fintype.card (Rect g) : ℝ) ≤ (g : ℝ) ^ 4 / 4 := by
  have hcard : Fintype.card (Rect g) =
      (univ.filter (fun p : Fin g × Fin g => p.1 < p.2)).card ^ 2 := by
    rw [Fintype.card_subtype, sq, ← Finset.card_product]
    congr 1
    ext ⟨⟨i, i'⟩, ⟨j, j'⟩⟩
    simp
  have h2 := sqrtW_two_mul_card_filter_le (g := g)
  rw [hcard]
  generalize (univ.filter (fun p : Fin g × Fin g => p.1 < p.2)).card = m at h2 ⊢
  have hm : (2 * m : ℝ) ≤ (g : ℝ) * g := by exact_mod_cast h2
  have hm' : (m : ℝ) ≤ (g : ℝ) * g / 2 := by linarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hsq := mul_le_mul hm' hm' hm0 (by positivity)
  push_cast
  nlinarith [hsq]

end RingCSP.Rcsp.Grid
