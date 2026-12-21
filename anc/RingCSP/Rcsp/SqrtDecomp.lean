module

public import RingCSP.Rcsp.SqrtDefs

@[expose] public section

namespace RingCSP.Rcsp.Grid

variable {c₀ DP lam g : ℕ} {d : Sym2 (Cell g) → ℕ} (pd : PiecesData c₀ DP lam)
  (ι : Rect g → Fin pd.n)

private theorem sqrtDecomp_ne03 (q : Rect g) : ¬ (s(q.corner 0, q.corner 3)).IsDiag := by
  rw [Sym2.mk_isDiag_iff]
  intro h
  have h1 : q.i = q.i' := congrArg Prod.fst h
  exact absurd h1 (ne_of_lt q.2.1)

private theorem sqrtDecomp_ne12 (q : Rect g) : ¬ (s(q.corner 1, q.corner 2)).IsDiag := by
  rw [Sym2.mk_isDiag_iff]
  intro h
  have h1 : q.i = q.i' := congrArg Prod.fst h
  exact absurd h1 (ne_of_lt q.2.1)

private theorem sqrtDecomp_d1_le (hdle : ∀ E, ¬ E.IsDiag → d E ≤ 2 ^ lam) (q : Rect g) :
    d1 d q ≤ 2 ^ lam :=
  hdle _ (sqrtDecomp_ne03 q)

private theorem sqrtDecomp_d2_le (hdle : ∀ E, ¬ E.IsDiag → d E ≤ 2 ^ lam) (q : Rect g) :
    d2 d q ≤ 2 ^ lam :=
  hdle _ (sqrtDecomp_ne12 q)

private theorem sqrtDecomp_d1_pos (hd : ∀ e : Sym2 (Cell g), ¬ e.IsDiag → 0 < d e) (q : Rect g) :
    0 < d1 d q :=
  hd _ (sqrtDecomp_ne03 q)

private theorem sqrtDecomp_d2_pos (hd : ∀ e : Sym2 (Cell g), ¬ e.IsDiag → 0 < d e) (q : Rect g) :
    0 < d2 d q :=
  hd _ (sqrtDecomp_ne12 q)

private theorem sqrtDecomp_divmod (a b D : ℕ) (hb : b < D) :
    (a * D + b) / D = a ∧ (a * D + b) % D = b := by
  have hD : 0 < D := lt_of_le_of_lt (Nat.zero_le _) hb
  have e : a * D + b = b + a * D := Nat.add_comm _ _
  constructor
  · rw [e, Nat.add_mul_div_right _ _ hD, Nat.div_eq_of_lt hb, zero_add]
  · rw [e, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]

private theorem sqrtDecomp_sum_single (N k : ℕ) (f : ℕ → ℤ) (hk : k < N) :
    ∑ ℓ ∈ Finset.range N, (if ℓ = k then (1 : ℤ) else 0) * (if ℓ < N then f ℓ else 0) = f k := by
  rw [Finset.sum_eq_single k]
  · simp [hk]
  · intro b _ hb
    simp [hb]
  · intro h
    exact absurd (Finset.mem_range.2 hk) h

theorem decomp_oS (hdle : ∀ E, ¬ E.IsDiag → d E ≤ 2 ^ lam) :
    Decomp d (oS pd ι) (rS d pd ι) (LfS d pd ι) (RfS d pd ι) (fun q => pd.A (ι q)) := by
  intro q x y u v hx hy hu hv
  have hd1 := sqrtDecomp_d1_le hdle q
  have hd2 := sqrtDecomp_d2_le hdle q
  have hx2 : x < 2 ^ lam := lt_of_lt_of_le hx hd1
  have hy2 : y < 2 ^ lam := lt_of_lt_of_le hy hd2
  have hu2 : u < 2 ^ lam := lt_of_lt_of_le hu hd2
  have hv2 : v < 2 ^ lam := lt_of_lt_of_le hv hd1
  by_cases hc : cS pd ι q ≤ 2 * lam
  · cases ho : oS pd ι
    · have hcS : cS pd ι q = pd.cc (ι q) := by simp [cS, ho]
      simp only [rS, LfS, RfS, hc, ho, Bool.false_eq_true, ite_true, ite_false]
      rw [hcS]
      exact pd.col_eq (ι q) x y u v hx2 hy2 hu2 hv2
    · have hcS : cS pd ι q = pd.cr (ι q) := by simp [cS, ho]
      simp only [rS, LfS, RfS, hc, ho, ite_true]
      rw [hcS]
      exact pd.row_eq (ι q) x y u v hx2 hy2 hu2 hv2
  · have hpos1 : 0 < d1 d q := lt_of_le_of_lt (Nat.zero_le _) hx
    have hpos2 : 0 < d2 d q := lt_of_le_of_lt (Nat.zero_le _) hy
    have hlt : x * d2 d q + y < d1 d q * d2 d q := by nlinarith
    have hlt' : x * d2 d q + u < d1 d q * d2 d q := by nlinarith
    cases ho : oS pd ι
    · simp only [rS, LfS, RfS, hc, ho, ite_true, ite_false, Bool.false_eq_true, ↓reduceIte]
      have key := sqrtDecomp_sum_single (d1 d q * d2 d q) (x * d2 d q + u)
        (fun ℓ => pd.A (ι q) (ℓ / d2 d q) y (ℓ % d2 d q) v) hlt'
      rw [key, (sqrtDecomp_divmod x u (d2 d q) hu).1, (sqrtDecomp_divmod x u (d2 d q) hu).2]
    · simp only [rS, LfS, RfS, hc, ho, ite_true, ite_false, ↓reduceIte]
      have key := sqrtDecomp_sum_single (d1 d q * d2 d q) (x * d2 d q + y)
        (fun ℓ => pd.A (ι q) (ℓ / d2 d q) (ℓ % d2 d q) u v) hlt
      rw [key, (sqrtDecomp_divmod x y (d2 d q) hy).1, (sqrtDecomp_divmod x y (d2 d q) hy).2]

theorem one_le_rS (hd : ∀ e : Sym2 (Cell g), ¬ e.IsDiag → 0 < d e) (q : Rect g) :
    1 ≤ rS d pd ι q := by
  unfold rS
  split_ifs
  · exact Nat.one_le_two_pow
  · exact Nat.mul_pos (sqrtDecomp_d1_pos hd q) (sqrtDecomp_d2_pos hd q)

theorem rS_le (hdle : ∀ E, ¬ E.IsDiag → d E ≤ 2 ^ lam) (q : Rect g) : rS d pd ι q ≤ 4 ^ lam := by
  unfold rS
  split_ifs with hc
  · rw [show (4 : ℕ) ^ lam = 2 ^ (2 * lam) by rw [pow_mul]; norm_num]
    exact Nat.pow_le_pow_right (by norm_num) hc
  · calc d1 d q * d2 d q ≤ 2 ^ lam * 2 ^ lam :=
          Nat.mul_le_mul (sqrtDecomp_d1_le hdle q) (sqrtDecomp_d2_le hdle q)
      _ = 4 ^ lam := by rw [← mul_pow]; norm_num

private theorem sqrtDecomp_rS_le_two_pow (hdle : ∀ E, ¬ E.IsDiag → d E ≤ 2 ^ lam) (q : Rect g) :
    rS d pd ι q ≤ 2 ^ cS pd ι q := by
  unfold rS
  split_ifs with hc
  · exact le_refl _
  · calc d1 d q * d2 d q ≤ 2 ^ lam * 2 ^ lam :=
          Nat.mul_le_mul (sqrtDecomp_d1_le hdle q) (sqrtDecomp_d2_le hdle q)
      _ = 2 ^ (2 * lam) := by rw [← pow_add, two_mul]
      _ ≤ 2 ^ cS pd ι q := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem sum_logb_rS_le (hd : ∀ e : Sym2 (Cell g), ¬ e.IsDiag → 0 < d e)
    (hdle : ∀ E, ¬ E.IsDiag → d E ≤ 2 ^ lam) :
    ∑ q, Real.logb 2 (rS d pd ι q) ≤
      (Fintype.card (Rect g) : ℝ) * (Real.sqrt 2 * lam + DP * phi lam / 2) := by
  have hlog : ∀ q, Real.logb 2 (rS d pd ι q) ≤ (cS pd ι q : ℝ) := by
    intro q
    have hpos : (0 : ℝ) < (rS d pd ι q : ℝ) := by
      exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (one_le_rS pd ι hd q)
    rw [Real.logb_le_iff_le_rpow one_lt_two hpos, Real.rpow_natCast]
    exact_mod_cast sqrtDecomp_rS_le_two_pow pd ι hdle q
  have hsum2 : 2 * ∑ q, cS pd ι q ≤ ∑ q, (pd.cr (ι q) + pd.cc (ι q)) := by
    rw [Finset.sum_add_distrib]
    cases ho : oS pd ι
    · have hlt : ∑ q, pd.cr (ι q) ≤ ∑ q, pd.cc (ι q) → False := by
        intro h
        have : oS pd ι = true := by
          unfold oS
          exact decide_eq_true h
        rw [ho] at this
        exact Bool.false_ne_true this
      have hs : ∑ q, cS pd ι q = ∑ q, pd.cc (ι q) :=
        Finset.sum_congr rfl (fun q _ => by simp [cS, ho])
      have hlt2 : ∑ q, pd.cc (ι q) ≤ ∑ q, pd.cr (ι q) := by
        by_contra hcon
        exact hlt (by omega)
      rw [hs]
      omega
    · have hle : ∑ q, pd.cr (ι q) ≤ ∑ q, pd.cc (ι q) := by
        unfold oS at ho
        exact of_decide_eq_true ho
      have hs : ∑ q, cS pd ι q = ∑ q, pd.cr (ι q) :=
        Finset.sum_congr rfl (fun q _ => by simp [cS, ho])
      rw [hs]
      omega
  have hcast : (2 : ℝ) * ((∑ q, cS pd ι q : ℕ) : ℝ) ≤
      ((∑ q, (pd.cr (ι q) + pd.cc (ι q)) : ℕ) : ℝ) := by
    exact_mod_cast hsum2
  have hc : ((∑ q, (pd.cr (ι q) + pd.cc (ι q)) : ℕ) : ℝ) ≤
      (Fintype.card (Rect g) : ℝ) * (2 * Real.sqrt 2 * lam + DP * phi lam) := by
    rw [Nat.cast_sum]
    calc ∑ q, (((pd.cr (ι q) + pd.cc (ι q) : ℕ)) : ℝ)
        ≤ ∑ _q : Rect g, (2 * Real.sqrt 2 * lam + DP * phi lam) :=
          Finset.sum_le_sum (fun q _ => pd.c_le (ι q))
      _ = (Fintype.card (Rect g) : ℝ) * (2 * Real.sqrt 2 * lam + DP * phi lam) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hS : ∑ q, Real.logb 2 (rS d pd ι q) ≤ ((∑ q, cS pd ι q : ℕ) : ℝ) := by
    push_cast
    exact Finset.sum_le_sum (fun q _ => hlog q)
  have hrhs : (Fintype.card (Rect g) : ℝ) * (2 * Real.sqrt 2 * lam + DP * phi lam) =
      2 * ((Fintype.card (Rect g) : ℝ) * (Real.sqrt 2 * lam + DP * phi lam / 2)) := by ring
  linarith

theorem abs_LfS_le (q : Rect g) (a b ℓ : ℕ) : |LfS d pd ι q a b ℓ| ≤ 2 ^ (2 ^ (c₀ * lam)) := by
  have h1 : (1 : ℤ) ≤ 2 ^ (2 ^ (c₀ * lam)) := one_le_pow₀ (by norm_num)
  unfold LfS
  split_ifs <;> first
    | exact pd.fr_bd _ _ _ _
    | exact pd.fc_bd _ _ _ _
    | (simp only [abs_one, abs_zero]; linarith)

theorem abs_RfS_le (q : Rect g) (a b ℓ : ℕ) : |RfS d pd ι q a b ℓ| ≤ 2 ^ (2 ^ (c₀ * lam)) := by
  have h1 : (1 : ℤ) ≤ 2 ^ (2 ^ (c₀ * lam)) := one_le_pow₀ (by norm_num)
  unfold RfS
  split_ifs <;> first
    | exact pd.hr_bd _ _ _ _
    | exact pd.hc_bd _ _ _ _
    | exact pd.A_bd _ _ _ _ _
    | (simp only [abs_one, abs_zero]; linarith)

end RingCSP.Rcsp.Grid
