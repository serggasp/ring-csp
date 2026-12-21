module

public import RingCSP.LastA.MfacArith
public import RingCSP.LastA.SegSumP
public import RingCSP.LastA.WidthP
public import RingCSP.LastA.GroupedBal
public import RingCSP.LastA.RowWidthP
public import RingCSP.LastA.ParamsA
public import RingCSP.Rcsp.AmplifyS
public import RingCSP.UnifSeg.SegDefs

@[expose] public section

namespace RingCSP.LastA

open RingCSPSpec RingCSP.Rcsp RingCSPSpecLastA

/-! ### The width `W` of the expanded instance -/

/-- The total line-pair width used here: Part A's `Wamp` with the excess `X` in place of
`D_P φ(λ)` (the paper's rank bound enters through `X`). -/
private noncomputable def A4_W (g lam : ℕ) (X : ℝ) : ℝ :=
  ((g : ℝ) ^ 4 / Real.sqrt 2 + (g : ℝ) ^ 3) * (lam : ℝ) + (g : ℝ) ^ 4 / 4 * X

section Iota

variable {c₀ DP lam g : ℕ} {d : Sym2 (Grid.Cell g) → ℕ}

/-- `r_q ≤ 2^{c_q}` (the private step of `RingCSP.Rcsp.Grid.sum_logb_rS_le`). -/
private theorem A4_rS_le_two_pow (pd : PiecesData c₀ DP lam) (ι : Grid.Rect g → Fin pd.n)
    (hdle : ∀ E, ¬ E.IsDiag → d E ≤ 2 ^ lam) (q : Grid.Rect g) :
    Grid.rS d pd ι q ≤ 2 ^ Grid.cS pd ι q := by
  by_cases hc : Grid.cS pd ι q ≤ 2 * lam
  · simp [Grid.rS, hc]
  · have h1 : Grid.rS d pd ι q ≤ 4 ^ lam := Grid.rS_le pd ι hdle q
    have h2 : (4 : ℕ) ^ lam = 2 ^ (2 * lam) := by rw [pow_mul]; norm_num
    exact h1.trans (h2.le.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))

/-- `∑_q log₂ r_q ≤ |Q| · R/2` for any bound `R` on `c^row_θ + c^col_θ` (the analogue of
`RingCSP.Rcsp.Grid.sum_logb_rS_le` for an abstract rank bound). -/
private theorem A4_sum_logb_rS_le (pd : PiecesData c₀ DP lam) (ι : Grid.Rect g → Fin pd.n)
    (hd : ∀ e : Sym2 (Grid.Cell g), ¬ e.IsDiag → 0 < d e)
    (hdle : ∀ E, ¬ E.IsDiag → d E ≤ 2 ^ lam) (R : ℝ)
    (hR : ∀ θ, ((pd.cr θ + pd.cc θ : ℕ) : ℝ) ≤ R) :
    ∑ q, Real.logb 2 (Grid.rS d pd ι q) ≤ (Fintype.card (Grid.Rect g) : ℝ) * (R / 2) := by
  have hlog : ∀ q, Real.logb 2 (Grid.rS d pd ι q) ≤ (Grid.cS pd ι q : ℝ) := by
    intro q
    have hpos : (0 : ℝ) < (Grid.rS d pd ι q : ℝ) := by
      exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (Grid.one_le_rS pd ι hd q)
    rw [Real.logb_le_iff_le_rpow one_lt_two hpos, Real.rpow_natCast]
    exact_mod_cast A4_rS_le_two_pow pd ι hdle q
  have hsum2 : 2 * ∑ q, Grid.cS pd ι q ≤ ∑ q, (pd.cr (ι q) + pd.cc (ι q)) := by
    rw [Finset.sum_add_distrib]
    cases ho : Grid.oS pd ι
    · have hlt : ∑ q, pd.cr (ι q) ≤ ∑ q, pd.cc (ι q) → False := by
        intro h
        have : Grid.oS pd ι = true := by
          unfold Grid.oS
          exact decide_eq_true h
        rw [ho] at this
        exact Bool.false_ne_true this
      have hs : ∑ q, Grid.cS pd ι q = ∑ q, pd.cc (ι q) :=
        Finset.sum_congr rfl (fun q _ => by simp [Grid.cS, ho])
      have hlt2 : ∑ q, pd.cc (ι q) ≤ ∑ q, pd.cr (ι q) := by
        by_contra hcon
        exact hlt (by omega)
      rw [hs]
      omega
    · have hle : ∑ q, pd.cr (ι q) ≤ ∑ q, pd.cc (ι q) := by
        unfold Grid.oS at ho
        exact of_decide_eq_true ho
      have hs : ∑ q, Grid.cS pd ι q = ∑ q, pd.cr (ι q) :=
        Finset.sum_congr rfl (fun q _ => by simp [Grid.cS, ho])
      rw [hs]
      omega
  have hcast : (2 : ℝ) * ((∑ q, Grid.cS pd ι q : ℕ) : ℝ) ≤
      ((∑ q, (pd.cr (ι q) + pd.cc (ι q)) : ℕ) : ℝ) := by
    exact_mod_cast hsum2
  have hc : ((∑ q, (pd.cr (ι q) + pd.cc (ι q)) : ℕ) : ℝ) ≤
      (Fintype.card (Grid.Rect g) : ℝ) * R := by
    rw [Nat.cast_sum]
    calc ∑ q, (((pd.cr (ι q) + pd.cc (ι q) : ℕ)) : ℝ)
        ≤ ∑ _q : Grid.Rect g, R := Finset.sum_le_sum (fun q _ => hR (ι q))
      _ = (Fintype.card (Grid.Rect g) : ℝ) * R := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hS : ∑ q, Real.logb 2 (Grid.rS d pd ι q) ≤ ((∑ q, Grid.cS pd ι q : ℕ) : ℝ) := by
    push_cast
    exact Finset.sum_le_sum (fun q _ => hlog q)
  have hrhs : (Fintype.card (Grid.Rect g) : ℝ) * R =
      2 * ((Fintype.card (Grid.Rect g) : ℝ) * (R / 2)) := by ring
  linarith

/-- The cost of `ZC` for one choice `ι` of pieces, with the balanced grouping of
`lem:grouping-balanced`, the paper's line-pair widths and an abstract per-width cost `F`
(the analogue of `RingCSP.Rcsp.Grid.cost_ZC_iota`). -/
private theorem A4_cost_ZC_iota (hd : ∀ e : Sym2 (Grid.Cell g), ¬ e.IsDiag → 0 < d e)
    (hdle : ∀ E, ¬ E.IsDiag → d E ≤ 2 ^ lam) (hlam : 1 ≤ lam) (pd : PiecesData c₀ DP lam)
    (X : ℝ) (hX0 : 0 ≤ X)
    (hRank : ∀ θ, ((pd.cr θ + pd.cc θ : ℕ) : ℝ) ≤ 2 * Real.sqrt 2 * (lam : ℝ) + X)
    (ι : Grid.Rect g → Fin pd.n) (K : ℕ) (hK : 2 ≤ K) (hKg : K ≤ g) (hdvd : K ∣ g)
    (F : ℕ → ℕ)
    (hAF : ∀ l : ℕ, 1 ≤ l → ∀ dd : Sym2 (Fin K) → ℕ,
      (∀ E, ¬ E.IsDiag → 1 ≤ dd E ∧ dd E ≤ 2 ^ l) → OCost (ZNF K dd) (F l))
    (ζ : ℝ) (hζ0 : 0 < ζ) (hζ1 : ζ ≤ 1)
    (hHoeff : (K : ℝ) * Real.log (2 * (g : ℝ) * (K : ℝ)) ≤ 2 * ζ ^ 2 * (g : ℝ)) :
    OCost (Grid.ZC hd (fun q => pd.A (ι q)))
      (costF F (lamB (A4_W g lam X) ((g : ℝ) ^ 3 * (lam : ℝ)) g K ζ)
        (gT (lamB (A4_W g lam X) ((g : ℝ) ^ 3 * (lam : ℝ)) g K ζ) g (lineT g lam c₀))) := by
  have hg2 : 2 ≤ g := le_trans hK hKg
  have hgR : (0 : ℝ) < g := by exact_mod_cast (show 0 < g by omega)
  have hlamR : (1 : ℝ) ≤ lam := by exact_mod_cast hlam
  set G := Grid.expGI hd (Grid.oS pd ι) (Grid.rS d pd ι) (Grid.LfS d pd ι) (Grid.RfS d pd ι)
    with hGdef
  set M := G.merge (Grid.rowMap (Grid.oS pd ι)) with hMdef
  have hc : Fintype.card M.ι = g := Fintype.card_fin g
  have hZ : OVal.Eq G.Z (Grid.ZC hd (fun q => pd.A (ι q))) :=
    Grid.Z_expGI hd (Grid.oS pd ι) (Grid.rS d pd ι) (Grid.LfS d pd ι) (Grid.RfS d pd ι)
      (fun q => pd.A (ι q)) (Grid.decomp_oS pd ι hdle)
  have hMZ : OVal.Eq M.Z G.Z := RingCSP.Rcsp.GI.Z_merge _ _
  have hEq : OVal.Eq M.Z (Grid.ZC hd (fun q => pd.A (ι q))) := by
    intro R _ env
    exact (hMZ R env).trans (hZ R env)
  have hr1 : ∀ q, 1 ≤ Grid.rS d pd ι q := fun q => Grid.one_le_rS pd ι hd q
  have hr4 : ∀ q, Grid.rS d pd ι q ≤ 4 ^ lam := fun q => Grid.rS_le pd ι hdle q
  have hLb : ∀ q a b ℓ, |Grid.LfS d pd ι q a b ℓ| ≤ 2 ^ (2 ^ (c₀ * lam)) :=
    fun q a b ℓ => Grid.abs_LfS_le pd ι q a b ℓ
  have hRb : ∀ q a b ℓ, |Grid.RfS d pd ι q a b ℓ| ≤ 2 ^ (2 ^ (c₀ * lam)) :=
    fun q a b ℓ => Grid.abs_RfS_le pd ι q a b ℓ
  have hFI : G.FCost (3 * 2 ^ (c₀ * lam) + 7) :=
    Grid.FCost_expGI hd (Grid.oS pd ι) (Grid.rS d pd ι) (Grid.LfS d pd ι) (Grid.RfS d pd ι)
      hLb hRb
  have hF : M.FCost (lineT g lam c₀) := fun A z => by
    have h1 := Grid.card_lineInner_le hd (Grid.oS pd ι) (Grid.rS d pd ι) (Grid.LfS d pd ι)
      (Grid.RfS d pd ι) hdle A
    refine (RingCSP.Rcsp.GI.cost_merge_F G (Grid.rowMap (Grid.oS pd ι)) hFI A z).mono ?_
    unfold lineT
    refine Nat.add_le_add_right ?_ 1
    refine Nat.mul_le_mul h1 ?_
    refine Nat.add_le_add_right ?_ 2
    refine Nat.mul_le_mul ?_ (le_of_eq (by ring))
    convert Grid.card_lineClass_le (Grid.oS pd ι) A
    rfl
  have hcardM : ∀ a b : M.ι, a ≠ b → 1 ≤ Fintype.card (M.D s(a, b)) := fun a b hab =>
    Grid.one_le_card_lineD hd (Grid.oS pd ι) (Grid.rS d pd ι) (Grid.LfS d pd ι)
      (Grid.RfS d pd ι) hr1 a b hab
  have hg : 2 ≤ Fintype.card M.ι := by rw [hc]; exact hg2
  have hdvdM : K ∣ Fintype.card M.ι := by rw [hc]; exact hdvd
  have hP0 : (0 : ℝ) < (g : ℝ) ^ 3 * (lam : ℝ) := by positivity
  have hR : ∀ a b : M.ι, a ≠ b →
      Real.logb 2 (Fintype.card (M.D s(a, b))) ≤
        (g : ℝ) ^ 3 * (lam : ℝ) / (Fintype.card M.ι : ℝ) := by
    intro a b hab
    rw [hc]
    have h1 := logb_card_lineD_le_sq hd (Grid.oS pd ι) (Grid.rS d pd ι) (Grid.LfS d pd ι)
      (Grid.RfS d pd ι) hdle hr1 hr4 a b hab
    refine h1.trans ?_
    rw [le_div_iff₀ hgR]
    exact le_of_eq (by ring)
  have hP : ∀ a, ∑ b ∈ Finset.univ.erase a, Real.logb 2 (Fintype.card (M.D s(a, b)))
      ≤ (g : ℝ) ^ 3 * (lam : ℝ) := fun a =>
    sum_logb_card_lineD_le_cube hd (Grid.oS pd ι) (Grid.rS d pd ι) (Grid.LfS d pd ι)
      (Grid.RfS d pd ι) hdle hr1 hr4 a
  have hW : ∑ a, ∑ b ∈ Finset.univ.erase a, Real.logb 2 (Fintype.card (M.D s(a, b)))
      ≤ A4_W g lam X := by
    refine (Grid.sum_sum_logb_card_lineD_le hd (Grid.oS pd ι) (Grid.rS d pd ι)
      (Grid.LfS d pd ι) (Grid.RfS d pd ι) hdle hr1).trans ?_
    have hS := A4_sum_logb_rS_le pd ι hd hdle (2 * Real.sqrt 2 * (lam : ℝ) + X) hRank
    have hcard := Grid.card_rect_le (g := g)
    have hlam0 : (0 : ℝ) ≤ lam := Nat.cast_nonneg lam
    have hSnn : (0 : ℝ) ≤ (2 * Real.sqrt 2 * (lam : ℝ) + X) / 2 := by
      have := Real.sqrt_nonneg 2
      have : (0 : ℝ) ≤ 2 * Real.sqrt 2 * (lam : ℝ) := by positivity
      linarith
    have hcS : (Fintype.card (Grid.Rect g) : ℝ) * ((2 * Real.sqrt 2 * (lam : ℝ) + X) / 2)
        ≤ (g : ℝ) ^ 4 / 4 * ((2 * Real.sqrt 2 * (lam : ℝ) + X) / 2) :=
      mul_le_mul_of_nonneg_right hcard hSnn
    have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hs0 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    have hinv : (g : ℝ) ^ 4 / Real.sqrt 2 = (g : ℝ) ^ 4 / 2 * Real.sqrt 2 := by
      rw [div_eq_iff hs0.ne']
      nlinarith [hs2]
    unfold A4_W
    rw [hinv]
    nlinarith [hS, hcS]
  have hHoeffM : (K : ℝ) * Real.log (2 * (Fintype.card M.ι : ℝ) * (K : ℝ)) ≤
      2 * ζ ^ 2 * (Fintype.card M.ι : ℝ) := by
    rw [hc]; exact hHoeff
  have key := cost_Z_grouped_B M K (by omega) F
    (lamB (A4_W g lam X) ((g : ℝ) ^ 3 * (lam : ℝ)) (Fintype.card M.ι) K ζ)
    (by
      intro l hl1 _hl2 dd hdd
      exact hAF l hl1 dd hdd)
    (lineT g lam c₀) hF hcardM hg hdvdM (A4_W g lam X) ((g : ℝ) ^ 3 * (lam : ℝ)) ζ
    hζ0 hζ1 hP0 hHoeffM hW hP hR le_rfl
  rw [hc] at key
  exact OCost.congr key hEq

end Iota

/-! ### Arithmetic helpers -/

/-- Every positive power is a power of `2`. -/
private lemma A4_rpow_two {x : ℝ} (hx : 0 < x) (y : ℝ) :
    x ^ y = (2 : ℝ) ^ (y * Real.logb 2 x) := by
  rw [← Real.logb_rpow_eq_mul_logb_of_pos (b := 2) hx,
    Real.rpow_logb (by norm_num) (by norm_num) (Real.rpow_pos_of_pos hx y)]

/-- `0 < λ_{0,j}` as a real. -/
private lemma A4_lam0_pos (x0 j : ℕ) : (0 : ℝ) < (lam0P x0 j : ℝ) := by
  have : 0 < lam0P x0 j := by simp [lam0P]
  exact_mod_cast this

/-- `log₂(2λ_{0,j}) = 2x₀ + j + 1`. -/
private lemma A4_logb_lam0 (x0 j : ℕ) :
    Real.logb 2 (2 * (lam0P x0 j : ℝ)) = ((2 * x0 + j : ℕ) : ℝ) + 1 := by
  have h : (2 : ℝ) * (lam0P x0 j : ℝ) = (2 : ℝ) ^ ((2 * x0 + j : ℕ) + 1) := by
    simp [lam0P, pow_succ]; ring
  rw [h]
  simp [Real.logb_pow]

/-- `37 ≤ log₂(2λ_{0,j})` for `x₀ ≥ 18`. -/
private lemma A4_logb_lam0_ge (x0 j : ℕ) (hx : 18 ≤ x0) :
    (37 : ℝ) ≤ Real.logb 2 (2 * (lam0P x0 j : ℝ)) := by
  rw [A4_logb_lam0]
  have : (36 : ℝ) ≤ ((2 * x0 + j : ℕ) : ℝ) := by
    have : (36 : ℕ) ≤ 2 * x0 + j := by omega
    exact_mod_cast this
  linarith

/-- The bridge to the paper's `q_j`: `c₀ log₂(2λ) ≤ 2 q_j λ + c₀ log₂(2λ_{0,j})`
(half of the available `4 q_j λ`). -/
private lemma A4_bridge_half (c₀ x0 j lam : ℕ) (hx : 18 ≤ x0) (hlam : 1 ≤ lam) :
    (c₀ : ℝ) * Real.logb 2 (2 * (lam : ℝ)) ≤
      2 * qP c₀ x0 j * (lam : ℝ) + (c₀ : ℝ) * Real.logb 2 (2 * (lam0P x0 j : ℝ)) := by
  have hc0 : (0 : ℝ) ≤ (c₀ : ℝ) := Nat.cast_nonneg _
  have hl0 : (0 : ℝ) < (lam0P x0 j : ℝ) := A4_lam0_pos x0 j
  have hlamR : (1 : ℝ) ≤ (lam : ℝ) := by exact_mod_cast hlam
  set L := Real.logb 2 (2 * (lam0P x0 j : ℝ)) with hL
  have hL37 : (37 : ℝ) ≤ L := A4_logb_lam0_ge x0 j hx
  -- `log₂(2λ) = L + log₂(λ/λ₀)` and `log₂ t ≤ (t-1)/ln 2`
  have hratio : (0 : ℝ) < (lam : ℝ) / (lam0P x0 j : ℝ) := by positivity
  have hsplit : Real.logb 2 (2 * (lam : ℝ)) = L + Real.logb 2 ((lam : ℝ) / (lam0P x0 j : ℝ)) := by
    rw [hL, ← Real.logb_mul (by positivity) (by positivity)]
    congr 1
    field_simp
  have hlog : Real.log ((lam : ℝ) / (lam0P x0 j : ℝ)) ≤ (lam : ℝ) / (lam0P x0 j : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos hratio
  have hln2 : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    norm_num at this ⊢
    linarith
  have hlb : Real.logb 2 ((lam : ℝ) / (lam0P x0 j : ℝ)) ≤
      2 * ((lam : ℝ) / (lam0P x0 j : ℝ)) := by
    rw [Real.logb, div_le_iff₀ (by linarith)]
    nlinarith [hlog, hratio.le]
  -- `2 q_j λ = c₀ L λ / (2 λ₀)`
  have hq : 2 * qP c₀ x0 j * (lam : ℝ) = (c₀ : ℝ) * L * ((lam : ℝ) / (lam0P x0 j : ℝ)) / 2 := by
    simp only [qP, hL]
    field_simp
    ring
  have hkey : (c₀ : ℝ) * (L + 2 * ((lam : ℝ) / (lam0P x0 j : ℝ))) ≤
      (c₀ : ℝ) * L * ((lam : ℝ) / (lam0P x0 j : ℝ)) / 2 + (c₀ : ℝ) * L := by
    have h1 : (2 : ℝ) * ((lam : ℝ) / (lam0P x0 j : ℝ)) ≤
        L * ((lam : ℝ) / (lam0P x0 j : ℝ)) / 2 := by
      nlinarith [hratio.le]
    nlinarith [mul_le_mul_of_nonneg_left h1 hc0]
  rw [hq, hsplit]
  nlinarith [mul_le_mul_of_nonneg_left hlb hc0, hkey]

/-- The second bridge: `2 c₀ ≤ q_j K̂_{j+1}²`. -/
private lemma A4_bridge_c0 (c₀ x0 j : ℕ) (hx : 18 ≤ x0)
    (hc₀Z : (c₀ : ℝ) * (lam0P x0 j : ℝ) ≤ (Khat x0 (j + 1) : ℝ) ^ 2) :
    2 * (c₀ : ℝ) ≤ qP c₀ x0 j * (Khat x0 (j + 1) : ℝ) ^ 2 := by
  rcases Nat.eq_zero_or_pos c₀ with h0 | h0
  · subst h0
    simp [qP]
  · have hc1 : (1 : ℝ) ≤ (c₀ : ℝ) := by exact_mod_cast h0
    have hl0 : (0 : ℝ) < (lam0P x0 j : ℝ) := A4_lam0_pos x0 j
    have hL37 : (37 : ℝ) ≤ Real.logb 2 (2 * (lam0P x0 j : ℝ)) := A4_logb_lam0_ge x0 j hx
    have hKl : (c₀ : ℝ) ≤ (Khat x0 (j + 1) : ℝ) ^ 2 / (lam0P x0 j : ℝ) := by
      rw [le_div_iff₀ hl0]
      linarith [hc₀Z]
    have hq : qP c₀ x0 j * (Khat x0 (j + 1) : ℝ) ^ 2 =
        (c₀ : ℝ) * Real.logb 2 (2 * (lam0P x0 j : ℝ)) / 4 *
          ((Khat x0 (j + 1) : ℝ) ^ 2 / (lam0P x0 j : ℝ)) := by
      simp only [qP]
      field_simp
    have hfac : (0 : ℝ) ≤ (c₀ : ℝ) * Real.logb 2 (2 * (lam0P x0 j : ℝ)) / 4 := by
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hKl hfac]

/-- `n^k ≤ 2^{c₀ log₂(2λ) · G}` for `n ≤ (2λ)^{c₀}` and `k ≤ G`. -/
private lemma A4_card_pow (c₀ lam n k : ℕ) (G : ℝ) (hlam : 1 ≤ lam) (hn : n ≤ (2 * lam) ^ c₀)
    (hk : (k : ℝ) ≤ G) :
    ((n : ℝ)) ^ k ≤ (2 : ℝ) ^ ((c₀ : ℝ) * Real.logb 2 (2 * (lam : ℝ)) * G) := by
  have hl : (1 : ℝ) ≤ (lam : ℝ) := by exact_mod_cast hlam
  have hpos : (0 : ℝ) < 2 * (lam : ℝ) := by linarith
  have hn' : (n : ℝ) ≤ (2 * (lam : ℝ)) ^ c₀ := by
    have := (Nat.cast_le (α := ℝ)).mpr hn
    push_cast at this
    exact this
  have key : (2 * (lam : ℝ)) ^ c₀ = (2 : ℝ) ^ ((c₀ : ℝ) * Real.logb 2 (2 * (lam : ℝ))) := by
    rw [← Real.rpow_natCast (2 * (lam : ℝ)) c₀, A4_rpow_two hpos, mul_comm]
  have hLnn : (0 : ℝ) ≤ (c₀ : ℝ) * Real.logb 2 (2 * (lam : ℝ)) := by
    have : (0 : ℝ) ≤ Real.logb 2 (2 * (lam : ℝ)) :=
      Real.logb_nonneg (by norm_num) (by linarith)
    positivity
  calc ((n : ℝ)) ^ k ≤ ((2 : ℝ) ^ ((c₀ : ℝ) * Real.logb 2 (2 * (lam : ℝ)))) ^ k :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (hn'.trans_eq key) k
    _ = (2 : ℝ) ^ ((c₀ : ℝ) * Real.logb 2 (2 * (lam : ℝ)) * (k : ℝ)) := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ _) k, ← Real.rpow_mul (by norm_num)]
    _ ≤ (2 : ℝ) ^ ((c₀ : ℝ) * Real.logb 2 (2 * (lam : ℝ)) * G) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_left hk hLnn)

/-- The core real inequality for the line-function cost (copy of the step of
`RingCSP.Rcsp.amplifyS_arith`). -/
private lemma A4_G_real (g p q : ℝ) (hg : 1 ≤ g) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    g * (p * ((g + g ^ 3) * (3 * q + 8) + 2) + 1 + 1) + 2 ≤ 32 * g ^ 4 * p * q := by
  have hg3 : 1 ≤ g ^ 3 := one_le_pow₀ hg
  have hM : (g + g ^ 3) * (3 * q + 8) + 2 ≤ 24 * g ^ 3 * q := by
    have hgg : g ≤ g ^ 3 := by
      nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ g) (by linarith : (0 : ℝ) ≤ g - 1))
        (by linarith : (0 : ℝ) ≤ g + 1)]
    have h1 : g + g ^ 3 ≤ 2 * g ^ 3 := by linarith
    have h2 : 3 * q + 8 ≤ 11 * q := by linarith
    have h3 : (g + g ^ 3) * (3 * q + 8) ≤ (2 * g ^ 3) * (11 * q) :=
      mul_le_mul h1 h2 (by linarith) (by positivity)
    have h4 : 1 ≤ g ^ 3 * q := one_le_mul_of_one_le_of_one_le hg3 hq
    nlinarith
  have hpM : p * ((g + g ^ 3) * (3 * q + 8) + 2) ≤ p * (24 * g ^ 3 * q) :=
    mul_le_mul_of_nonneg_left hM (by linarith)
  have hgpq : g ≤ g ^ 4 * p * q := by
    have h1 : g ≤ g ^ 4 := by nlinarith
    have h2 : 1 ≤ p * q := one_le_mul_of_one_le_of_one_le hp hq
    have h3 : g ^ 4 ≤ g ^ 4 * (p * q) := le_mul_of_one_le_right (by positivity) h2
    nlinarith
  have h5 : g * (p * ((g + g ^ 3) * (3 * q + 8) + 2) + 1 + 1) + 2 ≤
      g * (p * (24 * g ^ 3 * q) + 2) + 2 := by
    have h5a : p * ((g + g ^ 3) * (3 * q + 8) + 2) + 1 + 1 ≤ p * (24 * g ^ 3 * q) + 2 := by
      linarith [hpM]
    have := mul_le_mul_of_nonneg_left h5a (by linarith : (0 : ℝ) ≤ g)
    linarith
  nlinarith

/-- The cost of a class function after the balanced grouping, in real form. -/
private lemma A4_T_le (g lam c₀ ls : ℕ) (hg : 1 ≤ g) :
    ((gT ls g (lineT g lam c₀) : ℕ) : ℝ) + 2 ≤
      128 * (g : ℝ) ^ 4 * (2 : ℝ) ^ ((ls : ℝ) / 2 + (g : ℝ) ^ 3 * (lam : ℝ) +
        (c₀ : ℝ) * (lam : ℝ)) := by
  have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hg4 : (1 : ℝ) ≤ (g : ℝ) ^ 4 := one_le_pow₀ hg1
  have hp : (1 : ℝ) ≤ (2 : ℝ) ^ (g ^ 3 * lam) := one_le_pow₀ (by norm_num)
  have hq : (1 : ℝ) ≤ (2 : ℝ) ^ (c₀ * lam) := one_le_pow₀ (by norm_num)
  have hls : (0 : ℝ) ≤ (ls : ℝ) / 2 := by positivity
  have hc1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((ls : ℝ) / 2) := Real.one_le_rpow (by norm_num) hls
  have hceil : ((⌈(2 : ℝ) ^ ((ls : ℝ) / 2)⌉₊ : ℕ) : ℝ) ≤ 2 * (2 : ℝ) ^ ((ls : ℝ) / 2) := by
    have h := (Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (2 : ℝ) ^ ((ls : ℝ) / 2) by positivity)).le
    linarith
  have hG := A4_G_real (g : ℝ) ((2 : ℝ) ^ (g ^ 3 * lam)) ((2 : ℝ) ^ (c₀ * lam)) hg1 hp hq
  have hlt : ((lineT g lam c₀ : ℕ) : ℝ) =
      (2 : ℝ) ^ (g ^ 3 * lam) * (((g : ℝ) + (g : ℝ) ^ 3) * (3 * (2 : ℝ) ^ (c₀ * lam) + 8) + 2)
        + 1 := by
    unfold lineT
    push_cast
    ring
  have hexp : (2 : ℝ) ^ ((ls : ℝ) / 2 + (g : ℝ) ^ 3 * (lam : ℝ) + (c₀ : ℝ) * (lam : ℝ)) =
      (2 : ℝ) ^ ((ls : ℝ) / 2) * (2 : ℝ) ^ (g ^ 3 * lam) * (2 : ℝ) ^ (c₀ * lam) := by
    have e2 : (2 : ℝ) ^ ((g : ℝ) ^ 3 * (lam : ℝ)) = (2 : ℝ) ^ (g ^ 3 * lam) := by
      rw [← Real.rpow_natCast]
      norm_cast
    have e3 : (2 : ℝ) ^ ((c₀ : ℝ) * (lam : ℝ)) = (2 : ℝ) ^ (c₀ * lam) := by
      rw [← Real.rpow_natCast]
      norm_cast
    rw [Real.rpow_add (show (0 : ℝ) < 2 by norm_num),
      Real.rpow_add (show (0 : ℝ) < 2 by norm_num), e2, e3]
  have hcast : ((gT ls g (lineT g lam c₀) : ℕ) : ℝ) =
      ((⌈(2 : ℝ) ^ ((ls : ℝ) / 2)⌉₊ : ℕ) : ℝ) *
        ((g : ℝ) * (((lineT g lam c₀ : ℕ) : ℝ) + 1) + 2) + 1 := by
    unfold gT
    push_cast
    ring
  rw [hcast, hexp]
  have hGle : (g : ℝ) * (((lineT g lam c₀ : ℕ) : ℝ) + 1) + 2 ≤
      32 * (g : ℝ) ^ 4 * (2 : ℝ) ^ (g ^ 3 * lam) * (2 : ℝ) ^ (c₀ * lam) := by
    rw [hlt]
    linarith [hG]
  have hGnn : (0 : ℝ) ≤ (g : ℝ) * (((lineT g lam c₀ : ℕ) : ℝ) + 1) + 2 := by positivity
  have hstep : ((⌈(2 : ℝ) ^ ((ls : ℝ) / 2)⌉₊ : ℕ) : ℝ) *
      ((g : ℝ) * (((lineT g lam c₀ : ℕ) : ℝ) + 1) + 2) ≤
      2 * (2 : ℝ) ^ ((ls : ℝ) / 2) *
        (32 * (g : ℝ) ^ 4 * (2 : ℝ) ^ (g ^ 3 * lam) * (2 : ℝ) ^ (c₀ * lam)) :=
    mul_le_mul hceil hGle hGnn (by positivity)
  have hbig : (3 : ℝ) ≤ 64 * (g : ℝ) ^ 4 * ((2 : ℝ) ^ ((ls : ℝ) / 2) *
      (2 : ℝ) ^ (g ^ 3 * lam) * (2 : ℝ) ^ (c₀ * lam)) := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((ls : ℝ) / 2) * (2 : ℝ) ^ (g ^ 3 * lam) *
        (2 : ℝ) ^ (c₀ * lam) := by
      have := mul_le_mul hc1 hp (by norm_num) (by positivity)
      nlinarith
    nlinarith
  nlinarith [hstep, hbig]

/-- The whole count of one level, in real form. -/
private lemma A4_nat_bound (N Fl Tt : ℕ) (A B : ℝ) (hN1 : 1 ≤ (N : ℝ)) (hFl : (Fl : ℝ) ≤ A)
    (hA1 : 1 ≤ A) (hB : (Tt : ℝ) + 2 ≤ B) (hB1 : 1 ≤ B) :
    ((3 * (N * (Fl * (Tt + 2) + 2 + 1) + 1) + 2 : ℕ) : ℝ) ≤ 20 * (N : ℝ) * A * B := by
  have hFl0 : (0 : ℝ) ≤ (Fl : ℝ) := Nat.cast_nonneg _
  have hTt0 : (0 : ℝ) ≤ (Tt : ℝ) := Nat.cast_nonneg _
  have hprod : (Fl : ℝ) * ((Tt : ℝ) + 2) ≤ A * B :=
    mul_le_mul hFl hB (by linarith) (by linarith)
  have hAB : (1 : ℝ) ≤ A * B := one_le_mul_of_one_le_of_one_le hA1 hB1
  have hcast : ((3 * (N * (Fl * (Tt + 2) + 2 + 1) + 1) + 2 : ℕ) : ℝ) =
      3 * ((N : ℝ) * ((Fl : ℝ) * ((Tt : ℝ) + 2) + 3) + 1) + 2 := by
    push_cast
    ring
  rw [hcast]
  nlinarith [mul_le_mul_of_nonneg_left hprod (show (0 : ℝ) ≤ (N : ℝ) by linarith),
    mul_le_mul_of_nonneg_left hAB (show (0 : ℝ) ≤ (N : ℝ) by linarith)]

/-- `max 1 ⌈x⌉ ≤ x + 1` for `x ≥ 0`. -/
private lemma A4_ceil_max (x : ℝ) (hx : 0 ≤ x) : ((max 1 ⌈x⌉₊ : ℕ) : ℝ) ≤ x + 1 := by
  have hc : ((⌈x⌉₊ : ℕ) : ℝ) < x + 1 := Nat.ceil_lt_add_one hx
  rw [Nat.cast_max, Nat.cast_one]
  exact max_le (by linarith) (by linarith)

/-- `1/√2 ≤ 3/4`. -/
private lemma A4_inv_sqrt2 : 1 / Real.sqrt 2 ≤ 3 / 4 := by
  have h2 : (4 : ℝ) / 3 ≤ Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have hpos : (0 : ℝ) < Real.sqrt 2 := by linarith
  have h3 : 1 / Real.sqrt 2 ≤ 1 / (4 / 3) := one_div_le_one_div_of_le (by norm_num) h2
  have h4 : (1 : ℝ) / (4 / 3) = 3 / 4 := by norm_num
  linarith [h3, h4.le, h4.ge]

/-- The product of the factors of the count, against the factors of `mfac_total`. -/
private lemma A4_prod_step {U N G4 Zb V3 V4 V5 V6 V7 : ℝ} (hU : 0 ≤ U)
    (hNZb : 0 ≤ N * Zb) (hG4 : 0 ≤ G4) (h345 : N * Zb ≤ V3 * V4 * V5)
    (h7 : 2560 * G4 ≤ V7) (h6 : 1 ≤ V6) (h345nn : 0 ≤ V3 * V4 * V5) :
    20 * N * U * (128 * G4 * Zb) ≤ U * V3 * V4 * V5 * V6 * V7 := by
  have hV7nn : (0 : ℝ) ≤ V7 := le_trans (by linarith) h7
  have hstep : (2560 * G4) * (N * Zb) ≤ V7 * (V3 * V4 * V5) :=
    mul_le_mul h7 h345 hNZb hV7nn
  have h2 : U * ((2560 * G4) * (N * Zb)) ≤ U * (V7 * (V3 * V4 * V5)) :=
    mul_le_mul_of_nonneg_left hstep hU
  have hnn : (0 : ℝ) ≤ U * (V7 * (V3 * V4 * V5)) := mul_nonneg hU (mul_nonneg hV7nn h345nn)
  have h3 := mul_le_mul_of_nonneg_left h6 hnn
  rw [mul_one] at h3
  calc 20 * N * U * (128 * G4 * Zb) = U * ((2560 * G4) * (N * Zb)) := by ring
    _ ≤ U * (V7 * (V3 * V4 * V5)) := h2
    _ ≤ U * (V7 * (V3 * V4 * V5)) * V6 := h3
    _ = U * V3 * V4 * V5 * V6 * V7 := by ring
/-- The width of the grouped instance (step 3): the internal widths `λ*/2` and the row width
`g³λ` against the slack `2K'²λ/K` and `c₀K'² log₂ K'`. -/
private lemma A4_w2_step (Kr Gr Lr Lsr LKr Cr Lzr Wr : ℝ)
    (hK : 2 ≤ Kr) (hKg : Kr ≤ Gr) (hL : 1 ≤ Lr) (hC : 0 ≤ Cr) (hLK : 0 ≤ LKr)
    (hlog2 : Lzr ≤ 2 * LKr)
    (hmul : Kr ^ 2 * Lsr ≤ Wr + Kr ^ 2)
    (hWb : Wr ≤ 3 / 2 * (Gr ^ 4 * Lr) + Gr ^ 4 / 4 * (Cr * Lzr)) :
    Lsr / 2 + Gr ^ 3 * Lr ≤ 2 / Kr * Gr ^ 4 * Lr + Cr * Gr ^ 4 * LKr + 1 := by
  have hKpos : (0 : ℝ) < Kr := by linarith
  have hKsq : (0 : ℝ) < Kr ^ 2 := by positivity
  have hG2 : (2 : ℝ) ≤ Gr := by linarith
  have hG4l : (0 : ℝ) ≤ Gr ^ 4 * Lr := by positivity
  have hG3l : (0 : ℝ) ≤ Gr ^ 3 * Lr := by positivity
  have hclk : (0 : ℝ) ≤ Cr * Gr ^ 4 * LKr := mul_nonneg (mul_nonneg hC (by positivity)) hLK
  refine le_of_mul_le_mul_left ?_ hKsq
  have hexp : Kr ^ 2 * (2 / Kr * Gr ^ 4 * Lr + Cr * Gr ^ 4 * LKr + 1)
      = 2 * Kr * (Gr ^ 4 * Lr) + Kr ^ 2 * (Cr * Gr ^ 4 * LKr) + Kr ^ 2 := by
    field_simp
  rw [hexp]
  have t1 : Kr ^ 2 * (Gr ^ 3 * Lr) ≤ Kr * (Gr ^ 4 * Lr) := by
    have hKg3 : Kr * (Gr ^ 3 * Lr) ≤ Gr ^ 4 * Lr := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hKg3 hKpos.le]
  have t2 : 3 / 4 * (Gr ^ 4 * Lr) ≤ Kr * (Gr ^ 4 * Lr) :=
    mul_le_mul_of_nonneg_right (by linarith) hG4l
  have t3 : Gr ^ 4 / 8 * (Cr * Lzr) ≤ Kr ^ 2 * (Cr * Gr ^ 4 * LKr) := by
    have hstep : Gr ^ 4 / 8 * (Cr * Lzr) ≤ Gr ^ 4 / 8 * (Cr * (2 * LKr)) := by
      nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog2 hC)
        (show (0 : ℝ) ≤ Gr ^ 4 / 8 by positivity)]
    nlinarith [hstep, mul_le_mul_of_nonneg_right (show (4 : ℝ) ≤ Kr ^ 2 by nlinarith) hclk]
  have hhalf : Kr ^ 2 * (Lsr / 2 + Gr ^ 3 * Lr) = Kr ^ 2 * Lsr / 2 + Kr ^ 2 * (Gr ^ 3 * Lr) := by
    ring
  rw [hhalf]
  linarith [hmul, hWb, t1, t2, t3]

/-- The two bridges together: the piece count and the evaluation term against `q_j K̂_{j+1}² λ`
and `(c₀ K̂_{j+1}²/4) log₂(2λ_{0,j})`. -/
private lemma A4_bridge_sum (c₀ x0 j lam : ℕ) (G4 : ℝ) (hx : 18 ≤ x0) (hlam : 1 ≤ lam)
    (hG4 : 0 ≤ G4) (hb2 : 2 * (c₀ : ℝ) ≤ qP c₀ x0 j * G4) :
    (c₀ : ℝ) * Real.logb 2 (2 * (lam : ℝ)) * (G4 / 4) + (c₀ : ℝ) * (lam : ℝ) ≤
      qP c₀ x0 j * G4 * (lam : ℝ) +
        (c₀ : ℝ) * G4 / 4 * Real.logb 2 (2 * (lam0P x0 j : ℝ)) := by
  have hb1 := A4_bridge_half c₀ x0 j lam hx hlam
  have hlamR : (1 : ℝ) ≤ (lam : ℝ) := by exact_mod_cast hlam
  have hlam0nn : (0 : ℝ) ≤ (lam : ℝ) := by linarith
  have hG4nn : (0 : ℝ) ≤ G4 / 4 := by linarith
  nlinarith [mul_le_mul_of_nonneg_right hb1 hG4nn, mul_le_mul_of_nonneg_right hb2 hlam0nn]

/-- The bookkeeping factor `(K̂_{j+1}(λ+1))³` covers the constants of the count. -/
private lemma A4_book (g lam : ℕ) (hg : (262144 : ℝ) ≤ (g : ℝ)) (hlam : (1 : ℝ) ≤ (lam : ℝ)) :
    2560 * (g : ℝ) ^ 4 ≤ (((g * g : ℕ) : ℝ) * ((lam : ℝ) + 1)) ^ (3 : ℝ) := by
  have hx3 : (((g * g : ℕ) : ℝ) * ((lam : ℝ) + 1)) ^ (3 : ℝ) =
      (((g * g : ℕ) : ℝ) * ((lam : ℝ) + 1)) ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast (((g * g : ℕ) : ℝ) * ((lam : ℝ) + 1)) 3]
    norm_num
  rw [hx3]
  push_cast
  have hg0 : (0 : ℝ) ≤ (g : ℝ) := by linarith
  have hg2 : (320 : ℝ) ≤ (g : ℝ) ^ 2 := by nlinarith
  have hc3 : (8 : ℝ) ≤ ((lam : ℝ) + 1) ^ 3 := by
    calc (8 : ℝ) = 2 ^ 3 := by norm_num
      _ ≤ ((lam : ℝ) + 1) ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
  have hg6 : (0 : ℝ) ≤ (g : ℝ) ^ 6 := by positivity
  calc 2560 * (g : ℝ) ^ 4 ≤ 8 * (g : ℝ) ^ 6 := by nlinarith [pow_nonneg hg0 4]
    _ ≤ (g : ℝ) ^ 6 * ((lam : ℝ) + 1) ^ 3 := by nlinarith
    _ = ((g : ℝ) * (g : ℝ) * ((lam : ℝ) + 1)) ^ 3 := by ring
/-- `1 ≤ M_J(λ)`. -/
private lemma A4_one_le_Mfac (Chat : ℝ) (hChat : 0 ≤ Chat) (J l : ℕ) (hJ : 2 ≤ J) :
    1 ≤ Mfac Chat J l := by
  unfold Mfac
  refine Real.one_le_rpow ?_ (mul_nonneg hChat (by positivity))
  have hJR : (2 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
  have hl : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg _
  exact one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)

/-- `1 ≤ 128 g⁴ z` for `z ≥ 1`. -/
private lemma A4_one_le_B (g : ℕ) (hg : (2 : ℝ) ≤ (g : ℝ)) (z : ℝ) (hz : 1 ≤ z) :
    (1 : ℝ) ≤ 128 * (g : ℝ) ^ 4 * z := by
  have hg4 : (1 : ℝ) ≤ (g : ℝ) ^ 4 := one_le_pow₀ (by linarith)
  nlinarith

/-- Both diagonals of a rectangle are non-diagonal edges (copy of the step of
`RingCSP.Rcsp.amplifyS`). -/
private theorem A4_diag_le (g lam : ℕ) (d' : Sym2 (Grid.Cell g) → ℕ)
    (hdle : ∀ E : Sym2 (Grid.Cell g), ¬ E.IsDiag → d' E ≤ 2 ^ lam) (q : Grid.Rect g) :
    Grid.d1 d' q ≤ 2 ^ lam ∧ Grid.d2 d' q ≤ 2 ^ lam := by
  have hi : q.i < q.i' := q.2.1
  constructor
  · apply hdle
    rw [Sym2.mk_isDiag_iff]
    intro h
    have h1 := congrArg Prod.fst h
    simp [Grid.Rect.corner, Grid.Rect.i, Grid.Rect.i'] at h1
    exact absurd h1 (ne_of_lt hi)
  · apply hdle
    rw [Sym2.mk_isDiag_iff]
    intro h
    have h1 := congrArg Prod.fst h
    simp [Grid.Rect.corner, Grid.Rect.i, Grid.Rect.i'] at h1
    exact absurd h1 (ne_of_lt hi)

/-- `2^18 ≤ ĝ_j`. -/
private lemma A4_ghat_large (x0 j : ℕ) (hx : 18 ≤ x0) : 262144 ≤ ghat x0 j := by
  have h18 : 18 ≤ kk x0 j :=
    le_trans (by omega) (le_trans (Nat.le_mul_of_pos_right x0 (by positivity)) (kk_lower x0 j))
  have h1 : (262144 : ℕ) ≤ Khat x0 j := by
    rw [Khat_eq]
    calc (262144 : ℕ) = 2 ^ 18 := by norm_num
      _ ≤ 2 ^ kk x0 j := Nat.pow_le_pow_right (by norm_num) h18
  exact h1.trans (Khat_le_ghat x0 j)

/-! ### **A4**: paper `lem:amplify-pieces` with the paper's constants

Deviation from the plan of the header: the segment products of `RingCSP/UnifSeg/SegDefs.lean` are
not needed here. `PiecesSpecP` is applied at the full width `λ`, which gives the rank bound
`2√2 λ + c₀ log₂(2λ)` and the piece count `(2λ)^{c₀}` directly; the two places where the paper's
segments are used — the width excess and the number of piece choices — are then covered by
`A4_bridge_half` (`c₀ log₂(2λ) ≤ 2 q_j λ + c₀ log₂(2λ_{0,j})`), and the evaluation term
`2^{c₀ λ}` of the line functions (the segmented proof has `2^{c₀ λ_{0,j}}`) by `A4_bridge_c0`
(`2 c₀ ≤ q_j K̂_{j+1}²`), both of which hold with room to spare at `x₀ ≥ 18`. The remaining three
changes of the header are as planned: the widths, the balanced grouping
`cost_Z_grouped_B` with the hypotheses of `params_g`, and the final count
`mfac_total` with `λ'` bounded by `lam_prime_le`. -/

set_option maxHeartbeats 800000 in
theorem lem_amplify_pieces : LemAmplifyPieces := by
  intro c₀ x0 hx hc
  obtain ⟨C0, hC01, hC0⟩ := mfac_total c₀ x0 hx hc
  refine ⟨C0, hC01, ?_⟩
  intro hPS Chat hChat j e he0 he1 hA
  obtain ⟨hdvd, hgz, hHoeff, hlog2, hc₀Z⟩ := params_g c₀ x0 hx hc j
  have hKs : Khat x0 (j + 1) = ghat x0 j * ghat x0 j := Khat_succ x0 j
  have hK2 : 2 ≤ Khat x0 j := two_le_Khat x0 j (by omega)
  have hKg : Khat x0 j ≤ ghat x0 j := Khat_le_ghat x0 j
  have hgbig : 262144 ≤ ghat x0 j := A4_ghat_large x0 j hx
  rw [hKs]
  set g := ghat x0 j with hgdef
  set K := Khat x0 j with hKdef
  have hg2 : 2 ≤ g := le_trans hK2 hKg
  have hgR : (2 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg2
  have hgbigR : (262144 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hgbig
  have hKR : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK2
  have hKgR : (K : ℝ) ≤ (g : ℝ) := by exact_mod_cast hKg
  have hKpos : (0 : ℝ) < (K : ℝ) := by linarith
  have hKsq : (0 : ℝ) < (K : ℝ) ^ 2 := by positivity
  have hc₀nn : (0 : ℝ) ≤ (c₀ : ℝ) := Nat.cast_nonneg _
  have hζ0 : 0 < zeta j := by unfold zeta; positivity
  have hζ32 : zeta j ≤ 1 / 32 := zeta_le j
  have hq0 : 0 ≤ qP c₀ x0 j := qP_nonneg c₀ x0 j
  have hqs : qP c₀ x0 j ≤ 1 / 10000 := qP_small c₀ x0 j hx hc
  have hL0 : (0 : ℝ) ≤ Real.logb 2 (2 * (lam0P x0 j : ℝ)) := by
    rw [A4_logb_lam0]; positivity
  have hK'sq : ((g * g : ℕ) : ℝ) ^ 2 = (g : ℝ) ^ 4 := by push_cast; ring
  -- the achievability of the level below
  intro lam hlam d hd
  have hlamR : (1 : ℝ) ≤ (lam : ℝ) := by exact_mod_cast hlam
  obtain ⟨pd, hRankPd⟩ := hPS lam hlam
  set X : ℝ := 4 * qP c₀ x0 j * (lam : ℝ) +
    (c₀ : ℝ) * Real.logb 2 (2 * (lam0P x0 j : ℝ)) with hXdef
  have hX0 : (0 : ℝ) ≤ X := by
    rw [hXdef]
    have : (0 : ℝ) ≤ 4 * qP c₀ x0 j * (lam : ℝ) := by positivity
    have : (0 : ℝ) ≤ (c₀ : ℝ) * Real.logb 2 (2 * (lam0P x0 j : ℝ)) := by positivity
    linarith
  have hRank : ∀ θ, ((pd.cr θ + pd.cc θ : ℕ) : ℝ) ≤ 2 * Real.sqrt 2 * (lam : ℝ) + X := by
    intro θ
    refine (hRankPd θ).trans ?_
    have hb := A4_bridge_half c₀ x0 j lam hx hlam
    have : (0 : ℝ) ≤ 2 * qP c₀ x0 j * (lam : ℝ) := by positivity
    rw [hXdef]
    linarith
  -- the pieces on the copy ranges
  have hdp : ∀ E : Sym2 (Grid.Cell g), ¬ E.IsDiag →
      1 ≤ d (E.map finProdFinEquiv) ∧ d (E.map finProdFinEquiv) ≤ 2 ^ lam := by
    intro E hE
    apply hd
    rw [Sym2.isDiag_map finProdFinEquiv.injective]
    exact hE
  have hd0 : ∀ E : Sym2 (Grid.Cell g), ¬ E.IsDiag → 0 < d (E.map finProdFinEquiv) := by
    intro E hE
    have := (hdp E hE).1
    omega
  have hdle : ∀ E : Sym2 (Grid.Cell g), ¬ E.IsDiag → d (E.map finProdFinEquiv) ≤ 2 ^ lam :=
    fun E hE => (hdp E hE).2
  have hdiag := A4_diag_le g lam (fun E => d (E.map finProdFinEquiv)) hdle
  have hcong : ∀ (q : Grid.Rect g) (x y u v : ℕ),
      x < Grid.d1 (fun E => d (E.map finProdFinEquiv)) q →
      y < Grid.d2 (fun E => d (E.map finProdFinEquiv)) q →
      u < Grid.d2 (fun E => d (E.map finProdFinEquiv)) q →
      v < Grid.d1 (fun E => d (E.map finProdFinEquiv)) q →
      (Grid.Tnat : Grid.Pieces g) q x y u v
        = (fun (q : Grid.Rect g) (x y u v : ℕ) => ∑ θ, pd.A θ x y u v) q x y u v := by
    intro q x y u v hx hy hu hv
    have hx' : x < 2 ^ lam := lt_of_lt_of_le hx (hdiag q).1
    have hy' : y < 2 ^ lam := lt_of_lt_of_le hy (hdiag q).2
    have hu' : u < 2 ^ lam := lt_of_lt_of_le hu (hdiag q).2
    have hv' : v < 2 ^ lam := lt_of_lt_of_le hv (hdiag q).1
    simp only [Grid.Tnat]
    rw [pd.sum_eq x y u v hx' hy' hu' hv']
  have h1 : OVal.Eq (Grid.ZC (d := fun E => d (E.map finProdFinEquiv)) hd0 Grid.Tnat)
      (Grid.ZC (d := fun E => d (E.map finProdFinEquiv)) hd0
        (fun q x y u v => ∑ θ, pd.A θ x y u v)) :=
    Grid.ZC_congr hd0 (P := Grid.Tnat) (P' := fun q x y u v => ∑ θ, pd.A θ x y u v) hcong
  have h2 : OVal.Eq (Grid.ZC (d := fun E => d (E.map finProdFinEquiv)) hd0
        (fun q x y u v => ∑ θ, (fun (θ : Fin pd.n) (_ : Grid.Rect g) => pd.A θ) θ q x y u v))
      (OVal.sum (Finset.univ : Finset (Grid.Rect g → Fin pd.n))
        (fun ι => Grid.ZC (d := fun E => d (E.map finProdFinEquiv)) hd0 (fun q => pd.A (ι q)))) :=
    Grid.ZC_sum hd0 (fun θ (_ : Grid.Rect g) => pd.A θ)
  have h3 : OVal.Eq (OVal.sum (Finset.univ : Finset (Grid.Rect g → Fin pd.n))
        (fun ι => Grid.ZC (d := fun E => d (E.map finProdFinEquiv)) hd0 (fun q => pd.A (ι q))))
      (Grid.ZC (d := fun E => d (E.map finProdFinEquiv)) hd0 Grid.Tnat) := by
    intro R _ env
    exact ((h1 R env).trans (h2 R env)).symm
  -- one choice of pieces
  set F : ℕ → ℕ := fun l => ⌊(2 : ℝ) ^ (e * (K : ℝ) ^ 2 * (l : ℝ)) * Mfac Chat K l⌋₊ with hFdef
  set ls : ℕ := lamB (A4_W g lam X) ((g : ℝ) ^ 3 * (lam : ℝ)) g K (zeta j) with hlsdef
  have hsum : OCost (OVal.sum (Finset.univ : Finset (Grid.Rect g → Fin pd.n))
        (fun ι => Grid.ZC (d := fun E => d (E.map finProdFinEquiv)) hd0 (fun q => pd.A (ι q))))
      (Finset.univ.card * (costF F ls (gT ls g (lineT g lam c₀)) + 1) + 1) :=
    cost_sum _ _ _ (fun ι _ => A4_cost_ZC_iota (d := fun E => d (E.map finProdFinEquiv))
      hd0 hdle hlam pd X hX0 hRank ι K hK2 hKg hdvd F
      (fun l hl dd hdd => hA l hl dd hdd) (zeta j) hζ0 (by linarith) hHoeff)
  have hZ := OCost.congr hsum h3
  have hG := OCost.congr hZ (Grid.ZC_Tnat (d := fun E => d (E.map finProdFinEquiv)) hd0)
  have hZNF := cost_ZNF_of_grid g d _ hG
  have hcard : (Finset.univ : Finset (Grid.Rect g → Fin pd.n)).card
      = pd.n ^ Fintype.card (Grid.Rect g) := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  rw [hcard] at hZNF
  refine OCost.mono hZNF ?_
  apply Nat.le_floor
  unfold costF
  -- the parameters of the level
  have hls1 : 1 ≤ ls := le_max_left _ _
  have hlsR : (1 : ℝ) ≤ (ls : ℝ) := by exact_mod_cast hls1
  have hKK : ((Khat x0 (j + 1) : ℕ) : ℝ) ^ 2 = (g : ℝ) ^ 4 := by rw [hKs]; push_cast; ring
  have hg4l : (0 : ℝ) ≤ (g : ℝ) ^ 4 * (lam : ℝ) := by positivity
  have hWnn : (0 : ℝ) ≤ A4_W g lam X := by
    unfold A4_W
    have t1 : (0 : ℝ) ≤ ((g : ℝ) ^ 4 / Real.sqrt 2 + (g : ℝ) ^ 3) * (lam : ℝ) := by positivity
    have t2 : (0 : ℝ) ≤ (g : ℝ) ^ 4 / 4 * X := by positivity
    linarith
  have hPnn : (0 : ℝ) ≤ 2 * zeta j * (g : ℝ) * ((g : ℝ) ^ 3 * (lam : ℝ)) := by positivity
  have hanum : (0 : ℝ) ≤
      (A4_W g lam X + 2 * zeta j * (g : ℝ) * ((g : ℝ) ^ 3 * (lam : ℝ))) / (K : ℝ) ^ 2 :=
    div_nonneg (by linarith) hKsq.le
  have hlsle : (ls : ℝ) ≤
      (A4_W g lam X + 2 * zeta j * (g : ℝ) * ((g : ℝ) ^ 3 * (lam : ℝ))) / (K : ℝ) ^ 2 + 1 := by
    rw [hlsdef]
    unfold lamB
    exact A4_ceil_max _ hanum
  clear_value F ls X
  -- `eq:lambda-pieces`
  have hw1 : (K : ℝ) ^ 2 * (ls : ℝ) ≤
      (1 / Real.sqrt 2 + 3 * zeta j + qP c₀ x0 j) * ((Khat x0 (j + 1) : ℕ) : ℝ) ^ 2 * (lam : ℝ) +
        (c₀ : ℝ) / 4 * ((Khat x0 (j + 1) : ℕ) : ℝ) ^ 2 *
          Real.logb 2 (2 * (lam0P x0 j : ℝ)) + (K : ℝ) ^ 2 := by
    rw [hKK]
    refine lam_prime_le c₀ x0 j K g lam (A4_W g lam X) (ls : ℝ) (by omega) (by omega) hgz ?_ hlsle
    unfold A4_W
    rw [hXdef]
  -- the internal widths and the evaluation term
  have hmul : (K : ℝ) ^ 2 * (ls : ℝ) ≤
      A4_W g lam X + 2 * zeta j * (g : ℝ) * ((g : ℝ) ^ 3 * (lam : ℝ)) + (K : ℝ) ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hlsle hKsq.le
    have he : (K : ℝ) ^ 2 *
        ((A4_W g lam X + 2 * zeta j * (g : ℝ) * ((g : ℝ) ^ 3 * (lam : ℝ))) / (K : ℝ) ^ 2 + 1)
        = A4_W g lam X + 2 * zeta j * (g : ℝ) * ((g : ℝ) ^ 3 * (lam : ℝ)) + (K : ℝ) ^ 2 := by
      field_simp
    linarith [h, he.le, he.ge]
  have hWb : A4_W g lam X + 2 * zeta j * (g : ℝ) * ((g : ℝ) ^ 3 * (lam : ℝ)) ≤
      3 / 2 * ((g : ℝ) ^ 4 * (lam : ℝ)) +
        (g : ℝ) ^ 4 / 4 * ((c₀ : ℝ) * Real.logb 2 (2 * (lam0P x0 j : ℝ))) := by
    unfold A4_W
    rw [hXdef]
    have hexpand : ((g : ℝ) ^ 4 / Real.sqrt 2 + (g : ℝ) ^ 3) * (lam : ℝ) +
        (g : ℝ) ^ 4 / 4 * (4 * qP c₀ x0 j * (lam : ℝ) +
          (c₀ : ℝ) * Real.logb 2 (2 * (lam0P x0 j : ℝ))) +
        2 * zeta j * (g : ℝ) * ((g : ℝ) ^ 3 * (lam : ℝ)) =
        1 / Real.sqrt 2 * ((g : ℝ) ^ 4 * (lam : ℝ)) + (g : ℝ) ^ 3 * (lam : ℝ) +
          qP c₀ x0 j * ((g : ℝ) ^ 4 * (lam : ℝ)) +
          (g : ℝ) ^ 4 / 4 * ((c₀ : ℝ) * Real.logb 2 (2 * (lam0P x0 j : ℝ))) +
          2 * zeta j * ((g : ℝ) ^ 4 * (lam : ℝ)) := by ring
    rw [hexpand]
    have e1 : 1 / Real.sqrt 2 * ((g : ℝ) ^ 4 * (lam : ℝ)) ≤ 3 / 4 * ((g : ℝ) ^ 4 * (lam : ℝ)) :=
      mul_le_mul_of_nonneg_right A4_inv_sqrt2 hg4l
    have e2 : (g : ℝ) ^ 3 * (lam : ℝ) ≤ 1 / 2 * ((g : ℝ) ^ 4 * (lam : ℝ)) := by
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ (g : ℝ) ^ 3 by positivity)
        (show (0 : ℝ) ≤ (lam : ℝ) by linarith)]
    have e3 : qP c₀ x0 j * ((g : ℝ) ^ 4 * (lam : ℝ)) ≤
        1 / 10000 * ((g : ℝ) ^ 4 * (lam : ℝ)) := mul_le_mul_of_nonneg_right hqs hg4l
    have e4 : 2 * zeta j * ((g : ℝ) ^ 4 * (lam : ℝ)) ≤
        1 / 16 * ((g : ℝ) ^ 4 * (lam : ℝ)) := by nlinarith
    linarith
  have hw2 : (ls : ℝ) / 2 + (g : ℝ) ^ 3 * (lam : ℝ) ≤
      2 / (K : ℝ) * ((Khat x0 (j + 1) : ℕ) : ℝ) ^ 2 * (lam : ℝ) +
        (c₀ : ℝ) * ((Khat x0 (j + 1) : ℕ) : ℝ) ^ 2 *
          Real.logb 2 ((Khat x0 (j + 1) : ℕ) : ℝ) + 1 := by
    rw [hKK]
    refine A4_w2_step (K : ℝ) (g : ℝ) (lam : ℝ) (ls : ℝ)
      (Real.logb 2 ((Khat x0 (j + 1) : ℕ) : ℝ)) (c₀ : ℝ)
      (Real.logb 2 (2 * (lam0P x0 j : ℝ)))
      (A4_W g lam X + 2 * zeta j * (g : ℝ) * ((g : ℝ) ^ 3 * (lam : ℝ)))
      hKR hKgR hlamR hc₀nn (by linarith [hlog2, hL0]) hlog2 hmul hWb
  -- `mfac_total`
  have hM := hC0 Chat hChat j lam ls hlam hls1 e he0 he1 hw1 hw2
  rw [hKs] at hM
  -- the factors of the count
  have hChat0 : (0 : ℝ) ≤ Chat := by linarith
  have hA1 : (1 : ℝ) ≤ (2 : ℝ) ^ (e * (K : ℝ) ^ 2 * (ls : ℝ)) * Mfac Chat K ls := by
    refine one_le_mul_of_one_le_of_one_le ?_ (A4_one_le_Mfac Chat hChat0 K ls hK2)
    refine Real.one_le_rpow (by norm_num) ?_
    have : (0 : ℝ) ≤ (ls : ℝ) := by linarith
    positivity
  have hFle : ((F ls : ℕ) : ℝ) ≤ (2 : ℝ) ^ (e * (K : ℝ) ^ 2 * (ls : ℝ)) * Mfac Chat K ls := by
    rw [hFdef]
    exact Nat.floor_le (by linarith)
  have hBle := A4_T_le g lam c₀ ls (by omega)
  have hB1 : (1 : ℝ) ≤ 128 * (g : ℝ) ^ 4 *
      (2 : ℝ) ^ ((ls : ℝ) / 2 + (g : ℝ) ^ 3 * (lam : ℝ) + (c₀ : ℝ) * (lam : ℝ)) := by
    exact A4_one_le_B g hgR _ (Real.one_le_rpow (by norm_num) (by positivity))
  have hN1 : (1 : ℝ) ≤ ((pd.n ^ Fintype.card (Grid.Rect g) : ℕ) : ℝ) := by
    have : 1 ≤ pd.n ^ Fintype.card (Grid.Rect g) := Nat.one_le_pow _ _ pd.one_le_n
    exact_mod_cast this
  refine le_trans (A4_nat_bound (pd.n ^ Fintype.card (Grid.Rect g)) (F ls)
    (gT ls g (lineT g lam c₀)) ((2 : ℝ) ^ (e * (K : ℝ) ^ 2 * (ls : ℝ)) * Mfac Chat K ls)
    (128 * (g : ℝ) ^ 4 * (2 : ℝ) ^ ((ls : ℝ) / 2 + (g : ℝ) ^ 3 * (lam : ℝ) + (c₀ : ℝ) * (lam : ℝ)))
    hN1 hFle hA1 hBle hB1) ?_
  refine le_trans ?_ hM
  -- the count of the piece choices and the two bridges
  have hZn : ((pd.n ^ Fintype.card (Grid.Rect g) : ℕ) : ℝ) ≤
      (2 : ℝ) ^ ((c₀ : ℝ) * Real.logb 2 (2 * (lam : ℝ)) * ((g : ℝ) ^ 4 / 4)) := by
    push_cast
    exact A4_card_pow c₀ lam pd.n (Fintype.card (Grid.Rect g)) ((g : ℝ) ^ 4 / 4) hlam pd.n_le
      Grid.card_rect_le
  have hbr : (c₀ : ℝ) * Real.logb 2 (2 * (lam : ℝ)) * ((g : ℝ) ^ 4 / 4) +
      ((ls : ℝ) / 2 + (g : ℝ) ^ 3 * (lam : ℝ) + (c₀ : ℝ) * (lam : ℝ)) ≤
      ((ls : ℝ) / 2 + (g : ℝ) ^ 3 * (lam : ℝ) + (c₀ : ℝ) * (lam0P x0 j : ℝ)) +
        qP c₀ x0 j * (g : ℝ) ^ 4 * (lam : ℝ) +
        (c₀ : ℝ) * (g : ℝ) ^ 4 / 4 * Real.logb 2 (2 * (lam0P x0 j : ℝ)) := by
    have hb2 := A4_bridge_c0 c₀ x0 j hx hc₀Z
    rw [hKK] at hb2
    have hl0nn : (0 : ℝ) ≤ (c₀ : ℝ) * (lam0P x0 j : ℝ) := by positivity
    have := A4_bridge_sum c₀ x0 j lam ((g : ℝ) ^ 4) hx hlam (by positivity) hb2
    linarith
  rw [hK'sq, A4_rpow_two (show (0 : ℝ) < 2 * (lam0P x0 j : ℝ) by
    linarith [A4_lam0_pos x0 j])]
  refine A4_prod_step (by linarith) (by positivity) (by positivity) ?_ ?_ ?_ (by positivity)
  · -- the three exponent factors
    rw [← Real.rpow_add (show (0 : ℝ) < 2 by norm_num),
      ← Real.rpow_add (show (0 : ℝ) < 2 by norm_num)]
    calc ((pd.n ^ Fintype.card (Grid.Rect g) : ℕ) : ℝ) *
          (2 : ℝ) ^ ((ls : ℝ) / 2 + (g : ℝ) ^ 3 * (lam : ℝ) + (c₀ : ℝ) * (lam : ℝ))
        ≤ (2 : ℝ) ^ ((c₀ : ℝ) * Real.logb 2 (2 * (lam : ℝ)) * ((g : ℝ) ^ 4 / 4)) *
            (2 : ℝ) ^ ((ls : ℝ) / 2 + (g : ℝ) ^ 3 * (lam : ℝ) + (c₀ : ℝ) * (lam : ℝ)) :=
          mul_le_mul_of_nonneg_right hZn (by positivity)
      _ = (2 : ℝ) ^ ((c₀ : ℝ) * Real.logb 2 (2 * (lam : ℝ)) * ((g : ℝ) ^ 4 / 4) +
            ((ls : ℝ) / 2 + (g : ℝ) ^ 3 * (lam : ℝ) + (c₀ : ℝ) * (lam : ℝ))) := by
          rw [← Real.rpow_add (show (0 : ℝ) < 2 by norm_num)]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hbr])
  · -- the bookkeeping factor
    exact A4_book g lam hgbigR hlamR
  · -- the maps `π`
    exact one_le_pow₀ (by linarith)

end RingCSP.LastA
