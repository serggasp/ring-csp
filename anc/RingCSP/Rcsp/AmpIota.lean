module

public import RingCSP.Rcsp.SqrtDecomp
public import RingCSP.Rcsp.SqrtWidths
public import RingCSP.Rcsp.GroupSolveS
public import RingCSP.Rcsp.GridSplit
public import RingCSP.Rcsp.GridInner

@[expose] public section

namespace RingCSP.Rcsp.Grid

theorem cost_ZC_iota {c₀ DP lam g : ℕ} {d : Sym2 (Cell g) → ℕ}
    (hd : ∀ e : Sym2 (Cell g), ¬ e.IsDiag → 0 < d e) (hdle : ∀ E, ¬ E.IsDiag → d E ≤ 2 ^ lam)
    (hlam : 1 ≤ lam) (pd : PiecesData c₀ DP lam) (ι : Rect g → Fin pd.n) (K : ℕ) (hK : 2 ≤ K)
    (hKg : K ≤ g) {e D ζ : ℝ} (hA : AchievableS K e D) (hζ0 : 0 < ζ) (hζ1 : ζ ≤ 1)
    (hG2 : 2 * (g : ℝ) * K * Real.exp (-(ζ ^ 2 * g / (4 * K))) < 1) :
    OCost (ZC hd (fun q => pd.A (ι q)))
      (costS K e D (lamC (Wamp g lam DP) (Pamp g lam) g K ζ)
        (tC (Wamp g lam DP) (Pamp g lam) g K ζ (lineT g lam c₀))) := by
  have hg2 : 2 ≤ g := le_trans hK hKg
  have hgR : (0 : ℝ) < g := by exact_mod_cast (show 0 < g by omega)
  have hlamR : (1 : ℝ) ≤ lam := by exact_mod_cast hlam
  set G := expGI hd (oS pd ι) (rS d pd ι) (LfS d pd ι) (RfS d pd ι) with hGdef
  set M := G.merge (rowMap (oS pd ι)) with hMdef
  have hc : Fintype.card M.ι = g := Fintype.card_fin g
  have hZ : OVal.Eq G.Z (ZC hd (fun q => pd.A (ι q))) :=
    Z_expGI hd (oS pd ι) (rS d pd ι) (LfS d pd ι) (RfS d pd ι) (fun q => pd.A (ι q))
      (decomp_oS pd ι hdle)
  have hMZ : OVal.Eq M.Z G.Z := RingCSP.Rcsp.GI.Z_merge _ _
  have hEq : OVal.Eq M.Z (ZC hd (fun q => pd.A (ι q))) := by
    intro R _ env
    exact (hMZ R env).trans (hZ R env)
  have hr1 : ∀ q, 1 ≤ rS d pd ι q := fun q => one_le_rS pd ι hd q
  have hr4 : ∀ q, rS d pd ι q ≤ 4 ^ lam := fun q => rS_le pd ι hdle q
  have hLb : ∀ q a b ℓ, |LfS d pd ι q a b ℓ| ≤ 2 ^ (2 ^ (c₀ * lam)) :=
    fun q a b ℓ => abs_LfS_le pd ι q a b ℓ
  have hRb : ∀ q a b ℓ, |RfS d pd ι q a b ℓ| ≤ 2 ^ (2 ^ (c₀ * lam)) :=
    fun q a b ℓ => abs_RfS_le pd ι q a b ℓ
  have hFI : G.FCost (3 * 2 ^ (c₀ * lam) + 7) :=
    FCost_expGI hd (oS pd ι) (rS d pd ι) (LfS d pd ι) (RfS d pd ι) hLb hRb
  have hF : M.FCost (lineT g lam c₀) := fun A z => by
    have h1 := card_lineInner_le hd (oS pd ι) (rS d pd ι) (LfS d pd ι) (RfS d pd ι) hdle A
    refine (RingCSP.Rcsp.GI.cost_merge_F G (rowMap (oS pd ι)) hFI A z).mono ?_
    unfold lineT
    refine Nat.add_le_add_right ?_ 1
    refine Nat.mul_le_mul h1 ?_
    refine Nat.add_le_add_right ?_ 2
    refine Nat.mul_le_mul ?_ (le_of_eq (by ring))
    convert card_lineClass_le (oS pd ι) A
    rfl
  have hcardM : ∀ a b : M.ι, a ≠ b → 1 ≤ Fintype.card (M.D s(a, b)) := fun a b hab =>
    one_le_card_lineD hd (oS pd ι) (rS d pd ι) (LfS d pd ι) (RfS d pd ι) hr1 a b hab
  have hg : 2 ≤ Fintype.card M.ι := by rw [hc]; exact hg2
  have hP0 : 0 < Pamp g lam :=
    by unfold Pamp; exact mul_pos (mul_pos (by norm_num) (pow_pos hgR 3)) (by linarith)
  have hR : ∀ a b : M.ι, a ≠ b →
      Real.logb 2 (Fintype.card (M.D s(a, b))) ≤ Pamp g lam / (Fintype.card M.ι : ℝ) := by
    intro a b hab
    rw [hc]
    have h1 := logb_card_lineD_le_two hd (oS pd ι) (rS d pd ι) (LfS d pd ι) (RfS d pd ι)
      hdle hr1 hr4 a b hab
    refine h1.trans ?_
    unfold Pamp
    rw [le_div_iff₀ hgR]
    exact le_of_eq (by ring)
  have hP : ∀ a, ∑ b ∈ Finset.univ.erase a, Real.logb 2 (Fintype.card (M.D s(a, b)))
      ≤ Pamp g lam := by
    intro a
    refine (sum_logb_card_lineD_le hd (oS pd ι) (rS d pd ι) (LfS d pd ι) (RfS d pd ι)
      hdle hr1 hr4 a).trans ?_
    unfold Pamp
    have h3 : (0 : ℝ) ≤ (g : ℝ) ^ 3 * lam := by positivity
    linarith
  have hW : ∑ a, ∑ b ∈ Finset.univ.erase a, Real.logb 2 (Fintype.card (M.D s(a, b)))
      ≤ Wamp g lam DP := by
    refine (sum_sum_logb_card_lineD_le hd (oS pd ι) (rS d pd ι) (LfS d pd ι) (RfS d pd ι)
      hdle hr1).trans ?_
    have hS := sum_logb_rS_le pd ι hd hdle
    have hcard := card_rect_le (g := g)
    have hlam0 : (0 : ℝ) ≤ lam := Nat.cast_nonneg lam
    have hDP : (0 : ℝ) ≤ DP := Nat.cast_nonneg DP
    have hphi : 0 ≤ phi lam := mul_nonneg (Real.sqrt_nonneg _)
      (Real.logb_nonneg (by norm_num) (by linarith))
    have hSnn : 0 ≤ Real.sqrt 2 * lam + DP * phi lam / 2 := by
      have := Real.sqrt_nonneg 2
      have := mul_nonneg hDP hphi
      nlinarith
    have hcS : (Fintype.card (Rect g) : ℝ) * (Real.sqrt 2 * lam + DP * phi lam / 2)
        ≤ (g : ℝ) ^ 4 / 4 * (Real.sqrt 2 * lam + DP * phi lam / 2) :=
      mul_le_mul_of_nonneg_right hcard hSnn
    have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hs0 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    have hinv : (g : ℝ) ^ 4 / Real.sqrt 2 = (g : ℝ) ^ 4 / 2 * Real.sqrt 2 := by
      rw [div_eq_iff hs0.ne']
      nlinarith [hs2]
    unfold Wamp
    rw [hinv]
    nlinarith [hS, hcS]
  have hG2' : 2 * (Fintype.card M.ι : ℝ) * K *
      Real.exp (-(ζ ^ 2 * Fintype.card M.ι / (4 * K))) < 1 := by
    rw [hc]; exact hG2
  have key := cost_Z_chernoff M K hK hA (lineT g lam c₀) hF hcardM hg
    (Wamp g lam DP) (Pamp g lam) ζ hP0 hR hP hW hζ0 hζ1 hG2'
  rw [hc] at key
  exact OCost.congr key hEq

end RingCSP.Rcsp.Grid
