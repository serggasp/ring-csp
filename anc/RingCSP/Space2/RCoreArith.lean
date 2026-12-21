module

public import RingCSP.Space2.RDefs
public import RingCSP.WR.ArithCore

@[expose] public section

namespace RingCSP.Space2

section

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecWRate RingCSPSpecSpace RingCSPSpecSpace2 RingCSP.Space Finset
open RingCSP.WR Groundwork Groundwork.Prog PaddedDescent.F VariableBound VariableBound.Net
open ClauseBound.ParityChecks (LD Vof)
open PaddedDescent.F.Mark (qv WfL occ)

/-- Polynomially bounded in `n + ν + 1`. -/
private def W5_PB (f : ℕ → ℕ → ℕ) : Prop := ∃ A e : ℕ, ∀ n ν, f n ν ≤ A * (n + ν + 1) ^ e

private lemma W5_PB.const (c : ℕ) : W5_PB fun _ _ => c := ⟨c, 0, fun _ _ => by simp⟩

private lemma W5_PB.n : W5_PB fun n _ => n := ⟨1, 1, fun n ν => by simp; omega⟩

private lemma W5_PB.ν : W5_PB fun _ ν => ν := ⟨1, 1, fun n ν => by simp; omega⟩

private lemma W5_PB.mono {f g : ℕ → ℕ → ℕ} (hg : W5_PB g) (h : ∀ n ν, f n ν ≤ g n ν) :
    W5_PB f := by
  obtain ⟨A, e, hA⟩ := hg
  exact ⟨A, e, fun n ν => (h n ν).trans (hA n ν)⟩

private lemma W5_PB.add {f g : ℕ → ℕ → ℕ} (hf : W5_PB f) (hg : W5_PB g) :
    W5_PB fun n ν => f n ν + g n ν := by
  obtain ⟨A, e, hA⟩ := hf
  obtain ⟨B, e', hB⟩ := hg
  refine ⟨A + B, e + e', fun n ν => ?_⟩
  have h1 : (n + ν + 1) ^ e ≤ (n + ν + 1) ^ (e + e') := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : (n + ν + 1) ^ e' ≤ (n + ν + 1) ^ (e + e') := Nat.pow_le_pow_right (by omega) (by omega)
  have := hA n ν
  have := hB n ν
  have := Nat.mul_le_mul_left A h1
  have := Nat.mul_le_mul_left B h2
  show f n ν + g n ν ≤ _
  rw [add_mul]
  omega

private lemma W5_PB.mul {f g : ℕ → ℕ → ℕ} (hf : W5_PB f) (hg : W5_PB g) :
    W5_PB fun n ν => f n ν * g n ν := by
  obtain ⟨A, e, hA⟩ := hf
  obtain ⟨B, e', hB⟩ := hg
  refine ⟨A * B, e + e', fun n ν => ?_⟩
  calc f n ν * g n ν ≤ (A * (n + ν + 1) ^ e) * (B * (n + ν + 1) ^ e') :=
        Nat.mul_le_mul (hA n ν) (hB n ν)
    _ = A * B * (n + ν + 1) ^ (e + e') := by rw [pow_add]; ring

private lemma W5_PB.pow {f : ℕ → ℕ → ℕ} (hf : W5_PB f) (d : ℕ) :
    W5_PB fun n ν => f n ν ^ d := by
  induction d with
  | zero => simpa using W5_PB.const 1
  | succ d ih => simpa [pow_succ] using ih.mul hf

private lemma W5_two_pow_log (m : ℕ) : 2 ^ Nat.log 2 m ≤ m + 1 := by
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h; simp
  · exact (Nat.pow_log_le_self 2 h.ne').trans (Nat.le_succ m)

private lemma W5_clog_le (m : ℕ) : Nat.clog 2 m ≤ m :=
  Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le

private lemma W5_pow_max (a b : ℕ) : 2 ^ max a b ≤ 2 ^ a + 2 ^ b := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]; have : 0 < 2 ^ a := by positivity
    omega
  · rw [max_eq_left h]; have : 0 < 2 ^ b := by positivity
    omega

private lemma W5_PB_gW : W5_PB fun n _ => gW n := by
  refine (W5_PB.add (W5_PB.const 3) W5_PB.n).mono fun n _ => ?_
  unfold gW
  have h1 : 2 ^ (Nat.log 2 n / 3) ≤ 2 ^ Nat.log 2 n := Nat.pow_le_pow_right (by norm_num) (by omega)
  have := W5_two_pow_log n
  rcases le_total 2 (2 ^ (Nat.log 2 n / 3)) with h | h
  · rw [max_eq_right h]; omega
  · rw [max_eq_left h]; omega

private lemma W5_PB_Δ (k : ℕ) : W5_PB fun n _ => ΔW k n := by
  have hs : W5_PB fun n _ => 2 ^ (4 * sW k n) := by
    refine (W5_PB.add (W5_PB.const (2 ^ (4 * UniformInK.s0U k)))
      (W5_PB.mul (W5_PB.const 4) ((W5_PB.add (W5_PB.const 2) W5_PB.n).pow 2))).mono fun n _ => ?_
    unfold sW
    rw [← Nat.mul_max_mul_left]
    refine (W5_pow_max _ _).trans (Nat.add_le_add_left ?_ _)
    have h1 : 4 * ((Nat.log 2 (Nat.log 2 n) + 1) / 2) ≤ 2 * (Nat.log 2 (Nat.log 2 n) + 1) := by
      omega
    have h2 : 2 ^ (2 * (Nat.log 2 (Nat.log 2 n) + 1)) = 4 * (2 ^ Nat.log 2 (Nat.log 2 n)) ^ 2 := by
      rw [show 2 * (Nat.log 2 (Nat.log 2 n) + 1) = Nat.log 2 (Nat.log 2 n) * 2 + 2 by ring,
        pow_add, pow_mul]; ring
    have h3 : 2 ^ Nat.log 2 (Nat.log 2 n) ≤ 2 + n := by
      have := W5_two_pow_log (Nat.log 2 n)
      have := Nat.log_le_self 2 n
      omega
    calc 2 ^ (4 * ((Nat.log 2 (Nat.log 2 n) + 1) / 2))
        ≤ 2 ^ (2 * (Nat.log 2 (Nat.log 2 n) + 1)) := Nat.pow_le_pow_right (by norm_num) h1
      _ ≤ 4 * (2 + n) ^ 2 := by rw [h2]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h3 2)
  refine (W5_PB.mul ((W5_PB.mul (W5_PB.const (2 ^ 17)) hs).pow (2 * k))
    (W5_PB.add (W5_PB.const 1) W5_PB.n)).mono fun n _ => ?_
  unfold ΔW UniformInK.betaU
  refine Nat.mul_le_mul (le_of_eq ?_) ?_
  · rw [← pow_add, ← pow_mul]; congr 1; ring
  · have := Nat.log_le_self 2 n; omega

private lemma W5_step0 (B X Y Q : ℝ) (hB : 1 ≤ B) (hQ : 1 ≤ Q) (hY : 0 ≤ Y)
    (h : X ≤ Q * Y ^ 2) : B * (X + 1) ≤ Q * (B * (Y + 1)) ^ 2 := by
  have h1 : X + 1 ≤ Q * (Y + 1) ^ 2 := by nlinarith
  have h2 : B * (X + 1) ≤ B * (Q * (Y + 1) ^ 2) := mul_le_mul_of_nonneg_left h1 (by linarith)
  have h3 : 0 ≤ Q * (Y + 1) ^ 2 := by positivity
  have h4 : B * (Q * (Y + 1) ^ 2) ≤ B * (B * (Q * (Y + 1) ^ 2)) :=
    le_mul_of_one_le_left (mul_nonneg (by linarith) h3) hB
  calc B * (X + 1) ≤ B * (B * (Q * (Y + 1) ^ 2)) := h2.trans h4
    _ = Q * (B * (Y + 1)) ^ 2 := by ring

private lemma W5_step (A X Y Q : ℝ) (hA : 1 ≤ A) (hQ : 1 ≤ Q) (hY : 0 ≤ Y)
    (h : X ≤ Q * Y ^ 2) : A * (X + 1) + 1 ≤ Q * (A * (Y + 1) + 1) ^ 2 := by
  have h1 := W5_step0 A X Y Q hA hQ hY h
  have h2 : 0 ≤ A * (Y + 1) := by nlinarith
  nlinarith

private lemma W5_prof (c₀ : ℝ) (a d k n Δ ν : ℕ) :
    rprofCost c₀ a d k n Δ ν ≤
      (((a * (UW k n Δ ν + gW n ^ 2 + 1) ^ d : ℕ) : ℝ) + 4) * profCost c₀ k n Δ ν ^ 2 := by
  have hv : 0 < nValW n Δ := by
    unfold nValW gW
    exact Nat.mul_pos (lt_of_lt_of_le (by norm_num) (le_max_left _ _)) (by positivity)
  have hv' : nodeCost k n Δ ν + 1 ≤ nValW n Δ * (nodeCost k n Δ ν + 1) := Nat.le_mul_of_pos_left _ hv
  have hvR : ((nodeCost k n Δ ν : ℕ) : ℝ) + 1 ≤ ((nValW n Δ * (nodeCost k n Δ ν + 1) : ℕ) : ℝ) := by
    exact_mod_cast hv'
  unfold rprofCost profCost
  have hR0 : (0 : ℝ) ≤ (2 : ℝ) ^ (c₀ * RingCSP.Group2.rate ((UW k n Δ ν + gW n ^ 2 : ℕ) : ℝ)
    ((PW n Δ + gW n : ℕ) : ℝ)) := by positivity
  generalize (2 : ℝ) ^ (c₀ * RingCSP.Group2.rate ((UW k n Δ ν + gW n ^ 2 : ℕ) : ℝ)
    ((PW n Δ + gW n : ℕ) : ℝ)) = R at hR0 ⊢
  have hP : (0 : ℝ) ≤ a * (((UW k n Δ ν + gW n ^ 2 : ℕ) : ℝ) + 1) ^ d := by positivity
  have hvR1 : (1 : ℝ) ≤ (nValW n Δ : ℝ) := by exact_mod_cast hv
  push_cast at hvR hP ⊢
  generalize (a : ℝ) * ((UW k n Δ ν : ℝ) + (gW n : ℝ) ^ 2 + 1) ^ d = P at hP ⊢
  have hC : (0 : ℝ) ≤ (nodeCost k n Δ ν : ℝ) := Nat.cast_nonneg _
  generalize ((nodeCost k n Δ ν : ℕ) : ℝ) = C at hvR hC ⊢
  generalize ((nValW n Δ : ℕ) : ℝ) = V at hvR hvR1 ⊢
  set F := V * (C + 1) + 1 + R + 2 * V + 2 with hF
  have hF1 : 1 ≤ F := by nlinarith
  have hFR : R ≤ F := by nlinarith
  have hFC : 2 * C + 4 ≤ 2 * F := by nlinarith
  have e1 : R * (2 * C + 4) ≤ F * (2 * F) := mul_le_mul hFR hFC (by linarith) (by linarith)
  have hF2 : 1 ≤ F ^ 2 := one_le_pow₀ hF1
  have hPF : P ≤ P * F ^ 2 := le_mul_of_one_le_right hP hF2
  nlinarith

private lemma W5_wr_split (c : ℝ) (n ν : ℕ) :
    wrBound (2 * c + 1) n ν = wrBound 1 n ν * wrBound c n ν ^ 2 := by
  unfold wrBound
  set E := ((n : ℝ) + ν) * Real.logb 2 (Real.logb 2 ((n : ℝ) + 4)) /
    Real.sqrt (Real.logb 2 ((n : ℝ) + 4))
  have e : ∀ c' : ℝ, c' * ((n : ℝ) + ν) * Real.logb 2 (Real.logb 2 ((n : ℝ) + 4)) /
      Real.sqrt (Real.logb 2 ((n : ℝ) + 4)) = c' * E := fun c' => by rw [mul_assoc, mul_div_assoc]
  rw [e, e, e, sq, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
  congr 1; ring

private lemma W5_n4 (n : ℕ) (hn : 4 ≤ n) : n + 4 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ m hm ih => rw [pow_succ]; omega

private lemma W5_sqrt_le_wr (n ν : ℕ) (hn : 4 ≤ n) :
    (2 : ℝ) ^ Real.sqrt ((n : ℝ) + ν) ≤ wrBound 1 n ν := by
  unfold wrBound
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hN4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hν0 : (0 : ℝ) ≤ ν := Nat.cast_nonneg _
  set x : ℝ := (n : ℝ) + ν with hx
  set lam := Real.logb 2 ((n : ℝ) + 4) with hlam
  have hlam2 : 2 ≤ lam := by
    rw [hlam, Real.le_logb_iff_rpow_le one_lt_two (by linarith)]; norm_num
  have hlamx : lam ≤ x := by
    have h := W5_n4 n hn
    have hR : ((n : ℝ) + 4) ≤ (2 : ℝ) ^ (n : ℝ) := by
      rw [Real.rpow_natCast]; exact_mod_cast h
    have : lam ≤ n := by
      rw [hlam, Real.logb_le_iff_le_rpow one_lt_two (by linarith)]; exact hR
    linarith
  have hμ : 1 ≤ Real.logb 2 lam := by
    rw [Real.le_logb_iff_rpow_le one_lt_two (by linarith)]; norm_num; linarith
  have hsl : 0 < Real.sqrt lam := Real.sqrt_pos.mpr (by linarith)
  have hx0 : 0 < x := by linarith
  have hsx : Real.sqrt lam ≤ Real.sqrt x := Real.sqrt_le_sqrt hlamx
  rw [one_mul, le_div_iff₀ hsl]
  calc Real.sqrt x * Real.sqrt lam ≤ Real.sqrt x * Real.sqrt x :=
        mul_le_mul_of_nonneg_left hsx (Real.sqrt_nonneg _)
    _ = x := Real.mul_self_sqrt hx0.le
    _ ≤ x * Real.logb 2 lam := le_mul_of_one_le_right hx0.le hμ

private lemma W5_growth (a' d' : ℕ) : ∃ n₀ : ℕ, 4 ≤ n₀ ∧ ∀ n ν : ℕ, n₀ ≤ n →
    (a' : ℝ) * ((n : ℝ) + ν + 1) ^ d' ≤ wrBound 1 n ν := by
  have hb : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  have hK : (0 : ℝ) < (a' : ℝ) * 2 ^ d' + 1 := by positivity
  have h := (isLittleO_pow_exp_pos_mul_atTop (2 * d') hb).bound (inv_pos.mpr hK)
  obtain ⟨Y₀, hY⟩ := Filter.eventually_atTop.mp h
  set Z := max Y₀ 1
  refine ⟨max 4 (⌈Z⌉₊ ^ 2), le_max_left _ _, fun n ν hn => ?_⟩
  have hn4 : 4 ≤ n := le_of_max_le_left hn
  refine le_trans ?_ (W5_sqrt_le_wr n ν hn4)
  have hν0 : (0 : ℝ) ≤ ν := Nat.cast_nonneg _
  set x : ℝ := (n : ℝ) + ν with hx
  set y := Real.sqrt x with hy
  have hx0 : 0 ≤ x := by positivity
  have hyy : y ^ 2 = x := Real.sq_sqrt hx0
  have hZy : Z ≤ y := by
    have h1 : ((⌈Z⌉₊ ^ 2 : ℕ) : ℝ) ≤ x := by
      have : ((⌈Z⌉₊ ^ 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast le_of_max_le_right hn
      linarith
    push_cast at h1
    have h2 : (⌈Z⌉₊ : ℝ) ≤ y := by
      rw [hy]; exact Real.le_sqrt_of_sq_le h1
    exact (Nat.le_ceil Z).trans h2
  have hy1 : 1 ≤ y := (le_max_right _ _).trans hZy
  have hY' := hY y ((le_max_left _ _).trans hZy)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity)] at hY'
  have e2 : (2 : ℝ) ^ y = Real.exp (Real.log 2 * y) := by
    rw [Real.rpow_def_of_pos two_pos]
  rw [e2]
  have h3 : x + 1 ≤ 2 * y ^ 2 := by nlinarith
  have h4 : (x + 1) ^ d' ≤ 2 ^ d' * y ^ (2 * d') := by
    rw [pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by linarith) h3 d'
  set G := Real.exp (Real.log 2 * y)
  have hG : 0 ≤ G := (Real.exp_pos _).le
  calc (a' : ℝ) * (x + 1) ^ d' ≤ a' * (2 ^ d' * y ^ (2 * d')) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = ((a' : ℝ) * 2 ^ d') * y ^ (2 * d') := by ring
    _ ≤ ((a' : ℝ) * 2 ^ d' + 1) * (((a' : ℝ) * 2 ^ d' + 1)⁻¹ * G) :=
        mul_le_mul (by linarith) hY' (by positivity) hK.le
    _ = G := by rw [← mul_assoc, mul_inv_cancel₀ hK.ne', one_mul]

private lemma W5_regs (k a d : ℕ) : ∃ a' d' : ℕ, ∀ n ν : ℕ,
    a * (UW k n (ΔW k n) ν + gW n ^ 2 + 1) ^ d + 9 ≤ a' * (n + ν + 1) ^ d' := by
  have hΔ := W5_PB_Δ k
  have hg := W5_PB_gW
  have hLD : W5_PB fun n _ => LD (ΔW k n) :=
    (W5_PB.mul (W5_PB.const 2) hΔ).mono fun n _ => W5_clog_le _
  have hcl : W5_PB fun n _ => Nat.clog 2 (96 * ΔW k n * LD (ΔW k n)) :=
    (W5_PB.mul (W5_PB.mul (W5_PB.const 96) hΔ) hLD).mono fun n _ => W5_clog_le _
  have hUW : W5_PB fun n ν => UW k n (ΔW k n) ν := by
    unfold UW
    exact W5_PB.add (W5_PB.add (W5_PB.mul (W5_PB.const (6 * k)) (W5_PB.n.add hLD))
      (W5_PB.mul (W5_PB.mul (W5_PB.const (2 * k))
        ((W5_PB.mul (W5_PB.const 13) W5_PB.n).add W5_PB.ν)) hcl))
      (W5_PB.mul (W5_PB.const 2) (hg.pow 2))
  obtain ⟨A, e, h⟩ := W5_PB.add (W5_PB.mul (W5_PB.const a)
    (((hUW.add (hg.pow 2)).add (W5_PB.const 1)).pow d)) (W5_PB.const 9)
  exact ⟨A, e, h⟩

theorem arith_rcore (k : ℕ) (hk : 2 ≤ k) (c₀ : ℝ) (hc₀ : 0 < c₀) (a d : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ν : ℕ, n₀ ≤ n → 1 ≤ ν →
      29 * LD (ΔW k n) + 19 ≤ n ∧ rcoreCost c₀ a d k n ν ≤ wrBound c n ν := by
  obtain ⟨c₁, hc₁, n₁, hcore⟩ := arith_core k hk c₀ hc₀
  obtain ⟨a', d', hreg⟩ := W5_regs k a d
  obtain ⟨n₂, -, hg⟩ := W5_growth a' d'
  refine ⟨2 * c₁ + 1, by positivity, max n₁ n₂, fun n ν hn hν => ?_⟩
  obtain ⟨h1, h2⟩ := hcore n ν (le_of_max_le_left hn) hν
  refine ⟨h1, ?_⟩
  set Q : ℝ := ((a * (UW k n (ΔW k n) ν + gW n ^ 2 + 1) ^ d : ℕ) : ℝ) + 4 with hQdef
  have hQ1 : 1 ≤ Q := by
    rw [hQdef]
    have := Nat.cast_nonneg (α := ℝ) (a * (UW k n (ΔW k n) ν + gW n ^ 2 + 1) ^ d)
    linarith
  have hQ : Q ≤ wrBound 1 n ν := by
    have hr : ((a * (UW k n (ΔW k n) ν + gW n ^ 2 + 1) ^ d + 9 : ℕ) : ℝ) ≤
        ((a' * (n + ν + 1) ^ d' : ℕ) : ℝ) := by exact_mod_cast hreg n ν
    have := hg n ν (le_of_max_le_right hn)
    push_cast at hr this
    rw [hQdef]; push_cast
    linarith
  have hnPr : (1 : ℝ) ≤ (nPrW n (ΔW k n) : ℝ) := by
    have : 0 < nPrW n (ΔW k n) := by unfold nPrW; positivity
    exact_mod_cast this
  have hprof0 : 0 ≤ profCost c₀ k n (ΔW k n) ν := by unfold profCost; positivity
  have hsp0 : 0 ≤ sparseCost c₀ k n (ΔW k n) ν := by unfold sparseCost; positivity
  have hsp : rsparseCost c₀ a d k n (ΔW k n) ν ≤ Q * sparseCost c₀ k n (ΔW k n) ν ^ 2 := by
    unfold rsparseCost sparseCost
    exact W5_step _ _ _ _ hnPr hQ1 hprof0 (W5_prof c₀ a d k n (ΔW k n) ν)
  have hrc : rcoreCost c₀ a d k n ν ≤ Q * coreCost c₀ k n ν ^ 2 := by
    unfold rcoreCost coreCost
    have hB : (1 : ℝ) ≤ (2 : ℝ) ^ (k * n / (Nat.log 2 n + 1)) := one_le_pow₀ (by norm_num)
    have hA : (1 : ℝ) ≤ (2 : ℝ) ^ (n / 2 ^ sW k n + 1) := one_le_pow₀ (by norm_num)
    have hY : 0 ≤ (2 : ℝ) ^ (k * n / (Nat.log 2 n + 1)) * (sparseCost c₀ k n (ΔW k n) ν + 1) := by
      positivity
    exact W5_step _ _ _ _ hA hQ1 hY (W5_step0 _ _ _ _ hB hQ1 hsp0 hsp)
  have hc0 : 0 ≤ coreCost c₀ k n ν := by unfold coreCost; positivity
  have hw0 : 0 ≤ wrBound 1 n ν := by unfold wrBound; positivity
  rw [W5_wr_split]
  calc rcoreCost c₀ a d k n ν ≤ Q * coreCost c₀ k n ν ^ 2 := hrc
    _ ≤ wrBound 1 n ν * wrBound c₁ n ν ^ 2 :=
      mul_le_mul hQ (pow_le_pow_left₀ hc0 h2 2) (by positivity) hw0

theorem rcore_regs_poly (k a d : ℕ) : ∃ a' d' : ℕ, ∀ n ν : ℕ,
    a * (UW k n (ΔW k n) ν + gW n ^ 2 + 1) ^ d + 9 ≤ a' * (n + ν + 1) ^ d' := by
  exact W5_regs k a d

end

end RingCSP.Space2
