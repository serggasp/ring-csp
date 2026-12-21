module

public import RingCSP.Rcsp.PiecesDefs
public import RingCSP.Rcsp.PcN2Newton
public import RingCSP.Rcsp.PcN1Homog

@[expose] public section

namespace RingCSP.Rcsp.Pc

open MvPolynomial

section PcC1OdeGeneric

open PowerSeries Finset.HasAntidiagonal

variable {R : Type*} [CommRing R]

private noncomputable def PcC1Ode_W : PowerSeries R := PowerSeries.mk fun n => (-1 : R) ^ n

private lemma PcC1Ode_W_mul : (1 + PowerSeries.X) * (PcC1Ode_W : PowerSeries R) = 1 := by
  ext n
  rcases n with _ | n
  · simp [PcC1Ode_W]
  · rw [add_mul, one_mul, map_add, PowerSeries.coeff_succ_X_mul]
    simp [PcC1Ode_W, pow_succ, PowerSeries.coeff_one]

private lemma PcC1Ode_coeff_onePlusX_pow (m k : ℕ) :
    PowerSeries.coeff k ((1 + PowerSeries.X : PowerSeries R) ^ m) = (m.choose k : R) := by
  induction m generalizing k with
  | zero => cases k <;> simp [PowerSeries.coeff_one]
  | succ m ih =>
    rw [pow_succ, mul_add, mul_one, map_add, ih]
    cases k with
    | zero => simp
    | succ k =>
      rw [mul_comm, PowerSeries.coeff_succ_X_mul, ih, Nat.choose_succ_succ]
      push_cast; ring

private noncomputable def PcC1Ode_S (p : ℕ) : PowerSeries R :=
  PowerSeries.mk fun q => (-1 : R) ^ q * ((p + q - 1).choose q : R)

private lemma PcC1Ode_S_zero : (PcC1Ode_S 0 : PowerSeries R) = 1 := by
  ext q
  rcases q with _ | q
  · simp [PcC1Ode_S]
  · simp [PcC1Ode_S, PowerSeries.coeff_one]

private lemma PcC1Ode_S_succ (p : ℕ) :
    (1 + PowerSeries.X) * (PcC1Ode_S (p + 1) : PowerSeries R) = PcC1Ode_S p := by
  ext q
  rcases q with _ | q
  · simp [PcC1Ode_S]
  · rw [add_mul, one_mul, map_add, PowerSeries.coeff_succ_X_mul]
    simp only [PcC1Ode_S, PowerSeries.coeff_mk]
    have h1 : p + 1 + (q + 1) - 1 = (p + q) + 1 := by omega
    have h2 : p + 1 + q - 1 = p + q := by omega
    have h3 : p + (q + 1) - 1 = p + q := by omega
    rw [h1, h2, h3, Nat.choose_succ_succ]
    push_cast; ring

private lemma PcC1Ode_W_pow (p : ℕ) : (PcC1Ode_W : PowerSeries R) ^ p = PcC1Ode_S p := by
  induction p with
  | zero => rw [pow_zero, PcC1Ode_S_zero]
  | succ p ih =>
    rw [pow_succ, ih, ← PcC1Ode_S_succ p, mul_comm, ← mul_assoc, mul_comm _ (1 + PowerSeries.X),
      PcC1Ode_W_mul, one_mul]

private lemma PcC1Ode_coeff_W_pow (p q : ℕ) :
    PowerSeries.coeff q ((PcC1Ode_W : PowerSeries R) ^ p) =
      (-1 : R) ^ q * ((p + q - 1).choose q : R) := by
  rw [PcC1Ode_W_pow, PcC1Ode_S, PowerSeries.coeff_mk]

private lemma PcC1Ode_dW :
    d⁄dX (PcC1Ode_W : PowerSeries R) = -(PcC1Ode_W ^ 2) := by
  have h := congrArg (d⁄dX) (PcC1Ode_W_mul (R := R))
  rw [Derivation.leibniz, map_add, derivative_X, Derivation.map_one_eq_zero, zero_add,
    smul_eq_mul, smul_eq_mul, mul_one] at h
  have h2 : PcC1Ode_W * (PcC1Ode_W + (1 + PowerSeries.X) * d⁄dX (PcC1Ode_W : PowerSeries R)) = 0 := by
    rw [add_comm] at h; rw [h, mul_zero]
  rw [mul_add, ← mul_assoc, mul_comm PcC1Ode_W (1 + PowerSeries.X), PcC1Ode_W_mul, one_mul] at h2
  linear_combination h2

private lemma PcC1Ode_trunc_sq {M : Type*} [AddCommMonoid M] (K : ℕ) (f : ℕ → ℕ → M)
    (hf : ∀ a b, K < a + b → f a b = 0) :
    ∑ a ∈ Finset.range (K + 1), ∑ b ∈ Finset.range (K + 1), f a b =
      ∑ N ∈ Finset.range (K + 1), ∑ p ∈ antidiagonal N, f p.1 p.2 := by
  have h1 : ∀ a ∈ Finset.range (K + 1),
      ∑ b ∈ Finset.range (K + 1), f a b = ∑ b ∈ Finset.range (K + 1 - a), f a b := by
    intro a _
    symm; apply Finset.sum_subset
    · intro b; simp; omega
    · intro b hb hb'; simp at hb hb'; exact hf a b (by omega)
  rw [Finset.sum_congr rfl h1]
  simp_rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have := Finset.sum_Ico_Ico_comm 0 (K + 1) (fun k N => f k (N - k))
  simp only [← Finset.range_eq_Ico] at this
  rw [← this]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_Ico_eq_sum_range]
  simp

private lemma PcC1Ode_ode (K : ℕ) (a b : ℕ → R) (B Y : PowerSeries R)
    (hB : ∀ n : ℕ, PowerSeries.X * d⁄dX (B ^ n) = (n : PowerSeries R) * (Y * B ^ n))
    (hN : ∀ N : ℕ, (N : R) * a N = ∑ p ∈ antidiagonal N, b p.1 * a p.2)
    (hv : ∀ l n, K < l + n → b l * a n = 0) :
    PowerSeries.X * d⁄dX (∑ n ∈ Finset.range (K + 1), PowerSeries.C (a n) * B ^ n) =
      (∑ l ∈ Finset.range (K + 1), PowerSeries.C (b l) * B ^ l) * Y *
        ∑ n ∈ Finset.range (K + 1), PowerSeries.C (a n) * B ^ n := by
  have hL : PowerSeries.X * d⁄dX (∑ n ∈ Finset.range (K + 1), PowerSeries.C (a n) * B ^ n) =
      Y * ∑ N ∈ Finset.range (K + 1), ∑ p ∈ antidiagonal N,
        PowerSeries.C (b p.1 * a p.2) * B ^ (p.1 + p.2) := by
    rw [map_sum, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro N _
    rw [Derivation.leibniz, derivative_C, smul_zero, add_zero, smul_eq_mul, mul_left_comm, hB N]
    have : ∑ p ∈ antidiagonal N, PowerSeries.C (b p.1 * a p.2) * B ^ (p.1 + p.2) =
        PowerSeries.C ((N : R) * a N) * B ^ N := by
      rw [hN N, map_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro p hp; rw [mem_antidiagonal.mp hp]
    rw [this, map_mul, map_natCast]; ring
  rw [hL, mul_right_comm, mul_comm _ Y, Finset.sum_mul_sum]
  congr 1
  refine (PcC1Ode_trunc_sq K (fun l n => PowerSeries.C (b l * a n) * B ^ (l + n)) ?_).symm.trans ?_
  · intro l n h; simp [hv l n h]
  · apply Finset.sum_congr rfl; intro N _; apply Finset.sum_congr rfl; intro p _
    rw [map_mul, pow_add]; ring

private lemma PcC1Ode_hB1 (n : ℕ) :
    PowerSeries.X * d⁄dX ((1 + PowerSeries.X : PowerSeries R) ^ n) =
      (n : PowerSeries R) * ((PowerSeries.X * PcC1Ode_W) * (1 + PowerSeries.X) ^ n) := by
  rw [derivative_pow, map_add, Derivation.map_one_eq_zero, derivative_X, zero_add, mul_one]
  rcases n with _ | m
  · simp
  · have hw := PcC1Ode_W_mul (R := R)
    rw [Nat.add_sub_cancel, pow_succ]
    linear_combination (-PowerSeries.X * ((m + 1 : ℕ) : PowerSeries R) * (1 + PowerSeries.X) ^ m) * hw

private lemma PcC1Ode_hB2 (n : ℕ) :
    PowerSeries.X * d⁄dX ((PcC1Ode_W : PowerSeries R) ^ n) =
      (n : PowerSeries R) * (-(PowerSeries.X * PcC1Ode_W) * PcC1Ode_W ^ n) := by
  rw [derivative_pow, PcC1Ode_dW]
  rcases n with _ | m
  · simp
  · rw [Nat.add_sub_cancel]; ring

end PcC1OdeGeneric

section PcC1OdeNewton

open Finset.HasAntidiagonal

variable {R : Type*} [CommRing R] [Algebra ℚ R]

omit [Algebra ℚ R] in
private lemma PcC1Ode_sign (k j : ℕ) : ((-1 : R) ^ (k + j + 1)) * (-1) ^ k = -(-1) ^ j := by
  have : ((-1 : R) ^ (k + j + 1)) * (-1) ^ k = ((-1) ^ (k + k)) * (-1) ^ (j + 1) := by ring
  rw [this, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul, pow_succ]; ring

private lemma PcC1Ode_newtonH (φ : V →ₐ[ℚ] R) (N : ℕ) :
    (N : R) * φ (hN N) = ∑ p ∈ antidiagonal N,
      (if p.1 = 0 then 0 else φ (t p.1)) * φ (hN p.2) := by
  rcases N with _ | n
  · simp
  · rw [Finset.Nat.sum_antidiagonal_succ]
    simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, zero_mul, zero_add]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => φ (t (a + 1)) * φ (hN b))]
    rw [hN_succ, map_smul, map_sum, Algebra.smul_def, ← mul_assoc, ← map_natCast (algebraMap ℚ R),
      ← map_mul]
    rw [show ((n + 1 : ℕ) : ℚ) * (n + 1 : ℚ)⁻¹ = 1 by push_cast; field_simp, map_one, one_mul]
    rw [← Fin.sum_univ_eq_sum_range (fun k => φ (t (k + 1)) * φ (hN (n - k)))]
    simp [map_mul]

private lemma PcC1Ode_newtonE (φ : V →ₐ[ℚ] R) (N : ℕ) :
    (N : R) * ((-1) ^ N * φ (eN N)) = ∑ p ∈ antidiagonal N,
      (if p.1 = 0 then 0 else -φ (t p.1)) * ((-1) ^ p.2 * φ (eN p.2)) := by
  rcases N with _ | n
  · simp
  · rw [Finset.Nat.sum_antidiagonal_succ]
    simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, zero_mul, zero_add]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => -φ (t (a + 1)) * ((-1) ^ b * φ (eN b))), Nat.succ_eq_add_one]
    have key : ((n + 1 : ℕ) : R) * φ (eN (n + 1)) =
        ∑ k ∈ Finset.range (n + 1), (-1) ^ k * (φ (t (k + 1)) * φ (eN (n - k))) := by
      rw [eN_succ, map_smul, map_sum, Algebra.smul_def, ← mul_assoc,
        ← map_natCast (algebraMap ℚ R), ← map_mul]
      rw [show ((n + 1 : ℕ) : ℚ) * (n + 1 : ℚ)⁻¹ = 1 by push_cast; field_simp, map_one, one_mul]
      rw [← Fin.sum_univ_eq_sum_range
        (fun k => (-1 : R) ^ k * (φ (t (k + 1)) * φ (eN (n - k))))]
      simp [map_mul, Algebra.smul_def]
    calc ((n + 1 : ℕ) : R) * ((-1) ^ (n + 1) * φ (eN (n + 1)))
        = (-1) ^ (n + 1) * (((n + 1 : ℕ) : R) * φ (eN (n + 1))) := by ring
      _ = _ := by
        rw [key, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        obtain ⟨j, rfl⟩ : ∃ j, n = k + j := ⟨n - k, by simp at hk; omega⟩
        rw [Nat.add_sub_cancel_left]
        linear_combination (φ (t (k + 1)) * φ (eN j)) * PcC1Ode_sign (R := R) k j

private lemma PcC1Ode_const_one (φ : V →ₐ[ℚ] R) (K : ℕ)
    (hv : ∀ a b, K < a + b → φ (hN a * eN b) = 0) :
    (∑ a ∈ Finset.range (K + 1), φ (hN a)) *
      (∑ b ∈ Finset.range (K + 1), (-1) ^ b * φ (eN b)) = 1 := by
  rw [Finset.sum_mul_sum, PcC1Ode_trunc_sq K (fun a b => φ (hN a) * ((-1) ^ b * φ (eN b)))]
  · rw [Finset.sum_eq_single 0]
    · simp [hN_zero, eN_zero]
    · intro N _ hN0
      have h := congrArg φ (newton_eh N (by omega))
      rw [map_sum, map_zero] at h
      rw [← Finset.Nat.sum_antidiagonal_swap, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← h]
      apply Finset.sum_congr rfl
      intro k _
      simp [map_mul, Algebra.smul_def]
      ring
    · simp
  · intro a b h; rw [mul_left_comm, ← map_mul, hv a b h, mul_zero]

end PcC1OdeNewton

section PcC1OdeHom

private lemma PcC1Ode_aeval_hom {σ τ : Type*} (w : σ → ℕ) (w' : τ → ℕ)
    (g : σ → MvPolynomial τ ℚ) (hg : ∀ i, IsWeightedHomogeneous w' (g i) (w i))
    {f : MvPolynomial σ ℚ} {d : ℕ} (hf : IsWeightedHomogeneous w f d) :
    IsWeightedHomogeneous w' (aeval g f) d := by
  classical
  rw [f.as_sum, map_sum, ← mem_weightedHomogeneousSubmodule]
  refine Submodule.sum_mem _ fun m hm => ?_
  rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  refine Submodule.smul_mem _ _ ?_
  rw [mem_weightedHomogeneousSubmodule]
  have hd : d = ∑ i ∈ m.support, m i • w i := by
    rw [← hf (mem_support_iff.mp hm), Finsupp.weight_apply, Finsupp.sum]
  rw [hd, Finsupp.prod]
  exact IsWeightedHomogeneous.prod _ _ _ fun i _ => (hg i).pow (m i)

private lemma PcC1Ode_mem_Jtr_of_support (E T : ℕ) (q : Sym)
    (h : ∀ m ∈ q.support, E < dWt m ∨ T < tWt m) : q ∈ Jtr E T := by
  classical
  rw [q.as_sum]
  refine Ideal.sum_mem _ fun m hm => ?_
  rw [← mul_one (q.coeff m), ← C_mul_monomial]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨m, h m hm, rfl⟩)

private lemma PcC1Ode_mulSym_mem {E T w : ℕ} {f : V} (hf : f ∈ VE w) (hw : T < w) :
    mulSym f ∈ Jtr E T := by
  rw [VE, mem_weightedHomogeneousSubmodule] at hf
  have hh : IsWeightedHomogeneous (Sum.elim wt fun _ => 0) (mulSym f) w :=
    PcC1Ode_aeval_hom wt _ _ (fun i => isWeightedHomogeneous_X (R := ℚ) _ (Sum.inl i)) hf
  refine PcC1Ode_mem_Jtr_of_support E T _ fun m hm => Or.inr ?_
  rw [tWt, hh (mem_support_iff.mp hm)]; exact hw

private lemma PcC1Ode_perpSym_mem {E T w : ℕ} {f : V} (hf : f ∈ VE w) (hw : E < w) :
    perpSym f ∈ Jtr E T := by
  rw [VE, mem_weightedHomogeneousSubmodule] at hf
  have hg : ∀ i : ℕ, IsWeightedHomogeneous (Sum.elim (fun _ => 0) wt)
      (((i : ℚ) + 1) • (MvPolynomial.X (Sum.inr i) : Sym)) (wt i) := by
    intro i
    rw [← mem_weightedHomogeneousSubmodule]
    exact Submodule.smul_mem _ _ ((mem_weightedHomogeneousSubmodule _ _ _ _).mpr
      (isWeightedHomogeneous_X (R := ℚ) _ (Sum.inr i)))
  have hh : IsWeightedHomogeneous (Sum.elim (fun _ => 0) wt) (perpSym f) w :=
    PcC1Ode_aeval_hom wt _ _ hg hf
  refine PcC1Ode_mem_Jtr_of_support E T _ fun m hm => Or.inl ?_
  rw [dWt, hh (mem_support_iff.mp hm)]; exact hw

private lemma PcC1Ode_VE_mul {a b : ℕ} {f g : V} (hf : f ∈ VE a) (hg : g ∈ VE b) :
    f * g ∈ VE (a + b) := by
  rw [VE, mem_weightedHomogeneousSubmodule] at *
  exact hf.mul hg

private lemma PcC1Ode_t_mem {l : ℕ} (hl : l ≠ 0) : t l ∈ VE l := by
  rw [VE, mem_weightedHomogeneousSubmodule, t]
  have := isWeightedHomogeneous_X (R := ℚ) wt (l - 1)
  rwa [wt, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hl)] at this

end PcC1OdeHom

section PcC1OdeMain

open PowerSeries Finset.HasAntidiagonal

variable (E T : ℕ)

private noncomputable abbrev PcC1Ode_pi : Sym →ₐ[ℚ] Sym ⧸ Jtr E T :=
  Ideal.Quotient.mkₐ ℚ (Jtr E T)

private noncomputable abbrev PcC1Ode_φ1 : V →ₐ[ℚ] Sym ⧸ Jtr E T := (PcC1Ode_pi E T).comp mulSym

private noncomputable abbrev PcC1Ode_φ2 : V →ₐ[ℚ] Sym ⧸ Jtr E T := (PcC1Ode_pi E T).comp perpSym

private lemma PcC1Ode_pi_zero {q : Sym} (hq : q ∈ Jtr E T) : PcC1Ode_pi E T q = 0 := by
  rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]; exact hq

private lemma PcC1Ode_vM {w : ℕ} {f : V} (hf : f ∈ VE w) (hw : T < w) :
    PcC1Ode_φ1 E T f = 0 :=
  PcC1Ode_pi_zero E T (PcC1Ode_mulSym_mem hf hw)

private lemma PcC1Ode_vD {w : ℕ} {f : V} (hf : f ∈ VE w) (hw : E < w) :
    PcC1Ode_φ2 E T f = 0 :=
  PcC1Ode_pi_zero E T (PcC1Ode_perpSym_mem hf hw)

private noncomputable def PcC1Ode_M : PowerSeries (Sym ⧸ Jtr E T) :=
  ∑ n1 ∈ Finset.range (T + 1), ∑ n2 ∈ Finset.range (T + 1),
    PowerSeries.C (PcC1Ode_φ1 E T (hN n1) * ((-1) ^ n2 * PcC1Ode_φ1 E T (eN n2))) *
      (1 + PowerSeries.X) ^ n1

private noncomputable def PcC1Ode_D : PowerSeries (Sym ⧸ Jtr E T) :=
  ∑ p1 ∈ Finset.range (E + 1), ∑ p2 ∈ Finset.range (E + 1),
    PowerSeries.C (PcC1Ode_φ2 E T (hN p1) * ((-1) ^ p2 * PcC1Ode_φ2 E T (eN p2))) *
      PcC1Ode_W ^ p2

private noncomputable def PcC1Ode_At : PowerSeries (Sym ⧸ Jtr E T) :=
  ∑ l ∈ Finset.range (T + 1),
    PowerSeries.C (if l = 0 then 0 else PcC1Ode_φ1 E T (t l)) * (1 + PowerSeries.X) ^ l

private noncomputable def PcC1Ode_Ad : PowerSeries (Sym ⧸ Jtr E T) :=
  ∑ l ∈ Finset.range (E + 1),
    PowerSeries.C (if l = 0 then 0 else -PcC1Ode_φ2 E T (t l)) * PcC1Ode_W ^ l

private noncomputable def PcC1Ode_A : PowerSeries (Sym ⧸ Jtr E T) :=
  PcC1Ode_At E T * (PowerSeries.X * PcC1Ode_W) + PcC1Ode_Ad E T * (-(PowerSeries.X * PcC1Ode_W))

private lemma PcC1Ode_M_eq : PcC1Ode_M E T =
    PowerSeries.C (∑ n2 ∈ Finset.range (T + 1), (-1) ^ n2 * PcC1Ode_φ1 E T (eN n2)) *
      ∑ n1 ∈ Finset.range (T + 1),
        PowerSeries.C (PcC1Ode_φ1 E T (hN n1)) * (1 + PowerSeries.X) ^ n1 := by
  rw [PcC1Ode_M, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro n1 _
  rw [map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro n2 _
  rw [map_mul]; ring

private lemma PcC1Ode_D_eq : PcC1Ode_D E T =
    PowerSeries.C (∑ p1 ∈ Finset.range (E + 1), PcC1Ode_φ2 E T (hN p1)) *
      ∑ p2 ∈ Finset.range (E + 1),
        PowerSeries.C ((-1) ^ p2 * PcC1Ode_φ2 E T (eN p2)) * PcC1Ode_W ^ p2 := by
  rw [PcC1Ode_D, map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro p1 _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro p2 _
  rw [map_mul]; ring

omit E T in
private lemma PcC1Ode_dC {R : Type*} [CommRing R] (c : R) (F : PowerSeries R) :
    d⁄dX (PowerSeries.C c * F) = PowerSeries.C c * d⁄dX F := by
  rw [Derivation.leibniz, derivative_C, smul_zero, add_zero, smul_eq_mul]

private lemma PcC1Ode_odeG : PowerSeries.X * d⁄dX (PcC1Ode_M E T * PcC1Ode_D E T) =
    PcC1Ode_A E T * (PcC1Ode_M E T * PcC1Ode_D E T) := by
  have hM : PowerSeries.X * d⁄dX (PcC1Ode_M E T) =
      PcC1Ode_At E T * (PowerSeries.X * PcC1Ode_W) * PcC1Ode_M E T := by
    rw [PcC1Ode_M_eq, PcC1Ode_dC, mul_left_comm,
      PcC1Ode_ode T _ (fun l => if l = 0 then 0 else PcC1Ode_φ1 E T (t l)) _ _ PcC1Ode_hB1
        (PcC1Ode_newtonH (PcC1Ode_φ1 E T))]
    · rw [PcC1Ode_At]; ring
    · intro l n h
      split_ifs with hl
      · rw [zero_mul]
      · rw [← map_mul]
        exact PcC1Ode_vM E T (PcC1Ode_VE_mul (PcC1Ode_t_mem hl) (hN_mem_VE n)) h
  have hD : PowerSeries.X * d⁄dX (PcC1Ode_D E T) =
      PcC1Ode_Ad E T * (-(PowerSeries.X * PcC1Ode_W)) * PcC1Ode_D E T := by
    rw [PcC1Ode_D_eq, PcC1Ode_dC, mul_left_comm,
      PcC1Ode_ode E _ (fun l => if l = 0 then 0 else -PcC1Ode_φ2 E T (t l)) _ _ PcC1Ode_hB2
        (PcC1Ode_newtonE (PcC1Ode_φ2 E T))]
    · rw [PcC1Ode_Ad]; ring
    · intro l n h
      split_ifs with hl
      · rw [zero_mul]
      · rw [show -PcC1Ode_φ2 E T (t l) * ((-1) ^ n * PcC1Ode_φ2 E T (eN n)) =
            -((-1) ^ n * PcC1Ode_φ2 E T (t l * eN n)) by rw [map_mul]; ring,
          PcC1Ode_vD E T (PcC1Ode_VE_mul (PcC1Ode_t_mem hl) (eN_mem_VE n)) h, mul_zero, neg_zero]
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_add, PcC1Ode_A]
  linear_combination PcC1Ode_M E T * hD + PcC1Ode_D E T * hM

omit E T in
private lemma PcC1Ode_cW {R : Type*} [CommRing R] :
    PowerSeries.constantCoeff (PcC1Ode_W : PowerSeries R) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; simp [PcC1Ode_W]

private lemma PcC1Ode_const : PowerSeries.constantCoeff (PcC1Ode_M E T * PcC1Ode_D E T) = 1 := by
  rw [PcC1Ode_M_eq, PcC1Ode_D_eq]
  simp only [map_mul, map_sum, PowerSeries.constantCoeff_C, map_pow, map_add, map_one,
    PowerSeries.constantCoeff_X, add_zero, one_pow, mul_one, PcC1Ode_cW]
  have h1 := PcC1Ode_const_one (PcC1Ode_φ1 E T) T (fun a b h =>
    PcC1Ode_vM E T (PcC1Ode_VE_mul (hN_mem_VE a) (eN_mem_VE b)) h)
  have h2 := PcC1Ode_const_one (PcC1Ode_φ2 E T) E (fun a b h =>
    PcC1Ode_vD E T (PcC1Ode_VE_mul (hN_mem_VE a) (eN_mem_VE b)) h)
  linear_combination (∑ p1 ∈ Finset.range (E + 1), PcC1Ode_φ2 E T (hN p1)) *
      (∑ p2 ∈ Finset.range (E + 1), (-1) ^ p2 * PcC1Ode_φ2 E T (eN p2)) * h1 + h2

omit E T in
private lemma PcC1Ode_sum_Icc {M : Type*} [AddCommMonoid M] (K : ℕ) (f : ℕ → M) :
    ∑ l ∈ Finset.Icc 1 K, f l = ∑ l ∈ Finset.range K, f (l + 1) := by
  induction K with
  | zero => simp
  | succ K ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

private lemma PcC1Ode_A_eq : PcC1Ode_A E T = PowerSeries.X *
    (∑ l ∈ Finset.range T, PowerSeries.C (PcC1Ode_φ1 E T (t (l + 1))) * (1 + PowerSeries.X) ^ l +
      ∑ l ∈ Finset.range E,
        PowerSeries.C (PcC1Ode_φ2 E T (t (l + 1))) * PcC1Ode_W ^ (l + 2)) := by
  have hw := PcC1Ode_W_mul (R := Sym ⧸ Jtr E T)
  rw [PcC1Ode_A, PcC1Ode_At, PcC1Ode_Ad, Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [↓reduceIte, map_zero, zero_mul, add_zero, Nat.add_eq_zero_iff, one_ne_zero,
    and_false, map_neg]
  rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  congr 1
  · apply Finset.sum_congr rfl; intro l _
    linear_combination (PowerSeries.X * PowerSeries.C (PcC1Ode_φ1 E T (t (l + 1))) *
      (1 + PowerSeries.X) ^ l) * hw
  · apply Finset.sum_congr rfl; intro l _
    ring

private lemma PcC1Ode_coeffA0 : PowerSeries.coeff 0 (PcC1Ode_A E T) = 0 := by
  rw [PcC1Ode_A_eq, PowerSeries.coeff_zero_X_mul]

private lemma PcC1Ode_coeffA (n : ℕ) :
    PowerSeries.coeff (n + 1) (PcC1Ode_A E T) = PcC1Ode_pi E T (Jhat E T (n + 1)) := by
  rw [PcC1Ode_A_eq, PowerSeries.coeff_succ_X_mul, Jhat, map_add, map_add, map_sum, map_sum,
    map_sum, map_sum, PcC1Ode_sum_Icc, PcC1Ode_sum_Icc]
  congr 1
  · apply Finset.sum_congr rfl; intro l _
    rw [PowerSeries.coeff_C_mul, PcC1Ode_coeff_onePlusX_pow, Algebra.smul_def]
    simp [mulSym, t, that, mul_comm]
  · apply Finset.sum_congr rfl; intro l _
    rw [PowerSeries.coeff_C_mul, PcC1Ode_coeff_W_pow, Algebra.smul_def]
    have e1 : l + 2 + n - 1 = l + 1 + n := by omega
    have e2 : l + 1 + (n + 1) - 1 = l + 1 + n := by omega
    rw [e1, e2]
    simp [perpSym, t, dhat, Algebra.smul_def]
    ring

private lemma PcC1Ode_rec (n : ℕ) :
    PcC1Ode_pi E T (Yhat E T (hN n)) = PowerSeries.coeff n (PcC1Ode_M E T * PcC1Ode_D E T) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rcases n with _ | n
  · rw [hN_zero, map_one, map_one, PowerSeries.coeff_zero_eq_constantCoeff_apply, PcC1Ode_const]
  · have hode := congrArg (PowerSeries.coeff (n + 1)) (PcC1Ode_odeG E T)
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
      PowerSeries.coeff_mul (n + 1) (PcC1Ode_A E T),
      Finset.Nat.sum_antidiagonal_succ, PcC1Ode_coeffA0, zero_mul, zero_add,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff (i + 1)
        (PcC1Ode_A E T) * PowerSeries.coeff j (PcC1Ode_M E T * PcC1Ode_D E T))] at hode
    have hsum : PcC1Ode_pi E T (Yhat E T (∑ k : Fin (n + 1), t (k + 1) * hN (n - k))) =
        ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff (k + 1) (PcC1Ode_A E T) *
          PowerSeries.coeff (n - k) (PcC1Ode_M E T * PcC1Ode_D E T) := by
      rw [map_sum, map_sum,
        ← Fin.sum_univ_eq_sum_range (fun k => PowerSeries.coeff (k + 1) (PcC1Ode_A E T) *
          PowerSeries.coeff (n - k) (PcC1Ode_M E T * PcC1Ode_D E T))]
      apply Finset.sum_congr rfl; intro k _
      rw [map_mul, map_mul, ih (n - k) (by omega), PcC1Ode_coeffA]
      congr 2
      simp [Yhat, t]
    rw [Nat.succ_eq_add_one] at hode
    rw [hN_succ, map_smul, map_smul, hsum, ← hode]
    rw [show ((n : Sym ⧸ Jtr E T) + 1) = ((n : ℚ) + 1) • (1 : Sym ⧸ Jtr E T) by
        rw [add_smul, one_smul, Nat.cast_smul_eq_nsmul, nsmul_one],
      mul_smul_comm, mul_one, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]

private lemma PcC1Ode_coeff_prod (n n1 p2 : ℕ) :
    PowerSeries.coeff n ((1 + PowerSeries.X : PowerSeries (Sym ⧸ Jtr E T)) ^ n1 * PcC1Ode_W ^ p2) =
      ∑ m ∈ Finset.range (n + 1), (n1.choose m : Sym ⧸ Jtr E T) *
        ((-1) ^ (n - m) * ((p2 + (n - m) - 1).choose (n - m) : Sym ⧸ Jtr E T)) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i ((1 + PowerSeries.X : PowerSeries (Sym ⧸ Jtr E T)) ^ n1) *
      PowerSeries.coeff j (PcC1Ode_W ^ p2))]
  apply Finset.sum_congr rfl; intro m _
  rw [PcC1Ode_coeff_onePlusX_pow, PcC1Ode_coeff_W_pow]

end PcC1OdeMain

/-- With `C(-p₂, q) = (-1)^q C(p₂+q-1, q)`: `Ŷ_{E,T}(h_n)` is, modulo `J_{E,T}`, the sum over
`n₁ + n₂ ≤ T`, `p₁ + p₂ ≤ E`, `m ≤ n` of
`C(n₁,m) (-1)^{n₂+p₂} C(-p₂, n-m) · (h_{n₁} e_{n₂})^ · (h_{p₁} e_{p₂})^⊥`. -/
theorem Yhat_hN (n E T : ℕ) :
    Yhat E T (hN n) -
        ∑ n1 ∈ Finset.range (T + 1), ∑ n2 ∈ Finset.range (T + 1 - n1),
          ∑ p1 ∈ Finset.range (E + 1), ∑ p2 ∈ Finset.range (E + 1 - p1),
            ∑ m ∈ Finset.range (n + 1),
              ((n1.choose m : ℚ) * (-1 : ℚ) ^ (n2 + p2) *
                  ((-1 : ℚ) ^ (n - m) * ((p2 + (n - m) - 1).choose (n - m) : ℚ))) •
                (mulSym (hN n1 * eN n2) * perpSym (hN p1 * eN p2)) ∈ Jtr E T := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.mkₐ_eq_mk ℚ, map_sub, sub_eq_zero]
  change PcC1Ode_pi E T _ = PcC1Ode_pi E T _
  rw [PcC1Ode_rec, PcC1Ode_M]
  simp only [map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro n1 hn1
  symm
  rw [Finset.sum_subset (s₂ := Finset.range (T + 1)) (by intro x; simp; omega)]
  swap
  · intro n2 _ hn2
    simp at hn1 hn2
    refine Finset.sum_eq_zero fun p1 _ => Finset.sum_eq_zero fun p2 _ =>
      Finset.sum_eq_zero fun m _ => ?_
    rw [map_smul, map_mul, show PcC1Ode_pi E T (mulSym (hN n1 * eN n2)) =
      PcC1Ode_φ1 E T (hN n1 * eN n2) from rfl,
      PcC1Ode_vM E T (PcC1Ode_VE_mul (hN_mem_VE n1) (eN_mem_VE n2)) (by omega), zero_mul,
      smul_zero]
  apply Finset.sum_congr rfl; intro n2 _
  rw [PcC1Ode_D]
  simp only [Finset.mul_sum, map_sum]
  apply Finset.sum_congr rfl; intro p1 hp1
  rw [Finset.sum_subset (s₂ := Finset.range (E + 1)) (by intro x; simp; omega)]
  swap
  · intro p2 _ hp2
    simp at hp1 hp2
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [map_smul, map_mul, show PcC1Ode_pi E T (perpSym (hN p1 * eN p2)) =
      PcC1Ode_φ2 E T (hN p1 * eN p2) from rfl,
      PcC1Ode_vD E T (PcC1Ode_VE_mul (hN_mem_VE p1) (eN_mem_VE p2)) (by omega), mul_zero,
      smul_zero]
  apply Finset.sum_congr rfl; intro p2 _
  rw [show ∀ (a b : Sym ⧸ Jtr E T) (F G : PowerSeries (Sym ⧸ Jtr E T)),
      PowerSeries.C a * F * (PowerSeries.C b * G) = PowerSeries.C (a * b) * (F * G) by
    intros; rw [map_mul]; ring]
  rw [PowerSeries.coeff_C_mul, PcC1Ode_coeff_prod, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro m _
  simp only [map_mul, Algebra.smul_def, map_pow, map_neg, map_one, map_natCast,
    AlgHom.coe_comp, Function.comp_apply]
  ring

end RingCSP.Rcsp.Pc
