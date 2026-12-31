import PaperII.Proofs.Enc7PFCard
import PaperII.Proofs.Enc7Blocks
import PaperII.Proofs.Enc6Counting

/-! # `enc:parameters-fixed` (`PF.EncParametersFixedM`) -/

namespace PaperII.Batch7.Proofs

open PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6 PaperII.Batch7 PaperII.Batch7.PF
open Loc Loc.LocalSystem

open Classical

variable {x : RedInput}

/-- `⌈log₂ |Link|⌉ ≤ 2 G + ℓ + 4`. -/
lemma link_clog {B C : ℕ} (hC : 1 ≤ C) (h : x.Hyp B C) :
    Nat.clog 2 (Fintype.card (Link x)) ≤ 2 * GG x B C + LL x + 3 := by
  apply Nat.clog_le_of_le_pow
  have h1 : Fintype.card (Link x) ≤ M1 x + r' x + (Kmax x + 1) * (nV x * nV x) := by
    refine (Fintype.card_subtype_le _).trans (le_of_eq ?_)
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring
  have hM := M1_le_nV (x := x)
  have hr : r' x ≤ nV x := by have := nI_eq x; unfold nV; omega
  have hv := nV_pos x
  have hG := nV_le_G hC h
  have hK : Kmax x + 4 ≤ 2 ^ (LL x + 3) := by
    have a := Kmax_le (x := x)
    have b := lam_le_LL (x := x)
    have c := two_mul_le_two_pow (LL x + 3) (by omega)
    omega
  have h2 : Fintype.card (Link x) ≤ (Kmax x + 4) * (nV x * nV x) := by
    have : 3 * nV x ≤ 3 * (nV x * nV x) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hv)
    nlinarith
  have h3 : nV x * nV x ≤ 2 ^ GG x B C * 2 ^ GG x B C := Nat.mul_le_mul (by omega) (by omega)
  calc Fintype.card (Link x) ≤ (Kmax x + 4) * (nV x * nV x) := h2
    _ ≤ 2 ^ (LL x + 3) * (2 ^ GG x B C * 2 ^ GG x B C) := Nat.mul_le_mul hK h3
    _ = 2 ^ (2 * GG x B C + LL x + 3) := by rw [← pow_add, ← pow_add]; ring_nf

/-- The scope bound in natural numbers. -/
lemma scope_nat {B C : ℕ} (hC : 1 ≤ C) (h : x.Hyp B C) {X : Expo.Cand (nV x)}
    {o : (Lsys x C X).OuterData} (ha : Admissible x C B X o) (g : Fin (J x)) :
    ((Lsys x C X).scope o g).card ≤
      ((2 * c0 B + 2 * C + 9 + 714 * SW B C) * (2 * (13 + (max B 2) ^ 2)) + 1) * LL x ^ 4 *
        blkSize x g + CH x := by
  have hs := scopeF_le ha _ (fun θ => maxPay_le hC h θ) g
  have hl := link_clog hC h
  have hch := chan_card (C := C) X
  have hL := LL_pos x
  have hrm := rmax_le hC h
  set l := LL x
  set b := blkSize x g
  set S := SW B C
  have hS : 2 ≤ S := by show 2 ≤ c0 B + C + 2; omega
  have hMP : 200 * (S * l ^ 3) + l ^ 2 * (rmax x C + 3) ≤ 238 * S * l ^ 3 := by
    have e1 : l ^ 2 * (rmax x C + 3) ≤ l ^ 2 * (35 * (S * l) + 3) := Nat.mul_le_mul_left _ (by omega)
    have e2 : l ^ 2 * 3 ≤ 3 * S * l ^ 3 := by
      have : l ^ 2 ≤ l ^ 3 := Nat.pow_le_pow_right hL (by norm_num)
      nlinarith
    nlinarith
  have hΔ : ΔF x B ≤ (13 + (max B 2) ^ 2) * l := by
    have a := four_pow_ℓ0_le (x := x)
    have c := lam_le_LL (x := x)
    show 3 + max B 2 ^ 2 + 4 ^ ℓ0 x ≤ _
    nlinarith
  have hF : 4 + Nat.clog 2 (Fintype.card (Link x)) + 3 * (200 * (S * l ^ 3) + l ^ 2 * (rmax x C + 3))
      ≤ (2 * c0 B + 2 * C + 9 + 714 * S) * l ^ 3 := by
    have hG : 2 * GG x B C + l + 3 + 4 ≤ (2 * c0 B + 2 * C + 9) * l := by
      show 2 * (c0 B + C * l) + l + 3 + 4 ≤ _
      nlinarith
    have : l ≤ l ^ 3 := by
      calc l = l ^ 1 := (pow_one l).symm
        _ ≤ l ^ 3 := Nat.pow_le_pow_right hL (by norm_num)
    nlinarith
  have hD : 2 * (ΔF x B * b) ≤ 2 * ((13 + (max B 2) ^ 2) * l * b) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hΔ)
  have hP := Nat.mul_le_mul hF hD
  have e : (2 * c0 B + 2 * C + 9 + 714 * S) * l ^ 3 * (2 * ((13 + max B 2 ^ 2) * l * b))
      = (2 * c0 B + 2 * C + 9 + 714 * S) * (2 * (13 + max B 2 ^ 2)) * l ^ 4 * b := by ring
  rw [e] at hP
  have hb : b ≤ l ^ 4 * b := Nat.le_mul_of_pos_left _ (by positivity)
  have e2 : ((2 * c0 B + 2 * C + 9 + 714 * S) * (2 * (13 + max B 2 ^ 2)) + 1) * l ^ 4 * b
      = (2 * c0 B + 2 * C + 9 + 714 * S) * (2 * (13 + max B 2 ^ 2)) * l ^ 4 * b + l ^ 4 * b := by
    ring
  rw [e2]
  omega

/-- The scope bound in real numbers. -/
lemma scope_real {B C : ℕ} (hC : 1 ≤ C) (h : x.Hyp B C) {X : Expo.Cand (nV x)}
    {o : (Lsys x C X).OuterData} (ha : Admissible x C B X o) (g : Fin (J x)) (cb : ℝ)
    (hcb : (blkSize x g : ℝ) ≤ cb * ((x.Nfix : ℝ) + 1) ^ ((3 : ℝ) / 4)) :
    (((Lsys x C X).scope o g).card : ℝ) ≤
      ((((2 * c0 B + 2 * C + 9 + 714 * SW B C) * (2 * (13 + (max B 2) ^ 2)) + 1 : ℕ) : ℝ) * cb + 20) *
        ((x.Nfix : ℝ) + 1) ^ ((3 : ℝ) / 4) * ((LL x : ℝ) + 1) ^ 4 := by
  have hn := scope_nat hC h ha g
  have hF3 := F3 (x := x)
  set K : ℕ := (2 * c0 B + 2 * C + 9 + 714 * SW B C) * (2 * (13 + (max B 2) ^ 2)) + 1
  have hn' : (((Lsys x C X).scope o g).card : ℝ) ≤ (K : ℝ) * (LL x : ℝ) ^ 4 * blkSize x g + CH x := by
    exact_mod_cast hn
  set T : ℝ := ((x.Nfix : ℝ) + 1) ^ ((3 : ℝ) / 4)
  have hN0 : (0 : ℝ) ≤ x.Nfix := Nat.cast_nonneg _
  have hT1 : 1 ≤ T := Real.one_le_rpow (by linarith) (by norm_num)
  have hsq : Real.sqrt x.Nfix ≤ T := by
    have a : Real.sqrt x.Nfix ≤ Real.sqrt ((x.Nfix : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
    rw [Real.sqrt_eq_rpow ((x.Nfix : ℝ) + 1)] at a
    exact a.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
  have hl1 : (1 : ℝ) ≤ LL x := by exact_mod_cast LL_pos x
  have hlam : (x.lamR : ℝ) ≤ LL x + 1 := by exact_mod_cast lam_le_LL (x := x)
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have hb0 : (0 : ℝ) ≤ blkSize x g := Nat.cast_nonneg _
  have hcb0 : 0 ≤ cb := by
    have : (0 : ℝ) ≤ cb * T := hb0.trans hcb
    exact nonneg_of_mul_nonneg_left this (by linarith)
  set l : ℝ := (LL x : ℝ)
  have hl4 : l ^ 4 ≤ (l + 1) ^ 4 := by gcongr; linarith
  have hl1' : l + 1 ≤ (l + 1) ^ 4 := by
    have : (1 : ℝ) ≤ l + 1 := by linarith
    calc l + 1 = (l + 1) ^ 1 := (pow_one _).symm
      _ ≤ (l + 1) ^ 4 := pow_le_pow_right₀ this (by norm_num)
  have hCH : (CH x : ℝ) ≤ 20 * T * (l + 1) ^ 4 := by
    have hs0 : 0 ≤ Real.sqrt (x.Nfix : ℝ) := Real.sqrt_nonneg _
    have a : (CH x : ℝ) ≤ 20 * T * (l + 1) := by
      refine hF3.trans ?_
      have : Real.sqrt x.Nfix * x.lamR ≤ T * (l + 1) :=
        mul_le_mul hsq hlam (Nat.cast_nonneg _) (by linarith)
      linarith
    have : 0 ≤ 20 * T := by linarith
    nlinarith
  have hA : (K : ℝ) * l ^ 4 * blkSize x g ≤ (K : ℝ) * cb * T * (l + 1) ^ 4 := by
    have a : (K : ℝ) * l ^ 4 * blkSize x g ≤ (K : ℝ) * (l + 1) ^ 4 * (cb * T) := by
      have := mul_le_mul hl4 hcb hb0 (by positivity)
      nlinarith
    linarith [show (K : ℝ) * (l + 1) ^ 4 * (cb * T) = (K : ℝ) * cb * T * (l + 1) ^ 4 by ring]
  nlinarith

/-- The number of blocks: `J ≤ 9 (n₀ + μ' + 1)^C`. -/
lemma J_poly {B C : ℕ} (hC : 1 ≤ C) (h : x.Hyp B C) :
    (J x : ℝ) ≤ 9 * ((x.I0.n0 : ℝ) + x.μ' + 1) ^ (C : ℝ) := by
  have hJ := J_sq_le (x := x)
  have hJp := J_pos (x := x)
  have hN := Nfix_le x h
  have h1 : J x ≤ 3 * (x.Nfix + 1) := by nlinarith
  have h2 : x.I0.n0 ^ C ≤ (x.I0.n0 + x.μ' + 1) ^ C := Nat.pow_le_pow_left (by omega) _
  have h3 : x.I0.n0 + 1 ≤ (x.I0.n0 + x.μ' + 1) ^ C := by
    calc x.I0.n0 + 1 ≤ x.I0.n0 + x.μ' + 1 := by omega
      _ = (x.I0.n0 + x.μ' + 1) ^ 1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) hC
  have h4 : J x ≤ 9 * (x.I0.n0 + x.μ' + 1) ^ C := by omega
  rw [Real.rpow_natCast]
  exact_mod_cast h4

/-- **`enc:parameters-fixed`**. -/
theorem encParametersFixedM : PF.EncParametersFixedM := by
  intro B C hB hC
  obtain ⟨cb, hcb0, hcb⟩ := encBlocksFixedM B C hB hC
  set KS : ℝ := ((((2 * c0 B + 2 * C + 9 + 714 * SW B C) * (2 * (13 + (max B 2) ^ 2)) + 1 : ℕ) : ℝ)
    * cb + 20) with hKS
  set c : ℝ := max (max (max (24 * (KN B C : ℝ)) KS) (max 9 (C : ℝ))) (max (KO B C : ℝ) 4) with hc
  have c1 : 24 * (KN B C : ℝ) ≤ c := le_max_of_le_left (le_max_of_le_left (le_max_left _ _))
  have c2 : KS ≤ c := le_max_of_le_left (le_max_of_le_left (le_max_right _ _))
  have c3 : (9 : ℝ) ≤ c := le_max_of_le_left (le_max_of_le_right (le_max_left _ _))
  have c4 : (C : ℝ) ≤ c := le_max_of_le_left (le_max_of_le_right (le_max_right _ _))
  have c5 : (KO B C : ℝ) ≤ c := le_max_of_le_right (le_max_left _ _)
  have c6 : (4 : ℝ) ≤ c := le_max_of_le_right (le_max_right _ _)
  refine ⟨c, by linarith, fun x hx => ⟨fun F s E o ho _ => ?_, ?_⟩⟩
  · have ha : Admissible x C B o.1 o.2 := (Finset.mem_filter.1 (Finset.mem_sigma.1 ho).2).2
    have hN0 : (0 : ℝ) ≤ x.Nfix := Nat.cast_nonneg _
    refine ⟨rfl, (CountingProof.encCountingM _ (Lsys x C o.1) o.2 (fun _ => 0)).2.2.1, ?_, ?_, ?_⟩
    · -- message variables
      have h1 := nX_le ha
      have h2 := NB_le hC hx.1 (J_sq_le (x := x))
      have h3 := ddA_le (x := x)
      have hJ0 : (0 : ℝ) ≤ J x := Nat.cast_nonneg _
      have h4 : ((J x : ℝ) * ((J x : ℝ) - 1)) ≤ (J x : ℝ) * J x := by nlinarith
      have hK0 : (0 : ℝ) ≤ Kmax x + 3 := by positivity
      have h2' : (NB C x : ℝ) + (Kmax x + 3) * ((J x : ℝ) * J x) ≤
          (KN B C : ℝ) * (((dd x + 1) * AA x : ℕ) : ℝ) := by exact_mod_cast h2
      have hKN0 : (0 : ℝ) ≤ KN B C := Nat.cast_nonneg _
      have hQ0 : (0 : ℝ) ≤ ((x.Nfix : ℝ) * (x.lamR : ℝ) ^ 2 + (x.lamR : ℝ) * x.μ') / L2 x + 1 := by
        have := L2_ge_one (x := x)
        have : 0 ≤ (x.Nfix : ℝ) * (x.lamR : ℝ) ^ 2 + (x.lamR : ℝ) * x.μ' := by positivity
        have : 0 ≤ ((x.Nfix : ℝ) * (x.lamR : ℝ) ^ 2 + (x.lamR : ℝ) * x.μ') / L2 x := by positivity
        linarith
      have h5 := mul_le_mul_of_nonneg_left h3 hKN0
      have h6 := mul_le_mul_of_nonneg_right c1 hQ0
      show (((Lsys x C o.1).inst o.2).nX : ℝ) ≤ c * ((((x.Nfix : ℝ) * (x.lamR : ℝ) ^ 2 +
        (x.lamR : ℝ) * x.μ') / L2 x + 1))
      nlinarith
    · -- scopes
      intro cc hcc
      obtain ⟨g, rfl⟩ := List.mem_ofFn.1 hcc
      have hs := scope_real hC hx.1 ha g cb ((hcb x hx).2 g)
      show (((Lsys x C o.1).scope o.2 g).card : ℝ) ≤ _
      refine hs.trans ?_
      have hT : (0 : ℝ) ≤ ((x.Nfix : ℝ) + 1) ^ ((3 : ℝ) / 4) := by positivity
      have hl1 : (1 : ℝ) ≤ (LL x : ℝ) + 1 := by have : (0 : ℝ) ≤ LL x := Nat.cast_nonneg _; linarith
      have hp : ((LL x : ℝ) + 1) ^ 4 ≤ ((ellR x : ℝ) + 1) ^ c := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hl1 (by push_cast; linarith)
      have hp0 : (0 : ℝ) ≤ ((LL x : ℝ) + 1) ^ 4 := by positivity
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right c2 hT) hp0
      have h2 := mul_le_mul_of_nonneg_left hp (by positivity : (0 : ℝ) ≤ c * ((x.Nfix : ℝ) + 1) ^ ((3 : ℝ) / 4))
      linarith
    · -- number of constraints
      have hlen : (Qo x C o).cons.length = J x := by
        unfold Qo LocalSystem.inst; exact List.length_ofFn
      rw [hlen]
      have hJ := J_poly hC hx.1
      have hb1 : (1 : ℝ) ≤ (x.I0.n0 : ℝ) + x.μ' + 1 := by
        have : (0 : ℝ) ≤ (x.I0.n0 : ℝ) + x.μ' := by positivity
        linarith
      have hp : ((x.I0.n0 : ℝ) + x.μ' + 1) ^ (C : ℝ) ≤ ((x.I0.n0 : ℝ) + x.μ' + 1) ^ c :=
        Real.rpow_le_rpow_of_exponent_le hb1 c4
      have hp0 : (0 : ℝ) ≤ ((x.I0.n0 : ℝ) + x.μ' + 1) ^ (C : ℝ) := by positivity
      have hq0 : (0 : ℝ) ≤ ((x.I0.n0 : ℝ) + x.μ' + 1) ^ c := by positivity
      nlinarith
  · -- the number of outer indices
    have h1 := outer_card_real hC hx.1
    refine h1.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    have hN0 : (0 : ℝ) ≤ (x.Nfix : ℝ) / ellR x := by positivity
    have hl : (0 : ℝ) ≤ Real.sqrt x.Nfix * x.lamR * Real.logb 2 ((x.Nfix : ℝ) + x.μ' + 2) := by
      have : (0 : ℝ) ≤ Real.logb 2 ((x.Nfix : ℝ) + x.μ' + 2) := by
        have := LQ_ge_one (x := x); simp only [LQ] at this; linarith
      positivity
    exact mul_le_mul_of_nonneg_right c5 (by linarith)

end PaperII.Batch7.Proofs

#print axioms PaperII.Batch7.Proofs.encParametersFixedM
