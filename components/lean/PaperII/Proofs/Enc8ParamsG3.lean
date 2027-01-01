/-
Paper II, Appendix A, Part G, `enc:parameters`: the scope sizes of `𝒬_o` and of the trial
instances, `c(N+1)^{3/4} 2^{cλ³} (ℓ+1)^c`.
-/
import PaperII.Proofs.Enc8ParamsG2

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace PaperII.Batch8

namespace G

namespace Enc8ParamsG

open Finset PaperII.Batch5.Enc PaperII.Batch6 Loc Loc.LocalSystem PaperII.Batch7.Proofs

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)}

lemma rowStep_length (S : List (Row (keyData x C))) :
    (rowStep (P := params x) b S).length ≤ S.length + 1 := by
  unfold rowStep
  split <;> simp

lemma rowsOf_length_le : (rowsOf (P := params x) b).length ≤ nrw (P := params x) b := by
  unfold rowsOf
  generalize nrw (P := params x) b = k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (rowStep_length _).trans (by omega)

lemma card_link_Lsys (S : List (Row (keyData x C))) (X : Expo.Cand (nPV x C b)) :
    Fintype.card (Lsys b S X).Link ≤ 16 * MRL x C b S.length ^ 6 :=
  (Fintype.card_subtype_le _).trans card_RL_le

lemma card_link_Ltr (S : List (Row (keyData x C))) :
    Fintype.card (Ltr b S).Link ≤ 16 * MRL x C b S.length ^ 6 :=
  (Fintype.card_subtype_le _).trans card_RL_le

lemma clog_link_le {L M A ℓ : ℕ} (hL : L ≤ 16 * M ^ 6) (hM : M ≤ 2 ^ (A * ℓ)) :
    Nat.clog 2 L ≤ 6 * (A * ℓ) + 4 := by
  apply Nat.clog_le_of_le_pow
  calc L ≤ 16 * M ^ 6 := hL
    _ ≤ 16 * (2 ^ (A * ℓ)) ^ 6 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hM 6)
    _ = 2 ^ (6 * (A * ℓ) + 4) := by rw [← pow_mul, pow_add]; ring

lemma card_chan_le {nU : ℕ} (L : LocalSystem nU) :
    Fintype.card L.Chan ≤ L.J * L.J * Fintype.card L.Ty := by
  refine (Fintype.card_subtype_le _).trans (le_of_eq ?_)
  simp [Fintype.card_prod, mul_assoc]

lemma card_TyG : Fintype.card (TyG x) = 16 * tyB x := by simp [TyG]

lemma tyB_le : tyB x ≤ 10 * (ell x.Ngen + 1) ^ 2 := by
  have hh := Enc8Final.h_le' x
  have hl := lam_le_ell x.Ngen
  have hk := KmaxG_le x
  show 2 * ((params x).h + KmaxG x + 2) ≤ _
  nlinarith

lemma JG_le : (JG x : ℝ) ≤ (x.Ngen : ℝ) ^ ((1 : ℝ) / 4) + 1 := by
  have ht : 0 ≤ (x.Ngen : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  unfold JG
  push_cast
  exact max_le (by linarith) (Nat.ceil_lt_add_one ht).le

/-- `J² ≤ 4(N+1)^{3/4}`. -/
lemma JG_sq_le : (JG x : ℝ) * JG x ≤ 4 * ((x.Ngen : ℝ) + 1) ^ ((3 : ℝ) / 4) := by
  set t := (x.Ngen : ℝ) ^ ((1 : ℝ) / 4)
  have ht : 0 ≤ t := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hJ := JG_le (x := x)
  have hJ0 : (0 : ℝ) ≤ JG x := Nat.cast_nonneg _
  have hN0 : (0 : ℝ) ≤ x.Ngen := Nat.cast_nonneg _
  have ht2 : t ^ 2 = Real.sqrt x.Ngen := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hN0]; norm_num
  have hs : Real.sqrt x.Ngen ≤ ((x.Ngen : ℝ) + 1) ^ ((3 : ℝ) / 4) := by
    have a : Real.sqrt x.Ngen ≤ Real.sqrt ((x.Ngen : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
    rw [Real.sqrt_eq_rpow ((x.Ngen : ℝ) + 1)] at a
    exact a.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
  have h1 : (1 : ℝ) ≤ ((x.Ngen : ℝ) + 1) ^ ((3 : ℝ) / 4) := Real.one_le_rpow (by linarith) (by norm_num)
  have : (JG x : ℝ) * JG x ≤ (t + 1) ^ 2 := by nlinarith
  nlinarith

/-- The real-number form of the scope bound. -/
lemma scope_real_arith (S K1 A W Xi Ch : ℕ) (ℓ N lm cW cb : ℝ) (hℓ : 0 ≤ ℓ) (hN : 0 ≤ N)
    (hlm : 0 ≤ lm) (hcW : 0 ≤ cW) (hcb : 0 ≤ cb)
    (hS : S ≤ (4 + K1) * (2 * (W * Xi)) + 3 * (2 * (W * Xi)) + Ch + Xi)
    (hK1 : (K1 : ℝ) ≤ A * ℓ + 4) (hW : (W : ℝ) ≤ (2 : ℝ) ^ (cW * lm ^ 3))
    (hXi : (Xi : ℝ) ≤ cb * (N + 1) ^ ((3 : ℝ) / 4) * ℓ ^ 2)
    (hCh : (Ch : ℝ) ≤ 640 * (N + 1) ^ ((3 : ℝ) / 4) * (ℓ + 1) ^ 2) :
    (S : ℝ) ≤ (2 * (A + 11) * cb + 640 + cb) * (N + 1) ^ ((3 : ℝ) / 4) *
      (2 : ℝ) ^ (cW * lm ^ 3) * (ℓ + 1) ^ 3 := by
  set T := (N + 1) ^ ((3 : ℝ) / 4)
  set E := (2 : ℝ) ^ (cW * lm ^ 3)
  have hT : 1 ≤ T := Real.one_le_rpow (by linarith) (by norm_num)
  have hE : 1 ≤ E := Real.one_le_rpow (by norm_num) (by positivity)
  have hS' : (S : ℝ) ≤ ((K1 : ℝ) + 7) * (2 * ((W : ℝ) * Xi)) + Ch + Xi := by
    have : ((S : ℕ) : ℝ) ≤ (((4 + K1) * (2 * (W * Xi)) + 3 * (2 * (W * Xi)) + Ch + Xi : ℕ) : ℝ) := by
      exact_mod_cast hS
    push_cast at this; linarith
  have hW0 : (0 : ℝ) ≤ W := Nat.cast_nonneg _
  have hX0 : (0 : ℝ) ≤ Xi := Nat.cast_nonneg _
  have hA0 : (0 : ℝ) ≤ A := Nat.cast_nonneg _
  have hl1 : 1 ≤ ℓ + 1 := by linarith
  have hl2 : ℓ ^ 2 ≤ (ℓ + 1) ^ 2 := by nlinarith
  have hl3 : (ℓ + 1) ^ 2 ≤ (ℓ + 1) ^ 3 := by nlinarith
  have hK : (K1 : ℝ) + 7 ≤ (A + 11) * (ℓ + 1) := by nlinarith
  have hWX : (W : ℝ) * Xi ≤ E * (cb * T * ℓ ^ 2) := mul_le_mul hW hXi hX0 (by positivity)
  have hcbT : 0 ≤ cb * T := by positivity
  have h1 : ((K1 : ℝ) + 7) * (2 * ((W : ℝ) * Xi)) ≤
      2 * (A + 11) * cb * T * E * (ℓ + 1) ^ 3 := by
    have a : ((K1 : ℝ) + 7) * (2 * ((W : ℝ) * Xi)) ≤
        ((A + 11) * (ℓ + 1)) * (2 * (E * (cb * T * ℓ ^ 2))) :=
      mul_le_mul hK (by linarith) (by positivity) (by positivity)
    have b : ((A + 11) * (ℓ + 1)) * (2 * (E * (cb * T * ℓ ^ 2))) ≤
        ((A + 11) * (ℓ + 1)) * (2 * (E * (cb * T * (ℓ + 1) ^ 2))) := by gcongr
    have e : ((A + 11) * (ℓ + 1)) * (2 * (E * (cb * T * (ℓ + 1) ^ 2))) =
        2 * (A + 11) * cb * T * E * (ℓ + 1) ^ 3 := by ring
    linarith
  have h2 : (Ch : ℝ) ≤ 640 * T * E * (ℓ + 1) ^ 3 := by
    have : 640 * T * (ℓ + 1) ^ 2 ≤ 640 * T * E * (ℓ + 1) ^ 3 := by
      have a : (ℓ + 1) ^ 2 ≤ E * (ℓ + 1) ^ 3 := by nlinarith
      have : 0 ≤ 640 * T := by positivity
      nlinarith
    linarith
  have h3 : (Xi : ℝ) ≤ cb * T * E * (ℓ + 1) ^ 3 := by
    have a : ℓ ^ 2 ≤ E * (ℓ + 1) ^ 3 := by nlinarith
    have : cb * T * ℓ ^ 2 ≤ cb * T * (E * (ℓ + 1) ^ 3) := mul_le_mul_of_nonneg_left a hcbT
    nlinarith
  have e : (2 * (A + 11) * cb + 640 + cb) * T * E * (ℓ + 1) ^ 3 =
      2 * (A + 11) * cb * T * E * (ℓ + 1) ^ 3 + 640 * T * E * (ℓ + 1) ^ 3 +
        cb * T * E * (ℓ + 1) ^ 3 := by ring
  linarith

/-- `scB` is monotone in the constant. -/
lemma scB_mono {c c' N lm L : ℝ} (hc : 0 ≤ c) (hcc : c ≤ c') (hN : 0 ≤ N) (hlm : 0 ≤ lm)
    (hL : 0 ≤ L) :
    c * (N + 1) ^ ((3 : ℝ) / 4) * (2 : ℝ) ^ (c * lm ^ 3) * (L + 1) ^ c ≤
      c' * (N + 1) ^ ((3 : ℝ) / 4) * (2 : ℝ) ^ (c' * lm ^ 3) * (L + 1) ^ c' := by
  have h1 : (2 : ℝ) ^ (c * lm ^ 3) ≤ (2 : ℝ) ^ (c' * lm ^ 3) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith [pow_nonneg hlm 3])
  have h2 : (L + 1) ^ c ≤ (L + 1) ^ c' := Real.rpow_le_rpow_of_exponent_le (by linarith) hcc
  have hT : 0 ≤ (N + 1) ^ ((3 : ℝ) / 4) := by positivity
  have hc' : 0 ≤ c' := hc.trans hcc
  have h3 : 0 ≤ c' * (N + 1) ^ ((3 : ℝ) / 4) := by positivity
  have h4 : 0 ≤ c' * (N + 1) ^ ((3 : ℝ) / 4) * 2 ^ (c' * lm ^ 3) := by positivity
  gcongr

lemma chan_real {nU : ℕ} (L : LocalSystem nU) (hJ : L.J = JG x) (hT : Fintype.card L.Ty = 16 * tyB x) :
    (Fintype.card L.Chan : ℝ) ≤ 640 * ((x.Ngen : ℝ) + 1) ^ ((3 : ℝ) / 4) * ((ell x.Ngen : ℝ) + 1) ^ 2 := by
  have h1 := card_chan_le L
  have h2 := JG_sq_le (x := x)
  have h3 : (tyB x : ℝ) ≤ 10 * ((ell x.Ngen : ℝ) + 1) ^ 2 := by exact_mod_cast tyB_le (x := x)
  have h1'' : (Fintype.card L.Chan : ℝ) ≤ (L.J : ℝ) * L.J * (Fintype.card L.Ty : ℝ) := by
    exact_mod_cast h1
  have e1 : (L.J : ℝ) = JG x := by rw [hJ]
  have e2 : (Fintype.card L.Ty : ℝ) = 16 * (tyB x : ℝ) := by rw [hT]; push_cast; ring
  have h1' : (Fintype.card L.Chan : ℝ) ≤ (JG x : ℝ) * JG x * (16 * (tyB x : ℝ)) := by
    rw [e1, e2] at h1''; exact h1''
  have hty : (0 : ℝ) ≤ tyB x := Nat.cast_nonneg _
  have hJJ : (0 : ℝ) ≤ (JG x : ℝ) * JG x := by positivity
  calc (Fintype.card L.Chan : ℝ) ≤ (JG x : ℝ) * JG x * (16 * (tyB x : ℝ)) := h1'
    _ ≤ (4 * ((x.Ngen : ℝ) + 1) ^ ((3 : ℝ) / 4)) * (16 * (10 * ((ell x.Ngen : ℝ) + 1) ^ 2)) :=
        mul_le_mul h2 (by linarith) (by positivity) (by positivity)
    _ = _ := by ring

lemma JG_one (h : x.Ngen = 0) : JG x = 1 := by
  unfold JG; rw [h]; simp

lemma chan_empty {nU : ℕ} (L : LocalSystem nU) (hJ : L.J = 1) : Fintype.card L.Chan = 0 := by
  rw [Fintype.card_eq_zero_iff]
  refine ⟨fun γ => ?_⟩
  have h1 := γ.2
  have : γ.1.1 = γ.1.2.1 := by
    have a := γ.1.1.2; have b := γ.1.2.1.2
    exact Fin.ext (by omega)
  exact h1 this

/-- With one block, the scope consists of the `y_u` of the block. -/
lemma scope_one {nU : ℕ} (L : LocalSystem nU) (o : L.OuterData) (hJ : L.J = 1) (g : Fin L.J) :
    (L.scope o g).card ≤ nU := by
  refine (scope_card L o g).trans ?_
  have : ∑ γ ∈ Finset.univ.filter (fun γ : L.Chan => γ.1.1 = g ∨ γ.1.2.1 = g), L.nVar o γ = 0 := by
    have : (Finset.univ : Finset L.Chan) = ∅ := by
      rw [Finset.univ_eq_empty_iff, ← Fintype.card_eq_zero_iff]; exact chan_empty L hJ
    simp [this]
  rw [this, zero_add]
  exact (Finset.card_filter_le _ _).trans (by simp)

lemma cellU_count_Lsys (S : List (Row (keyData x C))) (X : Expo.Cand (nPV x C b)) (g : Fin (JG x)) :
    (Finset.univ.filter fun u => (Lsys b S X).blk ((Lsys b S X).cellU u) = g).card ≤
      blkSizeOf (Lsys b S X) g := by
  unfold blkSizeOf
  refine Finset.card_le_card_of_injOn (fun u => (Lsys b S X).cellU u) ?_ ?_
  · intro u hu
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hu ⊢
    exact hu
  · intro u _ u' _ h
    simpa [Lsys] using h

/-- **Scopes** of both systems. -/
theorem scopes_G (B C : ℕ) (hB : 1 ≤ B) (hC : 1 ≤ C) : ∃ c : ℝ, 3 ≤ c ∧ ∀ x : RedInput, x.Hyp B C →
    NF.Defined x →
    let scB : ℝ := c * ((x.Ngen : ℝ) + 1) ^ ((3 : ℝ) / 4) * (2 : ℝ) ^ (c * (x.lamR : ℝ) ^ 3) *
      ((ell x.Ngen : ℝ) + 1) ^ c
    ∀ b ∈ extBranches (keyData x C) (params x),
      (∀ X ∈ candSetG x C b, ∀ o ∈ admSetM x C b X, ∀ g,
        (((Lsys b (rowsOf (P := params x) b) X).scope o g).card : ℝ) ≤ scB) ∧
      ∀ S : List (Row (keyData x C)), RowHyp (P := params x) b S → ∀ o ∈ admSetT x C b S, ∀ g,
        (((Ltr b S).scope o g).card : ℝ) ≤ scB := by
  obtain ⟨A, hA⟩ := MRL_le B C hC
  obtain ⟨cW, hcW0, hW⟩ := Enc8PayloadG.encPayloadGM B C hB hC
  obtain ⟨cb, hcb0, hcb⟩ := Enc8Blocks.blocks_counts B C hB hC
  set K : ℝ := 2 * ((6 * A : ℕ) + 11) * cb + 640 + cb
  set c : ℝ := max cW (max 3 K)
  have c1 : cW ≤ c := le_max_left _ _
  have c2 : (3 : ℝ) ≤ c := le_max_of_le_right (le_max_left _ _)
  have c3 : K ≤ c := le_max_of_le_right (le_max_right _ _)
  refine ⟨c, c2, ?_⟩
  intro x hx hD scB b hb
  have hlamR : (x.lamR : ℝ) = ((params x).lam : ℝ) := rfl
  set ℓ : ℝ := (ell x.Ngen : ℝ)
  set lm : ℝ := (x.lamR : ℝ)
  have hℓ0 : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg _
  have hlm0 : (0 : ℝ) ≤ lm := Nat.cast_nonneg _
  have hN0 : (0 : ℝ) ≤ x.Ngen := Nat.cast_nonneg _
  have hscB0 : 0 ≤ scB := by positivity
  -- the final step from the arithmetic bound
  have fin : ∀ (Sc K1 W Xi Ch : ℕ),
      Sc ≤ (4 + K1) * (2 * (W * Xi)) + 3 * (2 * (W * Xi)) + Ch + Xi →
      K1 ≤ 6 * (A * ell x.Ngen) + 4 → (W : ℝ) ≤ (2 : ℝ) ^ (cW * lm ^ 3) →
      (Xi : ℝ) ≤ cb * ((x.Ngen : ℝ) + 1) ^ ((3 : ℝ) / 4) * ℓ ^ 2 →
      (Ch : ℝ) ≤ 640 * ((x.Ngen : ℝ) + 1) ^ ((3 : ℝ) / 4) * (ℓ + 1) ^ 2 → (Sc : ℝ) ≤ scB := by
    intro Sc K1 W Xi Ch hS hK1 hW hX hCh
    have hK1' : (K1 : ℝ) ≤ ((6 * A : ℕ) : ℝ) * ℓ + 4 := by
      have : ((K1 : ℕ) : ℝ) ≤ ((6 * (A * ell x.Ngen) + 4 : ℕ) : ℝ) := by exact_mod_cast hK1
      push_cast at this ⊢; linarith
    have h := scope_real_arith Sc K1 (6 * A) W Xi Ch ℓ x.Ngen lm cW cb hℓ0 hN0 hlm0 hcW0.le hcb0.le
      hS hK1' hW hX hCh
    refine h.trans ?_
    have hl1 : (1 : ℝ) ≤ ℓ + 1 := by linarith
    have hp : (ℓ + 1) ^ (3 : ℕ) ≤ (ℓ + 1) ^ c := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hl1 (by push_cast; linarith)
    have hE : (2 : ℝ) ^ (cW * lm ^ 3) ≤ (2 : ℝ) ^ (c * lm ^ 3) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith [pow_nonneg hlm0 3])
    have hT : (0 : ℝ) ≤ ((x.Ngen : ℝ) + 1) ^ ((3 : ℝ) / 4) := by positivity
    have hK0 : (0 : ℝ) ≤ K := by positivity
    show K * ((x.Ngen : ℝ) + 1) ^ ((3 : ℝ) / 4) * (2 : ℝ) ^ (cW * lm ^ 3) * (ℓ + 1) ^ 3 ≤ scB
    show _ ≤ c * ((x.Ngen : ℝ) + 1) ^ ((3 : ℝ) / 4) * (2 : ℝ) ^ (c * lm ^ 3) * (ℓ + 1) ^ c
    gcongr
  -- block sizes
  have hXi : ∀ nrows ≤ nrw (P := params x) b, 1 ≤ x.Ngen → ∀ g : Fin (JG x),
      ((univ.filter fun δ => blkG x C b nrows δ = g).card : ℝ) ≤
        cb * ((x.Ngen : ℝ) + 1) ^ ((3 : ℝ) / 4) * ℓ ^ 2 := by
    intro nrows hn hN1 g
    refine ((hcb x hx hD hN1 b hb nrows hn).2 g).trans ?_
    have : (x.Ngen : ℝ) ^ ((3 : ℝ) / 4) ≤ ((x.Ngen : ℝ) + 1) ^ ((3 : ℝ) / 4) :=
      Real.rpow_le_rpow hN0 (by linarith) (by norm_num)
    have : 0 ≤ ℓ ^ 2 := by positivity
    gcongr
  have hWp := hW x hx hD b hb
  refine ⟨fun X hX o ho g => ?_, fun S hS o ho g => ?_⟩
  · have ha : AdmG _ _ _ _ _ _ _ o := (Finset.mem_filter.1 ho).2
    by_cases hN : x.Ngen = 0
    · have h1 := scope_one (Lsys b (rowsOf (P := params x) b) X) o (JG_one hN) g
      have hU : x.U.card ≤ x.I0.n0 := Batch7.Proofs.k_le x
      have : x.I0.n0 = 0 := by have := hN; unfold RedInput.Ngen at this; omega
      have h0 : ((Lsys b (rowsOf (P := params x) b) X).scope o g).card = 0 := by omega
      rw [h0]; simpa using hscB0
    · have hs := scope_le_admG ha g _ (by convert cellU_count_Lsys (rowsOf (P := params x) b) X g)
      have hm := rowsOf_length_le (x := x) (C := C) (b := b)
      refine fin _ _ _ _ _ hs (clog_link_le (card_link_Lsys _ X) (hA x hx b hb _ hm)) ?_ ?_ ?_
      · rw [show lm = ((params x).lam : ℝ) from rfl]; exact (hWp.1 X hX).2.2
      · exact hXi _ hm (by omega) g
      · exact chan_real _ rfl card_TyG
  · have ha : AdmG _ _ _ _ _ _ _ o := (Finset.mem_filter.1 ho).2
    by_cases hN : x.Ngen = 0
    · have h1 := scope_one (Ltr b S) o (JG_one hN) g
      have h0 : ((Ltr b S).scope o g).card = 0 := by omega
      rw [h0]; simpa using hscB0
    · have hu : (Finset.univ.filter fun u => (Ltr b S).blk ((Ltr b S).cellU u) = g).card ≤
          blkSizeOf (Ltr b S) g := by simp
      have hs := scope_le_admG ha g _ hu
      refine fin _ _ _ _ _ hs (clog_link_le (card_link_Ltr S) (hA x hx b hb _ hS.1)) ?_ ?_ ?_
      · rw [show lm = ((params x).lam : ℝ) from rfl]; exact (hWp.2 S hS).2.2
      · exact hXi _ hS.1 (by omega) g
      · exact chan_real _ rfl card_TyG

end

end Enc8ParamsG

end G

end PaperII.Batch8
