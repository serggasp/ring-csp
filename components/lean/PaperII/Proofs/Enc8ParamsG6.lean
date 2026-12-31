/-
Paper II, Appendix A, Part G, `enc:parameters`: crude bounds on the totals of
`tab:enc-G-links` (counts and lengths per kind), polynomial in `Z = (N + μ' + 2) Q` with
`Q = 2^{K_B λ³}`; they are used for the number of outer indices, where only `log₂` of the totals
enters.
-/
import PaperII.Proofs.Enc8ParamsG5

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace PaperII.Batch8

namespace G

namespace Enc8ParamsG

open Finset PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6 Enc8PayloadG

open Classical

noncomputable section

variable {B C : ℕ} {x : RedInput} {b : ExtBranch (keyData x C)}

/-- The scale `Z = (N + μ + 2) Q`. -/
abbrev Zs (B C : ℕ) (x : RedInput) (μ : ℕ) : ℕ := (x.Ngen + μ + 2) * Q B C x

lemma q_le_Z (μ : ℕ) : Q B C x ≤ Zs B C x μ := Nat.le_mul_of_pos_left _ (by omega)

lemma N_le_Z (μ : ℕ) : x.Ngen + μ + 2 ≤ Zs B C x μ := Nat.le_mul_of_pos_right _ (Q_pos B C x)

lemma Z_big (μ : ℕ) : 4096 ≤ Zs B C x μ := (Q_ge B C x 4096 le_rfl).trans (q_le_Z μ)

lemma Z_pos (μ : ℕ) : 1 ≤ Zs B C x μ := le_trans (by norm_num) (Z_big (B := B) (C := C) (x := x) μ)

lemma n_le_Z (μ : ℕ) : (keyData x C).n ≤ Zs B C x μ := by
  have h1 := n_le_N (x := x) (C := C)
  have h2 : 2 * (x.Ngen + μ + 2) ≤ Zs B C x μ := by
    rw [mul_comm 2]; exact Nat.mul_le_mul_left _ (Q_ge B C x 2 (by norm_num))
  omega

lemma r'_le_Z (hx : x.Hyp B C) (μ : ℕ) : (keyData x C).r' ≤ 3 * (max B 2) ^ 2 * Zs B C x μ := by
  have := r'_le_N hx
  have h2 : x.Ngen ≤ Zs B C x μ := by have := N_le_Z (B := B) (C := C) (x := x) μ; omega
  exact this.trans (Nat.mul_le_mul_left _ h2)

lemma h_le_Z (μ : ℕ) : (params x).h ≤ Zs B C x μ := (h_le_Q B C x).trans (q_le_Z μ)

lemma lam_le_Z (μ : ℕ) : (params x).lam ≤ Zs B C x μ := (lam_le_Q B C x).trans (q_le_Z μ)

lemma t_le_Z (μ : ℕ) {i : ℕ} (hi : i ≤ (params x).h) : (params x).t i ≤ Zs B C x μ :=
  (t_le_Q B C x hi).trans (q_le_Z μ)

lemma four_pow_le_Z (μ : ℕ) {i : ℕ} (hi : i ≤ (params x).h) : 4 ^ i ≤ Zs B C x μ :=
  (four_pow_le_Q B C x hi).trans (q_le_Z μ)

lemma nP_le_Z (μ : ℕ) (i : ℕ) : nP (keyData x C) (params x) i ≤ Zs B C x μ :=
  (Nat.div_le_self _ _).trans (n_le_Z μ)

lemma D_le_Z (hC : 1 ≤ C) (μ : ℕ) : DG x C ≤ Zs B C x μ := by
  unfold DG; exact (D_le_Q hC).trans (q_le_Z μ)

lemma ell_le_Z (μ : ℕ) : ell x.Ngen ≤ Zs B C x μ := by
  have := Enc8Blocks.clog_lt_self (x.Ngen + 2)
  have h2 := N_le_Z (B := B) (C := C) (x := x) μ
  show Nat.clog 2 (x.Ngen + 2) ≤ _
  omega

/-- A sum over `i < h` of terms at most `M`. -/
lemma sum_h_le (f : ℕ → ℕ) (M : ℕ) (hf : ∀ i < (params x).h, f i ≤ M) (μ : ℕ) :
    ∑ i ∈ range (params x).h, f i ≤ Zs B C x μ * M := by
  calc ∑ i ∈ range (params x).h, f i ≤ ∑ _i ∈ range (params x).h, M :=
        sum_le_sum fun i hi => hf i (mem_range.1 hi)
    _ = (params x).h * M := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (h_le_Z μ)

lemma sum_Icc_le (f : ℕ → ℕ) (M a : ℕ) (ha : a ≤ (params x).h) (hf : ∀ i ∈ Icc 1 a, f i ≤ M) (μ : ℕ) :
    ∑ i ∈ Icc 1 a, f i ≤ Zs B C x μ * M := by
  calc ∑ i ∈ Icc 1 a, f i ≤ ∑ _i ∈ Icc 1 a, M := sum_le_sum hf
    _ = a * M := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (ha.trans (h_le_Z μ))

lemma mRet_le_Z (μ : ℕ) : mRet (keyData x C) (params x) ≤ 3 * Zs B C x μ ^ 3 := by
  unfold mRet
  set Z := Zs B C x μ
  refine (sum_h_le _ (3 * Z * Z) (fun i hi => ?_) μ).trans (le_of_eq (by ring))
  have := t_le_Z (B := B) (C := C) (x := x) μ (i := i) hi.le
  have h2 := nP_le_Z (B := B) (C := C) (x := x) μ i
  have hZ := Z_big (B := B) (C := C) (x := x) μ
  exact Nat.mul_le_mul (by omega) h2

lemma mHost_le_Z (μ : ℕ) : mHost (keyData x C) (params x) ≤ 6 * Zs B C x μ ^ 4 := by
  unfold mHost
  set Z := Zs B C x μ
  refine (sum_h_le _ (6 * Z * Z * Z) (fun i hi => ?_) μ).trans (le_of_eq (by ring))
  have h1 := t_le_Z (B := B) (C := C) (x := x) μ (i := i) hi.le
  have h2 := nP_le_Z (B := B) (C := C) (x := x) μ i
  have h3 := four_pow_le_Z (B := B) (C := C) (x := x) μ (i := i) hi.le
  have hZ := Z_big (B := B) (C := C) (x := x) μ
  calc 2 * 4 ^ i * (2 * (params x).t i + 2) * nP (keyData x C) (params x) i
      ≤ 2 * Z * (3 * Z) * Z := Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) h2
    _ = 6 * Z * Z * Z := by ring

lemma div_ceil_le (len d : ℕ) (hd : 1 ≤ d) : (len + d - 1) / d ≤ len := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  rcases Nat.eq_zero_or_pos len with h | h
  · subst h; rw [Nat.div_eq_of_lt (by omega)]
  · apply Nat.div_le_of_le_mul
    obtain ⟨l, rfl⟩ : ∃ l, len = l + 1 := ⟨len - 1, by omega⟩
    have : (e + 1) * (l + 1) = e * l + e + l + 1 := by ring
    omega

/-- `c_id ≤ 5Q`. -/
lemma cidG_le (hx : x.Hyp B C) (hb : b ∈ extBranches (keyData x C) (params x)) (μ : ℕ) :
    cidG x C b ≤ 5 * Zs B C x μ := by
  unfold cidG
  refine Finset.sup_le fun zw _ => ?_
  simp only
  have h1 := div_ceil_le (relName zw.1 zw.2).length (max 1 ((params x).lam * pMass zw.2))
    (le_max_left _ _)
  have h2 : (relName zw.1 zw.2).length ≤ 5 * Q B C x := relName_le hx hb zw.1 zw.2
  have h3 := q_le_Z (B := B) (C := C) (x := x) μ
  omega

/-- `I_0 ≤ I_1`. -/
lemma I0G_le_I1G : I0G x C ≤ I1G x C := by
  unfold I0G
  refine Finset.sup_le fun pc hpc => ?_
  refine le_trans ?_ (Finset.le_sup (f := fun pc => (insListWord (insOf (x := x) (C := C) pc)).length) hpc)
  simp only [insListWord, List.length_flatMap]
  apply List.sum_le_sum
  intro ins _
  unfold insWord
  rw [List.length_append]
  rcases ins.2 with _ | κ <;> simp

lemma I0G_le_Z (hC : 1 ≤ C) (μ : ℕ) : I0G x C ≤ Zs B C x μ ^ 7 :=
  I0G_le_I1G.trans ((I1G_le_Q hC).trans (Nat.pow_le_pow_left (q_le_Z μ) 7))

lemma recPayMax_le (hb : b ∈ extBranches (keyData x C) (params x)) (μ : ℕ) {i : ℕ}
    (hi : i ≤ (params x).h) : recPayMax x C b i ≤ 8 * Zs B C x μ := by
  unfold recPayMax
  have : (univ : Finset (Fin (keyData x C).n)).sup (fun u => bW b (3 * 4 ^ i) u) ≤ 2 * Zs B C x μ := by
    refine Finset.sup_le fun u _ => ?_
    unfold bW
    have h1 := Enc8Blocks.clog_lt_self ((ball (params x) b (3 * 4 ^ i) u).card + 1)
    have h4 : 4 ^ i ≤ 4 ^ (params x).h := Nat.pow_le_pow_right (by norm_num) hi
    have h2 := ball_le_Q B C x hb (R := 3 * 4 ^ i) (by omega) u
    have h3 := q_le_Z (B := B) (C := C) (x := x) μ
    have h5 := Z_big (B := B) (C := C) (x := x) μ
    omega
  omega

lemma dBG_le (hC : 1 ≤ C) (μ : ℕ) : dBG x C ≤ 2 * Zs B C x μ := by
  have h1 := Enc8Blocks.clog_lt_self (DG x C + 1)
  have h2 := D_le_Z (B := B) (x := x) hC μ
  have h3 := Z_pos (B := B) (C := C) (x := x) μ
  unfold dBG; omega

lemma ddG_le (μ : ℕ) : ddG x ≤ 2 * Zs B C x μ ^ 2 := by
  unfold ddG Asm.dd
  have h1 : Nat.log 2 (params x).Be ≤ (params x).Be := (Nat.log_lt_self 2 (by
    show ell x.Ngen ^ 2 ≠ 0; have := Enc8Final.ell_pos' x.Ngen; positivity)).le
  rw [Nat.div_one]
  have h3 : (params x).Be ≤ Zs B C x μ ^ 2 := by
    show ell x.Ngen ^ 2 ≤ _; exact Nat.pow_le_pow_left (ell_le_Z μ) 2
  have h4 := Z_pos (B := B) (C := C) (x := x) μ
  have h5 : 1 ≤ Zs B C x μ ^ 2 := Nat.one_le_pow _ _ h4
  omega

lemma BarrG_le (μ : ℕ) : BarrG x C ≤ 12 * Zs B C x μ ^ 4 := by
  unfold BarrG
  set Z := Zs B C x μ
  have hZ : 4096 ≤ Z := Z_big μ
  have hs : ∀ a ≤ (params x).h, ∑ j ∈ Icc 1 a, (2 * (params x).lam * 4 ^ j + 1) ≤ Z * (3 * Z * Z) := by
    intro a ha
    refine sum_Icc_le _ _ a ha (fun j hj => ?_) μ
    have hj' : j ≤ (params x).h := (Finset.mem_Icc.1 hj).2.trans ha
    have h1 := four_pow_le_Z (B := B) (C := C) (x := x) μ hj'
    have h2 := lam_le_Z (B := B) (C := C) (x := x) μ
    have : 2 * (params x).lam * 4 ^ j ≤ 2 * Z * Z := Nat.mul_le_mul (by omega) h1
    nlinarith
  have hb1 := hs (params x).hbar (Nat.div_le_self _ _)
  have hb2 := hs (params x).h le_rfl
  have hn := n_le_Z (B := B) (C := C) (x := x) μ
  have hnP := nP_le_Z (B := B) (C := C) (x := x) μ (params x).hbar
  calc 2 * (keyData x C).n * ∑ j ∈ Icc 1 (params x).hbar, (2 * (params x).lam * 4 ^ j + 1) +
        2 * nP (keyData x C) (params x) (params x).hbar *
          ∑ j ∈ Icc 1 (params x).h, (2 * (params x).lam * 4 ^ j + 1)
      ≤ 2 * Z * (Z * (3 * Z * Z)) + 2 * Z * (Z * (3 * Z * Z)) :=
        Nat.add_le_add (Nat.mul_le_mul (by omega) hb1) (Nat.mul_le_mul (by omega) hb2)
    _ = 12 * Z ^ 4 := by ring

end

end Enc8ParamsG

end G

end PaperII.Batch8
