/-
Proof of `lem:truncation` (`PaperII.Batch1.LemTruncation`), following the paper: `|Δ_ρ| ≤ 2^{1-ρ}`
(a nonzero polynomial of degree `< b` has fewer than `b` roots), the grades of a test sum to the
test, and a product of total grade above `R = 2K` is at most `2^{-K} Π_i 2 · 2^{-⌊ρ_i/2⌋}`, whose
sum over all grades is at most `8^{M_t} ≤ 16^M`. Does not depend on `TandonHyp`.
-/
import PaperII.Spec.Batch1

namespace PaperII.Batch1.TruncationProof

open Truncation Polynomial

section Field

variable {F : Type} [Field F] {b : ℕ}

/-- The pairs `(ξ, f_x(ξ))`: as many as field elements. -/
lemma card_pairs_eq (x : Fin b → Bool) :
    Nat.card {p : F × F // wordPoly x p.1 = p.2 ∧ wordPoly x p.1 = p.2} = Nat.card F := by
  apply Nat.card_congr
  exact
    { toFun := fun p => p.1.1
      invFun := fun ξ => ⟨(ξ, wordPoly x ξ), rfl, rfl⟩
      left_inv := fun p => by
        obtain ⟨⟨ξ, ζ⟩, h, -⟩ := p
        simp only at h
        subst h; rfl
      right_inv := fun ξ => rfl }

/-- The difference polynomial `f_x - f_{x'}`. -/
noncomputable def diffPoly (x x' : Fin b → Bool) : F[X] :=
  ∑ j : Fin b, C ((if x j then 1 else 0) - (if x' j then 1 else 0)) * X ^ (j : ℕ)

lemma eval_diffPoly (x x' : Fin b → Bool) (ξ : F) :
    (diffPoly x x').eval ξ = wordPoly x ξ - wordPoly x' ξ := by
  simp only [diffPoly, wordPoly, eval_finsetSum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  cases x j <;> cases x' j <;> simp

lemma diffPoly_ne_zero {x x' : Fin b → Bool} (h : x ≠ x') : diffPoly (F := F) x x' ≠ 0 := by
  obtain ⟨j, hj⟩ : ∃ j, x j ≠ x' j := by
    by_contra hc; push Not at hc; exact h (funext hc)
  intro h0
  have := congrArg (fun P : F[X] => P.coeff j) h0
  simp only [diffPoly, finsetSum_coeff, coeff_C_mul, coeff_X_pow, coeff_zero] at this
  rw [Finset.sum_eq_single j] at this
  · revert this hj
    cases x j <;> cases x' j <;> simp
  · intro i _ hij
    have : (j : ℕ) ≠ i := fun e => hij (Fin.ext e.symm)
    simp [this]
  · simp

lemma natDegree_diffPoly_lt (x x' : Fin b → Bool) (hb : 1 ≤ b) :
    (diffPoly (F := F) x x').natDegree ≤ b - 1 := by
  apply natDegree_sum_le_of_forall_le
  intro j _
  refine (natDegree_C_mul_le _ _).trans ?_
  simp only [natDegree_X_pow]
  omega

lemma card_pairs_le [Finite F] {x x' : Fin b → Bool} (h : x ≠ x') (hb : 1 ≤ b) :
    Nat.card {p : F × F // wordPoly x p.1 = p.2 ∧ wordPoly x' p.1 = p.2} ≤ b := by
  classical
  let _ := Fintype.ofFinite F
  have e : {p : F × F // wordPoly x p.1 = p.2 ∧ wordPoly x' p.1 = p.2} ≃
      {ξ : F // ξ ∈ Finset.univ.filter fun ξ => (diffPoly x x').eval ξ = 0} :=
    { toFun := fun p => ⟨p.1.1, by
        obtain ⟨⟨ξ, ζ⟩, h1, h2⟩ := p
        simp [eval_diffPoly, h1, h2]⟩
      invFun := fun ξ => ⟨(ξ.1, wordPoly x ξ.1), rfl, by
        obtain ⟨ξ, hξ⟩ := ξ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, eval_diffPoly, sub_eq_zero] at hξ
        exact hξ.symm⟩
      left_inv := fun p => by
        obtain ⟨⟨ξ, ζ⟩, h1, -⟩ := p
        simp only at h1
        subst h1; rfl
      right_inv := fun ξ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  have hZ := card_le_degree_of_subset_roots (p := diffPoly (F := F) x x')
    (Z := Finset.univ.filter fun ξ => (diffPoly x x').eval ξ = 0) (by
      intro ξ hξ
      have hξ' : ξ ∈ Finset.univ.filter fun ξ => (diffPoly x x').eval ξ = 0 := hξ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hξ'
      exact (mem_roots (diffPoly_ne_zero h)).2 hξ')
  have := natDegree_diffPoly_lt (F := F) x x' hb
  omega

end Field

lemma card_galois (b ρ : ℕ) (hρ : 1 ≤ ρ) :
    Nat.card (GaloisField 2 (fieldDeg b ρ)) = 2 ^ (fieldDeg b ρ) :=
  GaloisField.card 2 _ (by unfold fieldDeg; omega)

lemma eta_zero (b : ℕ) (x x' : Fin b → Bool) : eta b x x' 0 = 0 := by simp [Truncation.eta]

lemma eta_self (b : ℕ) (x : Fin b → Bool) (r : ℕ) (hr : 1 ≤ r) : eta b x x r = 1 := by
  unfold Truncation.eta
  have hr0 : r ≠ 0 := by omega
  simp only [hr0, ↓reduceIte]
  split_ifs with h
  · rfl
  · rw [card_pairs_eq (F := GaloisField 2 (fieldDeg b r)), card_galois b r hr]
    have : (0 : ℚ) < 2 ^ fieldDeg b r := by positivity
    push_cast
    exact div_self this.ne'

lemma eta_ne (b : ℕ) (hb : 1 ≤ b) {x x' : Fin b → Bool} (h : x ≠ x') (r : ℕ) :
    0 ≤ eta b x x' r ∧ eta b x x' r ≤ (1 / 2) ^ (r + 1) := by
  unfold Truncation.eta
  split_ifs with h0 h1
  · exact ⟨le_rfl, by positivity⟩
  · exact ⟨le_rfl, by positivity⟩
  · refine ⟨by positivity, ?_⟩
    have hc := card_pairs_le (F := GaloisField 2 (fieldDeg b r)) h hb
    rw [card_galois b r (by omega)]
    have h2b : 2 * b ≤ 2 ^ Nat.clog 2 (2 * b) := Nat.le_pow_clog (by norm_num) _
    have h2b' : (2 * b : ℚ) ≤ 2 ^ Nat.clog 2 (2 * b) := by exact_mod_cast h2b
    have hc' : (Nat.card {p : GaloisField 2 (fieldDeg b r) × GaloisField 2 (fieldDeg b r) //
        wordPoly x p.1 = p.2 ∧ wordPoly x' p.1 = p.2} : ℚ) ≤ b := by exact_mod_cast hc
    have hbq : (1 : ℚ) ≤ b := by exact_mod_cast hb
    rw [div_le_iff₀ (by positivity)]
    unfold fieldDeg
    push_cast
    calc _ ≤ (b : ℚ) := hc'
      _ = (1 / 2) ^ (r + 1) * (2 ^ r * (2 * b)) := by
          have : (1 / 2 : ℚ) ^ r * 2 ^ r = 1 := by rw [← mul_pow]; norm_num
          rw [pow_succ]; linear_combination (-(b : ℚ)) * this
      _ ≤ (1 / 2) ^ (r + 1) * (2 ^ r * 2 ^ Nat.clog 2 (2 * b)) := by gcongr
      _ = _ := by rw [pow_add]; ring

/-- `|Δ_ρ| ≤ 2^{1-ρ}`, written `2 (1/2)^ρ`. -/
lemma abs_delta_le (t : EqTest) (ρ : ℕ) : |delta t ρ| ≤ 2 * (1 / 2) ^ ρ := by
  unfold delta
  by_cases hx : t.x = t.x'
  · obtain ⟨b, hb, x, x'⟩ := t
    simp only at hx ⊢
    subst hx
    rcases Nat.lt_or_ge ρ 2 with hρ | hρ
    · interval_cases ρ
      · simp [eta_zero]
      · simp [eta_zero, eta_self _ _ 1 le_rfl]
    · rw [eta_self _ _ ρ (by omega), eta_self _ _ (ρ - 1) (by omega)]
      simp
  · have h1 := eta_ne t.b t.hb hx ρ
    have h2 := eta_ne t.b t.hb hx (ρ - 1)
    have h3 : (1 / 2 : ℚ) ^ (ρ - 1 + 1) ≤ 2 * (1 / 2) ^ ρ := by
      rcases Nat.eq_zero_or_pos ρ with h | h
      · subst h; norm_num
      · rw [Nat.sub_add_cancel h]; linarith [pow_nonneg (by norm_num : (0 : ℚ) ≤ 1 / 2) ρ]
    have h4 : (1 / 2 : ℚ) ^ (ρ + 1) ≤ 2 * (1 / 2) ^ ρ := by
      rw [pow_succ]; linarith [pow_nonneg (by norm_num : (0 : ℚ) ≤ 1 / 2) ρ]
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

lemma sum_Icc_telescope (g : ℕ → ℚ) (n : ℕ) :
    ∑ ρ ∈ Finset.Icc 1 n, (g ρ - g (ρ - 1)) = g n - g 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), ih]; simp

/-- The terms of grades `1, …, b` sum to the test. -/
lemma sum_delta (t : EqTest) : ∑ ρ ∈ Finset.Icc 1 t.b, delta t ρ = t.ind := by
  unfold delta
  rw [sum_Icc_telescope (fun ρ => Truncation.eta t.b t.x t.x' ρ), eta_zero, sub_zero]
  unfold Truncation.eta EqTest.ind
  have hb0 : t.b ≠ 0 := by have := t.hb; omega
  simp [hb0]

lemma sum_half_pow_div_two (N : ℕ) :
    ∑ ρ ∈ Finset.range (2 * N), (1 / 2 : ℚ) ^ (ρ / 2) = 4 - 4 * (1 / 2) ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      show (2 * N + 1) / 2 = N by omega, show 2 * N / 2 = N by omega, pow_succ]
    ring

lemma sum_weight_le (b : ℕ) : ∑ ρ ∈ Finset.Icc 1 b, 2 * (1 / 2 : ℚ) ^ (ρ / 2) ≤ 8 := by
  have h1 : Finset.Icc 1 b ⊆ Finset.range (2 * b + 1) := by
    intro ρ hρ; simp only [Finset.mem_Icc] at hρ; simp only [Finset.mem_range]; omega
  rw [← Finset.mul_sum]
  have h2 : ∑ ρ ∈ Finset.Icc 1 b, (1 / 2 : ℚ) ^ (ρ / 2) ≤
      ∑ ρ ∈ Finset.range (2 * (b + 1)), (1 / 2 : ℚ) ^ (ρ / 2) :=
    Finset.sum_le_sum_of_subset_of_nonneg (h1.trans (Finset.range_subset_range.2 (by omega)))
      (fun _ _ _ => by positivity)
  rw [sum_half_pow_div_two] at h2
  have : (0 : ℚ) ≤ 4 * (1 / 2) ^ (b + 1) := by positivity
  linarith

/-- A product of total grade above `2K` is small: `Π 2^{1-ρ_i} ≤ 2^{-K} Π 2 (1/2)^{⌊ρ_i/2⌋}`. -/
lemma prod_split {n : ℕ} (ρ : Fin n → ℕ) (K : ℕ) (h : ¬ ∑ i, ρ i ≤ 2 * K) :
    ∏ i, 2 * (1 / 2 : ℚ) ^ ρ i ≤ (1 / 2) ^ K * ∏ i, 2 * (1 / 2 : ℚ) ^ (ρ i / 2) := by
  have e : ∀ i, 2 * (1 / 2 : ℚ) ^ ρ i = (1 / 2) ^ ((ρ i + 1) / 2) * (2 * (1 / 2) ^ (ρ i / 2)) := by
    intro i
    rw [show ρ i = (ρ i + 1) / 2 + ρ i / 2 by omega, pow_add]
    rw [show ((ρ i + 1) / 2 + ρ i / 2 + 1) / 2 = (ρ i + 1) / 2 by omega,
      show ((ρ i + 1) / 2 + ρ i / 2) / 2 = ρ i / 2 by omega]
    ring
  simp_rw [e]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have : ∀ i, ρ i ≤ 2 * ((ρ i + 1) / 2) := fun i => by omega
  have h2 : ∑ i, ρ i ≤ 2 * ∑ i, (ρ i + 1) / 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => this i
  have hK : K ≤ ∑ i, (ρ i + 1) / 2 := by omega
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by norm_num) (by norm_num) hK)
    (Finset.prod_nonneg fun _ _ => by positivity)

lemma term_bound (T : EqTerm) (K M : ℕ) (hM : T.tests.length ≤ M) :
    |T.c * (T.tests.map EqTest.ind).prod - T.trunc (2 * K)| ≤ |T.c| * ((1 / 2) ^ K * 16 ^ M) := by
  classical
  set n := T.tests.length
  set t : Fin n → EqTest := fun i => T.tests.get i
  have hprod : (T.tests.map EqTest.ind).prod =
      ∑ ρ ∈ Fintype.piFinset (fun i : Fin n => Finset.Icc 1 (t i).b), ∏ i, delta (t i) (ρ i) := by
    rw [← Finset.prod_univ_sum, ← Fin.prod_univ_fun_getElem]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [sum_delta]; rfl
  unfold EqTerm.trunc
  rw [hprod, ← mul_sub, ← Finset.sum_filter_add_sum_filter_not _ (fun ρ => ∑ i, ρ i ≤ 2 * K),
    add_sub_cancel_left, abs_mul]
  gcongr
  set A := Fintype.piFinset (fun i : Fin n => Finset.Icc 1 (t i).b)
  calc |∑ ρ ∈ A.filter (fun ρ => ¬ ∑ i, ρ i ≤ 2 * K), ∏ i, delta (t i) (ρ i)|
      ≤ ∑ ρ ∈ A.filter (fun ρ => ¬ ∑ i, ρ i ≤ 2 * K), |∏ i, delta (t i) (ρ i)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ ρ ∈ A.filter (fun ρ => ¬ ∑ i, ρ i ≤ 2 * K),
          (1 / 2) ^ K * ∏ i, 2 * (1 / 2 : ℚ) ^ (ρ i / 2) := by
        refine Finset.sum_le_sum fun ρ hρ => ?_
        rw [Finset.abs_prod]
        refine le_trans ?_ (prod_split ρ K (Finset.mem_filter.1 hρ).2)
        exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => abs_delta_le _ _
    _ ≤ ∑ ρ ∈ A, (1 / 2) ^ K * ∏ i, 2 * (1 / 2 : ℚ) ^ (ρ i / 2) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => by positivity)
    _ = (1 / 2) ^ K * ∏ i : Fin n, ∑ r ∈ Finset.Icc 1 (t i).b, 2 * (1 / 2 : ℚ) ^ (r / 2) := by
        rw [← Finset.mul_sum, Finset.prod_univ_sum]
    _ ≤ (1 / 2) ^ K * ∏ _i : Fin n, (16 : ℚ) := by
        gcongr with i
        exact (sum_weight_le _).trans (by norm_num)
    _ ≤ (1 / 2) ^ K * 16 ^ M := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        gcongr
        norm_num

lemma list_bound (K M : ℕ) (S : EqSum) (hS : ∀ T ∈ S, T.tests.length ≤ M) :
    |value S - trunc S (2 * K)| ≤ norm1 S * ((1 / 2) ^ K * 16 ^ M) := by
  induction S with
  | nil => simp [value, trunc, norm1]
  | cons T S ih =>
    simp only [value, trunc, norm1, List.map_cons, List.sum_cons] at ih ⊢
    have h1 := term_bound T K M (hS T (by simp))
    have h2 := ih fun T' hT' => hS T' (by simp [hT'])
    calc _ = |(T.c * (T.tests.map EqTest.ind).prod - T.trunc (2 * K)) +
          ((S.map fun T => T.c * (T.tests.map EqTest.ind).prod).sum -
            (S.map fun T => T.trunc (2 * K)).sum)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := add_le_add h1 h2
      _ = _ := by ring

end PaperII.Batch1.TruncationProof

open PaperII.Batch1.TruncationProof in
/-- **lem:truncation** (truncated equality tests). Does not depend on `TandonHyp`. -/
theorem PaperII.Batch1.lemTruncation : PaperII.Batch1.LemTruncation := by
  intro H1 M S hS hM
  refine (list_bound (H1 + 4 * M + 4) M S hM).trans ?_
  have hpos : (0 : ℚ) ≤ (1 / 2) ^ (H1 + 4 * M + 4) * 16 ^ M := by positivity
  calc Truncation.norm1 S * ((1 / 2) ^ (H1 + 4 * M + 4) * 16 ^ M)
      ≤ 2 ^ H1 * ((1 / 2) ^ (H1 + 4 * M + 4) * 16 ^ M) := mul_le_mul_of_nonneg_right hS hpos
    _ = 1 / 16 := by
      rw [show (16 : ℚ) ^ M = 2 ^ (4 * M) by rw [pow_mul]; norm_num, pow_add, pow_add]
      have e1 : (2 : ℚ) ^ H1 * (1 / 2) ^ H1 = 1 := by rw [← mul_pow]; norm_num
      have e2 : (1 / 2 : ℚ) ^ (4 * M) * 2 ^ (4 * M) = 1 := by rw [← mul_pow]; norm_num
      linear_combination ((1 / 2 : ℚ) ^ 4 * ((1 / 2) ^ (4 * M) * 2 ^ (4 * M))) * e1 +
        (1 / 2 : ℚ) ^ 4 * e2

#print axioms PaperII.Batch1.lemTruncation
