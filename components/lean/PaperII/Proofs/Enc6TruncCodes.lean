/-
Proof of `enc:trunc-codes` (Paper II, Appendix A): `EncTruncCodesM`, from `lem:truncation`
(`PaperII.Batch1.lemTruncation`) and `enc:codes` (`Enc6Codes`). Does not depend on `TandonHyp`.
-/
import PaperII.Proofs.Enc6Codes

namespace PaperII.Batch6.TruncCodesProof

open PaperII.Batch1 PaperII.Batch6 Truncation PaperII.Batch6.CodesProof

open Classical

/-! ### Denominators of the grades -/

/-- `q · 2^k` is an integer. -/
def DyInt (k : ℕ) (q : ℚ) : Prop := ∃ z : ℤ, q * 2 ^ k = z

lemma dyInt_mono {k k' : ℕ} {q : ℚ} (h : DyInt k q) (hk : k ≤ k') : DyInt k' q := by
  obtain ⟨z, hz⟩ := h
  refine ⟨z * 2 ^ (k' - k), ?_⟩
  have e : (2 : ℚ) ^ k' = 2 ^ k * 2 ^ (k' - k) := by rw [← pow_add]; congr 1; omega
  rw [e, ← mul_assoc, hz]
  push_cast; ring

lemma den_dvd_of_dyInt {k : ℕ} {q : ℚ} (h : DyInt k q) : q.den ∣ 2 ^ k := by
  obtain ⟨z, hz⟩ := h
  have hq : q = (z : ℚ) / ((2 ^ k : ℕ) : ℚ) := by
    rw [← hz]; push_cast; field_simp
  have := Rat.den_dvd z (2 ^ k : ℕ)
  rw [Rat.divInt_eq_div] at this
  push_cast at this hq
  rw [← hq] at this
  exact_mod_cast this

lemma dyInt_eta (b r : ℕ) (x x' : Fin b → Bool) : DyInt (r + Codes.lamW b) (eta b x x' r) := by
  unfold eta
  split_ifs with h0 h1 h2
  · exact ⟨0, by simp⟩
  · exact ⟨2 ^ (r + Codes.lamW b), by push_cast; ring⟩
  · exact ⟨0, by simp⟩
  · rw [TruncationProof.card_galois b r (by omega)]
    refine ⟨Nat.card {p : GaloisField 2 (fieldDeg b r) × GaloisField 2 (fieldDeg b r) //
        wordPoly x p.1 = p.2 ∧ wordPoly x' p.1 = p.2}, ?_⟩
    have : fieldDeg b r = r + Codes.lamW b := rfl
    rw [this]
    push_cast
    field_simp

lemma dyInt_delta (t : EqTest) (ρ : ℕ) (hρ : 1 ≤ ρ) : DyInt (ρ + Codes.lamW t.b) (delta t ρ) := by
  obtain ⟨z1, h1⟩ := dyInt_eta t.b ρ t.x t.x'
  obtain ⟨z2, h2⟩ := dyInt_eta t.b (ρ - 1) t.x t.x'
  refine ⟨z1 - 2 * z2, ?_⟩
  unfold delta
  have e : ρ + Codes.lamW t.b = (ρ - 1 + Codes.lamW t.b) + 1 := by omega
  rw [sub_mul, h1, e, pow_succ, ← mul_assoc, h2]
  push_cast; ring

lemma dyInt_prod {k : ℕ} (s : Finset (Fin k)) (q : Fin k → ℚ) (e : Fin k → ℕ)
    (h : ∀ i, DyInt (e i) (q i)) : DyInt (∑ i ∈ s, e i) (∏ i ∈ s, q i) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | insert a s ha ih =>
    obtain ⟨z, hz⟩ := ih
    obtain ⟨z', hz'⟩ := h a
    refine ⟨z' * z, ?_⟩
    rw [Finset.prod_insert ha, Finset.sum_insert ha, pow_add]
    calc (q a * ∏ i ∈ s, q i) * (2 ^ e a * 2 ^ ∑ i ∈ s, e i)
        = (q a * 2 ^ e a) * ((∏ i ∈ s, q i) * 2 ^ ∑ i ∈ s, e i) := by ring
      _ = _ := by rw [hz, hz']; push_cast; ring

/-! ### Counting grades -/

lemma geom_le (b : ℕ) : ∑ r ∈ Finset.Icc 1 b, (1 / 2 : ℚ) ^ r ≤ 1 := by
  have : ∀ b, ∑ r ∈ Finset.Icc 1 b, (1 / 2 : ℚ) ^ r = 1 - (1 / 2) ^ b := by
    intro b
    induction b with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih]
      ring
  rw [this]
  have : (0 : ℚ) ≤ (1 / 2) ^ b := by positivity
  linarith

/-! ### Coefficients of codes -/

lemma coef_form (w ρ : ℕ) (κ : Codes.Code) (hκ : κ ∈ Codes.codesOf w ρ) :
    ∃ e ≤ ρ + Codes.lamW w, κ.coef w = 1 / 2 ^ e ∨ κ.coef w = -1 / 2 ^ e := by
  obtain ⟨b, _, s, _, rfl⟩ := (mem_codesOf w ρ κ).mp hκ
  have hr : (⟨ρ, b, s⟩ : Codes.Code).rho' ≤ ρ := by
    unfold Codes.Code.rho'; dsimp only; split_ifs <;> omega
  unfold Codes.Code.coef
  by_cases h : (⟨ρ, b, s⟩ : Codes.Code).rho' < w
  · refine ⟨(⟨ρ, b, s⟩ : Codes.Code).rho' + Codes.lamW w, by omega, ?_⟩
    rw [if_pos h]
    cases b
    · right; simp; ring
    · left; simp
  · refine ⟨0, by omega, ?_⟩
    rw [if_neg h]
    cases b
    · right; simp
    · left; simp

lemma coef_prod {k : ℕ} (s : Finset (Fin k)) (c : Fin k → ℚ) (bd : Fin k → ℕ)
    (h : ∀ i, ∃ e ≤ bd i, c i = 1 / 2 ^ e ∨ c i = -1 / 2 ^ e) :
    ∃ ε ≤ ∑ i ∈ s, bd i, ∏ i ∈ s, c i = 1 / 2 ^ ε ∨ ∏ i ∈ s, c i = -1 / 2 ^ ε := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp, Or.inl (by simp)⟩
  | insert a s ha ih =>
    obtain ⟨ε, hε, hp⟩ := ih
    obtain ⟨e, he, hc⟩ := h a
    refine ⟨e + ε, by rw [Finset.sum_insert ha]; omega, ?_⟩
    rw [Finset.prod_insert ha, pow_add]
    rcases hc with hc | hc <;> rcases hp with hp | hp <;> rw [hc, hp]
    · left; field_simp
    · right; field_simp
    · right; field_simp
    · left; field_simp

/-! ### The statement -/

theorem encTruncCodesM : EncTruncCodesM := by
  have hcodes := CodesProof.encCodesM
  refine ⟨?_, ?_⟩
  · intro H1 M S hn hM
    simp only
    refine ⟨PaperII.Batch1.lemTruncation H1 M S hn hM, ?_⟩
    intro T _ ρ hρ
    rw [Finset.mem_filter, Fintype.mem_piFinset] at hρ
    have h1 : ∀ i, 1 ≤ ρ i := fun i => (Finset.mem_Icc.mp (hρ.1 i)).1
    refine ⟨?_, ?_, ?_⟩
    · rw [Finset.abs_prod]
      apply Finset.prod_le_one₀ (fun i _ => abs_nonneg _)
      intro i _
      refine (TruncationProof.abs_delta_le _ _).trans ?_
      have : (1 / 2 : ℚ) ^ ρ i ≤ 1 / 2 := by
        calc (1 / 2 : ℚ) ^ ρ i ≤ (1 / 2) ^ 1 :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) (h1 i)
          _ = 1 / 2 := by norm_num
      linarith
    · exact den_dvd_of_dyInt (dyInt_prod Finset.univ _ _ fun i => dyInt_delta _ _ (h1 i))
    · rw [Finset.sum_add_distrib]; have := hρ.2; omega
  · intro k E R'
    refine ⟨?_, ?_, ?_⟩
    · intro ρ hρ
      rw [← Finset.prod_univ_sum (t := fun i => Codes.codesOf (E i).b (ρ i))
        (f := fun i κ => κ.term (E i).b (E i).x (E i).x')]
      apply Finset.prod_congr rfl
      intro i _
      exact ((hcodes.2.1 (E i).b (ρ i) (E i).hb (hρ i).1 (hρ i).2).1 (E i).x (E i).x').symm
    · have hq : ((∑ ρ ∈ (Fintype.piFinset fun i => Finset.Icc 1 (E i).b).filter
          (fun ρ => ∑ i, ρ i ≤ R'),
          (Fintype.piFinset (fun i => Codes.codesOf (E i).b (ρ i))).card : ℕ) : ℚ) ≤
          2 ^ (3 * R' + ∑ i, (2 * Codes.lamW (E i).b + 1)) := by
        push_cast
        have hterm : ∀ ρ ∈ (Fintype.piFinset fun i => Finset.Icc 1 (E i).b).filter
            (fun ρ => ∑ i, ρ i ≤ R'),
            ((Fintype.piFinset (fun i => Codes.codesOf (E i).b (ρ i))).card : ℚ) ≤
              2 ^ (3 * R' + ∑ i, (2 * Codes.lamW (E i).b + 1)) * ∏ i, (1 / 2 : ℚ) ^ ρ i := by
          intro ρ hρ
          rw [Finset.mem_filter, Fintype.mem_piFinset] at hρ
          rw [Fintype.card_piFinset]
          push_cast
          have hc : ∀ i, ((Codes.codesOf (E i).b (ρ i)).card : ℚ) ≤
              2 ^ (2 * ρ i + 2 * Codes.lamW (E i).b + 1) := by
            intro i
            have := (hcodes.2.1 (E i).b (ρ i) (E i).hb (Finset.mem_Icc.mp (hρ.1 i)).1
              (Finset.mem_Icc.mp (hρ.1 i)).2).2.2.2
            exact_mod_cast this
          refine (Finset.prod_le_prod₀ (fun i _ => by positivity) (fun i _ => hc i)).trans ?_
          have e1 : ∏ i, (2 : ℚ) ^ (2 * ρ i + 2 * Codes.lamW (E i).b + 1) =
              2 ^ (2 * ∑ i, ρ i) * 2 ^ (∑ i, (2 * Codes.lamW (E i).b + 1)) := by
            rw [Finset.prod_pow_eq_pow_sum, ← pow_add]
            congr 1
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro i _; ring
          have e2 : ∏ i, (1 / 2 : ℚ) ^ ρ i = (1 / 2) ^ ∑ i, ρ i := Finset.prod_pow_eq_pow_sum _ _ _
          rw [e1, e2, pow_add]
          have hs := hρ.2
          have : (2 : ℚ) ^ (2 * ∑ i, ρ i) ≤ 2 ^ (3 * R') * (1 / 2) ^ (∑ i, ρ i) := by
            rw [show (2 : ℚ) ^ (3 * R') * (1 / 2) ^ (∑ i, ρ i) =
              2 ^ (3 * R') / 2 ^ (∑ i, ρ i) by rw [one_div_pow]; ring]
            rw [le_div_iff₀ (by positivity), ← pow_add]
            exact pow_le_pow_right₀ (by norm_num) (by omega)
          calc (2 : ℚ) ^ (2 * ∑ i, ρ i) * 2 ^ (∑ i, (2 * Codes.lamW (E i).b + 1))
              ≤ (2 ^ (3 * R') * (1 / 2) ^ (∑ i, ρ i)) * 2 ^ (∑ i, (2 * Codes.lamW (E i).b + 1)) := by
                gcongr
            _ = _ := by ring
        refine (Finset.sum_le_sum hterm).trans ?_
        rw [← Finset.mul_sum]
        have : ∑ ρ ∈ (Fintype.piFinset fun i => Finset.Icc 1 (E i).b).filter
            (fun ρ => ∑ i, ρ i ≤ R'), ∏ i, (1 / 2 : ℚ) ^ ρ i ≤ 1 := by
          refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => by positivity)).trans ?_
          rw [← Finset.prod_univ_sum (t := fun i => Finset.Icc 1 (E i).b)
            (f := fun _ r => (1 / 2 : ℚ) ^ r)]
          exact Finset.prod_le_one₀ (fun i _ => by positivity) (fun i _ => geom_le _)
        calc _ ≤ (2 : ℚ) ^ (3 * R' + ∑ i, (2 * Codes.lamW (E i).b + 1)) * 1 := by gcongr
          _ = _ := mul_one _
      exact_mod_cast hq
    · intro ρ hρ κ hκ
      rw [Finset.mem_filter, Fintype.mem_piFinset] at hρ
      rw [Fintype.mem_piFinset] at hκ
      have hb : ∀ i, 1 ≤ ρ i ∧ ρ i ≤ (E i).b := fun i => Finset.mem_Icc.mp (hρ.1 i)
      refine ⟨?_, ?_⟩
      · obtain ⟨ε, hε, h⟩ := coef_prod Finset.univ (fun i => (κ i).coef (E i).b)
          (fun i => ρ i + Codes.lamW (E i).b) (fun i => coef_form _ _ _ (hκ i))
        refine ⟨ε, ?_, h⟩
        rw [Finset.sum_add_distrib] at hε
        have := hρ.2
        omega
      · have : ∀ i, (κ i).bits (E i).b ≤ 2 * ρ i + 3 * Codes.lamW (E i).b + 1 := fun i =>
          (code_facts _ _ (E i).hb (hb i).1 (hb i).2 _ (hκ i)).2.2.1
        refine (Finset.sum_le_sum fun i _ => this i).trans ?_
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
          ← Finset.mul_sum]
        have := hρ.2
        simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
        omega

end PaperII.Batch6.TruncCodesProof

#print axioms PaperII.Batch6.TruncCodesProof.encTruncCodesM
