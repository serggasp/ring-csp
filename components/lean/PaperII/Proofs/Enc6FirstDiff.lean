/-
Proof of `NFFirstDiffM` (Paper II, text after `enc:def-normal`: first differences of keys).
Does not depend on `TandonHyp`.
-/
import PaperII.Spec.Batch6

namespace PaperII.Batch6.FirstDiffProof

open PaperII PaperII.Batch5 PaperII.Batch6

lemma tb_hi (a i k : ℕ) (b : ℕ) (hb : b < 2 ^ k) :
    Nat.testBit (a * 2 ^ k + b) (k + i) = Nat.testBit a i := by
  have h : (a * 2 ^ k + b) / 2 ^ k = a := by
    rw [mul_comm, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hb, add_zero]
  calc Nat.testBit (a * 2 ^ k + b) (k + i) = Nat.testBit ((a * 2 ^ k + b) / 2 ^ k) i := by
        rw [Nat.testBit_div_two_pow, Nat.add_comm i k]
    _ = _ := by rw [h]

lemma mod_key (a k b : ℕ) (hb : b < 2 ^ k) : (a * 2 ^ k + b) % 2 ^ k = b := by
  rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]

/-- Two numbers whose bits agree above `p` and differ at `p`. -/
lemma lt_iff_of_first (k1 k2 p : ℕ) (hp : Nat.testBit k1 p ≠ Nat.testBit k2 p)
    (hab : ∀ q, p < q → Nat.testBit k1 q = Nat.testBit k2 q) :
    k1 < k2 ↔ Nat.testBit k1 p = false := by
  constructor
  · intro hlt
    by_contra h
    have h1 : Nat.testBit k1 p = true := by simpa using h
    have h2 : Nat.testBit k2 p = false := by
      cases h' : Nat.testBit k2 p
      · rfl
      · exact absurd (h1.trans h'.symm) hp
    have := Nat.lt_of_testBit p h2 h1 (fun q hq => (hab q hq).symm)
    omega
  · intro h1
    have h2 : Nat.testBit k2 p = true := by
      cases h' : Nat.testBit k2 p
      · exact absurd (h1.trans h'.symm) hp
      · rfl
    exact Nat.lt_of_testBit p h1 h2 hab

lemma ne_of_first (k1 k2 p : ℕ) (hp : Nat.testBit k1 p ≠ Nat.testBit k2 p) : k1 ≠ k2 := by
  rintro rfl; exact hp rfl

theorem nfFirstDiffM : NFFirstDiffM := by
  intro x B C hx ι hι a ha u v huv
  simp only
  set Di := NF.Diota x
  set Dv := NF.Dval x C
  have hD : NF.D x C = Dv + Di := rfl
  -- bounds on values
  have hval : ∀ w, 0 ≤ a w ∧ (a w).toNat < 2 ^ Dv := by
    intro w
    have hw := Fintype.mem_piFinset.mp ha w
    rw [Finset.mem_Icc] at hw
    have hhi : (NF.I1 x).hi w ≤ x.I0.n0 ^ C := by
      show NF.hi1 x w ≤ _
      unfold NF.hi1
      split_ifs
      · exact hx.1.1 _
      · exact Nat.zero_le _
      · exact hx.1.1 _
    have h0 : (0 : ℤ) ≤ a w := le_trans (by positivity) hw.1
    refine ⟨h0, ?_⟩
    have h1 : (a w).toNat ≤ x.I0.n0 ^ C := by
      have := hw.2; omega
    have h2 : x.I0.n0 ^ C + 1 ≤ 2 ^ Dv := Nat.le_pow_clog (by norm_num) _
    omega
  have hιlt : ∀ w, ι w < 2 ^ Di := hι.2.1
  have hkey : ∀ w, NF.key x ι a w = (a w).toNat * 2 ^ Di + ι w := fun w => rfl
  have hklt : ∀ w, NF.key x ι a w < 2 ^ NF.D x C := by
    intro w
    rw [hkey, hD, pow_add]
    have := (hval w).2
    have h3 := hιlt w
    calc (a w).toNat * 2 ^ Di + ι w < ((a w).toNat + 1) * 2 ^ Di := by nlinarith
      _ ≤ 2 ^ Dv * 2 ^ Di := Nat.mul_le_mul_right _ this
  refine ⟨?_, hklt u, ?_⟩
  · intro he
    have := congrArg (· % 2 ^ Di) he
    simp only [hkey, mod_key _ _ _ (hιlt u), mod_key _ _ _ (hιlt v)] at this
    exact huv (hι.1 this)
  · intro j hj hdiff hagree
    rw [Finset.mem_Icc] at hj
    unfold NF.digit at hdiff hagree ⊢
    have hku : NF.key x ι a u = (a u).toNat * 2 ^ Di + ι u := hkey u
    have hkv : NF.key x ι a v = (a v).toNat * 2 ^ Di + ι v := hkey v
    set ku := NF.key x ι a u
    set kv := NF.key x ι a v
    set D := NF.D x C
    -- agreement above position `D - j`
    have hab : ∀ q, D - j < q → Nat.testBit ku q = Nat.testBit kv q := by
      intro q hq
      by_cases hqD : q < D
      · have := hagree (D - q) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (by omega)
        rwa [show D - (D - q) = q by omega] at this
      · push Not at hqD
        rw [Nat.testBit_eq_false_of_lt ((hklt u).trans_le (Nat.pow_le_pow_right (by norm_num) hqD)),
          Nat.testBit_eq_false_of_lt ((hklt v).trans_le (Nat.pow_le_pow_right (by norm_num) hqD))]
    refine ⟨lt_iff_of_first ku kv (D - j) hdiff hab, ?_, ?_⟩
    · intro hjv
      have hp : D - j = Di + (Dv - j) := by rw [hD]; omega
      rw [hp] at hdiff hab ⊢
      rw [hku, tb_hi _ _ _ _ (hιlt u)]
      have hdiff' : Nat.testBit (a u).toNat (Dv - j) ≠ Nat.testBit (a v).toNat (Dv - j) := by
        rwa [hku, hkv, tb_hi _ _ _ _ (hιlt u), tb_hi _ _ _ _ (hιlt v)] at hdiff
      have hab' : ∀ q, Dv - j < q → Nat.testBit (a u).toNat q = Nat.testBit (a v).toNat q := by
        intro q hq
        have := hab (Di + q) (by omega)
        rwa [hku, hkv, tb_hi _ _ _ _ (hιlt u), tb_hi _ _ _ _ (hιlt v)] at this
      have hne := ne_of_first _ _ _ hdiff'
      have hlt := lt_iff_of_first _ _ _ hdiff' hab'
      have e1 := Int.toNat_of_nonneg (hval u).1
      have e2 := Int.toNat_of_nonneg (hval v).1
      refine ⟨fun h => hne (by rw [h]), ?_⟩
      rw [← hlt]
      omega
    · intro hjv
      have : (a u).toNat = (a v).toNat := by
        apply Nat.eq_of_testBit_eq
        intro i
        by_cases hi : i < Dv
        · have := hagree (Dv - i) (Finset.mem_Icc.mpr ⟨by omega, by rw [hD]; omega⟩) (by omega)
          rw [show D - (Dv - i) = Di + i by rw [hD]; omega, hku, hkv,
            tb_hi _ _ _ _ (hιlt u), tb_hi _ _ _ _ (hιlt v)] at this
          exact this
        · push Not at hi
          rw [Nat.testBit_eq_false_of_lt ((hval u).2.trans_le (Nat.pow_le_pow_right (by norm_num) hi)),
            Nat.testBit_eq_false_of_lt ((hval v).2.trans_le (Nat.pow_le_pow_right (by norm_num) hi))]
      have e1 := Int.toNat_of_nonneg (hval u).1
      have e2 := Int.toNat_of_nonneg (hval v).1
      omega

end PaperII.Batch6.FirstDiffProof

#print axioms PaperII.Batch6.FirstDiffProof.nfFirstDiffM
