/-
Paper II, Appendix A, Part G: proof of `enc:checkprog` (`PaperII.Batch8.G.CheckProgM`).
-/
import PaperII.Proofs.Enc8CheckProgB

namespace PaperII.Batch8.G.Enc8CheckProg

open PaperII.Batch8.G Finset

variable {K : KeyData}

/-- The cost of a step of level `j < h`, standard parameters. -/
def Mstep (a j : ℕ) : ℕ := 10 * 2 ^ j + 20 * a + 50

lemma step_bound {ℓ N : ℕ} (hℓ : 1 ≤ ℓ) {j : ℕ} (hj : j < (GParams.std ℓ N).h) {st : StepInfo}
    (hQ : QL (GParams.std ℓ N) K j st) :
    st.descBits (GParams.std ℓ N) ≤ Mstep (Nat.clog 2 (2 * Nat.clog 2 (2 * ℓ))) j ∧
    st.outBits (GParams.std ℓ N) K ≤ Mstep (Nat.clog 2 (2 * Nat.clog 2 (2 * ℓ))) j ∧
    st.logWidths (GParams.std ℓ N) K ≤ Mstep (Nat.clog 2 (2 * Nat.clog 2 (2 * ℓ))) j := by
  obtain ⟨ha1, ha2, ha3⟩ := a_facts hℓ
  have hw := wcol_std_le N hℓ (Nat.clog 2 (2 * Nat.clog 2 (2 * ℓ))) (by omega) (j + 1)
  generalize Nat.clog 2 (2 * Nat.clog 2 (2 * ℓ)) = a at *
  have hh : (GParams.std ℓ N).h = hStd ℓ := rfl
  have ht : (GParams.std ℓ N).t = tStd := rfl
  obtain ⟨-, -, -, hd, ho, hl⟩ := hQ
  rw [ht, hh] at hd; rw [ht] at ho
  have hja : j < a := lt_of_lt_of_le hj ha1
  have c1 : Nat.clog 2 (tStd j) = 2 ^ j + j + 1 := Nat.clog_pow 2 _ (by norm_num)
  have c2 : Nat.clog 2 (hStd ℓ + 1) ≤ hStd ℓ + 1 := clog_le_of (Nat.lt_two_pow_self).le
  have c3 : Nat.clog 2 (2 * tStd j + 2) ≤ 2 ^ j + j + 3 := by
    apply clog_le_of
    unfold tStd
    rw [show 2 ^ j + j + 3 = (2 ^ j + j + 1) + 2 by ring]
    generalize 2 ^ j + j + 1 = m
    have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    rw [pow_add]; omega
  have c4 : Nat.clog 2 (2 * wcol (GParams.std ℓ N) (j + 1) + 1) ≤ 2 * j + a + 12 := by
    apply clog_le_of
    have e : 2 ^ (2 * j + a + 12) = 2 ^ (2 * (j + 1) + a + 8) * 4 := by
      rw [show 2 * j + a + 12 = 2 * (j + 1) + a + 8 + 2 by ring, pow_add]; norm_num
    have : 1 ≤ 2 ^ (2 * (j + 1) + a + 8) := Nat.one_le_two_pow
    omega
  have c5 : Nat.clog 2 (2 * wcol (GParams.std ℓ N) (j + 1)) ≤ 2 * j + a + 12 :=
    (Nat.clog_mono_right _ (by omega)).trans c4
  unfold Mstep
  refine ⟨by rw [c1] at hd; omega, by omega, by omega⟩

lemma sum_geom_lt (h : ℕ) : ∑ j ∈ range h, 2 ^ j < 2 ^ h := by
  induction h with
  | zero => simp
  | succ k ih => rw [sum_range_succ, pow_succ]; omega

/-- **enc:checkprog.** -/
theorem checkProgM : CheckProgM := by
  refine ⟨?_, ?_⟩
  · intro K P hK hP b hb p hp r hr
    refine ⟨run_checkProg hK hP hb hp hr, ?_, ?_⟩
    · have := runSteps_progFrom (K := K) (b := b) (r := r) (p := p) hP.1 P.h 0 (by omega)
      unfold checkProg; omega
    · intro st hst
      have hhomes := trace_homes (b := b) (r := r) (p := p) _ st hst
      rcases trace_progFrom (K := K) hP.1 P.h 0 (by omega) st hst with ⟨j, -, hj, hQ⟩ | ⟨c, rfl⟩
      · obtain ⟨hl, hw, hh, hd, -, -⟩ := hQ
        refine ⟨fun _ o ho => ?_, fun h => by omega, fun hm hm' s j' e => ?_, fun _ => by rw [hl]; exact hd,
          fun h => by omega⟩
        · rw [hl]; apply hw
          cases st with
          | read => exact absurd ho id
          | cmp o1 o2 res => rcases ho with rfl | rfl <;> simp [wordOps]
          | search o' hm i res => subst ho; simp [wordOps]
        · exact ⟨by rw [hl]; exact hh hm hm' s j' e, hhomes hm hm' s j' e⟩
      · refine ⟨fun h => by simp [StepInfo.level, Desc.level] at h, fun _ o1 o2 res e => ?_,
          fun hm hm' s j' e => ?_, fun h => by simp [StepInfo.level, Desc.level] at h, fun _ => ?_⟩
        · cases e; exact ⟨rfl, rfl⟩
        · refine ⟨?_, hhomes hm hm' s j' e⟩
          simp only [StepInfo.homes, List.mem_cons, List.not_mem_nil, or_false] at hm'
          rcases hm' with rfl | rfl <;> cases e <;> rfl
        · simp only [StepInfo.descBits, Desc.bits]; omega
  · intro cD
    set A : ℕ := ⌈cD⌉₊
    refine ⟨6000 + A, by positivity, ?_⟩
    intro K ℓ N hK hℓ hD P b hb p hp r hr
    have hΔ : 1 ≤ P.Δs := Nat.one_le_pow _ _ (by omega)
    have hDA : K.D ≤ A * ℓ := by
      have h1 : cD ≤ (A : ℝ) := Nat.le_ceil cD
      have h2 : (K.D : ℝ) ≤ A * ℓ := hD.trans (by gcongr)
      exact_mod_cast h2
    obtain ⟨ha1, ha2, ha3⟩ := a_facts hℓ
    have hL := lam_pos hℓ
    have hl2 : 2 * ℓ ≤ 2 ^ Nat.clog 2 (2 * ℓ) := Nat.le_pow_clog (by norm_num) _
    have hh : P.h = hStd ℓ := rfl
    have hstep : ∀ j st, j < P.h → QL P K j st →
        st.descBits P ≤ Mstep (Nat.clog 2 (2 * Nat.clog 2 (2 * ℓ))) j ∧
        st.outBits P K ≤ Mstep (Nat.clog 2 (2 * Nat.clog 2 (2 * ℓ))) j ∧
        st.logWidths P K ≤ Mstep (Nat.clog 2 (2 * Nat.clog 2 (2 * ℓ))) j :=
      fun j st hj hQ => step_bound hℓ hj hQ
    generalize Nat.clog 2 (2 * ℓ) = L at *
    generalize Nat.clog 2 (2 * L) = a at *
    have hA1 : A + 1 ≤ 2 ^ A := Nat.lt_two_pow_self
    have hDL : 2 * K.D + 1 ≤ 2 ^ (A + L) := by
      have h1 : 2 * K.D ≤ A * 2 ^ L := by nlinarith
      have h2 : 1 ≤ 2 ^ L := Nat.one_le_two_pow
      calc 2 * K.D + 1 ≤ A * 2 ^ L + 2 ^ L := by omega
        _ = (A + 1) * 2 ^ L := by ring
        _ ≤ 2 ^ A * 2 ^ L := Nat.mul_le_mul_right _ hA1
        _ = 2 ^ (A + L) := by rw [pow_add]
    have cD1 : Nat.clog 2 (2 * K.D + 1) ≤ A + L := clog_le_of hDL
    have cD2 : Nat.clog 2 (2 * K.D) ≤ A + L := (Nat.clog_mono_right _ (by omega)).trans cD1
    have ch : Nat.clog 2 (P.h + 1) ≤ P.h + 1 := clog_le_of (Nat.lt_two_pow_self).le
    have hMh : ∀ (g : StepInfo → ℕ), (g = StepInfo.descBits P ∨ g = StepInfo.outBits P K ∨
        g = StepInfo.logWidths P K) → ∀ st, QH P st → g st ≤ 2 * a + 10 + A + L := by
      rintro g hg st ⟨c, rfl⟩
      rcases hg with rfl | rfl | rfl
      · simp only [StepInfo.descBits, Desc.bits]; omega
      · simp only [StepInfo.outBits, Desc.width]; omega
      · simp only [StepInfo.logWidths, Desc.width]; omega
    have hsum : ∀ (g : StepInfo → ℕ), (g = StepInfo.descBits P ∨ g = StepInfo.outBits P K ∨
        g = StepInfo.logWidths P K) →
        ((trace b r p (checkProg P)).map g).sum ≤ 6000 * L + A * L := by
      intro g hg
      have hM : ∀ j st, j < P.h → QL P K j st → g st ≤ Mstep a j := by
        intro j st hj hQ
        have := hstep j st hj hQ
        rcases hg with rfl | rfl | rfl
        · exact this.1
        · exact this.2.1
        · exact this.2.2
      have h1 := sum_progFrom (b := b) (r := r) (p := p) hΔ g (Mstep a) (2 * a + 10 + A + L) hM
        (hMh g hg) P.h 0 (by omega)
      unfold checkProg
      have e : ∑ j ∈ Finset.Ico 0 P.h, 10 * Mstep a j =
          100 * ∑ j ∈ range P.h, 2 ^ j + P.h * (200 * a + 500) := by
        rw [← Finset.range_eq_Ico]
        have : ∀ j, 10 * Mstep a j = 100 * 2 ^ j + (200 * a + 500) := by
          intro j; unfold Mstep; ring
        simp only [this, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const,
          Finset.card_range, smul_eq_mul]
        ring
      have hg2 := sum_geom_lt P.h
      have hpa : 2 ^ P.h ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hha : P.h * (200 * a + 500) ≤ a * (200 * a + 500) := Nat.mul_le_mul_right _ (by omega)
      have hsq := sq_le_four_two_pow a
      have hal : a < 2 ^ a := Nat.lt_two_pow_self
      have hAL : A ≤ A * L := Nat.le_mul_of_pos_right _ hL
      have e2 : a * (200 * a + 500) = 200 * a ^ 2 + 500 * a := by ring
      omega
    have hc : ((6000 * L + A * L : ℕ) : ℝ) = ((6000 + A : ℕ) : ℝ) * (L : ℝ) := by push_cast; ring
    refine ⟨?_, ?_, ?_⟩
    · have h := hsum _ (Or.inl rfl)
      have : ((((trace b r p (checkProg P)).map (StepInfo.descBits P)).sum : ℕ) : ℝ) ≤
          ((6000 * L + A * L : ℕ) : ℝ) := by exact_mod_cast h
      rw [hc] at this; push_cast at this ⊢; linarith
    · have h := hsum _ (Or.inr (Or.inl rfl))
      have : ((((trace b r p (checkProg P)).map (StepInfo.outBits P K)).sum : ℕ) : ℝ) ≤
          ((6000 * L + A * L : ℕ) : ℝ) := by exact_mod_cast h
      rw [hc] at this; push_cast at this ⊢; linarith
    · have h := hsum _ (Or.inr (Or.inr rfl))
      have : ((((trace b r p (checkProg P)).map (StepInfo.logWidths P K)).sum : ℕ) : ℝ) ≤
          ((6000 * L + A * L : ℕ) : ℝ) := by exact_mod_cast h
      rw [hc] at this; push_cast at this ⊢; linarith

end PaperII.Batch8.G.Enc8CheckProg

namespace PaperII.Batch8.G

theorem checkProgM : CheckProgM := Enc8CheckProg.checkProgM

#print axioms checkProgM

end PaperII.Batch8.G
