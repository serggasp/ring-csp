/-
Paper II, Appendix A, Part G: proof of `enc:transcript` (`PaperII.Batch8.G.TranscriptM`).
-/
import PaperII.Proofs.Enc8TranscriptB
import PaperII.Proofs.Enc8TranscriptC
import PaperII.Proofs.Enc8CheckProgM

namespace PaperII.Batch8.G.Enc8Transcript

open PaperII.Batch8.G Finset Enc8CheckProg

lemma std_node_bounds {ℓ N : ℕ} (hℓ : 1 ≤ ℓ) {j : ℕ} (hj : j < (GParams.std ℓ N).h) :
    Abits (GParams.std ℓ N) j ≤ Mstep (Nat.clog 2 (2 * Nat.clog 2 (2 * ℓ))) j ∧
    Alog (GParams.std ℓ N) j ≤ Mstep (Nat.clog 2 (2 * Nat.clog 2 (2 * ℓ))) j := by
  obtain ⟨ha1, ha2, ha3⟩ := a_facts hℓ
  have hw := wcol_std_le N hℓ (Nat.clog 2 (2 * Nat.clog 2 (2 * ℓ))) (by omega) j
  generalize Nat.clog 2 (2 * Nat.clog 2 (2 * ℓ)) = a at *
  have hh : (GParams.std ℓ N).h = hStd ℓ := rfl
  have ht : (GParams.std ℓ N).t = tStd := rfl
  rw [hh] at hj
  have hja : j < a := lt_of_lt_of_le hj ha1
  have c3 : Nat.clog 2 (2 * tStd j + 2) ≤ 2 ^ j + j + 3 := by
    apply clog_le_of
    unfold tStd
    rw [show 2 ^ j + j + 3 = (2 ^ j + j + 1) + 2 by ring]
    generalize 2 ^ j + j + 1 = m
    have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    rw [pow_add]; omega
  have c3' : Nat.clog 2 (tStd j + 1) ≤ Nat.clog 2 (2 * tStd j + 2) :=
    Nat.clog_mono_right _ (by omega)
  have c4 : Nat.clog 2 (4 * wcol (GParams.std ℓ N) j + 1) ≤ 2 * j + a + 11 := by
    apply clog_le_of
    have e : 2 ^ (2 * j + a + 11) = 2 ^ (2 * j + a + 8) * 8 := by
      rw [show 2 * j + a + 11 = (2 * j + a + 8) + 3 by ring, pow_add]; norm_num
    have : 1 ≤ 2 ^ (2 * j + a + 8) := Nat.one_le_two_pow
    omega
  have c5 : Nat.clog 2 (4 * wcol (GParams.std ℓ N) j) ≤ 2 * j + a + 11 :=
    (Nat.clog_mono_right _ (by omega)).trans c4
  have hp : j < 2 ^ j := Nat.lt_two_pow_self
  unfold Abits Alog Mstep
  rw [ht]
  constructor <;> omega

/-- **enc:transcript.** -/
theorem transcriptM : TranscriptM := by
  refine ⟨?_, ?_⟩
  · intro K P hK hP b hb p hp r hr
    refine ⟨count_eq hK hP hb hp hr, fun t obs bits h => ?_⟩
    have := (replay_progFrom (K := K) (P := P) P.h 0 (by omega) t obs bits h).1
    change pc obs ≤ _
    omega
  · intro cD
    set A : ℕ := ⌈max cD 0⌉₊
    refine ⟨12000 + 2 * A, ?_⟩
    intro K ℓ N hK hℓ hD P t obs bits h
    have hDA : K.D ≤ A * ℓ := by
      have h1 : cD ≤ (A : ℝ) := (le_max_left _ _).trans (Nat.le_ceil _)
      have h2 : (K.D : ℝ) ≤ A * ℓ := hD.trans (by gcongr)
      exact_mod_cast h2
    obtain ⟨ha1, ha2, ha3⟩ := a_facts hℓ
    have hL := lam_pos hℓ
    have hl2 : 2 * ℓ ≤ 2 ^ Nat.clog 2 (2 * ℓ) := Nat.le_pow_clog (by norm_num) _
    have hstep : ∀ j, j < P.h → Abits P j ≤ Mstep (Nat.clog 2 (2 * Nat.clog 2 (2 * ℓ))) j ∧
        Alog P j ≤ Mstep (Nat.clog 2 (2 * Nat.clog 2 (2 * ℓ))) j :=
      fun j hj => std_node_bounds hℓ hj
    obtain ⟨-, f2, f3⟩ := replay_progFrom (K := K) (P := P) P.h 0 (by omega) t obs bits h
    have s1 : ∑ j ∈ Finset.Ico 0 P.h, 10 * Abits P j ≤
        ∑ j ∈ Finset.Ico 0 P.h, 10 * Mstep (Nat.clog 2 (2 * Nat.clog 2 (2 * ℓ))) j :=
      Finset.sum_le_sum fun j hj => by
        have := (hstep j (Finset.mem_Ico.1 hj).2).1; omega
    have s2 : ∑ j ∈ Finset.Ico 0 P.h, 20 * Alog P j ≤
        2 * ∑ j ∈ Finset.Ico 0 P.h, 10 * Mstep (Nat.clog 2 (2 * Nat.clog 2 (2 * ℓ))) j := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j hj => by
        have := (hstep j (Finset.mem_Ico.1 hj).2).2; omega
    change bits ≤ (12000 + 2 * A) * Nat.clog 2 (2 * ℓ) ∧ pl obs ≤ (12000 + 2 * A) * Nat.clog 2 (2 * ℓ)
    have hh : P.h ≤ Nat.clog 2 (2 * Nat.clog 2 (2 * ℓ)) := ha1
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
    have e : ∑ j ∈ Finset.Ico 0 P.h, 10 * Mstep a j =
        100 * ∑ j ∈ range P.h, 2 ^ j + P.h * (200 * a + 500) := by
      rw [← Finset.range_eq_Ico]
      have : ∀ j, 10 * Mstep a j = 100 * 2 ^ j + (200 * a + 500) := by
        intro j; unfold Mstep; ring
      simp only [this, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const,
        Finset.card_range, smul_eq_mul]
      ring
    have hg2 := sum_geom_lt P.h
    have hpa : 2 ^ P.h ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) hh
    have hha : P.h * (200 * a + 500) ≤ a * (200 * a + 500) := Nat.mul_le_mul_right _ hh
    have hsq := sq_le_four_two_pow a
    have hal : a < 2 ^ a := Nat.lt_two_pow_self
    have hAL : A ≤ A * L := Nat.le_mul_of_pos_right _ hL
    have e2 : a * (200 * a + 500) = 200 * a ^ 2 + 500 * a := by ring
    have e3 : (12000 + 2 * A) * L = 12000 * L + 2 * (A * L) := by ring
    have hS : ∑ j ∈ Finset.Ico 0 P.h, 10 * Mstep a j ≤ 5600 * L := by omega
    constructor
    · omega
    · omega

end PaperII.Batch8.G.Enc8Transcript

namespace PaperII.Batch8.G

/-- **enc:transcript.** -/
theorem transcriptM : TranscriptM := Enc8Transcript.transcriptM

end PaperII.Batch8.G

#print axioms PaperII.Batch8.G.transcriptM
