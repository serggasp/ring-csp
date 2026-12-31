module

public import RingCSP.Sparse2.TPDefs
public import RingCSP.WFree.PtRuns
public import RingCSP.Cont.PMRuns

@[expose] public section

namespace RingCSP.Sparse2

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecSpace2 RingCSPSpecCont RingCSPSpecSparsify RingCSPSpecSparsify2 RingCSP.ContSp RingCSP.WFree RingCSP.Cont RingCSP.Cont.Pack

/-- The selector value is at least `1` (`ptLam` is `1` or a ceiling of a positive real). -/
private theorem TFamRuns_ptLam_pos (c : ℝ) (ev : List ℕ → ℕ → List ℕ → Option ℕ) (b : BCsp)
    (e : ℕ) : 1 ≤ ptLam c ev b e := by
  unfold ptLam
  split
  · exact le_rfl
  · exact Nat.ceil_pos.mpr (by unfold RingCSP.Unif.TsqU; positivity)

theorem TFamRuns_runs (c1 : ℕ) (hc1 : RingCSP.Unif.C1OK c1) (cp : ℕ) :
    ∃ x0 : ℕ, 1 ≤ x0 ∧ ∃ c : ℝ, 0 < c ∧ ∃ e' C : ℕ,
      ∀ (I : PI) (j : ℕ) (F : List ℕ) (Λ : ℕ),
        (∀ a < bigBL (piWt I) F, ptLam c tabEv (tpFamB I j F) (a + j * bigBL (piWt I) F) ≤ Λ) →
        ∃ T S : ℕ, (famEvM c1 cp x0).Runs ((I, j), F) T S (famVal I j F) ∧
          T ≤ C * (bigBL (piWt I) F + 1) *
              (Λ * (size (tpFamB I j F) + (j + 1) * bigBL (piWt I) F + 2)) ^ e' + C ∧
          S ≤ C * (size ((I, j), F) + size (tpFamB I j F) +
              size ((j + 1) * bigBL (piWt I) F) + 2) ^ e' := by
  obtain ⟨x0, hx0, c, hc, e', hE⟩ := engPtM_runs c1 hc1 cp
  refine ⟨x0, hx0, c, hc, e' + 1, 3, fun I j F Λ hΛ => ?_⟩
  set B := bigBL (piWt I) F with hBdef
  set b := tpFamB I j F with hbdef
  have hWF : b.WF := R_famB_WF (0, 0, piSets I, piWt I) j [] F
  have hy : ∀ y : ℕ, ∃ t Sz : ℕ,
      t ≤ (ptLam c tabEv b (y + j * B) * (size b + (y + j * B) + 2)) ^ e' ∧
      Sz ≤ (size b + size (y + j * B) + 1) ^ e' ∧
      (engPtM c1 cp x0 tabEv).Runs (b, y + j * B) t Sz (gfCoef tabEv b (y + j * B)) :=
    fun y => hE tabEv b hWF (y + j * B)
  choose t Sz ht hSz hR using hy
  have hsB : ∀ y, y < B → y + j * B ≤ (j + 1) * B := fun y hy => by
    have : (j + 1) * B = j * B + B := by ring
    omega
  have hsize : ∀ y, y < B → size (y + j * B) ≤ size ((j + 1) * B) := fun y hy => by
    simp only [size_nat]
    have := Nat.size_le_size (hsB y hy)
    omega
  have hBs : size B ≤ size ((j + 1) * B) := by
    have h : B ≤ (j + 1) * B := by
      have : (j + 1) * B = j * B + B := by ring
      omega
    simp only [size_nat]
    have := Nat.size_le_size h
    omega
  have hSm : ∀ y, y < B → Sz y ≤ (size b + size ((j + 1) * B) + 1) ^ e' := fun y hy =>
    (hSz y).trans (Nat.pow_le_pow_left (by have := hsize y hy; omega) e')
  have hacc : ∀ k, k ≤ B → size ((List.range k).foldl
      (fun c y => if gfCoef tabEv b (y + j * B) = 0 then c else some y) (none : Option ℕ))
        ≤ size B + 1 := by
    intro k
    induction k with
    | zero => intro _; show 1 ≤ size B + 1; omega
    | succ k ih =>
      intro hk
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      split_ifs
      · exact ih (by omega)
      · have h1 := Nat.size_le_size (show k ≤ B by omega)
        show size k + 1 ≤ size B + 1
        simp only [size_nat]
        omega
  have hfold := Stepped.foldRange_runs
    (N := fun z : (PI × ℕ) × List ℕ => bigBL (piWt z.1.1) z.2)
    (M := Stepped.mapIn (fun p : ((PI × ℕ) × List ℕ) × ℕ =>
        (tpFamB p.1.1.1 p.1.1.2 p.1.2, p.2 + p.1.1.2 * bigBL (piWt p.1.1.1) p.1.2))
      (engPtM c1 cp x0 tabEv))
    (g := fun (acc : Option ℕ) (y : ℕ) (v : ℕ) => if v = 0 then acc else some y)
    (c₀ := fun _ => (none : Option ℕ))
    (a := ((I, j), F)) t (fun y => gfCoef tabEv b (y + j * B)) (size B + 1)
    ((size b + size ((j + 1) * B) + 1) ^ e')
    (fun y hy => Stepped.Runs.mono (Stepped.mapIn_runs (hR y)) le_rfl (hSm y hy))
    (fun k hk => hacc k hk)
  refine ⟨_, _, hfold, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos B with hB0 | hBpos
    · rw [← hBdef, hB0, Finset.range_zero, Finset.sum_empty]
      exact Nat.zero_le _
    · have hΛ1 : 1 ≤ Λ := by
        have h0 := hΛ 0 hBpos
        have := TFamRuns_ptLam_pos c tabEv b (0 + j * B)
        omega
      have hQ : 2 ≤ size b + (j + 1) * B + 2 := by omega
      have hY1 : 1 ≤ Λ * (size b + (j + 1) * B + 2) := by
        have := Nat.mul_le_mul hΛ1 (show 1 ≤ size b + (j + 1) * B + 2 by omega)
        simpa using this
      have hty : ∀ y ∈ Finset.range B,
          t y + 1 ≤ (Λ * (size b + (j + 1) * B + 2)) ^ e' + 1 := by
        intro y hy
        have hyB := Finset.mem_range.1 hy
        have h1 : ptLam c tabEv b (y + j * B) ≤ Λ := hΛ y hyB
        have h2 : size b + (y + j * B) + 2 ≤ size b + (j + 1) * B + 2 := by
          have := hsB y hyB
          omega
        have h3 := Nat.mul_le_mul h1 h2
        have h4 := Nat.pow_le_pow_left h3 e'
        exact Nat.add_le_add_right ((ht y).trans h4) 1
      have hsum : ∑ y ∈ Finset.range B, (t y + 1) ≤
          B * ((Λ * (size b + (j + 1) * B + 2)) ^ e' + 1) := by
        calc ∑ y ∈ Finset.range B, (t y + 1)
            ≤ ∑ _y ∈ Finset.range B, ((Λ * (size b + (j + 1) * B + 2)) ^ e' + 1) :=
              Finset.sum_le_sum hty
          _ = B * ((Λ * (size b + (j + 1) * B + 2)) ^ e' + 1) := by
              simp [Finset.sum_const, Finset.card_range]
      have hP1 : 1 ≤ (Λ * (size b + (j + 1) * B + 2)) ^ e' := Nat.one_le_pow _ _ hY1
      have hP2 : (Λ * (size b + (j + 1) * B + 2)) ^ e' ≤
          (Λ * (size b + (j + 1) * B + 2)) ^ (e' + 1) :=
        Nat.pow_le_pow_right hY1 (by omega)
      have hP3 : (Λ * (size b + (j + 1) * B + 2)) ^ e' + 1 ≤
          2 * (Λ * (size b + (j + 1) * B + 2)) ^ (e' + 1) := by linarith
      calc ∑ y ∈ Finset.range B, (t y + 1)
          ≤ B * ((Λ * (size b + (j + 1) * B + 2)) ^ e' + 1) := hsum
        _ ≤ B * (2 * (Λ * (size b + (j + 1) * B + 2)) ^ (e' + 1)) := Nat.mul_le_mul_left _ hP3
        _ ≤ 3 * (B + 1) * (Λ * (size b + (j + 1) * B + 2)) ^ (e' + 1) + 3 := by
          nlinarith [Nat.zero_le (B * (Λ * (size b + (j + 1) * B + 2)) ^ (e' + 1))]
  · have hW1 : 1 ≤ size ((I, j), F) + size b + size ((j + 1) * B) + 2 := by omega
    have f1 : size ((I, j), F) + 2 * size B + 2 ≤
        2 * (size ((I, j), F) + size b + size ((j + 1) * B) + 2) := by omega
    have f2 : (size ((I, j), F) + size b + size ((j + 1) * B) + 2) ≤
        (size ((I, j), F) + size b + size ((j + 1) * B) + 2) ^ (e' + 1) := by
      calc _ = (size ((I, j), F) + size b + size ((j + 1) * B) + 2) ^ 1 := (pow_one _).symm
        _ ≤ _ := Nat.pow_le_pow_right hW1 (by omega)
    have f3 : (size b + size ((j + 1) * B) + 1) ^ e' ≤
        (size ((I, j), F) + size b + size ((j + 1) * B) + 2) ^ (e' + 1) :=
      le_trans (Nat.pow_le_pow_left (by omega) e') (Nat.pow_le_pow_right hW1 (by omega))
    nlinarith [f1, f2, f3, hBs]

end RingCSP.Sparse2
