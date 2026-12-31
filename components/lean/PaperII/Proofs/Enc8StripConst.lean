/-
Paper II, Appendix A, Part G: `StripSameConst`, the earlier `PaperII.Batch8.G.StripM` (with
`ℓ² ≤ n`, before the second change of 2026-12-29), is false
because one constant `c` serves both as the hypothesis constant of `D ≤ c ℓ` and as the
conclusion constant of `H_ext ≤ c n / ℓ`.

For `n = ℓ²` and `Δ_s = ℓ²` the term `(2n/Δ_s)(log₂ n + D)` of `H_ext` is at least `2D`, and
`D = ⌊c ℓ⌋` is allowed by `D ≤ c ℓ`, so `H_ext ≥ 2⌊cℓ⌋ > c ℓ = c n / ℓ` once `c ℓ ≥ 2`.
The paper's `H_ext = O(n/ℓ)` has a constant depending on the constant of `D = O(ℓ)`; the
companion statements of batch 8 (`CheckProgM`, `RowsM`, `LocalityM`) quantify this as
`∀ cD, ∃ c`.

Counterexample: for `c > 0` take `m = ⌈2/c⌉ + 4`, `ℓ = 2^m`, `n = 2^{2m}` tasks, `D_ι = 2m`,
`D_val = ⌊c 2^m⌋ - 2m`, `ι = id`, all domains `{0}`, no arcs, no tests.
-/
import PaperII.Proofs.Enc8StripFalse

namespace PaperII.Batch8

namespace G

namespace Enc8StripConst

/-- The counterexample key data. -/
def cK (m F : ℕ) : KeyData where
  n := 2 ^ (2 * m)
  Dval := F - 2 * m
  Dι := 2 * m
  ι v := v
  lo _ := 0
  hi _ := 0
  arcs := ∅
  tests := []

lemma cK_good (m F : ℕ) : (cK m F).Good := by
  refine ⟨fun a b h => Fin.ext h, fun v => v.2, fun v => by simp [cK], ?_⟩
  intro e he; exact absurd he (Finset.notMem_empty e)

end Enc8StripConst

/-- The statement of `enc:strip` frozen as `StripM` before the second change of 2026-12-29
(hypothesis `ℓ² ≤ n`, one constant `c` in `D ≤ c ℓ`, `n ≤ 2^{c ℓ}` and `H_ext ≤ c n / ℓ`),
verbatim. -/
def StripSameConst : Prop :=
  (∀ (K : KeyData) (Δs : ℕ), K.Good → 1 ≤ Δs →
    -- (i)
    (∀ a : Fin K.n → ℤ, K.IsAssign a → (∀ e ∈ K.arcs, K.SatArc a e) →
      ∃! cs : List (Choice K), ∃ st, stripRun K Δs cs = some st ∧
        (∀ v, (st.I v).1 ≤ K.key a v ∧ K.key a v ≤ (st.I v).2)) ∧
    (∀ a : Fin K.n → ℤ, ∀ cs st, stripRun K Δs cs = some st →
        (∀ v, (st.I v).1 ≤ K.key a v ∧ K.key a v ≤ (st.I v).2) →
        (∀ e ∈ K.arcs, K.SatArc a e) → ∀ e ∈ st.E, K.SatArc a e) ∧
    -- (ii)
    (∀ a : Fin K.n → ℤ, ∀ cs st, stripRun K Δs cs = some st →
        (∀ v, (st.I v).1 ≤ K.key a v ∧ K.key a v ≤ (st.I v).2) →
        (∀ e ∈ st.E, K.SatArc a e) → ∀ e ∈ K.arcs, K.SatArc a e) ∧
    -- (iii)
    (∀ cs st, stripRun K Δs cs = some st →
        (∀ v, (st.outN v).card ≤ Δs ∧ (st.inN v).card ≤ Δs) ∧ st.E.card ≤ K.n * Δs ∧
        (let k := fwdRounds Δs (StripState.init K) cs
         ((k : ℝ) < K.n / Δs ∨ k = 0) ∧ (((cs.length - k : ℕ) : ℝ) < K.n / Δs ∨ cs.length = k)))) ∧
  -- (iv)
  (∀ (K : KeyData) (P : GParams), K.Good → P.Pos →
    (((extBranches K P).card : ℝ) ≤ 2 ^ Hext K P) ∧
    ∀ b : ExtBranch K, IsExtBranch P b → b ∈ extBranches K P) ∧
  ∃ c : ℝ, 0 < c ∧ ∀ (K : KeyData) (ℓ N : ℕ), K.Good → 1 ≤ ℓ → ℓ ^ 2 ≤ K.n → (K.D : ℝ) ≤ c * ℓ →
    (K.n : ℝ) ≤ 2 ^ (c * ℓ) →
    Hext K (GParams.std ℓ N) ≤ c * K.n / ℓ ∧
    ∃ code : ExtBranch K → List Bool, Function.Injective code ∧
      ∀ b, IsExtBranch (GParams.std ℓ N) b → ((code b).length : ℝ) ≤ c * K.n / ℓ

open Enc8StripConst Enc8StripFalse in
/-- **`StripSameConst` is false**: with `D = ⌊c ℓ⌋` and `n = ℓ²`, `H_ext ≥ 2D > c n / ℓ`. -/
theorem not_stripSameConst : ¬ StripSameConst := by
  rintro ⟨-, -, c, hc, hall⟩
  set m : ℕ := ⌈2 / c⌉₊ + 4 with hm
  have hm4 : 4 ≤ m := by omega
  have hm2c : 2 ≤ c * m := by
    have h1 := Nat.le_ceil (2 / c)
    have : (⌈2 / c⌉₊ : ℝ) ≤ m := by rw [hm]; push_cast; linarith
    have : 2 / c ≤ m := by linarith
    rw [div_le_iff₀ hc] at this; linarith
  have hsq : ((m : ℝ)) ^ 2 ≤ (2 : ℝ) ^ m := by exact_mod_cast sq_le_two_pow m hm4
  have hm0 : (0 : ℝ) ≤ m := by positivity
  -- `2m ≤ c 2^m`
  have h2m : 2 * (m : ℝ) ≤ c * 2 ^ m := by
    calc 2 * (m : ℝ) ≤ c * m * m := by nlinarith
      _ = c * (m : ℝ) ^ 2 := by ring
      _ ≤ c * 2 ^ m := mul_le_mul_of_nonneg_left hsq hc.le
  set F : ℕ := ⌊c * 2 ^ m⌋₊ with hF
  have hFle : (F : ℝ) ≤ c * 2 ^ m := Nat.floor_le (by positivity)
  have hFgt : c * 2 ^ m < F + 1 := Nat.lt_floor_add_one _
  have hF2m : 2 * m ≤ F := by
    rw [hF]; apply Nat.le_floor; push_cast; linarith
  have hn : (cK m F).n = 2 ^ (2 * m) := rfl
  have hD : (cK m F).D = F := by simp only [KeyData.D, cK]; omega
  have hl2 : (2 ^ m) ^ 2 = 2 ^ (2 * m) := by rw [← pow_mul, mul_comm]
  obtain ⟨hH, -⟩ := hall (cK m F) (2 ^ m) 0 (cK_good m F) Nat.one_le_two_pow
    (by rw [hn, hl2])
    (by rw [hD]; push_cast; exact hFle)
    (by
      rw [hn]
      calc ((2 ^ (2 * m) : ℕ) : ℝ) = (2 : ℝ) ^ ((2 * m : ℕ) : ℝ) := by
            rw [Real.rpow_natCast]; push_cast; rfl
        _ ≤ (2 : ℝ) ^ (c * ((2 ^ m : ℕ) : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith))
  -- lower bound on `H_ext`
  unfold Hext at hH
  rw [hn, hD] at hH
  simp only [GParams.std] at hH
  have hpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hnR : ((2 ^ (2 * m) : ℕ) : ℝ) = ((2 : ℝ) ^ m) ^ 2 := by
    push_cast; rw [← pow_mul, mul_comm]
  have hΔ : (((2 ^ m) ^ 2 : ℕ) : ℝ) = ((2 : ℝ) ^ m) ^ 2 := by push_cast; ring
  rw [hnR, hΔ] at hH
  push_cast at hH
  have h2 : 2 * ((2 : ℝ) ^ m) ^ 2 / ((2 : ℝ) ^ m) ^ 2 = 2 := by field_simp
  rw [h2] at hH
  have hlog : 0 ≤ Real.logb 2 (((2 : ℝ) ^ m) ^ 2) :=
    Real.logb_nonneg (by norm_num) (by nlinarith [one_le_pow₀ (M₀ := ℝ) (a := 2) (n := m) (by norm_num)])
  have hlog1 : 0 ≤ Real.logb 2 (((2 : ℝ) ^ m) ^ 2 + 1) :=
    Real.logb_nonneg (by norm_num) (by nlinarith)
  have hrhs : c * ((2 : ℝ) ^ m) ^ 2 / (2 : ℝ) ^ m = c * 2 ^ m := by field_simp
  rw [hrhs] at hH
  have hF0 : (0 : ℝ) ≤ F := by positivity
  have hX : 0 ≤ ((2 : ℝ) ^ m) ^ 2 / ((GParams.Pp ⟨(2 ^ m) ^ 2, hStd (2 ^ m), tStd,
      (0 + 2 ^ m - 1) / 2 ^ m, (2 ^ m) ^ 2, 2 ^ m⟩ (hStd (2 ^ m)) : ℕ) : ℝ) := by positivity
  generalize ((2 : ℝ) ^ m) ^ 2 / ((GParams.Pp ⟨(2 ^ m) ^ 2, hStd (2 ^ m), tStd,
      (0 + 2 ^ m - 1) / 2 ^ m, (2 ^ m) ^ 2, 2 ^ m⟩ (hStd (2 ^ m)) : ℕ) : ℝ) = X at hH hX
  generalize Real.logb 2 (((2 : ℝ) ^ m) ^ 2) = L at hH hlog
  generalize Real.logb 2 (((2 : ℝ) ^ m) ^ 2 + 1) = L1 at hH hlog1
  have hF2mR : 2 * (m : ℝ) ≤ F := by exact_mod_cast hF2m
  have hm4R : (4 : ℝ) ≤ m := by exact_mod_cast hm4
  nlinarith [mul_nonneg hX (add_nonneg hlog hF0)]

end G

end PaperII.Batch8

#print axioms PaperII.Batch8.G.not_stripSameConst
