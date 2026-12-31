/-
Paper II, Appendix A, Part G: the earlier statement of `enc:strip`, kept here verbatim as
`StripOld` (the hypothesis `ℓ ≤ n`), is false. `PaperII.Batch8.G.StripM` now assumes `ℓ² ≤ n`
 and is not affected by this file.

The last conjunct asks for a constant `c` with `H_ext ≤ c n / ℓ` under `n ≥ ℓ`. But
`H_ext ≥ 3 log₂(n+1)`, and for `n = ℓ = 2^m` the bound `c n/ℓ = c` is beaten once `3m > c`.
(The paper's proof of `enc:strip` (iv) writes `O(nℓ/ℓ² + ℓ) = O(n/ℓ)` "as `n ≥ ℓ`"; the term
`ℓ` (from `3 log₂(n+1)`) needs `n ≥ ℓ²`, which holds for `𝓘_1` once `N_*` is large.)
Counterexample: `n = ℓ = 2^m` tasks, `D_val = 0`, `D_ι = m`, `ι = id`, all domains `{0}`, no arcs,
no tests, with `m ≥ max(4, c, 1/c)`.
-/
import PaperII.Spec.Batch8a

namespace PaperII.Batch8

namespace G

namespace Enc8StripFalse

lemma sq_le_two_pow : ∀ m : ℕ, 4 ≤ m → m ^ 2 ≤ 2 ^ m := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have : (k + 1) ^ 2 ≤ 2 * k ^ 2 := by nlinarith
    calc (k + 1) ^ 2 ≤ 2 * k ^ 2 := this
      _ ≤ 2 * 2 ^ k := by omega
      _ = 2 ^ (k + 1) := by ring

/-- The counterexample key data: `2^m` tasks, tie rank the identity, domains `{0}`, no arcs. -/
def cexK (m : ℕ) : KeyData where
  n := 2 ^ m
  Dval := 0
  Dι := m
  ι v := v
  lo _ := 0
  hi _ := 0
  arcs := ∅
  tests := []

lemma cexK_good (m : ℕ) : (cexK m).Good := by
  refine ⟨fun a b h => Fin.ext h, fun v => v.2, fun v => by simp [cexK], by intro e he; exact absurd he (Finset.notMem_empty e)⟩

lemma Hext_ge (K : KeyData) (P : GParams) (hn : 1 ≤ K.n) :
    3 * Real.logb 2 (K.n + 1) ≤ Hext K P := by
  unfold Hext
  have h1 : 0 ≤ Real.logb 2 K.n := Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
  have h2 : 0 ≤ (2 * K.n / P.Δs + K.n / P.Pp P.h : ℝ) := by positivity
  have h3 : (0 : ℝ) ≤ K.D := by positivity
  nlinarith [mul_nonneg h2 (add_nonneg h1 h3)]

end Enc8StripFalse

/-- The earlier statement of `enc:strip` (`StripM` before 2026-12-29, with `ℓ ≤ n` in place of
`ℓ² ≤ n`), verbatim. -/
def StripOld : Prop :=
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
  ∃ c : ℝ, 0 < c ∧ ∀ (K : KeyData) (ℓ N : ℕ), K.Good → 1 ≤ ℓ → ℓ ≤ K.n → (K.D : ℝ) ≤ c * ℓ →
    (K.n : ℝ) ≤ 2 ^ (c * ℓ) →
    Hext K (GParams.std ℓ N) ≤ c * K.n / ℓ ∧
    ∃ code : ExtBranch K → List Bool, Function.Injective code ∧
      ∀ b, IsExtBranch (GParams.std ℓ N) b → ((code b).length : ℝ) ≤ c * K.n / ℓ

open Enc8StripFalse in
/-- **`StripOld` is false**: its bound `H_ext ≤ c n/ℓ` fails for `n = ℓ`. -/
theorem not_stripOld : ¬ StripOld := by
  rintro ⟨-, -, c, hc, hall⟩
  set m : ℕ := ⌈1 / c⌉₊ + ⌈c⌉₊ + 4 with hm
  have hm4 : 4 ≤ m := by omega
  have hmc : c ≤ m := by
    have := Nat.le_ceil c
    have : (⌈c⌉₊ : ℝ) ≤ m := by rw [hm]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌈1 / c⌉₊]
    linarith
  have hm1c : 1 ≤ c * m := by
    have h1 := Nat.le_ceil (1 / c)
    have : (⌈1 / c⌉₊ : ℝ) ≤ m := by rw [hm]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌈c⌉₊]
    have : 1 / c ≤ m := by linarith
    rw [div_le_iff₀ hc] at this; linarith
  have hsq : ((m : ℝ)) ^ 2 ≤ (2 : ℝ) ^ m := by exact_mod_cast sq_le_two_pow m hm4
  have hmle : (m : ℝ) ≤ c * (2 ^ m : ℕ) := by
    push_cast
    have hm0 : (0 : ℝ) ≤ m := by positivity
    calc (m : ℝ) ≤ c * m * m := by nlinarith
      _ = c * (m : ℝ) ^ 2 := by ring
      _ ≤ c * 2 ^ m := by exact mul_le_mul_of_nonneg_left hsq hc.le
  have hn : (cexK m).n = 2 ^ m := rfl
  have hD : (cexK m).D = m := by simp [KeyData.D, cexK]
  obtain ⟨hH, -⟩ := hall (cexK m) (2 ^ m) 0 (cexK_good m) Nat.one_le_two_pow le_rfl
    (by rw [hD]; exact hmle)
    (by
      rw [hn]
      calc ((2 ^ m : ℕ) : ℝ) = (2 : ℝ) ^ (m : ℝ) := by push_cast; rw [Real.rpow_natCast]
        _ ≤ (2 : ℝ) ^ (c * ((2 ^ m : ℕ) : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hmle)
  have hge := Hext_ge (cexK m) (GParams.std (2 ^ m) 0) (by rw [hn]; exact Nat.one_le_two_pow)
  rw [hn] at hH hge
  have hpos : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := by positivity
  rw [mul_div_assoc, div_self hpos.ne', mul_one] at hH
  have hlog : (m : ℝ) < Real.logb 2 (((2 ^ m : ℕ) : ℝ) + 1) := by
    rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity), Real.rpow_natCast]
    push_cast; linarith
  linarith

end G

end PaperII.Batch8

#print axioms PaperII.Batch8.G.not_stripOld
