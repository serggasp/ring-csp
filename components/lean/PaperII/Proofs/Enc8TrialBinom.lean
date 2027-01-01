/-
Paper II, Appendix A, Part G, `enc:trial-sum` (support): the number of choices `(Y_ς)` with
`Σ|Y_ς| ≤ Y` is at most `binom(L+Y, Y) ≤ (e(L+Y)/Y)^Y` (Vandermonde and `k! ≥ (k/e)^k`).
-/
import Mathlib

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.style.multiGoal false

namespace PaperII.Batch8.G.Enc8Trial

open Finset

/-- `Σ_{j ≤ Y} binom(L, j) ≤ binom(L + Y, Y)`. -/
lemma sum_choose_le (L Y : ℕ) : ∑ j ∈ range (Y + 1), L.choose j ≤ (L + Y).choose Y := by
  rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply sum_le_sum
  intro j hj
  have hj' : j ≤ Y := Nat.lt_succ_iff.1 (mem_range.1 hj)
  have : 1 ≤ Y.choose (Y - j) := Nat.choose_pos (Nat.sub_le _ _)
  simp only
  nlinarith

/-- The choices `(Y_k ⊆ ς_k)` with `Σ|Y_k| ≤ Y` number at most `binom(Σ|ς_k| + Y, Y)`. -/
lemma card_sel_le {α : Type} [DecidableEq α] {n : ℕ} (ς : Fin n → Finset α) (Y : ℕ) :
    ((Fintype.piFinset fun k => (ς k).powerset).filter fun Ys => ∑ k, (Ys k).card ≤ Y).card ≤
      (∑ k, (ς k).card + Y).choose Y := by
  classical
  set PS : Finset (Σ _ : Fin n, α) := univ.sigma ς
  have hinj : Set.InjOn (fun Ys : Fin n → Finset α => univ.sigma Ys)
      ((Fintype.piFinset fun k => (ς k).powerset).filter fun Ys => ∑ k, (Ys k).card ≤ Y) := by
    intro Y1 _ Y2 _ h
    funext k; ext a
    have := congrArg (fun s : Finset (Σ _ : Fin n, α) => (⟨k, a⟩ : Σ _ : Fin n, α) ∈ s) h
    simpa using this
  rw [← card_image_of_injOn hinj]
  calc _ ≤ ((PS.powerset).filter fun s => s.card ≤ Y).card := by
        apply card_le_card
        intro s hs
        obtain ⟨Ys, hYs, rfl⟩ := mem_image.1 hs
        rw [mem_filter, Fintype.mem_piFinset] at hYs
        rw [mem_filter, mem_powerset]
        refine ⟨?_, by rw [card_sigma]; exact hYs.2⟩
        intro x hx
        rw [mem_sigma] at hx ⊢
        exact ⟨mem_univ _, mem_powerset.1 (hYs.1 x.1) hx.2⟩
    _ = ∑ j ∈ range (Y + 1), PS.card.choose j := by
        have : (PS.powerset).filter (fun s => s.card ≤ Y) =
            (range (Y + 1)).biUnion fun j => PS.powersetCard j := by
          ext s
          simp only [mem_filter, mem_powerset, mem_biUnion, mem_range, mem_powersetCard]
          constructor
          · rintro ⟨h1, h2⟩; exact ⟨s.card, by omega, h1, rfl⟩
          · rintro ⟨j, hj, h1, rfl⟩; exact ⟨h1, by omega⟩
        rw [this, card_biUnion]
        · simp [card_powersetCard]
        · intro i _ j _ hij
          exact disjoint_left.2 fun s hi hj => hij ((mem_powersetCard.1 hi).2.symm.trans
            (mem_powersetCard.1 hj).2)
    _ ≤ (PS.card + Y).choose Y := sum_choose_le _ _
    _ = _ := by rw [card_sigma]

/-- `binom(L + Y, Y)` is monotone in `L` and in `Y`. -/
lemma choose_mono {L Y L' Y' : ℕ} (hL : L ≤ L') (hY : Y ≤ Y') :
    (L + Y).choose Y ≤ (L' + Y').choose Y' := by
  calc (L + Y).choose Y ≤ (L' + Y).choose Y := Nat.choose_le_choose _ (by omega)
    _ = (L' + Y).choose L' := by rw [Nat.choose_symm_add]
    _ ≤ (L' + Y').choose L' := Nat.choose_le_choose _ (by omega)
    _ = (L' + Y').choose Y' := by rw [Nat.choose_symm_add]

/-- `binom(n, k) ≤ (e n / k)^k ≤ 2^{⌈k log₂(e n / k)⌉}` for `1 ≤ k ≤ n`. -/
lemma choose_le_two_pow (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    ((n.choose k : ℕ) : ℝ) ≤ 2 ^ ⌈(k : ℝ) * Real.logb 2 (Real.exp 1 * n / k)⌉₊ := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h1 : ((n.choose k : ℕ) : ℝ) ≤ (n : ℝ) ^ k / k.factorial := Nat.choose_le_pow_div k n
  have h2 : (k : ℝ) ^ k / k.factorial ≤ Real.exp k := Real.pow_div_factorial_le_exp (k : ℝ) hk0.le k
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hx : (0 : ℝ) < Real.exp 1 * n / k := by positivity
  have h3 : (n : ℝ) ^ k / k.factorial ≤ (Real.exp 1 * n / k) ^ k := by
    rw [div_pow, mul_pow, ← Real.exp_nat_mul, mul_one]
    rw [div_le_div_iff₀ hf (by positivity)]
    rw [div_le_iff₀ hf] at h2
    calc (n : ℝ) ^ k * k ^ k = n ^ k * (k ^ k) := rfl
      _ ≤ n ^ k * (Real.exp k * k.factorial) := by gcongr
      _ = Real.exp k * n ^ k * k.factorial := by ring
  have h4 : (Real.exp 1 * n / k) ^ k = (2 : ℝ) ^ ((k : ℝ) * Real.logb 2 (Real.exp 1 * n / k)) := by
    generalize Real.exp 1 * n / k = x at hx ⊢
    rw [show (k : ℝ) * Real.logb 2 x = Real.logb 2 x * k from mul_comm _ _,
      Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hx, Real.rpow_natCast]
  calc ((n.choose k : ℕ) : ℝ) ≤ (Real.exp 1 * n / k) ^ k := h1.trans h3
    _ = (2 : ℝ) ^ ((k : ℝ) * Real.logb 2 (Real.exp 1 * n / k)) := h4
    _ ≤ (2 : ℝ) ^ ((⌈(k : ℝ) * Real.logb 2 (Real.exp 1 * n / k)⌉₊ : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
    _ = _ := Real.rpow_natCast _ _

/-- The bound used for the choices `(Y_ς)`: for `L ≤ Lm`, `Y ≤ Ym`, `1 ≤ Ym`,
`binom(L+Y, Y) ≤ 2^{⌈Ym log₂(e(Lm+Ym)/Ym)⌉}`. -/
lemma choose_le_logterm {L Y Lm Ym : ℕ} (hL : L ≤ Lm) (hY : Y ≤ Ym) (hYm : 1 ≤ Ym) :
    (L + Y).choose Y ≤ 2 ^ ⌈(Ym : ℝ) * Real.logb 2 (Real.exp 1 * ((Lm : ℝ) + Ym) / Ym)⌉₊ := by
  have h := choose_le_two_pow (Lm + Ym) Ym hYm (by omega)
  push_cast at h
  have h' : (((L + Y).choose Y : ℕ) : ℝ) ≤ 2 ^ ⌈(Ym : ℝ) * Real.logb 2 (Real.exp 1 * ((Lm : ℝ) + Ym) / Ym)⌉₊ :=
    (by exact_mod_cast choose_mono hL hY : (((L + Y).choose Y : ℕ) : ℝ) ≤ ((Lm + Ym).choose Ym : ℕ)).trans h
  exact_mod_cast h'

end PaperII.Batch8.G.Enc8Trial

#print axioms PaperII.Batch8.G.Enc8Trial.card_sel_le
#print axioms PaperII.Batch8.G.Enc8Trial.choose_le_logterm
