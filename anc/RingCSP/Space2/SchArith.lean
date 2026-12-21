module

public import RingCSP.SpecSpace2
public import RingCSP.Main.Basics
public import RingCSP.Main.MainDefs

@[expose] public section

namespace RingCSP.Space2

open RingCSPSpecSpace2 Algolean.Problems.SAT UniformInK RingCSP.Main

/-- Bounds of the form `c · a · (L+1)^e` grow with `c` and `e`. -/
theorem bound_mono {c c' e e' : ℕ} (a L : ℕ) (hc : c ≤ c') (he : e ≤ e') :
    c * a * (L + 1) ^ e ≤ c' * a * (L + 1) ^ e' := by
  exact Nat.mul_le_mul (Nat.mul_le_mul_right a hc) (Nat.pow_le_pow_right (Nat.succ_pos L) he)

theorem inSpace_mono (Γ : Type) [Inhabited Γ] [Fintype Γ] [DecidableEq Γ] [Nontrivial Γ]
    {d d' : ℕ} (h : d ≤ d') (F : RingCSPSpec.Formula) : inSpace Γ d F ≤ inSpace Γ d' F := by
  unfold inSpace
  exact Nat.pow_le_pow_right (Nat.succ_pos _) h

/-- Arithmetic core of `space_const`: `x + G ≤ (G+1)(8x+1)`. -/
theorem A1_const_core (x G : ℕ) : x + G ≤ (G + 1) * (8 * x + 1) := by
  nlinarith [Nat.zero_le (x * G)]

/-- The state size of `mainM` with a constant precision is polynomial in the input. -/
theorem space_const (k s₀ D : ℕ) : ∃ c : ℕ,
    ∀ (Γ : Type) [Inhabited Γ] [Fintype Γ] [DecidableEq Γ] [Nontrivial Γ] (F : RingCSPSpec.Formula),
      (RingCSP.Main.encLen F + 2 ^ betaU k s₀ + s₀ + 2) ^ D ≤ c * inSpace Γ D F := by
  refine ⟨(2 ^ betaU k s₀ + s₀ + 2 + 1) ^ D, fun Γ _ _ _ _ F => ?_⟩
  unfold inSpace
  rw [length_encodingOver Γ F, ← mul_pow]
  apply Nat.pow_le_pow_left
  have h := A1_const_core (RingCSP.Main.encLen F) (2 ^ betaU k s₀ + s₀ + 2)
  calc RingCSP.Main.encLen F + 2 ^ betaU k s₀ + s₀ + 2
      = RingCSP.Main.encLen F + (2 ^ betaU k s₀ + s₀ + 2) := by ring
    _ ≤ _ := h
    _ = _ := by ring

/-- `2^{⌊log₂ log₂ n⌋} ≤ n + 1`. -/
theorem A1_pow_loglog_le (n : ℕ) : 2 ^ Nat.log 2 (Nat.log 2 n) ≤ n + 1 := by
  rcases Nat.eq_zero_or_pos (Nat.log 2 n) with h | h
  · rw [h]
    simp
  · have h1 := Nat.pow_log_le_self 2 h.ne'
    have h2 : Nat.log 2 n ≤ n := Nat.log_le_self 2 n
    omega

/-- `log₂ log₂ n ≤ n`. -/
theorem A1_loglog_le (n : ℕ) : Nat.log 2 (Nat.log 2 n) ≤ n :=
  (Nat.log_le_self 2 _).trans (Nat.log_le_self 2 n)

/-- `schU k n ≤ s0U k + n`. -/
theorem A1_schU_le (k n : ℕ) : RingCSP.Main.schU k n ≤ UniformInK.s0U k + n := by
  unfold RingCSP.Main.schU
  apply max_le
  · omega
  · exact (Nat.div_le_self _ _).trans (by have := A1_loglog_le n; omega)

/-- `8k · schU k n ≤ 8k · s0U k + log₂ log₂ n`. -/
theorem A1_schU_mul_le (k n : ℕ) :
    8 * k * RingCSP.Main.schU k n ≤ 8 * k * UniformInK.s0U k + Nat.log 2 (Nat.log 2 n) := by
  unfold RingCSP.Main.schU
  generalize Nat.log 2 (Nat.log 2 n) = x
  have h1 : 8 * k * (x / (1000 * k)) ≤ x := by
    calc 8 * k * (x / (1000 * k)) ≤ (1000 * k) * (x / (1000 * k)) :=
          Nat.mul_le_mul_right _ (by omega)
      _ ≤ x := Nat.mul_div_le x (1000 * k)
  rcases le_total (UniformInK.s0U k) (x / (1000 * k)) with h | h
  · rw [max_eq_right h]
    exact h1.trans (Nat.le_add_left _ _)
  · rw [max_eq_left h]
    exact Nat.le_add_right _ _

/-- `2^{betaU k (schU k n)} ≤ 2^{2k(4 s0U k + 17)} · (n+1)`. -/
theorem A1_beta_le (k n : ℕ) :
    2 ^ betaU k (RingCSP.Main.schU k n) ≤ 2 ^ (2 * k * (4 * UniformInK.s0U k + 17)) * (n + 1) := by
  have hL := A1_schU_mul_le k n
  have hexp : betaU k (RingCSP.Main.schU k n) ≤
      2 * k * (4 * UniformInK.s0U k + 17) + Nat.log 2 (Nat.log 2 n) := by
    unfold betaU
    nlinarith [hL]
  calc 2 ^ betaU k (RingCSP.Main.schU k n)
      ≤ 2 ^ (2 * k * (4 * UniformInK.s0U k + 17) + Nat.log 2 (Nat.log 2 n)) :=
        Nat.pow_le_pow_right (by norm_num) hexp
    _ = 2 ^ (2 * k * (4 * UniformInK.s0U k + 17)) * 2 ^ Nat.log 2 (Nat.log 2 n) := pow_add _ _ _
    _ ≤ 2 ^ (2 * k * (4 * UniformInK.s0U k + 17)) * (n + 1) :=
        Nat.mul_le_mul_left _ (A1_pow_loglog_le n)

/-- Arithmetic core of `space_uniform`. -/
theorem A1_uniform_core (m B s A s0 : ℕ) (hB : B ≤ A * (m + 1)) (hs : s ≤ s0 + m) :
    m + B + s + 2 ≤ (A + s0 + 3) * (8 * m + 1) := by
  have h1 : m + B + s + 2 ≤ (A + s0 + 3) * (m + 1) := by
    nlinarith [Nat.zero_le (s0 * m)]
  exact h1.trans (Nat.mul_le_mul_left _ (by omega))

/-- The state size of `mainM` with the precision `schU` is polynomial in the input. -/
theorem space_uniform (k : ℕ) (hk : 1 ≤ k) (D : ℕ) : ∃ c : ℕ,
    ∀ (Γ : Type) [Inhabited Γ] [Fintype Γ] [DecidableEq Γ] [Nontrivial Γ] (F : RingCSPSpec.Formula),
      (RingCSP.Main.encLen F + 2 ^ betaU k (RingCSP.Main.schU k (RingCSP.Front.nVars F)) + RingCSP.Main.schU k (RingCSP.Front.nVars F) + 2) ^ D ≤
        c * inSpace Γ D F := by
  refine ⟨(2 ^ (2 * k * (4 * UniformInK.s0U k + 17)) + UniformInK.s0U k + 3) ^ D,
    fun Γ _ _ _ _ F => ?_⟩
  unfold inSpace
  rw [length_encodingOver Γ F, ← mul_pow]
  apply Nat.pow_le_pow_left
  have hn := nVars_le_encLen F
  apply A1_uniform_core
  · exact (A1_beta_le k _).trans (Nat.mul_le_mul_left _ (by omega))
  · exact (A1_schU_le k _).trans (by omega)

/-- The space of `stepped_singleTape_space` for a state size `c (L+1)^e`. -/
theorem final_space_arith (C q c e : ℕ) : ∃ c' e' : ℕ, ∀ L : ℕ,
    C * (q * (L + c * (L + 1) ^ e + 1) ^ q + L + 1) ≤ c' * (L + 1) ^ e' := by
  refine ⟨C * (q * (c + 2) ^ q + 1), (e + 1) * q + 1, fun L => ?_⟩
  have hQ : 1 ≤ (L + 1) ^ e := Nat.one_le_pow _ _ (Nat.succ_pos L)
  have h1 : L + c * (L + 1) ^ e + 1 ≤ (c + 2) * (L + 1) ^ (e + 1) := by
    rw [pow_succ]
    nlinarith [Nat.zero_le (c * (L + 1) ^ e * L), Nat.mul_le_mul_right L hQ]
  have hP : 1 ≤ (L + 1) ^ ((e + 1) * q) := Nat.one_le_pow _ _ (Nat.succ_pos L)
  have h2 : (L + c * (L + 1) ^ e + 1) ^ q ≤ (c + 2) ^ q * (L + 1) ^ ((e + 1) * q) := by
    calc (L + c * (L + 1) ^ e + 1) ^ q ≤ ((c + 2) * (L + 1) ^ (e + 1)) ^ q :=
          Nat.pow_le_pow_left h1 q
      _ = (c + 2) ^ q * (L + 1) ^ ((e + 1) * q) := by rw [mul_pow, ← pow_mul]
  have hsucc : (L + 1) ^ ((e + 1) * q + 1) = (L + 1) ^ ((e + 1) * q) * (L + 1) := pow_succ _ _
  have h3 : q * (L + c * (L + 1) ^ e + 1) ^ q + (L + 1)
      ≤ (q * (c + 2) ^ q + 1) * (L + 1) ^ ((e + 1) * q + 1) := by
    rw [hsucc]
    have h4 : q * (L + c * (L + 1) ^ e + 1) ^ q ≤ q * (c + 2) ^ q * (L + 1) ^ ((e + 1) * q) := by
      calc q * (L + c * (L + 1) ^ e + 1) ^ q ≤ q * ((c + 2) ^ q * (L + 1) ^ ((e + 1) * q)) :=
            Nat.mul_le_mul_left q h2
        _ = q * (c + 2) ^ q * (L + 1) ^ ((e + 1) * q) := by ring
    nlinarith [Nat.zero_le (q * (c + 2) ^ q * (L + 1) ^ ((e + 1) * q) * L),
      Nat.mul_le_mul_right L hP]
  calc C * (q * (L + c * (L + 1) ^ e + 1) ^ q + L + 1)
      = C * (q * (L + c * (L + 1) ^ e + 1) ^ q + (L + 1)) := by ring
    _ ≤ C * ((q * (c + 2) ^ q + 1) * (L + 1) ^ ((e + 1) * q + 1)) := Nat.mul_le_mul_left C h3
    _ = C * (q * (c + 2) ^ q + 1) * (L + 1) ^ ((e + 1) * q + 1) := by ring

end RingCSP.Space2
