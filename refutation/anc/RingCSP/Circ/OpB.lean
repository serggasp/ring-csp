module

public import RingCSP.Circ.Defs

@[expose] public section

namespace RingCSP.Circ

open RingCSPSpec RingCSPSpecUniform RingCSPSpecCircuits Groundwork
variable {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] [DecidableEq κ] [DecidableEq μ]

theorem opB_mono {c c' : ℝ} (hc : 0 ≤ c) (h : c ≤ c') {M : Matrix ι κ ℂ} (hM : OpB c M) :
    OpB c' M := by
  unfold OpB at hM ⊢
  intro v
  have h2 : c ^ 2 ≤ c' ^ 2 := pow_le_pow_left₀ hc h 2
  exact (hM v).trans (mul_le_mul_of_nonneg_right h2 (Finset.sum_nonneg fun x _ => by positivity))

theorem opB_entry {c : ℝ} {M : Matrix ι κ ℂ} (hc : 0 ≤ c) (hM : OpB c M) (r : ι) (x : κ) :
    ‖M r x‖ ≤ c := by
  unfold OpB at hM
  have h := hM (Pi.single x 1)
  have hsum : ∑ x' : κ, ‖(Pi.single x (1 : ℂ) : κ → ℂ) x'‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single x]
    · simp
    · intro b _ hb
      simp [Pi.single_apply, hb]
    · intro h
      exact absurd (Finset.mem_univ x) h
  have hcol : ∀ r' : ι, Matrix.mulVec M (Pi.single x (1 : ℂ)) r' = M r' x := by
    intro r'
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [hsum, mul_one] at h
  simp only [hcol] at h
  have hle : ‖M r x‖ ^ 2 ≤ c ^ 2 :=
    le_trans (Finset.single_le_sum (f := fun r' => ‖M r' x‖ ^ 2)
      (fun r' _ => by positivity) (Finset.mem_univ r)) h
  nlinarith [norm_nonneg (M r x)]

theorem opB_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {A : Matrix ι κ ℂ} {B : Matrix κ μ ℂ}
    (hA : OpB a A) (hB : OpB b B) : OpB (a * b) (A * B) := by
  unfold OpB at hA hB ⊢
  intro v
  have hA' := hA (B.mulVec v)
  have hB' := hB v
  rw [← Matrix.mulVec_mulVec]
  calc ∑ r, ‖A.mulVec (B.mulVec v) r‖ ^ 2
      ≤ a ^ 2 * ∑ x, ‖B.mulVec v x‖ ^ 2 := hA'
    _ ≤ a ^ 2 * (b ^ 2 * ∑ x, ‖v x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hB' (sq_nonneg _)
    _ = (a * b) ^ 2 * ∑ x, ‖v x‖ ^ 2 := by ring

theorem opB_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {A B : Matrix ι κ ℂ}
    (hA : OpB a A) (hB : OpB b B) : OpB (a + b) (A + B) := by
  unfold OpB at hA hB ⊢
  intro v
  have hA' := hA v
  have hB' := hB v
  set S := ∑ x, ‖v x‖ ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun x _ => by positivity
  set p : ι → ℝ := fun r => ‖Matrix.mulVec A v r‖ with hp
  set q : ι → ℝ := fun r => ‖Matrix.mulVec B v r‖ with hq
  have hp0 : ∀ r, 0 ≤ p r := fun r => norm_nonneg _
  have hq0 : ∀ r, 0 ≤ q r := fun r => norm_nonneg _
  have hP : ∑ r, p r ^ 2 ≤ a ^ 2 * S := hA'
  have hQ : ∑ r, q r ^ 2 ≤ b ^ 2 * S := hB'
  have hP0 : 0 ≤ ∑ r, p r ^ 2 := Finset.sum_nonneg fun r _ => sq_nonneg _
  have hQ0 : 0 ≤ ∑ r, q r ^ 2 := Finset.sum_nonneg fun r _ => sq_nonneg _
  -- Cauchy-Schwarz: ∑ p q ≤ a b S
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) p q
  have hsq : (∑ r, p r ^ 2) * (∑ r, q r ^ 2) ≤ (a ^ 2 * S) * (b ^ 2 * S) :=
    mul_le_mul hP hQ hQ0 (by positivity)
  have hpq0 : 0 ≤ ∑ r, p r * q r := Finset.sum_nonneg fun r _ => mul_nonneg (hp0 r) (hq0 r)
  have hpq : ∑ r, p r * q r ≤ a * b * S := by
    have hsq2 : (∑ r, p r * q r) ^ 2 ≤ (a * b * S) ^ 2 := by
      calc (∑ r, p r * q r) ^ 2 ≤ (∑ r, p r ^ 2) * (∑ r, q r ^ 2) := hcs
        _ ≤ (a ^ 2 * S) * (b ^ 2 * S) := hsq
        _ = (a * b * S) ^ 2 := by ring
    have hab : 0 ≤ a * b * S := by positivity
    nlinarith
  -- triangle inequality pointwise
  have htri : ∀ r, ‖Matrix.mulVec (A + B) v r‖ ^ 2 ≤ (p r + q r) ^ 2 := by
    intro r
    have h1 : Matrix.mulVec (A + B) v r = Matrix.mulVec A v r + Matrix.mulVec B v r := by
      rw [Matrix.add_mulVec]; rfl
    have h2 : ‖Matrix.mulVec (A + B) v r‖ ≤ p r + q r := by
      rw [h1]; exact norm_add_le _ _
    exact pow_le_pow_left₀ (norm_nonneg _) h2 2
  have hexp : ∑ r, (p r + q r) ^ 2 = ∑ r, p r ^ 2 + 2 * ∑ r, p r * q r + ∑ r, q r ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ => by ring
  calc ∑ r, ‖Matrix.mulVec (A + B) v r‖ ^ 2
      ≤ ∑ r, (p r + q r) ^ 2 := Finset.sum_le_sum fun r _ => htri r
    _ = ∑ r, p r ^ 2 + 2 * ∑ r, p r * q r + ∑ r, q r ^ 2 := hexp
    _ ≤ a ^ 2 * S + 2 * (a * b * S) + b ^ 2 * S := by linarith
    _ = (a + b) ^ 2 * S := by ring

theorem opB_frob (M : Matrix ι κ ℂ) : OpB (Real.sqrt (∑ r, ∑ x, ‖M r x‖ ^ 2)) M := by
  unfold OpB
  intro v
  set F := ∑ r, ∑ x, ‖M r x‖ ^ 2 with hF
  have hF0 : 0 ≤ F := Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun x _ => sq_nonneg _
  rw [Real.sq_sqrt hF0]
  have key : ∀ r, ‖Matrix.mulVec M v r‖ ^ 2 ≤ (∑ x, ‖M r x‖ ^ 2) * ∑ x, ‖v x‖ ^ 2 := by
    intro r
    have h1 : ‖Matrix.mulVec M v r‖ ≤ ∑ x, ‖M r x‖ * ‖v x‖ := by
      rw [Matrix.mulVec, dotProduct]
      calc ‖∑ x, M r x * v x‖ ≤ ∑ x, ‖M r x * v x‖ := norm_sum_le _ _
        _ = ∑ x, ‖M r x‖ * ‖v x‖ := by simp
    have h2 : (∑ x, ‖M r x‖ * ‖v x‖) ^ 2 ≤ (∑ x, ‖M r x‖ ^ 2) * ∑ x, ‖v x‖ ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun x => ‖M r x‖) (fun x => ‖v x‖)
    exact le_trans (pow_le_pow_left₀ (norm_nonneg _) h1 2) h2
  calc ∑ r, ‖Matrix.mulVec M v r‖ ^ 2
      ≤ ∑ r, (∑ x, ‖M r x‖ ^ 2) * ∑ x, ‖v x‖ ^ 2 := Finset.sum_le_sum fun r _ => key r
    _ = F * ∑ x, ‖v x‖ ^ 2 := by rw [hF, Finset.sum_mul]

end RingCSP.Circ
