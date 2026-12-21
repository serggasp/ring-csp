module

public import RingCSP.Circ.OpB

@[expose] public section

namespace RingCSP.Circ

open RingCSPSpec RingCSPSpecUniform RingCSPSpecCircuits Groundwork

/-- `(1 + δ)^m ≤ 1 + mδ + (mδ)²` for `mδ ≤ 1`. -/
theorem Pert_pow_aux (δ : ℝ) (hδ : 0 ≤ δ) :
    ∀ m : ℕ, (m : ℝ) * δ ≤ 1 → (1 + δ) ^ m ≤ 1 + (m : ℝ) * δ + ((m : ℝ) * δ) ^ 2 := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have hk' : (k : ℝ) * δ ≤ 1 := by
      have : (k : ℝ) * δ ≤ ((k + 1 : ℕ) : ℝ) * δ := by push_cast; nlinarith
      linarith
    have h1 := ih hk'
    rw [pow_succ]
    have hkk : (k : ℝ) * ((k : ℝ) * δ) ≤ (k : ℝ) := by
      nlinarith [mul_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) (sub_nonneg.mpr hk')]
    have h4 : 0 ≤ δ ^ 2 * ((k : ℝ) + 1 - (k : ℝ) ^ 2 * δ) :=
      mul_nonneg (sq_nonneg δ) (by nlinarith)
    have h3 : (1 + (k : ℝ) * δ + ((k : ℝ) * δ) ^ 2) * (1 + δ) ≤
        1 + ((k + 1 : ℕ) : ℝ) * δ + (((k + 1 : ℕ) : ℝ) * δ) ^ 2 := by
      push_cast
      nlinarith [h4]
    calc (1 + δ) ^ k * (1 + δ)
        ≤ (1 + (k : ℝ) * δ + ((k : ℝ) * δ) ^ 2) * (1 + δ) :=
          mul_le_mul_of_nonneg_right h1 (by linarith)
      _ ≤ _ := h3

theorem one_add_pow_le (m : ℕ) (δ : ℝ) (hδ : 0 ≤ δ) (h : (m : ℝ) * δ ≤ 1) :
    (1 + δ) ^ m - 1 ≤ 2 * m * δ := by
  have h1 := Pert_pow_aux δ hδ m h
  have h2 : ((m : ℝ) * δ) ^ 2 ≤ (m : ℝ) * δ := by
    nlinarith [mul_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m) hδ]
  nlinarith

/-- The circuit matrix of a list, read from its head: `G_1` acts first. -/
theorem Pert_circMat_cons (n : ℕ) (g : Gate ℂ) (gs : List (Gate ℂ)) :
    circMat ℂ n (g :: gs) = circMat ℂ n gs * gateMat ℂ n g := by
  unfold circMat
  simp [List.reverse_cons, List.map_append, List.prod_append]

/-- Every gate of norm at most `1` gives a circuit of norm at most `1`. -/
theorem Pert_circ_contr (n : ℕ) : ∀ gs : List (Gate ℂ),
    (∀ j, OpB 1 (gateMat ℂ n (gs.getD j ⟨[], []⟩))) → OpB 1 (circMat ℂ n gs) := by
  intro gs
  induction gs with
  | nil =>
    intro _
    have h1 : circMat ℂ n [] = 1 := by simp [circMat]
    rw [h1]
    intro v
    simp
  | cons g gs ih =>
    intro hg
    rw [Pert_circMat_cons]
    have hg0 : OpB 1 (gateMat ℂ n g) := by
      have := hg 0
      rwa [List.getD_cons_zero] at this
    have hgs : ∀ j, OpB 1 (gateMat ℂ n (gs.getD j ⟨[], []⟩)) := by
      intro j
      have := hg (j + 1)
      rwa [List.getD_cons_succ] at this
    have := opB_mul zero_le_one zero_le_one (ih hgs) hg0
    rwa [mul_one] at this

/-- The telescoping bound, by induction from the head of the lists:
`U̇ = Ũ − U = (Ũ' − U') H_1 + U' (H_1 − G_1)`. -/
theorem Pert_telescope (n : ℕ) (δ : ℝ) (hδ : 0 ≤ δ) : ∀ (gs hs : List (Gate ℂ)),
    gs.length = hs.length →
    (∀ j, OpB 1 (gateMat ℂ n (gs.getD j ⟨[], []⟩))) →
    (∀ j, OpB (1 + δ) (gateMat ℂ n (hs.getD j ⟨[], []⟩))) →
    (∀ j, OpB δ (gateMat ℂ n (hs.getD j ⟨[], []⟩) - gateMat ℂ n (gs.getD j ⟨[], []⟩))) →
    OpB ((1 + δ) ^ gs.length - 1) (circMat ℂ n hs - circMat ℂ n gs) := by
  intro gs
  induction gs with
  | nil =>
    intro hs hlen _ _ _
    cases hs with
    | nil =>
      simp only [List.length_nil, pow_zero, sub_self]
      intro v
      simp
    | cons _ _ => simp at hlen
  | cons g gs ih =>
    intro hs hlen hg hh he
    cases hs with
    | nil => simp at hlen
    | cons h hs =>
      have hlen' : gs.length = hs.length := by simpa using hlen
      have hg' : ∀ j, OpB 1 (gateMat ℂ n (gs.getD j ⟨[], []⟩)) := by
        intro j
        have := hg (j + 1)
        rwa [List.getD_cons_succ] at this
      have hh' : ∀ j, OpB (1 + δ) (gateMat ℂ n (hs.getD j ⟨[], []⟩)) := by
        intro j
        have := hh (j + 1)
        rwa [List.getD_cons_succ] at this
      have he' : ∀ j, OpB δ
          (gateMat ℂ n (hs.getD j ⟨[], []⟩) - gateMat ℂ n (gs.getD j ⟨[], []⟩)) := by
        intro j
        have := he (j + 1)
        rwa [List.getD_cons_succ, List.getD_cons_succ] at this
      have hh0 : OpB (1 + δ) (gateMat ℂ n h) := by
        have := hh 0
        rwa [List.getD_cons_zero] at this
      have he0 : OpB δ (gateMat ℂ n h - gateMat ℂ n g) := by
        have := he 0
        rwa [List.getD_cons_zero, List.getD_cons_zero] at this
      have ih' := ih hs hlen' hg' hh' he'
      have hpow : (1 : ℝ) ≤ (1 + δ) ^ gs.length :=
        one_le_pow₀ (by linarith : (1 : ℝ) ≤ 1 + δ)
      have ha : 0 ≤ (1 + δ) ^ gs.length - 1 := by linarith
      have t1 := opB_mul ha (by linarith : (0 : ℝ) ≤ 1 + δ) ih' hh0
      have t2 := opB_mul (zero_le_one) hδ (Pert_circ_contr n gs hg') he0
      have hsum := opB_add (mul_nonneg ha (by linarith)) (by linarith : (0 : ℝ) ≤ 1 * δ) t1 t2
      have heq1 : ((1 + δ) ^ gs.length - 1) * (1 + δ) + 1 * δ = (1 + δ) ^ (gs.length + 1) - 1 := by
        rw [pow_succ]; ring
      rw [heq1] at hsum
      have hid : circMat ℂ n (h :: hs) - circMat ℂ n (g :: gs) =
          (circMat ℂ n hs - circMat ℂ n gs) * gateMat ℂ n h +
            circMat ℂ n gs * (gateMat ℂ n h - gateMat ℂ n g) := by
        rw [Pert_circMat_cons, Pert_circMat_cons]
        simp only [sub_mul, mul_sub]
        abel
      rw [hid, List.length_cons]
      exact hsum

theorem opB_circMat_sub (n : ℕ) (gs hs : List (Gate ℂ)) (hlen : gs.length = hs.length) (δ : ℝ)
    (hδ : 0 ≤ δ) (hmδ : (gs.length : ℝ) * δ ≤ 1)
    (hg : ∀ j, OpB 1 (gateMat ℂ n (gs.getD j ⟨[], []⟩)))
    (hh : ∀ j, OpB (1 + δ) (gateMat ℂ n (hs.getD j ⟨[], []⟩)))
    (he : ∀ j, OpB δ (gateMat ℂ n (hs.getD j ⟨[], []⟩) - gateMat ℂ n (gs.getD j ⟨[], []⟩))) :
    OpB (2 * gs.length * δ) (circMat ℂ n hs - circMat ℂ n gs) := by
  have key := Pert_telescope n δ hδ gs hs hlen hg hh he
  have hpow : (1 : ℝ) ≤ (1 + δ) ^ gs.length :=
    one_le_pow₀ (by linarith : (1 : ℝ) ≤ 1 + δ)
  exact opB_mono (by linarith) (one_add_pow_le gs.length δ hδ hmδ) key

end RingCSP.Circ
