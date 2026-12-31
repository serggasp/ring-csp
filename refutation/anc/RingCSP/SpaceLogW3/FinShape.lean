module

public import RingCSP.SpaceLogW3.W3Defs
public import RingCSP.SpecSpaceLogW3

@[expose] public section

namespace RingCSP.SpaceLogW3

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecSpace RingCSPSpecSpace2 RingCSPSpecSpace4 RingCSPSpecWRate RingCSPSpecSpaceLogW
  RingCSPSpecSpaceLogW2 RingCSPSpecSpaceLogW3

/-- The partition function of a Boolean shape on `Fin n` with values that depend only on their
scopes. -/
theorem finShape_partitionFn {R : Type} [CommRing R] (n : ℕ) (sc : List (Finset (Fin n)))
    (vals : List ((Fin n → Bool) → R))
    (hloc : ∀ (j : ℕ) (hj : j < sc.length) (x x' : Fin n → Bool),
      (∀ v ∈ sc.get ⟨j, hj⟩, x v = x' v) → vals.getD j (fun _ => 1) x = vals.getD j (fun _ => 1) x') :
    partitionFn (finShape n sc) R (finFns n sc vals) =
      ∑ x : Fin n → Bool, ∏ j : Fin sc.length, vals.getD j (fun _ => 1) x := by
  classical
  unfold partitionFn
  let e : (finShape n sc).FullAssign ≃ (Fin n → Bool) :=
    { toFun := fun φ v => decide ((φ v : ℕ) = 1)
      invFun := fun b v => ⟨if b v then 1 else 0, by by_cases h : b v <;> simp [h, finShape]⟩
      left_inv := by
        intro φ
        funext v
        apply Fin.ext
        have hv : (φ v : ℕ) < 2 := (φ v).isLt
        by_cases h : (φ v : ℕ) = 1
        · simp [h]
        · have h0 : (φ v : ℕ) = 0 := by omega
          simp [h0]
      right_inv := by
        intro b
        funext v
        by_cases h : b v <;> simp [h] }
  refine Fintype.sum_equiv e _ _ ?_
  intro φ
  refine Finset.prod_congr rfl ?_
  intro j _
  unfold finFns
  have hj : (j : ℕ) < sc.length := j.isLt
  refine hloc j hj _ _ ?_
  intro v hv
  have hv' : v ∈ sc.get j := hv
  exact dif_pos hv'

/-- A Boolean shape on `Fin n` is reduced if it has a constraint, nonempty scopes and covers every
variable. -/
theorem finShape_reduced (n : ℕ) (sc : List (Finset (Fin n))) (h1 : sc ≠ [])
    (h2 : ∀ s ∈ sc, s.Nonempty) (h3 : ∀ v, ∃ s ∈ sc, v ∈ s) : (finShape n sc).Reduced := by
  unfold Shape.Reduced
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact List.length_pos_iff.mpr h1
  · intro c
    exact h2 _ (List.get_mem _ _)
  · intro x
    exact le_refl 2
  · intro x
    obtain ⟨s, hs, hx⟩ := h3 x
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hs
    exact ⟨j, hx⟩

/-- The total width of a Boolean shape is the total size of its scopes. -/
theorem finShape_totalWidth (n : ℕ) (sc : List (Finset (Fin n))) :
    (finShape n sc).totalWidth = ((sc.map Finset.card).sum : ℕ) := by
  have hsum : (sc.map Finset.card).sum = ∑ i : Fin sc.length, (sc.get i).card := by
    rw [← List.sum_ofFn (f := fun i : Fin sc.length => (sc.get i).card)]
    congr 1
    conv_lhs => rw [← List.ofFn_get sc]
    rw [List.map_ofFn]
    rfl
  have hw : ∀ x : Fin (finShape n sc).n, (finShape n sc).width x = 1 := by
    intro x
    unfold Shape.width
    show Real.logb 2 ((2 : ℕ) : ℝ) = 1
    rw [Nat.cast_ofNat]
    exact Real.logb_self_eq_one (by norm_num)
  unfold Shape.totalWidth Shape.cwidth
  simp only [hw, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hsum, Nat.cast_sum]
  rfl

/-- The rate `x/√log₂(2+x)` under `x ≤ K y`. -/
theorem rate_le (K x y : ℝ) (hK : 1 ≤ K) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x ≤ K * y) :
    x / Real.sqrt (Real.logb 2 (2 + x)) ≤ K * (y / Real.sqrt (Real.logb 2 (2 + y))) := by
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL' : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  unfold Real.logb
  rw [← mul_div_assoc]
  obtain ⟨u, hu⟩ : ∃ u, K * y = u := ⟨_, rfl⟩
  rw [hu]
  have hyu : y ≤ u := by rw [← hu]; nlinarith
  have hxu : x ≤ u := by rw [← hu]; nlinarith
  have hu0 : 0 ≤ u := le_trans hx hxu
  -- logarithms
  have hp1 : Real.log 2 ≤ Real.log (2 + x) := Real.log_le_log (by norm_num) (by linarith)
  have hq1 : Real.log 2 ≤ Real.log (2 + u) := Real.log_le_log (by norm_num) (by linarith)
  have hr1 : Real.log 2 ≤ Real.log (2 + y) := Real.log_le_log (by norm_num) (by linarith)
  have hqr : Real.log (2 + y) ≤ Real.log (2 + u) := Real.log_le_log (by linarith) (by linarith)
  have hdiff : Real.log (2 + u) - Real.log (2 + x) ≤ (u - x) / (2 + x) := by
    have h1 : Real.log ((2 + u) / (2 + x)) ≤ (2 + u) / (2 + x) - 1 :=
      Real.log_le_sub_one_of_pos (by apply div_pos <;> linarith)
    rw [Real.log_div (by linarith) (by linarith)] at h1
    have h3 : (2 + u) / (2 + x) - 1 = (u - x) / (2 + x) := by
      field_simp
      ring
    linarith
  have hD : (Real.log (2 + u) - Real.log (2 + x)) * (2 + x) ≤ u - x := by
    rwa [le_div_iff₀ (by linarith : (0:ℝ) < 2 + x)] at hdiff
  have hx2 : x ^ 2 ≤ (2 + x) * ((u + x) * Real.log (2 + x)) := by
    have h1 : x ≤ (u + x) * Real.log (2 + x) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0:ℝ) ≤ 2 + x)]
  have hstep : x ^ 2 * (Real.log (2 + u) - Real.log (2 + x)) * (2 + x) ≤ (u - x) * x ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hD (sq_nonneg x)]
  have hmain : x ^ 2 * (Real.log (2 + u) - Real.log (2 + x)) * (2 + x)
      ≤ (u - x) * (u + x) * Real.log (2 + x) * (2 + x) := by
    nlinarith [mul_le_mul_of_nonneg_left hx2 (by linarith : (0:ℝ) ≤ u - x)]
  have hcancel : x ^ 2 * (Real.log (2 + u) - Real.log (2 + x))
      ≤ (u - x) * (u + x) * Real.log (2 + x) :=
    le_of_mul_le_mul_right hmain (by linarith)
  have hkey : x ^ 2 * Real.log (2 + u) ≤ u ^ 2 * Real.log (2 + x) := by
    have e1 : x ^ 2 * Real.log (2 + u) = x ^ 2 * (Real.log (2 + u) - Real.log (2 + x)) + x ^ 2 * Real.log (2 + x) := by ring
    have e2 : u ^ 2 * Real.log (2 + x) = (u - x) * (u + x) * Real.log (2 + x) + x ^ 2 * Real.log (2 + x) := by ring
    linarith
  -- square roots
  have hs : 0 < Real.sqrt (Real.log (2 + x) / Real.log 2) :=
    Real.sqrt_pos.mpr (div_pos (by linarith) hL)
  have ht : 0 < Real.sqrt (Real.log (2 + u) / Real.log 2) :=
    Real.sqrt_pos.mpr (div_pos (by linarith) hL)
  have hsr : 0 < Real.sqrt (Real.log (2 + y) / Real.log 2) :=
    Real.sqrt_pos.mpr (div_pos (by linarith) hL)
  have hsq1 : Real.sqrt (Real.log (2 + x) / Real.log 2) ^ 2 = Real.log (2 + x) / Real.log 2 :=
    Real.sq_sqrt (div_nonneg (by linarith) hL.le)
  have hsq2 : Real.sqrt (Real.log (2 + u) / Real.log 2) ^ 2 = Real.log (2 + u) / Real.log 2 :=
    Real.sq_sqrt (div_nonneg (by linarith) hL.le)
  have hle : Real.sqrt (Real.log (2 + y) / Real.log 2) ≤ Real.sqrt (Real.log (2 + u) / Real.log 2) := by
    gcongr
  have step1 : x / Real.sqrt (Real.log (2 + x) / Real.log 2)
      ≤ u / Real.sqrt (Real.log (2 + u) / Real.log 2) := by
    rw [div_le_div_iff₀ hs ht]
    have hsq : (x * Real.sqrt (Real.log (2 + u) / Real.log 2)) ^ 2
        ≤ (u * Real.sqrt (Real.log (2 + x) / Real.log 2)) ^ 2 := by
      rw [mul_pow, mul_pow, hsq1, hsq2]
      rw [← mul_div_assoc, ← mul_div_assoc]
      gcongr
    exact (sq_le_sq₀ (mul_nonneg hx ht.le) (mul_nonneg hu0 hs.le)).mp hsq
  calc x / Real.sqrt (Real.log (2 + x) / Real.log 2)
      ≤ u / Real.sqrt (Real.log (2 + u) / Real.log 2) := step1
    _ ≤ u / Real.sqrt (Real.log (2 + y) / Real.log 2) :=
        div_le_div_of_nonneg_left hu0 hsr hle

end RingCSP.SpaceLogW3
