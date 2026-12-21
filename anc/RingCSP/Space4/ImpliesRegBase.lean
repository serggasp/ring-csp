module

public import RingCSP.Space4.Defs
public import RingCSP.Space2.ToO

@[expose] public section

namespace RingCSP.Space4

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecSpace RingCSPSpecSpace2 RingCSP.Space2

theorem runSLP_map_oToInstr (S : Shape) (R : Type) [CommRing R] (f : Fns S R)
    (P : List (OInstr (SQuery S))) :
    runSLP S R f (P.map (oToInstr S)) = runO R (fun q => f q.1 q.2) P := by
  unfold runSLP runO
  rw [List.foldl_map]
  congr 1
  funext regs ins
  cases ins <;> rfl

theorem rprogWithin_toOProg {Q : Type} {P : List (RInstr Q)}
    {v : (R : Type) → [CommRing R] → (Q → R) → R} {T Sp : ℝ} (h : RProgWithin P v T Sp) :
    ((toOProg P).length : ℝ) ≤ T + 1 ∧
      ∀ (R : Type) [CommRing R] (env : Q → R), (runO R env (toOProg P)).getLast? = some (v R env) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_⟩
  · rw [length_toOProg]
    push_cast
    linarith
  · intro R _ env
    rw [toOProg_last, h3 R env]

theorem computesWithin_toSLPAlg {A : RAlg} {S : Shape} {T Sp : ℝ}
    (h : RComputesWithin A S T Sp) : ComputesWithin (toSLPAlg A) S (T + 1) := by
  have h' : RProgWithin (A S) (fun R _ env => partitionFn S R (fun c y => env ⟨c, y⟩)) T Sp := h
  obtain ⟨hl, hv⟩ := rprogWithin_toOProg h'
  refine ⟨?_, ?_⟩
  · show (((toOProg (A S)).map (oToInstr S)).length : ℝ) ≤ T + 1
    rw [List.length_map]
    exact hl
  · intro R inst f
    show (runSLP S R f ((toOProg (A S)).map (oToInstr S))).getLast? = some (partitionFn S R f)
    rw [runSLP_map_oToInstr]
    exact hv R (fun q => f q.1 q.2)

theorem two_rpow_add_one_le {c X : ℝ} (hc : 0 ≤ c) (hX : 1 / 2 ≤ X) :
    (2 : ℝ) ^ (c * X) + 1 ≤ (2 : ℝ) ^ ((c + 2) * X) := by
  have hcX : 0 ≤ c * X := mul_nonneg hc (by linarith)
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (c * X) := Real.one_le_rpow (by norm_num) hcX
  have h2 : (2 : ℝ) ^ (1 : ℝ) ≤ (2 : ℝ) ^ (2 * X) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  rw [Real.rpow_one] at h2
  have h3 : (2 : ℝ) ^ ((c + 2) * X) = (2 : ℝ) ^ (c * X) * (2 : ℝ) ^ (2 * X) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  rw [h3]
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]

end RingCSP.Space4
