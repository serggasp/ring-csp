module

public import RingCSP.Sparse2.LDefs
public import RingCSP.Sparse2.LGfIp

@[expose] public section

namespace RingCSP.Sparse2

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecSpace2 RingCSPSpecSparsify RingCSPSpecSparsify2 RingCSP.ContSp RingCSP.WFree

theorem LRem_cons (b : Bool) (cf : List Bool) :
    polyOfCoeffs (b :: cf) =
      (if b then 1 else 0 : Polynomial (ZMod 2)) + Polynomial.X * polyOfCoeffs cf := by
  unfold polyOfCoeffs
  erw [Fin.sum_univ_succ, Finset.mul_sum]
  congr 1
  · cases b <;> simp
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Fin.getElem_fin, Fin.val_succ, List.getElem_cons_succ, pow_succ]
    ring

theorem LRem_sum_range (L : List Bool) :
    ∑ i : Fin L.length, (if L[i] then 1 else 0 : Polynomial (ZMod 2)) * Polynomial.X ^ (i : ℕ)
      = ∑ i ∈ Finset.range L.length,
          (if L.getD i false then 1 else 0 : Polynomial (ZMod 2)) * Polynomial.X ^ i := by
  rw [← Fin.sum_univ_eq_sum_range
    (fun i => (if L.getD i false then 1 else 0 : Polynomial (ZMod 2)) * Polynomial.X ^ i)
    L.length]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp

theorem LRem_mk (gl cf : List Bool) (h1 : 1 ≤ gl.length) :
    (polyRem gl cf).length = gl.length ∧
      AdjoinRoot.mk (polyOf gl) (polyOfCoeffs cf) = gfToF gl (polyRem gl cf) := by
  induction cf with
  | nil =>
    have hz := LGfArith_zero gl
    have hp : polyRem gl [] = gfZero gl := rfl
    have hc : polyOfCoeffs ([] : List Bool) = 0 := by simp [polyOfCoeffs]
    refine ⟨?_, ?_⟩
    · rw [hp]; exact hz.1
    · rw [hc, hp, hz.2, map_zero]
  | cons b cf ih =>
    obtain ⟨ihl, ihm⟩ := ih
    have hz := LGfArith_z gl (polyRem gl cf) h1 ihl
    have hone := LGfArith_one gl h1
    have hunfold : polyRem gl (b :: cf) =
        (if b then gfAdd (gfZ gl (polyRem gl cf)) (gfOne gl) else gfZ gl (polyRem gl cf)) := by
      cases b <;> rfl
    have hm : AdjoinRoot.mk (polyOf gl) (if b then 1 else 0 : Polynomial (ZMod 2))
        = if b then 1 else 0 := by
      cases b <;> simp
    refine ⟨?_, ?_⟩
    · rw [hunfold]
      cases b
      · simpa using hz.1
      · exact (LGfArith_add gl _ _ hz.1 hone.1).1
    · rw [LRem_cons, map_add, map_mul, AdjoinRoot.mk_X, hm, ihm, hunfold]
      cases b
      · simp [hz.2]
      · simp only [↓reduceIte]
        rw [(LGfArith_add gl _ _ hz.1 hone.1).2, hz.2, hone.2]
        ring

theorem LRem_coeffs (fl : List Bool) : polyOfCoeffs (fl ++ [true]) = polyOf fl := by
  unfold polyOfCoeffs polyOf
  rw [LRem_sum_range, LRem_sum_range]
  simp only [List.length_append, List.length_singleton]
  rw [Finset.sum_range_succ]
  have hs : ∑ i ∈ Finset.range fl.length,
      (if (fl ++ [true]).getD i false then (1 : Polynomial (ZMod 2)) else 0) * Polynomial.X ^ i
        = ∑ i ∈ Finset.range fl.length,
          (if fl.getD i false then (1 : Polynomial (ZMod 2)) else 0) * Polynomial.X ^ i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [List.getD_append _ _ _ _ (Finset.mem_range.mp hi)]
  rw [hs, add_comm]
  simp

theorem LRem_divides (gl fl : List Bool) (h1 : 1 ≤ gl.length) :
    divides gl fl = true ↔ polyOf gl ∣ polyOf fl := by
  obtain ⟨b, hb⟩ := LGfPoly_basis gl
  have hm := LRem_mk gl (fl ++ [true]) h1
  have hc := LRem_coeffs fl
  have hz := LGfArith_zero gl
  have hzr : gfZero gl = List.replicate gl.length false := by
    simp [gfZero]
  have hdiv : polyOf gl ∣ polyOf fl ↔ gfToF gl (polyRem gl (fl ++ [true])) = 0 := by
    rw [← hc, ← AdjoinRoot.mk_eq_zero, hm.2]
  have hiff : gfToF gl (polyRem gl (fl ++ [true])) = 0 ↔
      polyRem gl (fl ++ [true]) = gfZero gl := by
    constructor
    · intro h0
      exact LGfIp_inj gl b hb _ _ hm.1 hz.1 (h0.trans hz.2.symm)
    · intro h
      rw [h, hz.2]
  have hany : (polyRem gl (fl ++ [true])).any id = false ↔
      polyRem gl (fl ++ [true]) = gfZero gl := by
    rw [hzr, List.eq_replicate_iff, hm.1]
    simp [List.any_eq_false]
  unfold divides
  rw [hdiv, hiff, ← hany]
  simp

end RingCSP.Sparse2
