module

public import RingCSP.Zamir.ZFamCount
public import RingCSP.Zamir.ZAMGM

@[expose] public section

namespace RingCSP.Zamir

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecCont RingCSPSpecZamir RingCSP.Cont RingCSP.Cont.SC

theorem zCell_prod_le (t : LECT) (r : List ℕ) (hr : r ∈ boundedLists (outB t))
    (hg : zGood t r = true) :
    ((zEs r).map (zCell t)).prod ≤ (zLamm (zm t) / zBm (zm t) + 1) ^ zBm (zm t) := by
  have hlen : (zEs r).length = zBm (zm t) := (outB_mem t r hr).2.1
  have hS : zS4 t (zEs r) ≤ zLamm (zm t) := by
    simpa only [zGood, decide_eq_true_eq] using hg
  have hsum : ((zEs r).map (zCell t)).sum ≤ zLamm (zm t) := hS
  have hl : ((zEs r).map (zCell t)).length = zBm (zm t) := by
    rw [List.length_map, hlen]
  have h1 := list_prod_le_avg_pow ((zEs r).map (zCell t))
  rw [hl] at h1
  have h2 : ((zEs r).map (zCell t)).sum / zBm (zm t) ≤ zLamm (zm t) / zBm (zm t) :=
    Nat.div_le_div_right hsum
  exact le_trans h1 (Nat.pow_le_pow_left (Nat.add_le_add_right h2 1) _)

/-- The product of the squared bucket primes is bounded by the squared cell product times
`(2 L₂ + 4)^(2 |es|)`. -/
theorem ZFamSize_prod_le (t : LECT) (es : List ℕ) :
    (es.map fun e => zQ t e ^ 2).prod ≤
      ((es.map (zCell t)).prod) ^ 2 * (2 * zL2m (zm t) + 4) ^ (2 * es.length) := by
  induction es with
  | nil => simp
  | cons e es ih =>
    have hq : zQ t e ^ 2 ≤ (zCell t e * (2 * zL2m (zm t) + 4)) ^ 2 :=
      Nat.pow_le_pow_left (zQ_spec t e).2.2 2
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    refine le_trans (Nat.mul_le_mul hq ih) (le_of_eq ?_)
    ring

theorem inB_length_le (t : LECT) (r : List ℕ) (hr : r ∈ boundedLists (outB t))
    (hg : zGood t r = true) : (boundedLists (inB t r)).length ≤ zFi (zm t) := by
  have hlen : (zEs r).length = zBm (zm t) := (outB_mem t r hr).2.1
  rw [inB_length]
  have hP := ZFamSize_prod_le t (zEs r)
  rw [hlen] at hP
  have hc := zCell_prod_le t r hr hg
  have hA : ((zEs r).map (zCell t)).prod ^ 2 ≤
      ((zLamm (zm t) / zBm (zm t) + 1) ^ zBm (zm t)) ^ 2 :=
    Nat.pow_le_pow_left hc 2
  unfold zFi
  refine le_trans hP ?_
  refine le_trans (Nat.mul_le_mul hA le_rfl) (le_of_eq ?_)
  rw [mul_pow, ← pow_mul]
  ring

theorem zFamBase_pow (m : ℕ) : zFamBase m ^ zBm m = (zEm m + 1) ^ zBm m * zFi m := by
  unfold zFamBase zFi
  generalize (zLamm m / zBm m + 1) * (2 * zL2m m + 4) = Y
  rw [mul_pow, ← pow_mul]

theorem zFam_le (t : LECT) (r : List ℕ) (hr : r ∈ boundedLists (outB t))
    (hg : zGood t r = true) :
    (boundedLists (outB t)).length * (boundedLists (inB t r)).length ≤
      zP1 t ^ 3 * zFamBase (zm t) ^ zBm (zm t) := by
  have h1 := inB_length_le t r hr hg
  rw [outB_length, zFamBase_pow]
  have h2 : zP1 t ^ 3 * (zEm (zm t) + 1) ^ zBm (zm t) * (boundedLists (inB t r)).length ≤
      zP1 t ^ 3 * (zEm (zm t) + 1) ^ zBm (zm t) * zFi (zm t) :=
    Nat.mul_le_mul le_rfl h1
  refine le_trans h2 (le_of_eq ?_)
  ring

theorem outB_length_le (t : LECT) :
    (boundedLists (outB t)).length ≤ zP1 t ^ 3 * zFamBase (zm t) ^ zBm (zm t) := by
  rw [outB_length]
  refine Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left ?_ _)
  unfold zFamBase
  have hY : 1 ≤ ((zLamm (zm t) / zBm (zm t) + 1) * (2 * zL2m (zm t) + 4)) ^ 2 :=
    Nat.one_le_pow _ _ (by positivity)
  nlinarith

end RingCSP.Zamir
