module

public import RingCSP.SpaceLogW2.VLDefs
public import RingCSP.Value.Sizes

@[expose] public section

namespace RingCSP.SpaceLogW2

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecValue RingCSP.Unif RingCSP.Cont RingCSP.Value RingCSP.WFree

/-- A list of numbers: twice its length is at most the sum of the `size` contributions. -/
private theorem VLSize_two (l : List ℕ) : 2 * l.length ≤ (l.map fun k => Nat.size k + 2).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

/-- The `size` of a list of numbers. -/
private theorem VLSize_sizeL (l : List ℕ) : size l = (l.map fun k => Nat.size k + 2).sum + 1 := rfl

/-- One entry of the flattened description of a constraint, bounded by its `size`. -/
private theorem VLSize_elem (c : VCon) :
    ((c.1.length :: (c.1 ++ c.2)).map fun k => Nat.size k + 2).sum ≤ 2 * size c := by
  have h1 := VLSize_two c.1
  have h2 : size c = size c.1 + size c.2 := rfl
  rw [VLSize_sizeL, VLSize_sizeL] at h2
  have h5 : Nat.size c.1.length ≤ c.1.length := Nat.size_le.mpr Nat.lt_two_pow_self
  simp only [List.map_cons, List.map_append, List.sum_cons, List.sum_append]
  omega

/-- The flattened description of a list of constraints, bounded by its `size`. -/
private theorem VLSize_flat (R : List VCon) :
    (((R.map fun c => c.1.length :: (c.1 ++ c.2)).flatten).map fun k => Nat.size k + 2).sum
      ≤ 2 * (R.map fun c => size c).sum := by
  induction R with
  | nil => simp
  | cons c R ih =>
    have := VLSize_elem c
    simp only [List.map_cons, List.flatten_cons, List.map_append, List.sum_append,
      List.sum_cons] at this ih ⊢
    omega

/-- The `size` of a list of constraints, in terms of the sizes of its entries. -/
private theorem VLSize_sum_succ (R : List VCon) :
    (R.map fun c => size c + 1).sum = (R.map fun c => size c).sum + R.length := by
  induction R with
  | nil => simp
  | cons c R ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

/-- The engine instance has size linear in the size of the prepared data. -/
private theorem VLSize_bc (p : VPrep) : size (vlBC p) ≤ 3 * size p + 10 := by
  have hn : (vlInst p).nats = [p.dom.length] ++ p.dom ++ [p.R.length] ++
      (p.R.map fun c => c.1.length :: (c.1 ++ c.2)).flatten := by
    simp [vlInst, VInst.nats, List.map_map, Function.comp_def]
  have hd : size (vlDat p) = (Nat.size 0 + 2) +
      ((vlInst p).nats.map fun k => Nat.size k + 2).sum + 1 := by
    unfold vlDat
    rw [VLSize_sizeL, List.map_cons, List.sum_cons]
  rw [hn] at hd
  simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
    List.sum_nil] at hd
  have hF := VLSize_flat p.R
  have hdom2 := VLSize_two p.dom
  have hR2 := VLSize_sum_succ p.R
  have hdsz : size p.dom = (p.dom.map fun k => Nat.size k + 2).sum + 1 := VLSize_sizeL p.dom
  have hRsz : size p.R = (p.R.map fun c => size c + 1).sum + 1 := rfl
  have hsdsz : size p.sd = size p.sd.n + (size p.sd.m + (size p.sd.dom + size p.sd.sc)) := rfl
  have hPsz : size p = size p.sd + (size p.R + (size p.dom + (size p.K + (size p.h' + size p.N))))
    := rfl
  have hbc : size (vlBC p) = size (vlDat p) + (size p.sd.dom + (size p.sd.sc + 1)) := by
    rfl
  have hs0 : Nat.size 0 = 0 := Nat.size_zero
  have hs1 : Nat.size p.dom.length ≤ p.dom.length := Nat.size_le.mpr Nat.lt_two_pow_self
  have hs2 : Nat.size p.R.length ≤ p.R.length := Nat.size_le.mpr Nat.lt_two_pow_self
  rw [hbc, hPsz]
  omega

/-- **V5.** The engine instance is polynomial in the input. -/
theorem vlBC_size : ∃ a : ℕ, ∀ (h : ℕ) (I : VInst), I.WellFormed → ∀ p : VPrep,
    vPrepT (h, toVT I) = .inr p → size (vlBC p) ≤ a * ((vInput h I).length + 1) ^ 2 := by
  obtain ⟨a0, ha0⟩ := prep_size
  refine ⟨3 * a0 + 10, fun h I hI p hp => ?_⟩
  have h1 := (ha0 h I hI p hp).1
  have h2 := VLSize_bc p
  have h3 : 1 ≤ ((vInput h I).length + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  generalize ((vInput h I).length + 1) ^ 2 = X at h1 h3 ⊢
  nlinarith

/-- **V5.** The rounds: their number and their degrees are at most `N + 1`, which is at most the
measure. -/
theorem vlLen_le (c : ℝ) (hc : 0 < c) (h : ℕ) (I : VInst) (p : VPrep)
    (hp : vPrepT (h, toVT I) = .inr p) :
    vlLen p ≤ p.N + 1 ∧ (∀ i < vlLen p, p.h' + i ≤ p.N) ∧ p.N + 1 ≤ vLam c h I := by
  obtain ⟨-, hR, -, hpe⟩ := vPrepT_inr hp
  have hN : p.N = p.K * (p.R.length * p.h' + 1) := by
    subst hpe
    rfl
  have hK1 : 1 ≤ p.K := by
    subst hpe
    exact Nat.le_add_left _ _
  have hRne : p.R ≠ [] := by
    subst hpe
    exact hR
  have hRpos : 1 ≤ p.R.length := List.length_pos_of_ne_nil hRne
  obtain ⟨m, hm⟩ : ∃ m, p.R.length = m + 1 := ⟨p.R.length - 1, by omega⟩
  have hlen : vlLen p = m * p.h' + 1 := by
    unfold vlLen
    rw [hm]
    simp
  have hK := Nat.mul_le_mul_right ((m + 1) * p.h' + 1) hK1
  refine ⟨?_, ?_, ?_⟩
  · rw [hlen, hN, hm]
    nlinarith
  · intro i hi
    rw [hlen] at hi
    have hi' : i ≤ m * p.h' := Nat.le_of_lt_succ hi
    rw [hN, hm]
    nlinarith
  · rw [vLam_inr hp]
    have hT : 0 < TsqU c (shapeOfSD p.sd) := by
      unfold TsqU
      exact Real.rpow_pos_of_pos (by norm_num) _
    have hc1 : 1 ≤ ⌈TsqU c (shapeOfSD p.sd)⌉₊ := Nat.one_le_ceil_iff.mpr hT
    have := Nat.mul_le_mul_right (p.N + 1) hc1
    rw [one_mul] at this
    exact this

end RingCSP.SpaceLogW2
