module

public import RingCSP.Sparse2.LDefs
public import RingCSP.Sparse2.LGfPoly

@[expose] public section

namespace RingCSP.Sparse2

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecSpace2 RingCSPSpecSparsify RingCSPSpecSparsify2 RingCSP.ContSp RingCSP.WFree

theorem LGfArith_two (fl : List Bool) : (2 : AdjoinRoot (polyOf fl)) = 0 := by
  have h : (2 : ZMod 2) = 0 := by decide
  calc (2 : AdjoinRoot (polyOf fl)) = algebraMap (ZMod 2) (AdjoinRoot (polyOf fl)) 2 :=
        (map_ofNat _ 2).symm
    _ = algebraMap (ZMod 2) (AdjoinRoot (polyOf fl)) 0 := by rw [h]
    _ = 0 := map_zero _

theorem LGfArith_one_add_one (fl : List Bool) : (1 : AdjoinRoot (polyOf fl)) + 1 = 0 := by
  rw [one_add_one_eq_two]
  exact LGfArith_two fl

theorem LGfArith_bitxor (fl : List Bool) (a b : Bool) :
    (if (a != b) then (1 : AdjoinRoot (polyOf fl)) else 0) =
      (if a then 1 else 0) + (if b then 1 else 0) := by
  cases a <;> cases b <;> simp [LGfArith_one_add_one]

theorem LGfArith_getD_eq (x : List Bool) (i : ℕ) (h : i < x.length) :
    x.getD i false = x[i] :=
  List.getD_eq_getElem x false h

theorem LGfArith_sum (fl x : List Bool) (N : ℕ) (hN : x.length ≤ N) :
    gfToF fl x = ∑ i ∈ Finset.range N,
      (if x.getD i false then (1 : AdjoinRoot (polyOf fl)) else 0) *
        AdjoinRoot.root (polyOf fl) ^ i := by
  have hsub : Finset.range x.length ⊆ Finset.range N := Finset.range_subset_range.mpr hN
  have hzero : ∀ i ∈ Finset.range N, i ∉ Finset.range x.length →
      (if x.getD i false then (1 : AdjoinRoot (polyOf fl)) else 0) *
        AdjoinRoot.root (polyOf fl) ^ i = 0 := by
    intro i _ hi
    have hi' : x.length ≤ i := by simpa [Finset.mem_range] using hi
    rw [List.getD_eq_default x false hi']
    simp
  rw [← Finset.sum_subset hsub hzero, ← Fin.sum_univ_eq_sum_range
    (fun i => (if x.getD i false then (1 : AdjoinRoot (polyOf fl)) else 0) *
      AdjoinRoot.root (polyOf fl) ^ i) x.length]
  unfold gfToF
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LGfArith_getD_eq x i i.2]
  rfl

theorem LGfArith_nil (fl : List Bool) : gfToF fl [] = 0 := by
  rw [LGfArith_sum fl [] 0 (by simp)]
  simp

theorem LGfArith_cons (fl : List Bool) (b : Bool) (y : List Bool) :
    gfToF fl (b :: y) =
      (if b then (1 : AdjoinRoot (polyOf fl)) else 0) +
        AdjoinRoot.root (polyOf fl) * gfToF fl y := by
  rw [LGfArith_sum fl (b :: y) (y.length + 1) (by simp),
    LGfArith_sum fl y y.length le_rfl, Finset.sum_range_succ', Finset.mul_sum, add_comm]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp only [List.getD_cons_succ, pow_succ]
    ring

theorem LGfArith_snoc (fl : List Bool) (y : List Bool) (b : Bool) :
    gfToF fl (y ++ [b]) =
      gfToF fl y + (if b then (1 : AdjoinRoot (polyOf fl)) else 0) *
        AdjoinRoot.root (polyOf fl) ^ y.length := by
  rw [LGfArith_sum fl (y ++ [b]) (y.length + 1) (by simp),
    LGfArith_sum fl y y.length le_rfl, Finset.sum_range_succ]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i < y.length := Finset.mem_range.mp hi
    rw [List.getD_append y [b] false i hi']
  · simp

theorem LGfArith_add (fl x y : List Bool) (hx : x.length = fl.length) (hy : y.length = fl.length) :
    (gfAdd x y).length = fl.length ∧ gfToF fl (gfAdd x y) = gfToF fl x + gfToF fl y := by
  have hlen : (gfAdd x y).length = fl.length := by simp [gfAdd, hx, hy]
  refine ⟨hlen, ?_⟩
  rw [LGfArith_sum fl (gfAdd x y) fl.length hlen.le, LGfArith_sum fl x fl.length hx.le,
    LGfArith_sum fl y fl.length hy.le, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i < fl.length := Finset.mem_range.mp hi
  have hxi : i < x.length := by omega
  have hyi : i < y.length := by omega
  have hg : (gfAdd x y).getD i false = (x.getD i false != y.getD i false) := by
    rw [LGfArith_getD_eq (gfAdd x y) i (by omega), LGfArith_getD_eq x i hxi,
      LGfArith_getD_eq y i hyi]
    simp [gfAdd]
  rw [hg, LGfArith_bitxor, add_mul]

theorem LGfArith_zero (fl : List Bool) :
    (gfZero fl).length = fl.length ∧ gfToF fl (gfZero fl) = 0 := by
  refine ⟨by simp [gfZero], ?_⟩
  rw [LGfArith_sum fl (gfZero fl) fl.length (by simp [gfZero])]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hi' : i < fl.length := Finset.mem_range.mp hi
  have hg : (gfZero fl).getD i false = false := by
    rw [LGfArith_getD_eq _ i (by simpa [gfZero] using hi')]
    simp [gfZero]
  rw [hg]
  simp

theorem LGfArith_one (fl : List Bool) (h1 : 1 ≤ fl.length) :
    (gfOne fl).length = fl.length ∧ gfToF fl (gfOne fl) = 1 := by
  obtain ⟨a, t, rfl⟩ : ∃ a t, fl = a :: t := by
    cases fl with
    | nil => simp at h1
    | cons a t => exact ⟨a, t, rfl⟩
  refine ⟨by simp [gfOne], ?_⟩
  rw [LGfArith_sum (a :: t) (gfOne (a :: t)) (a :: t).length (by simp [gfOne])]
  rw [Finset.sum_eq_single 0]
  · simp [gfOne]
  · intro i _ hi0
    have hg : (gfOne (a :: t)).getD i false = false := by
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      simp [gfOne]
    rw [hg]
    simp
  · intro h
    exact (h (by simp)).elim

theorem LGfArith_z (fl x : List Bool) (h1 : 1 ≤ fl.length) (hx : x.length = fl.length) :
    (gfZ fl x).length = fl.length ∧
      gfToF fl (gfZ fl x) = AdjoinRoot.root (polyOf fl) * gfToF fl x := by
  rcases List.eq_nil_or_concat x with rfl | ⟨y, b, rfl⟩
  · simp only [List.length_nil] at hx
    omega
  rw [List.concat_eq_append] at hx ⊢
  have hy : y.length + 1 = fl.length := by simpa using hx
  -- `r ^ |fl| = gfToF fl fl`, from `f(r) = 0` in characteristic 2
  have hA : Polynomial.aeval (AdjoinRoot.root (polyOf fl))
      (∑ i : Fin fl.length,
        (if fl[i] then 1 else 0 : Polynomial (ZMod 2)) * Polynomial.X ^ (i : ℕ)) =
      gfToF fl fl := by
    unfold gfToF
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, Polynomial.aeval_X]
    congr 1
    split_ifs <;> simp
  have h0 : Polynomial.aeval (AdjoinRoot.root (polyOf fl))
      (Polynomial.X ^ fl.length +
        ∑ i : Fin fl.length,
          (if fl[i] then 1 else 0 : Polynomial (ZMod 2)) * Polynomial.X ^ (i : ℕ)) = 0 := by
    rw [AdjoinRoot.aeval_eq]
    exact AdjoinRoot.mk_self
  have hrn : AdjoinRoot.root (polyOf fl) ^ fl.length = gfToF fl fl := by
    rw [map_add, map_pow, Polynomial.aeval_X, hA] at h0
    linear_combination h0 - (gfToF fl fl) * LGfArith_two fl
  have hpow : AdjoinRoot.root (polyOf fl) ^ y.length * AdjoinRoot.root (polyOf fl) =
      gfToF fl fl := by
    rw [← pow_succ, hy, hrn]
  have hlen : (false :: y).length = fl.length := by simp; omega
  cases b
  · have hg : gfZ fl (y ++ [false]) = false :: y := by simp [gfZ]
    rw [hg]
    refine ⟨hlen, ?_⟩
    rw [LGfArith_cons, LGfArith_snoc]
    simp
  · have hg : gfZ fl (y ++ [true]) = gfAdd (false :: y) fl := by simp [gfZ]
    rw [hg]
    obtain ⟨hA1, hA2⟩ := LGfArith_add fl (false :: y) fl hlen rfl
    refine ⟨hA1, ?_⟩
    rw [hA2, LGfArith_cons, LGfArith_snoc]
    simp
    linear_combination -hpow

theorem LGfArith_mul (fl x y : List Bool) (h1 : 1 ≤ fl.length) (hx : x.length = fl.length) :
    (gfMul fl x y).length = fl.length ∧ gfToF fl (gfMul fl x y) = gfToF fl x * gfToF fl y := by
  have key : ∀ z : List Bool,
      (z.foldr (fun b acc => if b then gfAdd (gfZ fl acc) x else gfZ fl acc) (gfZero fl)).length
        = fl.length ∧
      gfToF fl (z.foldr (fun b acc => if b then gfAdd (gfZ fl acc) x else gfZ fl acc)
        (gfZero fl)) = gfToF fl x * gfToF fl z := by
    intro z
    induction z with
    | nil =>
      obtain ⟨hl0, hv0⟩ := LGfArith_zero fl
      simp only [List.foldr_nil, LGfArith_nil, mul_zero]
      exact ⟨hl0, hv0⟩
    | cons b t ih =>
      obtain ⟨hl, hv⟩ := ih
      simp only [List.foldr_cons]
      obtain ⟨hzl1, hzl2⟩ := LGfArith_z fl _ h1 hl
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨hzl1, ?_⟩
        rw [hzl2, LGfArith_cons, hv]
        simp
        ring
      · simp only [↓reduceIte]
        obtain ⟨hA1, hA2⟩ := LGfArith_add fl _ x hzl1 hx
        refine ⟨hA1, ?_⟩
        rw [hA2, hzl2, LGfArith_cons, hv]
        simp
        ring
  unfold gfMul
  exact key y

end RingCSP.Sparse2
