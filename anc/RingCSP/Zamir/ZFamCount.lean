module

public import RingCSP.Zamir.ZPrime

@[expose] public section

namespace RingCSP.Zamir

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecCont RingCSPSpecZamir RingCSP.Cont RingCSP.Cont.SC

theorem mem_boundedLists_iff (bs r : List ℕ) :
    r ∈ boundedLists bs ↔ List.Forall₂ (· ≤ ·) r bs := by
  induction bs generalizing r with
  | nil =>
    cases r with
    | nil => simp [boundedLists]
    | cons a l => simp [boundedLists]
  | cons b bs ih =>
    cases r with
    | nil => simp [boundedLists]
    | cons a l =>
      simp [boundedLists, ih, List.forall₂_cons]

/-- The length of `boundedLists` as a product, by induction on the list of bounds. -/
theorem length_boundedLists (bs : List ℕ) :
    (boundedLists bs).length = (bs.map (· + 1)).prod := by
  induction bs with
  | nil => simp [boundedLists]
  | cons b bs ih =>
    simp only [boundedLists, List.length_flatMap, List.length_map, List.map_cons, List.prod_cons]
    rw [List.map_const', List.length_range, List.sum_replicate, smul_eq_mul, ih]

/-- Pointwise bound of `getD` from the `Forall₂` relation. -/
theorem ZFamCount_getD_le (r bs : List ℕ) (h : List.Forall₂ (· ≤ ·) r bs) (i : ℕ) :
    r.getD i 0 ≤ bs.getD i 0 := by
  induction h generalizing i with
  | nil => simp
  | cons hab _ ih =>
    cases i with
    | zero => simpa using hab
    | succ j => simpa using ih j

/-- The entries of `zEs r` are bounded by the exponent bound. -/
theorem ZFamCount_zEs_le (t : LECT) (r : List ℕ) (hr : r ∈ boundedLists (outB t)) :
    ∀ e ∈ zEs r, e ≤ zEm (zm t) := by
  have hF := (mem_boundedLists_iff _ _).1 hr
  have hl := hF.length_eq
  intro e he
  unfold zEs at he
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 he
  rw [List.getElem?_drop] at hn
  have hlt : 3 + n < r.length := (List.getElem?_eq_some_iff.1 hn).1
  have hnB : n < zBm (zm t) := by
    simp only [outB, List.length_append, List.length_replicate, List.length_cons,
      List.length_nil] at hl
    omega
  have hget : r.getD (3 + n) 0 = e := by
    rw [List.getD_eq_getElem?_getD, hn]
    simp
  have hb := ZFamCount_getD_le r _ hF (3 + n)
  rw [hget] at hb
  have hv : (outB t).getD (3 + n) 0 = zEm (zm t) := by
    have e3 : 3 + n = n + 1 + 1 + 1 := by omega
    rw [List.getD_eq_getElem?_getD]
    simp only [outB, e3]
    simp [hnB]
  omega

theorem outB_mem (t : LECT) (r : List ℕ) (hr : r ∈ boundedLists (outB t)) :
    r.length = 3 + zBm (zm t) ∧ (zEs r).length = zBm (zm t) ∧
      (∀ e ∈ zEs r, e ≤ zEm (zm t)) ∧
      r.getD 0 0 < zP1 t ∧ r.getD 1 0 < zP1 t ∧ r.getD 2 0 < zP1 t := by
  have hF := (mem_boundedLists_iff _ _).1 hr
  have hl := hF.length_eq
  have hp := (zP1_spec t).1.two_le
  have hG := ZFamCount_getD_le r _ hF
  have hout : ∀ k, k < 3 → (outB t).getD k 0 = zP1 t - 1 := by
    intro k hk
    interval_cases k <;> simp [outB]
  simp only [outB, List.length_append, List.length_replicate, List.length_cons,
    List.length_nil] at hl
  refine ⟨by omega, ?_, ZFamCount_zEs_le t r hr, ?_, ?_, ?_⟩
  · unfold zEs
    rw [List.length_drop]
    omega
  · have := hG 0
    rw [hout 0 (by norm_num)] at this
    omega
  · have := hG 1
    rw [hout 1 (by norm_num)] at this
    omega
  · have := hG 2
    rw [hout 2 (by norm_num)] at this
    omega

/-- The value of `flatMap` with two copies, at the indices `2i` and `2i + 1`. -/
theorem ZFamCount_flatMap_getD (es : List ℕ) (g : ℕ → ℕ) (i : ℕ) (hi : i < es.length) :
    (es.flatMap fun e => [g e, g e]).getD (2 * i) 0 = g (es.getD i 0) ∧
      (es.flatMap fun e => [g e, g e]).getD (2 * i + 1) 0 = g (es.getD i 0) := by
  induction es generalizing i with
  | nil => simp at hi
  | cons e es ih =>
    cases i with
    | zero => simp
    | succ j =>
      have hj : j < es.length := by simpa using hi
      obtain ⟨h1, h2⟩ := ih j hj
      have e1 : 2 * (j + 1) = 2 + 2 * j := by ring
      have e2 : 2 * (j + 1) + 1 = 2 + 2 * j + 1 := by ring
      simp only [List.flatMap_cons, e1, List.getD_eq_getElem?_getD,
        List.getElem?_cons_succ] at h1 h2 ⊢
      have hle1 : [g e, g e].length ≤ 2 + 2 * j := by simp
      have hle2 : [g e, g e].length ≤ 2 + 2 * j + 1 := by simp; omega
      have hk1 : 2 + 2 * j - [g e, g e].length = 2 * j := by simp
      have hk2 : 2 + 2 * j + 1 - [g e, g e].length = 2 * j + 1 := by simp; omega
      refine ⟨?_, ?_⟩
      · rw [List.getElem?_append_right hle1, hk1]
        exact h1
      · rw [List.getElem?_append_right hle2, hk2]
        exact h2

/-- The number of entries of `inB`. -/
theorem ZFamCount_inB_length (es : List ℕ) (g : ℕ → ℕ) :
    ((es.flatMap fun e => [g e, g e]).length) = 2 * es.length := by
  induction es with
  | nil => simp
  | cons e es ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih,
      List.length_cons]
    ring

/-- The product over `inB` of `(q - 1 + 1)`, by induction on the profile. -/
theorem ZFamCount_inB_prod (es : List ℕ) (g : ℕ → ℕ) (h : ∀ e ∈ es, 1 ≤ g e) :
    ((es.flatMap fun e => [g e - 1, g e - 1]).map (· + 1)).prod =
      (es.map fun e => g e ^ 2).prod := by
  induction es with
  | nil => simp
  | cons e es ih =>
    have he := h e List.mem_cons_self
    have hes := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    have hp : g e - 1 + 1 = g e := by omega
    simp only [List.flatMap_cons, List.map_append, List.prod_append, hes, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil, hp, pow_two, mul_one, mul_assoc]

theorem inB_mem (t : LECT) (r r' : List ℕ) (hr' : r' ∈ boundedLists (inB t r)) :
    r'.length = 2 * (zEs r).length ∧
      ∀ i < (zEs r).length, r'.getD (2 * i) 0 < zQ t ((zEs r).getD i 0) ∧
        r'.getD (2 * i + 1) 0 < zQ t ((zEs r).getD i 0) := by
  have hF := (mem_boundedLists_iff _ _).1 hr'
  refine ⟨?_, ?_⟩
  · rw [hF.length_eq]
    unfold inB
    exact ZFamCount_inB_length (zEs r) (fun e => zQ t e - 1)
  · intro i hi
    have hG := ZFamCount_getD_le r' _ hF
    obtain ⟨h1, h2⟩ := ZFamCount_flatMap_getD (zEs r) (fun e => zQ t e - 1) i hi
    have hq := (zQ_spec t ((zEs r).getD i 0)).1.two_le
    have h1' : (inB t r).getD (2 * i) 0 = zQ t ((zEs r).getD i 0) - 1 := by
      unfold inB; exact h1
    have h2' : (inB t r).getD (2 * i + 1) 0 = zQ t ((zEs r).getD i 0) - 1 := by
      unfold inB; exact h2
    have g1 := hG (2 * i)
    have g2 := hG (2 * i + 1)
    rw [h1'] at g1
    rw [h2'] at g2
    constructor <;> omega

theorem outB_length (t : LECT) :
    (boundedLists (outB t)).length = zP1 t ^ 3 * (zEm (zm t) + 1) ^ zBm (zm t) := by
  have hp : zP1 t - 1 + 1 = zP1 t := by
    have := (zP1_spec t).1.two_le
    omega
  rw [length_boundedLists]
  simp [outB, List.map_replicate, List.prod_replicate, hp]
  ring

theorem inB_length (t : LECT) (r : List ℕ) :
    (boundedLists (inB t r)).length = ((zEs r).map fun e => zQ t e ^ 2).prod := by
  rw [length_boundedLists]
  unfold inB
  exact ZFamCount_inB_prod (zEs r) (zQ t) fun e _ => (zQ_spec t e).1.one_lt.le

end RingCSP.Zamir
