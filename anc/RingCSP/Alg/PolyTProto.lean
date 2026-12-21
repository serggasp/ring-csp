module

public import RingCSP.Alg.CGDefs
public import ToTuring.Lib.Unary
public import ToTuring.Lib.Int

/-!
# Prototype: polynomial time (`PolyT`) for Phase-A algorithm pieces

Gate prototype: certifies with the ported `ToTuring` library (`Groundwork.PolyT`) that

* the mixed-radix digit `mrDigit` and the encoding `mrEncode` (`CombDefs`),
* one merged-table entry `cdProd` in list form, and `edgesOver` with `μ` given as a list
  (`CGDefs`), and
* the subset DP `subsetDP` (`CombDefs`), in a list form and for the original definition with
  tabulated `a, b`,

are polynomial-time. Functions-as-tables are replaced by lists read with `getD`.
-/

@[expose] public section

namespace RingCSP.Alg.PolyTProto

open Groundwork Groundwork.PolyT

variable {α : Type} [Enc α]

/-! ### Arithmetic helpers -/

theorem size_add_le (a b : ℕ) : Nat.size (a + b) ≤ Nat.size a + Nat.size b + 1 := by
  rw [Nat.size_le]
  have ha := Nat.lt_size_self a
  have hb := Nat.lt_size_self b
  have h1 : 2 ^ Nat.size a ≤ 2 ^ (Nat.size a + Nat.size b) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : 2 ^ Nat.size b ≤ 2 ^ (Nat.size a + Nat.size b) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [pow_succ]
  omega

theorem len_add_le (a b : ℕ) : len (a + b) ≤ len a + len b + 1 := by
  rw [len_nat, len_nat, len_nat]
  have := size_add_le a b
  omega

/-- The product of a polynomial-time list of numbers. -/
@[fun_prop] theorem prodN {l : α → List ℕ} (hl : PolyT l) : PolyT fun x => (l x).prod := by
  obtain ⟨b, hb, hfb⟩ := len_bound_mem (f := fun _ (e : ℕ) => e) (by fun_prop) hl
  have h : PolyT fun x => (l x).foldr (fun e c => e * c) 1 :=
    foldr_add (g := fun _ e c => e * c) hl (by fun_prop) (by fun_prop)
      ⟨b, hb, fun x c e he => (len_mul_le e c).trans (by have := hfb x e he; omega)⟩
  exact h.congr fun x => by rw [List.prod_eq_foldr]

/-! ### 1. Mixed radix -/

theorem mrDigit_polyT : PolyT fun p : List ℕ × ℕ × ℕ => mrDigit p.1 p.2.1 p.2.2 := by
  unfold mrDigit
  exact mod (div (by fun_prop) (prodN (by fun_prop))) (by fun_prop)

theorem mrEncode_eq : ∀ (ds xs : List ℕ),
    mrEncode ds xs = (ds.zip xs).foldr (fun p acc => p.2 + p.1 * acc) 0
  | d :: ds, x :: xs => by simp [mrEncode, mrEncode_eq ds xs]
  | [], _ => by simp [mrEncode]
  | _ :: _, [] => by simp [mrEncode]

theorem mrEncode_polyT : PolyT fun p : List ℕ × List ℕ => mrEncode p.1 p.2 := by
  have hz : PolyT fun p : List ℕ × List ℕ => p.1.zip p.2 := by fun_prop
  obtain ⟨b, hb, hfb⟩ := len_bound_mem (f := fun _ (e : ℕ × ℕ) => e) (by fun_prop) hz
  have h : PolyT fun p : List ℕ × List ℕ => (p.1.zip p.2).foldr (fun q acc => q.2 + q.1 * acc) 0 :=
    foldr_add (g := fun _ q acc => q.2 + q.1 * acc) hz (by fun_prop) (by fun_prop)
      ⟨b, hb, fun x c e he => by
        have h1 := len_add_le e.2 (e.1 * c)
        have h2 := len_mul_le e.1 c
        have h3 := hfb x e he
        rw [len_pair] at h3
        omega⟩
  exact h.congr fun p => (mrEncode_eq p.1 p.2).symm

/-! ### 2. Pairs, `edgesOver`, `cdProd` -/

theorem pairs_polyT {n : α → ℕ} (hn : Unary n) : PolyT fun x => pairs (n x) := by
  unfold pairs
  have hr' : PolyT fun p : α × ℕ => List.range (n p.1) :=
    range (Unary.comp hn (h := fun p : α × ℕ => p.1) (by fun_prop))
  have hf : PolyT fun p : α × ℕ => (List.range (n p.1)).filter fun b => decide (p.2 < b) :=
    filter (f := fun p b => decide (p.2 < b)) (decide_lt (by fun_prop) (by fun_prop)) hr'
  exact flatMap (f := fun x a => ((List.range (n x)).filter fun b => decide (a < b)).map fun b => (a, b))
    (by fun_prop) (range hn)

/-- `edgesOver` with the vertex map `μ` given as a list (`N` = its length). -/
theorem edgesOver_polyT :
    PolyT fun p : List ℕ × ℕ × ℕ => edgesOver p.1.length (fun a => p.1.getD a 0) p.2.1 p.2.2 := by
  unfold edgesOver
  have hP : PolyT fun p : List ℕ × ℕ × ℕ => pairs p.1.length :=
    pairs_polyT (Unary.of_length (w := fun p : List ℕ × ℕ × ℕ => p.1) (by fun_prop))
  refine filter (f := fun (p : List ℕ × ℕ × ℕ) (e : ℕ × ℕ) =>
      decide ((p.1.getD e.1 0 = p.2.1 ∧ p.1.getD e.2 0 = p.2.2) ∨
        (p.1.getD e.1 0 = p.2.2 ∧ p.1.getD e.2 0 = p.2.1))) ?_ hP
  exact decide_or (decide_and (decide_eq (by fun_prop) (by fun_prop)) (decide_eq (by fun_prop) (by fun_prop)))
    (decide_and (decide_eq (by fun_prop) (by fun_prop)) (decide_eq (by fun_prop) (by fun_prop)))

/-- One merged-table entry in list form: the product of the table entries over the edges `l`. -/
theorem tableProd_polyT :
    PolyT fun p : List (List ℕ) × List (ℕ × ℕ) => (p.2.map fun e => (p.1.getD e.1 []).getD e.2 1).prod := by
  fun_prop

/-- A table `d : List (List ℕ)` read as a function (default `1`). -/
def tbl (d : List (List ℕ)) : ℕ → ℕ → ℕ := fun a b => (d.getD a []).getD b 1

/-- The graph instance with `N` vertices and edge sizes read from `d` (vertex functions `0`). -/
def cgOf (d : List (List ℕ)) (N : ℕ) : CG ℤ := ⟨N, tbl d, fun _ _ => 0⟩

/-- `cdProd` of the original definition, with table and vertex map given as lists. -/
theorem cdProd_polyT :
    PolyT fun p : List (List ℕ) × List ℕ × ℕ × ℕ =>
      (cgOf p.1 p.2.1.length).cdProd (fun a => p.2.1.getD a 0) p.2.2.1 p.2.2.2 := by
  have hE := PolyT.comp edgesOver_polyT (g := fun p : List (List ℕ) × List ℕ × ℕ × ℕ => p.2) (by fun_prop)
  have h : PolyT fun p : List (List ℕ) × List ℕ × ℕ × ℕ =>
      ((edgesOver p.2.1.length (fun a => p.2.1.getD a 0) p.2.2.1 p.2.2.2).map
        fun e => (p.1.getD e.1 []).getD e.2 1).prod :=
    prodN (map (f := fun (p : List (List ℕ) × List ℕ × ℕ × ℕ) (e : ℕ × ℕ) => (p.1.getD e.1 []).getD e.2 1)
      (by fun_prop) hE)
  exact h.congr fun p => rfl

/-! ### 3. The subset DP -/

/-- One step of the subset DP, on the pair `(a i, b i)`. -/
def dpStep (E : List ℤ) (ab : ℤ × ℤ) : List ℤ :=
  (List.range (E.length + 1)).map fun h =>
    E.getD h 0 * ab.2 + (if h = 0 then 0 else E.getD (h - 1) 0 * ab.1)

/-- The subset DP on the list of pairs `(a j, b j)`. -/
def subsetDPL (L : List (ℤ × ℤ)) : List ℤ := L.foldl dpStep [1]

theorem length_subsetDP (a b : ℕ → ℤ) : ∀ i, (subsetDP a b i).length = i + 1
  | 0 => rfl
  | i + 1 => by simp [subsetDP]

theorem subsetDP_eq (a b : ℕ → ℤ) : ∀ i,
    subsetDP a b i = subsetDPL ((List.range i).map fun j => (a j, b j))
  | 0 => rfl
  | i + 1 => by
    rw [subsetDPL, List.range_succ, List.map_append, List.foldl_append, ← subsetDPL,
      ← subsetDP_eq a b i]
    simp [subsetDP, dpStep, length_subsetDP]

/-- The original `subsetDP`, with `a`, `b` tabulated as a list of pairs. -/
theorem subsetDP_tab (L : List (ℤ × ℤ)) :
    subsetDP (fun j => (L.getD j (0, 0)).1) (fun j => (L.getD j (0, 0)).2) L.length = subsetDPL L := by
  rw [subsetDP_eq]
  congr 1
  apply List.ext_getElem (by simp)
  intro n h1 h2
  simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem h2]
  rfl

theorem natAbs_getD_le {E : List ℤ} {B : ℕ} (hE : ∀ z ∈ E, z.natAbs ≤ B) (h : ℕ) :
    (E.getD h 0).natAbs ≤ B := by
  rw [List.getD_eq_getElem?_getD]
  cases hh : E[h]? with
  | none => simp
  | some z => exact hE z (List.mem_of_getElem? hh)

theorem dpStep_bound {E : List ℤ} {B : ℕ} (hE : ∀ z ∈ E, z.natAbs ≤ B) (ab : ℤ × ℤ) :
    (dpStep E ab).length = E.length + 1 ∧
      ∀ z ∈ dpStep E ab, z.natAbs ≤ B * (ab.1.natAbs + ab.2.natAbs) := by
  refine ⟨by simp [dpStep], fun z hz => ?_⟩
  simp only [dpStep, List.mem_map] at hz
  obtain ⟨h, -, rfl⟩ := hz
  have e1 := natAbs_getD_le hE h
  have e2 := natAbs_getD_le hE (h - 1)
  refine (Int.natAbs_add_le _ _).trans ?_
  rw [Int.natAbs_mul, Nat.mul_add]
  have k1 : (E.getD h 0).natAbs * ab.2.natAbs ≤ B * ab.2.natAbs := Nat.mul_le_mul_right _ e1
  have k2 : (if h = 0 then (0 : ℤ) else E.getD (h - 1) 0 * ab.1).natAbs ≤ B * ab.1.natAbs := by
    split_ifs
    · simp
    · rw [Int.natAbs_mul]; exact Nat.mul_le_mul_right _ e2
  omega

/-- The bound on the entries after a list of steps. -/
def bprod (L : List (ℤ × ℤ)) : ℕ := (L.map fun p => p.1.natAbs + p.2.natAbs).prod

theorem foldl_dpStep_bound : ∀ (L : List (ℤ × ℤ)) (E : List ℤ) (B : ℕ), (∀ z ∈ E, z.natAbs ≤ B) →
    (L.foldl dpStep E).length = E.length + L.length ∧
      ∀ z ∈ L.foldl dpStep E, z.natAbs ≤ B * bprod L
  | [], E, B, hE => by simpa [bprod] using hE
  | ab :: L, E, B, hE => by
    obtain ⟨h1, h2⟩ := dpStep_bound hE ab
    obtain ⟨h3, h4⟩ := foldl_dpStep_bound L _ _ h2
    refine ⟨by rw [List.foldl_cons, h3, h1, List.length_cons]; omega, fun z hz => ?_⟩
    have := h4 z hz
    simp only [bprod, List.map_cons, List.prod_cons] at this ⊢
    rw [← Nat.mul_assoc]
    exact this

theorem size_mul_le (a b : ℕ) : Nat.size (a * b) ≤ Nat.size a + Nat.size b := by
  have := len_mul_le a b
  rw [len_nat, len_nat, len_nat] at this
  omega

theorem size_le_of_le {a b : ℕ} (h : a ≤ b) : Nat.size a ≤ Nat.size b := by
  have := len_nat_mono h
  rw [len_nat, len_nat] at this
  omega

theorem size_bprod_le : ∀ L : List (ℤ × ℤ), Nat.size (bprod L) ≤ len L
  | [] => by simp [bprod, len_nil]
  | (x, y) :: L => by
    have ih := size_bprod_le L
    have h1 := size_mul_le (x.natAbs + y.natAbs) (bprod L)
    have h2 := size_add_le x.natAbs y.natAbs
    have h3 := len_int x
    have h4 := len_int y
    have h5 := len_pair x y
    simp only [bprod, List.map_cons, List.prod_cons] at h1 ⊢
    rw [len_cons]
    simp only [bprod] at ih
    omega

/-- The length of a list of integers of bounded size. -/
theorem len_intList_le (E : List ℤ) (s : ℕ) (h : ∀ z ∈ E, Nat.size z.natAbs ≤ s) :
    len E ≤ E.length * (3 * s + 7) + 2 := by
  induction E with
  | nil => simp [len_nil]
  | cons z E ih =>
    rw [len_cons, len_int, List.length_cons]
    have h1 := h z List.mem_cons_self
    have h2 := ih fun w hw => h w (List.mem_cons_of_mem _ hw)
    rw [Nat.add_mul, Nat.one_mul]
    omega

theorem len_take_le (L : List (ℤ × ℤ)) (k : ℕ) : len (L.take k) ≤ len L := by
  have h := len_append (L.take k) (L.drop k)
  rw [List.take_append_drop] at h
  have := two_le_len_list (L.drop k)
  omega

/-- The DP accumulator after a prefix has polynomial length. -/
theorem len_subsetDPL_le (L : List (ℤ × ℤ)) : len (subsetDPL L) ≤ (len L + 1) * (3 * len L + 7) + 2 := by
  have hE : ∀ z ∈ ([1] : List ℤ), z.natAbs ≤ 1 := by simp
  obtain ⟨h1, h2⟩ := foldl_dpStep_bound L [1] 1 hE
  refine (len_intList_le _ (len L) fun z hz => ?_).trans ?_
  · have := size_le_of_le (h2 z hz)
    rw [Nat.one_mul] at this
    exact this.trans (size_bprod_le L)
  · rw [subsetDPL, h1]
    have := length_le_len L
    simp only [List.length_singleton]
    have : (1 + L.length) * (3 * len L + 7) ≤ (len L + 1) * (3 * len L + 7) :=
      Nat.mul_le_mul_right _ (by omega)
    omega

theorem dpStep_polyT : PolyT fun p : List ℤ × ℤ × ℤ => dpStep p.1 p.2 := by
  unfold dpStep
  have hr : PolyT fun p : List ℤ × ℤ × ℤ => List.range (p.1.length + 1) :=
    range ((Unary.of_length (w := fun p : List ℤ × ℤ × ℤ => p.1) (by fun_prop)).add (Unary.const 1))
  refine map (f := fun (p : List ℤ × ℤ × ℤ) (h : ℕ) =>
    p.1.getD h 0 * p.2.2 + (if h = 0 then 0 else p.1.getD (h - 1) 0 * p.2.1)) ?_ hr
  exact addZ (by fun_prop) (ite' (decide_eq (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop))

/-- The subset DP in list form is polynomial-time. -/
theorem subsetDPL_polyT : PolyT fun L : List (ℤ × ℤ) => subsetDPL L := by
  unfold subsetDPL
  refine foldl (g := fun _ E ab => dpStep E ab) (by fun_prop) (by fun_prop)
    (PolyT.comp dpStep_polyT (g := fun p : List (ℤ × ℤ) × List ℤ × ℤ × ℤ => p.2) (by fun_prop))
    ⟨fun n => (n + 1) * (3 * n + 7) + 2, ?_, fun L k => ?_⟩
  · exact (((PB.id'.add (PB.const 1)).mul (((PB.const 3).mul PB.id').add (PB.const 7))).add (PB.const 2))
  · have h := len_subsetDPL_le (L.take k)
    have h' := len_take_le L k
    refine h.trans ?_
    have : (len (L.take k) + 1) * (3 * len (L.take k) + 7) ≤ (len L + 1) * (3 * len L + 7) :=
      Nat.mul_le_mul (by omega) (by omega)
    exact Nat.add_le_add_right this 2

/-- The original `subsetDP` with `a`, `b` tabulated as a list of pairs is polynomial-time. -/
theorem subsetDP_polyT : PolyT fun L : List (ℤ × ℤ) =>
    subsetDP (fun j => (L.getD j (0, 0)).1) (fun j => (L.getD j (0, 0)).2) L.length :=
  subsetDPL_polyT.congr fun L => (subsetDP_tab L).symm

end RingCSP.Alg.PolyTProto
