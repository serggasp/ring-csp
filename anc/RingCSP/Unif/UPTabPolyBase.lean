module

public import RingCSP.Unif.UPDefs
public import RingCSP.Unif.UPTabDefs
public import ToTuring.Lib.Nat2
public import ToTuring.Lib.List2
public import ToTuring.Lib.List3
public import ToTuring.Lib.Unary
public import ToTuring.Lib.Int

@[expose] public section

namespace RingCSP.Unif

open RingCSP.Rcsp RingCSP.Rcsp.Pc Groundwork Groundwork.PolyT

variable {β : Type} [Enc β]

private theorem UPTabPolyBase_len_add_le (a b : ℕ) : len (a + b) ≤ len a + len b + 1 := by
  rw [len_nat, len_nat, len_nat]
  have h1 := Nat.lt_size_self a
  have h2 := Nat.lt_size_self b
  have h : Nat.size (a + b) ≤ max (Nat.size a) (Nat.size b) + 1 := by
    rw [Nat.size_le, pow_succ]
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (le_max_left (Nat.size a) (Nat.size b))
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (le_max_right (Nat.size a) (Nat.size b))
    omega
  have : max (Nat.size a) (Nat.size b) ≤ Nat.size a + Nat.size b := max_le (by omega) (by omega)
  omega

private theorem UPTabPolyBase_len_mod_le (a M : ℕ) : len (a % M) ≤ len a := len_nat_mono (Nat.mod_le _ _)

private theorem UPTabPolyBase_zipWith_eq {γ δ ε : Type} (f : γ → δ → ε) :
    ∀ (a : List γ) (b : List δ), List.zipWith f a b = (List.zip a b).map (fun p => f p.1 p.2)
  | [], _ => by simp
  | _ :: _, [] => by simp
  | u :: a, v :: b => by simp [UPTabPolyBase_zipWith_eq f a b]

private theorem UPTabPolyBase_len_zipWith (M : ℕ) :
    ∀ (a b : List ℕ), len (List.zipWith (fun u v => (u + v) % M) a b) ≤ len a + len b
  | [], b => by
    have : 2 ≤ len b := by cases b <;> simp [len_nil, len_cons]
    simp [len_nil]
  | u :: a, [] => by simp [len_nil, len_cons]
  | u :: a, v :: b => by
    have h1 := UPTabPolyBase_len_zipWith M a b
    have h2 := UPTabPolyBase_len_mod_le (u + v) M
    have h3 := UPTabPolyBase_len_add_le u v
    simp only [List.zipWith_cons_cons, len_cons]
    omega

private def UPTabPolyBase_descF (a j : ℕ) : ℕ := (List.range j).foldl (fun c i => c * (a - i)) 1

private theorem UPTabPolyBase_descF_eq (a : ℕ) : ∀ j, UPTabPolyBase_descF a j = a.descFactorial j
  | 0 => by simp [UPTabPolyBase_descF]
  | j + 1 => by
    have := UPTabPolyBase_descF_eq a j
    simp only [UPTabPolyBase_descF] at this ⊢
    rw [List.range_succ, List.foldl_append, this, Nat.descFactorial_succ]
    simp [Nat.mul_comm]

private theorem UPTabPolyBase_polyT_descF {a j : β → ℕ} (ha : PolyT a) (hj : Unary j) :
    PolyT fun x => UPTabPolyBase_descF (a x) (j x) := by
  obtain ⟨t, ht, -, hat⟩ := len_bound ha
  refine foldl_add (PolyT.range hj) (by fun_prop) (by fun_prop) ⟨t, ht, fun x c e _ => ?_⟩
  have h1 := len_mul_le c (a x - e)
  have h2 : len (a x - e) ≤ len (a x) := len_nat_mono (Nat.sub_le _ _)
  have h3 := hat x
  omega

/-- **P10g.** -/
@[fun_prop] theorem polyT_md_add {M D Di a b : β → ℕ} (hM : PolyT M) (hD : PolyT D) (hDi : PolyT Di)
    (ha : PolyT a) (hb : PolyT b) : PolyT fun x => (opsMD (M x) (D x) (Di x)).add (a x) (b x) := by
  simp only [opsMD, modOps]
  fun_prop

/-- **P10g.** -/
@[fun_prop] theorem polyT_md_mul {M D Di a b : β → ℕ} (hM : PolyT M) (hD : PolyT D) (hDi : PolyT Di)
    (ha : PolyT a) (hb : PolyT b) : PolyT fun x => (opsMD (M x) (D x) (Di x)).mul (a x) (b x) := by
  simp only [opsMD, modOps]
  fun_prop

/-- **P10g.** -/
@[fun_prop] theorem polyT_md_neg {M D Di a : β → ℕ} (hM : PolyT M) (hD : PolyT D) (hDi : PolyT Di)
    (ha : PolyT a) : PolyT fun x => (opsMD (M x) (D x) (Di x)).neg (a x) := by
  simp only [opsMD, modOps]
  fun_prop

/-- **P10g.** -/
@[fun_prop] theorem polyT_md_nat {M D Di k : β → ℕ} (hM : PolyT M) (hD : PolyT D) (hDi : PolyT Di)
    (hk : PolyT k) : PolyT fun x => (opsMD (M x) (D x) (Di x)).nat (k x) := by
  simp only [opsMD, modOps]
  fun_prop

/-- **P10g.** -/
@[fun_prop] theorem polyT_md_inv {M D Di k : β → ℕ} (hM : PolyT M) (hD : PolyT D) (hDi : PolyT Di)
    (hk : PolyT k) : PolyT fun x => (opsMD (M x) (D x) (Di x)).inv (k x) := by
  simp only [opsMD, modOps]
  fun_prop

/-- **P10g.** -/
@[fun_prop] theorem polyT_md_one {M D Di : β → ℕ} (hM : PolyT M) (hD : PolyT D) (hDi : PolyT Di) :
    PolyT fun x => (opsMD (M x) (D x) (Di x)).one := by
  simp only [opsMD, modOps]
  fun_prop

/-- **P10g.** -/
@[fun_prop] theorem polyT_md_zero {M D Di : β → ℕ} (hM : PolyT M) (hD : PolyT D) (hDi : PolyT Di) :
    PolyT fun x => (opsMD (M x) (D x) (Di x)).zero := by
  simp only [opsMD, modOps]
  fun_prop

/-- **P10g.** -/
@[fun_prop] theorem polyT_md_sum {M D Di : β → ℕ} {l : β → List ℕ} (hM : PolyT M) (hD : PolyT D)
    (hDi : PolyT Di) (hl : PolyT l) : PolyT fun x => (opsMD (M x) (D x) (Di x)).sum (l x) := by
  simp only [ROps.sum, opsMD, modOps]
  obtain ⟨t, ht, -, hlt⟩ := len_bound hl
  refine foldr_add hl (by fun_prop) (by fun_prop) ⟨fun n => t n + 1, ht.add (PB.const 1), fun x c e he => ?_⟩
  have h1 := UPTabPolyBase_len_mod_le (e + c) (M x)
  have h2 := UPTabPolyBase_len_add_le e c
  have h3 := len_le_of_mem he
  have h4 := hlt x
  simp only
  omega

/-- **P10g.** -/
@[fun_prop] theorem polyT_md_sgn {M D Di i : β → ℕ} (hM : PolyT M) (hD : PolyT D) (hDi : PolyT Di)
    (hi : PolyT i) : PolyT fun x => (opsMD (M x) (D x) (Di x)).sgn (i x) := by
  simp only [ROps.sgn, opsMD, modOps]
  fun_prop

/-- **P10g.** -/
@[fun_prop] theorem polyT_md_vadd {M D Di : β → ℕ} {a b : β → List ℕ} (hM : PolyT M) (hD : PolyT D)
    (hDi : PolyT Di) (ha : PolyT a) (hb : PolyT b) :
    PolyT fun x => (opsMD (M x) (D x) (Di x)).vadd (a x) (b x) := by
  simp only [ROps.vadd, opsMD, modOps]
  simp only [UPTabPolyBase_zipWith_eq]
  fun_prop

/-- **P10g.** -/
@[fun_prop] theorem polyT_md_vscale {M D Di c : β → ℕ} {a : β → List ℕ} (hM : PolyT M) (hD : PolyT D)
    (hDi : PolyT Di) (hc : PolyT c) (ha : PolyT a) :
    PolyT fun x => (opsMD (M x) (D x) (Di x)).vscale (c x) (a x) := by
  simp only [ROps.vscale, opsMD, modOps]
  fun_prop

/-- **P10g.** `n` unary (in the algorithm it is a length). -/
theorem polyT_md_vsumN {M D Di n : β → ℕ} {l : β → List (List ℕ)} (hM : PolyT M) (hD : PolyT D)
    (hDi : PolyT Di) (hn : Unary n) (hl : PolyT l) :
    PolyT fun x => (opsMD (M x) (D x) (Di x)).vsumN (n x) (l x) := by
  simp only [ROps.vsumN, opsMD, modOps]
  obtain ⟨t, ht, -, hlt⟩ := len_bound hl
  have h0 : PolyT fun x => List.replicate (n x) (0 : ℕ) :=
    (PolyT.map (f := fun _ (_ : Unit) => (0 : ℕ)) (by fun_prop) hn).congr fun x => by simp
  have hg : PolyT fun p : β × List ℕ × List ℕ =>
      List.zipWith (fun u v => (u + v) % M p.1) p.2.1 p.2.2 := by
    simp only [UPTabPolyBase_zipWith_eq]
    fun_prop
  refine foldr_add hl h0 hg ⟨t, ht, fun x c e he => ?_⟩
  have h1 := UPTabPolyBase_len_zipWith (M x) e c
  have h3 := len_le_of_mem he
  have h4 := hlt x
  dsimp only [ROps.vadd]
  omega

/-- **P10g.** -/
@[fun_prop] theorem polyT_md_get {M D Di i : β → ℕ} {v : β → List ℕ} (hM : PolyT M) (hD : PolyT D)
    (hDi : PolyT Di) (hv : PolyT v) (hi : PolyT i) :
    PolyT fun x => (opsMD (M x) (D x) (Di x)).get (v x) (i x) := by
  simp only [ROps.get, opsMD, modOps]
  fun_prop

/-- **P10g.** -/
@[fun_prop] theorem polyT_md_getM {M D Di i j : β → ℕ} {X : β → List (List ℕ)} (hM : PolyT M)
    (hD : PolyT D) (hDi : PolyT Di) (hX : PolyT X) (hi : PolyT i) (hj : PolyT j) :
    PolyT fun x => (opsMD (M x) (D x) (Di x)).getM (X x) (i x) (j x) := by
  simp only [ROps.getM, ROps.get, opsMD, modOps]
  fun_prop

/-- **P10g.** -/
theorem unary_rangeQ_bound {PT : β → PartT} {n : β → ℕ} (hPT : PolyT PT) (hn : PolyT n) :
    Unary fun x => min (n x) (PT x).length := by
  exact unary_min_length hn hPT

/-- **P10g.** -/
@[fun_prop] theorem polyT_rangeQ {PT : β → PartT} {n : β → ℕ} (hPT : PolyT PT) (hn : PolyT n) :
    PolyT fun x => rangeQ (PT x) (n x) := by
  simp only [rangeQ]
  exact PolyT.range (unary_rangeQ_bound hPT hn)

/-- **P10g.** -/
@[fun_prop] theorem polyT_chooseQ {PT : β → PartT} {n k : β → ℕ} (hPT : PolyT PT) (hn : PolyT n)
    (hk : PolyT k) : PolyT fun x => chooseQ (PT x) (n x) (k x) := by
  have hm := unary_rangeQ_bound hPT hn
  have hk' : Unary fun x => min (k x) (min (n x) (PT x).length) :=
    Unary.of_le hm (by fun_prop) fun x => min_le_right _ _
  have h1 := UPTabPolyBase_polyT_descF hm.poly hk'
  have h2 := UPTabPolyBase_polyT_descF hk'.poly hk'
  have h : PolyT fun x => if k x ≤ min (n x) (PT x).length then
      UPTabPolyBase_descF (min (n x) (PT x).length) (min (k x) (min (n x) (PT x).length)) /
        UPTabPolyBase_descF (min (k x) (min (n x) (PT x).length))
          (min (k x) (min (n x) (PT x).length)) else 0 := by
    exact PolyT.ite' (decide_le hk hm.poly) (div h1 h2) (PolyT.const 0)
  refine h.congr fun x => ?_
  simp only [chooseQ, UPTabPolyBase_descF_eq]
  split_ifs with hle
  · rw [min_eq_left hle, Nat.descFactorial_self, Nat.choose_eq_descFactorial_div_factorial]
  · rw [Nat.choose_eq_zero_of_lt (by omega)]

/-- **P10g.** -/
@[fun_prop] theorem polyT_ppartQ {PT : β → PartT} {E i : β → ℕ} (hPT : PolyT PT) (hE : PolyT E)
    (hi : PolyT i) : PolyT fun x => ppartQ (PT x) (E x) (i x) := by
  simp only [ppartQ]
  fun_prop

/-- **P10g.** -/
@[fun_prop] theorem polyT_pidxQ {PT : β → PartT} {E : β → ℕ} {μ : β → List ℕ} (hPT : PolyT PT)
    (hE : PolyT E) (hμ : PolyT μ) : PolyT fun x => pidxQ (PT x) (E x) (μ x) := by
  simp only [pidxQ]
  fun_prop

/-- **P10g.** -/
@[fun_prop] theorem polyT_allPartsQ {PT : β → PartT} {N : β → ℕ} (hPT : PolyT PT) (hN : PolyT N) :
    PolyT fun x => allPartsQ (PT x) (N x) := by
  simp only [allPartsQ]
  have := polyT_rangeQ hPT (n := fun x => N x + 1) (by fun_prop)
  fun_prop

/-- **P10g.** -/
@[fun_prop] theorem polyT_conjLQ {PT : β → PartT} {μ : β → List ℕ} (hPT : PolyT PT) (hμ : PolyT μ) :
    PolyT fun x => conjLQ (PT x) (μ x) := by
  simp only [conjLQ]
  have := polyT_rangeQ hPT (n := fun x => (μ x).headD 0) (by fun_prop)
  fun_prop

/-- **P10g.** -/
@[fun_prop] theorem polyT_zeroVQ {M D Di E : β → ℕ} {PT : β → PartT} (hM : PolyT M) (hD : PolyT D)
    (hDi : PolyT Di) (hPT : PolyT PT) (hE : PolyT E) :
    PolyT fun x => zeroVQ (opsMD (M x) (D x) (Di x)) (PT x) (E x) := by
  simp only [zeroVQ, opsMD, modOps]
  fun_prop

/-- **P10g.** -/
@[fun_prop] theorem polyT_basisVQ {M D Di E : β → ℕ} {PT : β → PartT} {μ : β → List ℕ} (hM : PolyT M)
    (hD : PolyT D) (hDi : PolyT Di) (hPT : PolyT PT) (hE : PolyT E) (hμ : PolyT μ) :
    PolyT fun x => basisVQ (opsMD (M x) (D x) (Di x)) (PT x) (E x) (μ x) := by
  simp only [basisVQ, opsMD, modOps]
  refine PolyT.map (f := fun x ν => if ν = μ x then 1 % M x else 0) ?_ (by fun_prop)
  exact PolyT.ite' (c := fun p : β × List ℕ => p.2 = μ p.1) (decide_eq (by fun_prop) (by fun_prop))
    (by fun_prop) (by fun_prop)

end RingCSP.Unif
