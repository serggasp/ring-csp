module

public import RingCSP.Alg.NodeDefs
public import RingCSP.Alg.PolyTProto
public import ToTuring.PolyT
public import ToTuring.EncLemmas
public import ToTuring.Lib.Unary
public import ToTuring.Lib.Int
public import ToTuring.Lib.Table
public import ToTuring.Lib.List3

@[expose] public section

namespace RingCSP.Alg

open RingCSP.Rcsp RingCSP.Front Groundwork Groundwork.PolyT RingCSP.Alg.PolyTProto RingCSP.Rcsp.Cross

/-! ### Size helpers -/

private theorem PolyTLeaf_len_natList_le (E : List ℕ) (s : ℕ) (h : ∀ z ∈ E, Nat.size z ≤ s) :
    len E ≤ E.length * (3 * s + 4) + 2 := by
  induction E with
  | nil => simp [len_nil]
  | cons z E ih =>
    rw [len_cons, len_nat, List.length_cons]
    have h1 := h z List.mem_cons_self
    have h2 := ih fun w hw => h w (List.mem_cons_of_mem _ hw)
    rw [Nat.add_mul, Nat.one_mul]
    omega

private theorem PolyTLeaf_size_four_pow (n : ℕ) : Nat.size (4 ^ n) ≤ 2 * n + 1 := by
  rw [Nat.size_le, pow_succ, pow_mul]
  norm_num

/-! ### `cntW` -/

private theorem PolyTLeaf_cntW_le : ∀ i h, cntW i h ≤ 4 ^ i
  | 0, _ => by simp [cntW]
  | _ + 1, 0 => by simp [cntW]; exact Nat.one_le_pow _ _ (by norm_num)
  | i + 1, h + 1 => by
    have h1 := PolyTLeaf_cntW_le i (h + 1)
    have h2 := PolyTLeaf_cntW_le i h
    simp only [cntW, pow_succ]
    omega

private theorem PolyTLeaf_cntW_sat : ∀ i h, i ≤ h → cntW i h = 4 ^ i
  | 0, _, _ => by simp [cntW]
  | _ + 1, 0, hh => by omega
  | i + 1, h + 1, hh => by
    simp only [cntW, pow_succ]
    rw [PolyTLeaf_cntW_sat i (h + 1) (by omega), PolyTLeaf_cntW_sat i h (by omega)]
    ring

private theorem PolyTLeaf_cntW_min (i h : ℕ) : cntW i (min h i) = cntW i h := by
  rcases le_total h i with hh | hh
  · rw [min_eq_left hh]
  · rw [min_eq_right hh, PolyTLeaf_cntW_sat i i le_rfl, PolyTLeaf_cntW_sat i h hh]

/-- One row step of the `cntW` table (row of length `n + 1`). -/
private def PolyTLeaf_cwStep (n : ℕ) (r : List ℕ) : List ℕ :=
  (List.range (n + 1)).map fun h => if h = 0 then 1 else r.getD h 0 + 3 * r.getD (h - 1) 0

/-- The row `[cntW k 0, …, cntW k n]`. -/
private def PolyTLeaf_cwRow (n k : ℕ) : List ℕ := (List.range (n + 1)).map (cntW k)

private theorem PolyTLeaf_cwStep_row (n k : ℕ) :
    PolyTLeaf_cwStep n (PolyTLeaf_cwRow n k) = PolyTLeaf_cwRow n (k + 1) := by
  unfold PolyTLeaf_cwStep PolyTLeaf_cwRow
  apply List.map_congr_left
  intro h hh
  rw [List.mem_range] at hh
  rcases h with _ | h
  · simp [cntW]
  · simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
    rw [List.getD_eq_getElem _ _ (by simpa using hh), List.getD_eq_getElem _ _ (by simp; omega)]
    simp [cntW]

private theorem PolyTLeaf_cw_fold (n k : ℕ) :
    (List.range k).foldl (fun r _ => PolyTLeaf_cwStep n r) (PolyTLeaf_cwRow n 0) = PolyTLeaf_cwRow n k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.range_succ, List.foldl_append, ih]; simp [PolyTLeaf_cwStep_row]

private theorem PolyTLeaf_len_cwRow (n k : ℕ) (hk : k ≤ n) :
    len (PolyTLeaf_cwRow n k) ≤ (n + 1) * (6 * n + 7) + 2 := by
  refine (PolyTLeaf_len_natList_le _ (2 * n + 1) fun z hz => ?_).trans ?_
  · simp only [PolyTLeaf_cwRow, List.mem_map] at hz
    obtain ⟨h, -, rfl⟩ := hz
    refine (size_le_of_le ((PolyTLeaf_cntW_le k h).trans (Nat.pow_le_pow_right (by norm_num) hk))).trans ?_
    exact PolyTLeaf_size_four_pow n
  · simp [PolyTLeaf_cwRow]
    nlinarith

/-- `cntW` with the length in unary, in any context. -/
private theorem PolyTLeaf_cntW_ctx {α : Type} [Enc α] {n h : α → ℕ} (hn : Unary n) (hh : PolyT h) :
    PolyT fun x => cntW (n x) (h x) := by
  have hr : PolyT fun x => List.range (n x + 1) := range (hn.add (Unary.const 1))
  have h0 : PolyT fun x => PolyTLeaf_cwRow (n x) 0 := by
    unfold PolyTLeaf_cwRow
    exact map (f := fun _ h => cntW 0 h) (by simp only [cntW]; fun_prop) hr
  have hstep : PolyT fun p : α × List ℕ × ℕ => PolyTLeaf_cwStep (n p.1) p.2.1 := by
    unfold PolyTLeaf_cwStep
    refine map (f := fun (p : α × List ℕ × ℕ) (h : ℕ) =>
      if h = 0 then 1 else p.2.1.getD h 0 + 3 * p.2.1.getD (h - 1) 0) ?_
      (range ((hn.comp (h := fun p : α × List ℕ × ℕ => p.1) (by fun_prop)).add (Unary.const 1)))
    exact ite' (decide_eq (by fun_prop) (by fun_prop)) (by fun_prop) (by fun_prop)
  obtain ⟨t, ht, htm, htl⟩ := len_bound hn
  have hnt : ∀ x, n x ≤ t (len x) := fun x => by
    have := htl x
    rw [len_units, List.length_replicate] at this
    omega
  have hfold : PolyT fun x => (List.range (n x)).foldl (fun r _ => PolyTLeaf_cwStep (n x) r)
      (PolyTLeaf_cwRow (n x) 0) :=
    foldl (g := fun x r _ => PolyTLeaf_cwStep (n x) r) (range hn) h0
      (hstep.comp (g := fun p : α × List ℕ × ℕ => (p.1, p.2.1, p.2.2)) (by fun_prop))
      ⟨fun m => (t m + 1) * (6 * t m + 7) + 2, by
        exact ((ht.add (PB.const 1)).mul (((PB.const 6).mul ht).add (PB.const 7))).add (PB.const 2),
        fun x k => by
          rw [List.take_range, PolyTLeaf_cw_fold]
          refine (PolyTLeaf_len_cwRow _ _ (min_le_right _ _)).trans ?_
          have := hnt x
          have : (n x + 1) * (6 * n x + 7) ≤ (t (len x) + 1) * (6 * t (len x) + 7) :=
            Nat.mul_le_mul (by omega) (by omega)
          show _ ≤ (t (len x) + 1) * (6 * t (len x) + 7) + 2
          omega⟩
  have hg : PolyT fun x => ((List.range (n x)).foldl (fun r _ => PolyTLeaf_cwStep (n x) r)
      (PolyTLeaf_cwRow (n x) 0)).getD (min (h x) (n x)) 0 :=
    getD hfold (min' hh hn.poly) (const 0)
  refine hg.congr fun x => ?_
  rw [PolyTLeaf_cw_fold, PolyTLeaf_cwRow, List.getD_eq_getElem _ _ (by simp)]
  simp [PolyTLeaf_cntW_min]

theorem polyT_cntW : PolyT fun p : List Unit × ℕ => cntW p.1.length p.2 :=
  PolyTLeaf_cntW_ctx (Unary.of_length (w := fun p : List Unit × ℕ => p.1) (by fun_prop)) (by fun_prop)

/-! ### `unrankL` -/

/-- One position of the unranking (state: budget `h`, rank `ℓ`, letters so far). -/
private def PolyTLeaf_uStep (n : ℕ) (s : ℕ × ℕ × List ℕ) (i : ℕ) : ℕ × ℕ × List ℕ :=
  if s.1 = 0 then (0, s.2.1, s.2.2 ++ [0])
  else if s.2.1 < cntW (min i n) s.1 then (s.1, s.2.1, s.2.2 ++ [0])
  else (s.1 - 1, (s.2.1 - cntW (min i n) s.1) % cntW (min i n) (s.1 - 1),
    s.2.2 ++ [1 + (s.2.1 - cntW (min i n) s.1) / cntW (min i n) (s.1 - 1)])

private theorem PolyTLeaf_unrankL_zero : ∀ i ℓ, unrankL i 0 ℓ = List.replicate i 0
  | 0, _ => rfl
  | _ + 1, _ => rfl

private theorem PolyTLeaf_u_fold (n : ℕ) : ∀ i, i ≤ n → ∀ h ℓ acc,
    ((List.range i).reverse.foldl (PolyTLeaf_uStep n) (h, ℓ, acc)).2.2 = acc ++ unrankL i h ℓ
  | 0, _, h, ℓ, acc => by simp [unrankL]
  | i + 1, hi, h, ℓ, acc => by
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.foldl_cons]
    have hm : min i n = i := min_eq_left (by omega)
    rcases h with _ | h
    · rw [show PolyTLeaf_uStep n (0, ℓ, acc) i = (0, ℓ, acc ++ [0]) by simp [PolyTLeaf_uStep],
        PolyTLeaf_u_fold n i (by omega), PolyTLeaf_unrankL_zero, PolyTLeaf_unrankL_zero,
        List.replicate_succ]
      simp
    · by_cases hl : ℓ < cntW i (h + 1)
      · rw [show PolyTLeaf_uStep n (h + 1, ℓ, acc) i = (h + 1, ℓ, acc ++ [0]) by
          simp [PolyTLeaf_uStep, hm, hl], PolyTLeaf_u_fold n i (by omega)]
        simp [unrankL, hl]
      · rw [show PolyTLeaf_uStep n (h + 1, ℓ, acc) i = (h, (ℓ - cntW i (h + 1)) % cntW i h,
            acc ++ [1 + (ℓ - cntW i (h + 1)) / cntW i h]) by
          simp [PolyTLeaf_uStep, hm, hl], PolyTLeaf_u_fold n i (by omega)]
        simp [unrankL, hl]

/-- The invariant of the unranking state. -/
private theorem PolyTLeaf_u_inv (n h0 ℓ0 : ℕ) : ∀ (L : List ℕ) (s : ℕ × ℕ × List ℕ),
    s.1 ≤ h0 → s.2.1 ≤ ℓ0 → (∀ e ∈ s.2.2, e ≤ ℓ0 + 1) →
    let s' := L.foldl (PolyTLeaf_uStep n) s
    s'.1 ≤ h0 ∧ s'.2.1 ≤ ℓ0 ∧ (∀ e ∈ s'.2.2, e ≤ ℓ0 + 1) ∧ s'.2.2.length = s.2.2.length + L.length
  | [], s, h1, h2, h3 => ⟨h1, h2, h3, by simp⟩
  | i :: L, ⟨h, ℓ, acc⟩, h1, h2, h3 => by
    simp only [List.foldl_cons]
    have key : (PolyTLeaf_uStep n (h, ℓ, acc) i).1 ≤ h0 ∧ (PolyTLeaf_uStep n (h, ℓ, acc) i).2.1 ≤ ℓ0 ∧
        (∀ e ∈ (PolyTLeaf_uStep n (h, ℓ, acc) i).2.2, e ≤ ℓ0 + 1) ∧
        (PolyTLeaf_uStep n (h, ℓ, acc) i).2.2.length = acc.length + 1 := by
      simp only at h1 h2 h3
      unfold PolyTLeaf_uStep
      split_ifs
      · simp only [List.mem_append, List.mem_singleton, List.length_append, List.length_singleton]
        exact ⟨by omega, h2, fun e he => he.elim (h3 e) (by omega), trivial⟩
      · simp only [List.mem_append, List.mem_singleton, List.length_append, List.length_singleton]
        exact ⟨h1, h2, fun e he => he.elim (h3 e) (by omega), trivial⟩
      · simp only [List.mem_append, List.mem_singleton, List.length_append, List.length_singleton]
        refine ⟨by omega, (Nat.mod_le _ _).trans (by omega), fun e he => he.elim (h3 e) ?_, trivial⟩
        rintro rfl
        have := Nat.div_le_self (ℓ - cntW (min i n) h) (cntW (min i n) (h - 1))
        omega
    obtain ⟨k1, k2, k3, k4⟩ := key
    obtain ⟨j1, j2, j3, j4⟩ := PolyTLeaf_u_inv n h0 ℓ0 L _ k1 k2 k3
    refine ⟨j1, j2, j3, ?_⟩
    rw [j4, k4, List.length_cons]
    omega

theorem polyT_unrankL : PolyT fun p : List Unit × ℕ × ℕ => unrankL p.1.length p.2.1 p.2.2 := by
  have hn : Unary fun p : List Unit × ℕ × ℕ => p.1.length :=
    Unary.of_length (w := fun p : List Unit × ℕ × ℕ => p.1) (by fun_prop)
  have hstep : PolyT fun p : (List Unit × ℕ × ℕ) × (ℕ × ℕ × List ℕ) × ℕ =>
      PolyTLeaf_uStep p.1.1.length p.2.1 p.2.2 := by
    have hc : ∀ {h : (List Unit × ℕ × ℕ) × (ℕ × ℕ × List ℕ) × ℕ → ℕ}, PolyT h →
        PolyT fun p : (List Unit × ℕ × ℕ) × (ℕ × ℕ × List ℕ) × ℕ => cntW (min p.2.2 p.1.1.length) (h p) :=
      fun hh => PolyTLeaf_cntW_ctx
        (Unary.of_le (hn.comp (h := fun p : (List Unit × ℕ × ℕ) × (ℕ × ℕ × List ℕ) × ℕ => p.1) (by fun_prop))
          (min' (by fun_prop) (by fun_prop)) fun _ => min_le_right _ _) hh
    unfold PolyTLeaf_uStep
    refine ite' (decide_eq (by fun_prop) (by fun_prop)) (by fun_prop)
      (ite' (decide_lt (by fun_prop) (hc (by fun_prop))) (by fun_prop) ?_)
    refine prodMk (by fun_prop) (prodMk ?_ ?_)
    · exact mod (sub (by fun_prop) (hc (by fun_prop))) (hc (by fun_prop))
    · exact append (by fun_prop) (cons' (add (const 1) (div (sub (by fun_prop) (hc (by fun_prop)))
        (hc (by fun_prop)))) (const []))
  have hfold : PolyT fun p : List Unit × ℕ × ℕ =>
      (List.range p.1.length).reverse.foldl (PolyTLeaf_uStep p.1.length) (p.2.1, p.2.2, []) := by
    have hl : PolyT fun p : List Unit × ℕ × ℕ => (List.range p.1.length).reverse := reverse (range hn)
    have ha : PolyT fun p : List Unit × ℕ × ℕ => ((p.2.1, p.2.2, []) : ℕ × ℕ × List ℕ) := by fun_prop
    have hpb : PB fun m => m + m + m * (3 * m + 4) + 2 + 4 :=
      ((((PB.id'.add PB.id').add (PB.id'.mul (((PB.const 3).mul PB.id').add (PB.const 4)))).add
          (PB.const 2)).add (PB.const 4))
    refine foldl (l := fun p : List Unit × ℕ × ℕ => (List.range p.1.length).reverse)
      (a := fun p : List Unit × ℕ × ℕ => ((p.2.1, p.2.2, []) : ℕ × ℕ × List ℕ))
      (g := fun p s i => PolyTLeaf_uStep p.1.length s i) hl ha
      hstep ⟨_, hpb, fun x k => ?_⟩
    obtain ⟨l, h0, ℓ0⟩ := x
    obtain ⟨j1, j2, j3, j4⟩ := PolyTLeaf_u_inv l.length h0 ℓ0 ((List.range l.length).reverse.take k)
      (h0, ℓ0, []) le_rfl le_rfl (by simp)
    set s' := ((List.range l.length).reverse.take k).foldl (PolyTLeaf_uStep l.length) (h0, ℓ0, [])
    obtain ⟨a, b, c⟩ := s'
    simp only at j1 j2 j3 j4
    have e1 := len_nat_mono j1
    have e2 := len_nat_mono j2
    have e3 := PolyTLeaf_len_natList_le c (Nat.size ℓ0 + 2) fun z hz =>
      (size_le_of_le (j3 z hz)).trans (by
        have := size_add_le ℓ0 1
        have : Nat.size 1 = 1 := by decide
        omega)
    have e4 : c.length ≤ l.length := by
      rw [j4]; simp
    have e5 := length_le_len l
    have e6 := len_nat ℓ0
    rw [len_pair, len_pair, len_pair, len_pair]
    show _ ≤ (len l + (len h0 + len ℓ0 + 2) + 2) + (len l + (len h0 + len ℓ0 + 2) + 2) +
      (len l + (len h0 + len ℓ0 + 2) + 2) * (3 * (len l + (len h0 + len ℓ0 + 2) + 2) + 4) + 2 + 4
    have : c.length * (3 * (Nat.size ℓ0 + 2) + 4) ≤
        (len l + (len h0 + len ℓ0 + 2) + 2) * (3 * (len l + (len h0 + len ℓ0 + 2) + 2) + 4) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  refine ((snd (snd hfold))).congr fun p => ?_
  rw [PolyTLeaf_u_fold p.1.length p.1.length le_rfl]
  rfl

/-! ### Integer lists -/

private theorem PolyTLeaf_len_mulZ (a b : ℤ) : len (a * b) ≤ len a + len b := by
  rw [len_int, len_int, len_int, Int.natAbs_mul]
  have := size_mul_le a.natAbs b.natAbs
  omega

private theorem PolyTLeaf_len_addZ (a b : ℤ) : len (a + b) ≤ len a + len b := by
  rw [len_int, len_int, len_int]
  have := size_le_of_le (Int.natAbs_add_le a b)
  have := size_add_le a.natAbs b.natAbs
  omega

private theorem PolyTLeaf_prodZ {α : Type} [Enc α] {l : α → List ℤ} (hl : PolyT l) :
    PolyT fun x => (l x).prod := by
  obtain ⟨b, hb, hfb⟩ := len_bound_mem (f := fun _ (e : ℤ) => e) (by fun_prop) hl
  have h : PolyT fun x => (l x).foldr (fun e c => e * c) 1 :=
    foldr_add (g := fun _ e c => e * c) hl (by fun_prop) (mulZ (by fun_prop) (by fun_prop))
      ⟨b, hb, fun x c e he => (PolyTLeaf_len_mulZ e c).trans (by have := hfb x e he; omega)⟩
  exact h.congr fun x => by rw [List.prod_eq_foldr]

private theorem PolyTLeaf_sumZ {α : Type} [Enc α] {l : α → List ℤ} (hl : PolyT l) :
    PolyT fun x => (l x).sum := by
  obtain ⟨b, hb, hfb⟩ := len_bound_mem (f := fun _ (e : ℤ) => e) (by fun_prop) hl
  have h : PolyT fun x => (l x).foldr (fun e c => e + c) 0 :=
    foldr_add (g := fun _ e c => e + c) hl (by fun_prop) (addZ (by fun_prop) (by fun_prop))
      ⟨b, hb, fun x c e he => (PolyTLeaf_len_addZ e c).trans (by have := hfb x e he; omega)⟩
  exact h.congr fun x => by rw [List.sum_eq_foldr]

/-- `cardSum` with unary length and polynomial-time `a`, `b`, `P`. -/
private theorem PolyTLeaf_cardSum {α : Type} [Enc α] {lam : α → ℕ} {a b : α → ℕ → ℤ} {P : α → ℕ → Bool}
    (hlam : Unary lam) (ha : PolyT fun p : α × ℕ => a p.1 p.2) (hb : PolyT fun p : α × ℕ => b p.1 p.2)
    (hP : PolyT fun p : α × ℕ => P p.1 p.2) :
    PolyT fun x => cardSum (lam x) (a x) (b x) (P x) := by
  have hS : PolyT fun x => subsetDPL ((List.range (lam x)).map fun j => (a x j, b x j)) :=
    subsetDPL_polyT.comp (map (f := fun x j => (a x j, b x j)) (prodMk ha hb) (range hlam))
  have hsum : PolyT fun x => ((List.range (lam x + 1)).map fun h =>
      if P x h = true then (subsetDPL ((List.range (lam x)).map fun j => (a x j, b x j))).getD h 0
      else 0).sum := by
    refine PolyTLeaf_sumZ (map (f := fun x h =>
      if P x h = true then (subsetDPL ((List.range (lam x)).map fun j => (a x j, b x j))).getD h 0
      else 0) ?_ (range (hlam.add (Unary.const 1))))
    exact ite' (decide_eq_true hP) (getD (hS.comp (g := fun p : α × ℕ => p.1) (by fun_prop))
      (by fun_prop) (const 0)) (const 0)
  refine hsum.congr fun x => ?_
  simp only [cardSum, subsetDP_eq]

private theorem PolyTLeaf_polyT_D (F : Bool → Bool → Bool → Bool → ℤ) :
    PolyT fun p : (ℕ × ℕ × ℕ × ℕ) × ℕ =>
      F (p.1.1.testBit p.2) (p.1.2.1.testBit p.2) (p.1.2.2.1.testBit p.2) (p.1.2.2.2.testBit p.2) := by
  exact table₁ (fun t : Bool × Bool × Bool × Bool => F t.1 t.2.1 t.2.2.1 t.2.2.2)
    (f := fun p : (ℕ × ℕ × ℕ × ℕ) × ℕ =>
      (p.1.1.testBit p.2, p.1.2.1.testBit p.2, p.1.2.2.1.testBit p.2, p.1.2.2.2.testBit p.2))
    (by fun_prop)

theorem polyT_TrowN :
    PolyT fun p : List Unit × ℕ × ℕ × ℕ × ℕ =>
      TrowN p.1.length p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
  unfold TrowN
  refine PolyTLeaf_cardSum (Unary.of_length (w := fun p : List Unit × ℕ × ℕ × ℕ × ℕ => p.1) (by fun_prop))
    ((PolyTLeaf_polyT_D D1).comp (g := fun p : (List Unit × ℕ × ℕ × ℕ × ℕ) × ℕ => (p.1.2, p.2))
      (by fun_prop))
    ((PolyTLeaf_polyT_D D0).comp (g := fun p : (List Unit × ℕ × ℕ × ℕ × ℕ) × ℕ => (p.1.2, p.2))
      (by fun_prop)) ?_
  exact decide_le (by fun_prop) (mul (const 2) (by fun_prop))

theorem polyT_TcolN :
    PolyT fun p : List Unit × ℕ × ℕ × ℕ × ℕ =>
      TcolN p.1.length p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
  unfold TcolN
  refine PolyTLeaf_cardSum (Unary.of_length (w := fun p : List Unit × ℕ × ℕ × ℕ × ℕ => p.1) (by fun_prop))
    ((PolyTLeaf_polyT_D D1).comp (g := fun p : (List Unit × ℕ × ℕ × ℕ × ℕ) × ℕ => (p.1.2, p.2))
      (by fun_prop))
    ((PolyTLeaf_polyT_D D0).comp (g := fun p : (List Unit × ℕ × ℕ × ℕ × ℕ) × ℕ => (p.1.2, p.2))
      (by fun_prop)) ?_
  exact decide_lt (mul (const 2) (by fun_prop)) (by fun_prop)

/-! ### Label words -/

/-- The letter code `0 ↦ (f,f)`, `1 ↦ (f,t)`, `2 ↦ (t,f)`, `3 ↦ (t,t)`, else `(f,f)`. -/
private def PolyTLeaf_code (n : ℕ) : Bool × Bool :=
  if n = 1 then (false, true) else if n = 2 then (true, false) else if n = 3 then (true, true)
  else (false, false)

private def PolyTLeaf_decR : Bool × Bool → RL
  | (false, true) => RL.c00
  | (true, false) => RL.c11
  | (true, true) => RL.c10
  | (false, false) => RL.s

private def PolyTLeaf_decC : Bool × Bool → CL
  | (false, true) => CL.c11
  | (true, false) => CL.c01
  | (true, true) => CL.c10
  | (false, false) => CL.e

private theorem PolyTLeaf_letterRow (n : ℕ) : letterRow n = PolyTLeaf_decR (PolyTLeaf_code n) := by
  rcases n with _ | _ | _ | _ | n <;> simp [letterRow, PolyTLeaf_code, PolyTLeaf_decR]

private theorem PolyTLeaf_letterCol (n : ℕ) : letterCol n = PolyTLeaf_decC (PolyTLeaf_code n) := by
  rcases n with _ | _ | _ | _ | n <;> simp [letterCol, PolyTLeaf_code, PolyTLeaf_decC]

private theorem PolyTLeaf_code_polyT {α : Type} [Enc α] {n : α → ℕ} (hn : PolyT n) :
    PolyT fun x => PolyTLeaf_code (n x) := by
  unfold PolyTLeaf_code
  exact ite' (decide_eq hn (const 1)) (const _) (ite' (decide_eq hn (const 2)) (const _)
    (ite' (decide_eq hn (const 3)) (const _) (const _)))

/-- A function of the letter code at position `i` of an unranked word and of bits `i` of two
numbers. -/
private theorem PolyTLeaf_word (F : Bool × Bool → Bool × Bool → ℤ) {H : List Unit × ℕ × ℕ × ℕ → ℕ}
    (hH : PolyT H) :
    PolyT fun p : (List Unit × ℕ × ℕ × ℕ) × ℕ =>
      F (PolyTLeaf_code ((unrankL p.1.1.length (H p.1) p.1.2.1).getD p.2 0))
        (p.1.2.2.1.testBit p.2, p.1.2.2.2.testBit p.2) := by
  have hU : PolyT fun p : List Unit × ℕ × ℕ × ℕ => unrankL p.1.length (H p) p.2.1 :=
    polyT_unrankL.comp (g := fun p : List Unit × ℕ × ℕ × ℕ => (p.1, H p, p.2.1)) (by fun_prop)
  exact table₂ F (PolyTLeaf_code_polyT (getD (hU.comp (g := fun p : (List Unit × ℕ × ℕ × ℕ) × ℕ => p.1)
    (by fun_prop)) (by fun_prop) (const 0))) (by fun_prop)

private theorem PolyTLeaf_unaryLen :
    Unary fun p : List Unit × ℕ × ℕ × ℕ => p.1.length :=
  Unary.of_length (w := fun p : List Unit × ℕ × ℕ × ℕ => p.1) (by fun_prop)

private theorem PolyTLeaf_hRow : PolyT fun p : List Unit × ℕ × ℕ × ℕ => p.1.length / 2 :=
  div (by fun_prop) (const 2)

private theorem PolyTLeaf_hCol : PolyT fun p : List Unit × ℕ × ℕ × ℕ => (p.1.length - 1) / 2 :=
  div (sub (by fun_prop) (const 1)) (const 2)

theorem polyT_tauRow :
    PolyT fun p : List Unit × ℕ × ℕ × ℕ =>
      tauRowN p.1.length (unrankRow p.1.length p.2.1) p.2.2.1 p.2.2.2 := by
  have hw := PolyTLeaf_word (fun c bc => (PolyTLeaf_decR c).val bc.1 bc.2)
    (H := fun p => p.1.length / 2) PolyTLeaf_hRow
  have h := PolyTLeaf_prodZ (map (f := fun (p : List Unit × ℕ × ℕ × ℕ) i =>
    (PolyTLeaf_decR (PolyTLeaf_code ((unrankL p.1.length (p.1.length / 2) p.2.1).getD i 0))).val
      (p.2.2.1.testBit i) (p.2.2.2.testBit i))
    (l := fun p => List.range p.1.length) hw (range PolyTLeaf_unaryLen))
  refine h.congr fun p => ?_
  simp only [tauRowN, unrankRow, PolyTLeaf_letterRow]

theorem polyT_tauCol :
    PolyT fun p : List Unit × ℕ × ℕ × ℕ =>
      tauColN p.1.length (unrankCol p.1.length p.2.1) p.2.2.1 p.2.2.2 := by
  have hw := PolyTLeaf_word (fun c bc => (PolyTLeaf_decC c).val bc.1 bc.2)
    (H := fun p => (p.1.length - 1) / 2) PolyTLeaf_hCol
  have h := PolyTLeaf_prodZ (map (f := fun (p : List Unit × ℕ × ℕ × ℕ) i =>
    (PolyTLeaf_decC (PolyTLeaf_code ((unrankL p.1.length ((p.1.length - 1) / 2) p.2.1).getD i 0))).val
      (p.2.2.1.testBit i) (p.2.2.2.testBit i))
    (l := fun p => List.range p.1.length) hw (range PolyTLeaf_unaryLen))
  refine h.congr fun p => ?_
  simp only [tauColN, unrankCol, PolyTLeaf_letterCol]

theorem polyT_betaRow :
    PolyT fun p : List Unit × ℕ × ℕ × ℕ =>
      betaRowN p.1.length (unrankRow p.1.length p.2.1) p.2.2.1 p.2.2.2 := by
  have ha : PolyT fun p : (List Unit × ℕ × ℕ × ℕ) × ℕ =>
      if PolyTLeaf_decR (PolyTLeaf_code ((unrankL p.1.1.length (p.1.1.length / 2) p.1.2.1).getD p.2 0))
        = RL.s then -(sgn (p.1.2.2.1.testBit p.2) (p.1.2.2.2.testBit p.2)) else 0 :=
    PolyTLeaf_word (fun c (bc : Bool × Bool) => if PolyTLeaf_decR c = RL.s then -(sgn bc.1 bc.2) else 0)
      (H := fun p => p.1.length / 2) PolyTLeaf_hRow
  have hb : PolyT fun p : (List Unit × ℕ × ℕ × ℕ) × ℕ =>
      (PolyTLeaf_decR (PolyTLeaf_code ((unrankL p.1.1.length (p.1.1.length / 2) p.1.2.1).getD p.2 0))).partner
        (p.1.2.2.1.testBit p.2) (p.1.2.2.2.testBit p.2) :=
    PolyTLeaf_word (fun c (bc : Bool × Bool) => (PolyTLeaf_decR c).partner bc.1 bc.2)
      (H := fun p => p.1.length / 2) PolyTLeaf_hRow
  have hP : PolyT fun p : (List Unit × ℕ × ℕ × ℕ) × ℕ => decide (p.1.1.length ≤ 2 * p.2) :=
    decide_le (by fun_prop) (mul (const 2) (by fun_prop))
  have h := PolyTLeaf_cardSum (lam := fun p : List Unit × ℕ × ℕ × ℕ => p.1.length)
    (a := fun p i => if PolyTLeaf_decR (PolyTLeaf_code ((unrankL p.1.length (p.1.length / 2) p.2.1).getD i 0))
        = RL.s then -(sgn (p.2.2.1.testBit i) (p.2.2.2.testBit i)) else 0)
    (b := fun p i => (PolyTLeaf_decR (PolyTLeaf_code ((unrankL p.1.length (p.1.length / 2) p.2.1).getD i 0))).partner
        (p.2.2.1.testBit i) (p.2.2.2.testBit i))
    (P := fun p h => decide (p.1.length ≤ 2 * h)) PolyTLeaf_unaryLen ha hb hP
  refine h.congr fun p => ?_
  simp only [betaRowN, unrankRow, PolyTLeaf_letterRow]

theorem polyT_betaCol :
    PolyT fun p : List Unit × ℕ × ℕ × ℕ =>
      betaColN p.1.length (unrankCol p.1.length p.2.1) p.2.2.1 p.2.2.2 := by
  have ha : PolyT fun p : (List Unit × ℕ × ℕ × ℕ) × ℕ =>
      (PolyTLeaf_decC (PolyTLeaf_code ((unrankL p.1.1.length ((p.1.1.length - 1) / 2) p.1.2.1).getD p.2 0))).partner
        (p.1.2.2.1.testBit p.2) (p.1.2.2.2.testBit p.2) :=
    PolyTLeaf_word (fun c (bc : Bool × Bool) => (PolyTLeaf_decC c).partner bc.1 bc.2)
      (H := fun p => (p.1.length - 1) / 2) PolyTLeaf_hCol
  have hb : PolyT fun p : (List Unit × ℕ × ℕ × ℕ) × ℕ =>
      if PolyTLeaf_decC (PolyTLeaf_code ((unrankL p.1.1.length ((p.1.1.length - 1) / 2) p.1.2.1).getD p.2 0))
        = CL.e then eta (p.1.2.2.1.testBit p.2) (p.1.2.2.2.testBit p.2) else 0 :=
    PolyTLeaf_word (fun c (bc : Bool × Bool) => if PolyTLeaf_decC c = CL.e then eta bc.1 bc.2 else 0)
      (H := fun p => (p.1.length - 1) / 2) PolyTLeaf_hCol
  have hP : PolyT fun p : (List Unit × ℕ × ℕ × ℕ) × ℕ => decide (2 * p.2 < p.1.1.length) :=
    decide_lt (mul (const 2) (by fun_prop)) (by fun_prop)
  have h := PolyTLeaf_cardSum (lam := fun p : List Unit × ℕ × ℕ × ℕ => p.1.length)
    (a := fun p i => (PolyTLeaf_decC (PolyTLeaf_code ((unrankL p.1.length ((p.1.length - 1) / 2) p.2.1).getD i 0))).partner
        (p.2.2.1.testBit i) (p.2.2.2.testBit i))
    (b := fun p i => if PolyTLeaf_decC (PolyTLeaf_code ((unrankL p.1.length ((p.1.length - 1) / 2) p.2.1).getD i 0))
        = CL.e then eta (p.2.2.1.testBit i) (p.2.2.2.testBit i) else 0)
    (P := fun p h => decide (2 * h < p.1.length)) PolyTLeaf_unaryLen ha hb hP
  refine h.congr fun p => ?_
  simp only [betaColN, unrankCol, PolyTLeaf_letterCol]

/-! ### `λ = lamOf T` -/

private theorem PolyTLeaf_clog_eq (m : ℕ) : Nat.clog 2 m = Nat.size (m - 1) := by
  have key : ∀ y, Nat.clog 2 m ≤ y ↔ Nat.size (m - 1) ≤ y := fun y => by
    rw [Nat.clog_le_iff_le_pow (by norm_num), Nat.size_le]
    have := Nat.one_le_two_pow (n := y)
    omega
  exact le_antisymm ((key _).2 le_rfl) ((key _).1 le_rfl)

private theorem PolyTLeaf_size_max (a b : ℕ) : Nat.size (max a b) ≤ Nat.size a + Nat.size b := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]; omega
  · rw [max_eq_left h]; omega

private theorem PolyTLeaf_size_rowMax (r : List ℕ) :
    Nat.size (r.foldr max 0) ≤ (r.flatMap Nat.bits).length := by
  induction r with
  | nil => simp
  | cons e r ih =>
    rw [List.foldr_cons, List.flatMap_cons, List.length_append, Nat.size_eq_bits_len]
    have := PolyTLeaf_size_max e (r.foldr max 0)
    omega

private theorem PolyTLeaf_size_maxTable (T : List (List ℕ)) :
    Nat.size (maxTable T) ≤ (T.flatMap fun r => r.flatMap Nat.bits).length := by
  induction T with
  | nil => simp [maxTable]
  | cons r T ih =>
    simp only [maxTable, List.map_cons, List.foldr_cons, List.flatMap_cons, List.length_append] at ih ⊢
    have := PolyTLeaf_size_max (r.foldr max 0) ((T.map fun r => r.foldr max 0).foldr max 0)
    have := PolyTLeaf_size_rowMax r
    omega

private theorem PolyTLeaf_lamOf_le (T : List (List ℕ)) :
    lamOf T ≤ (T.flatMap fun r => r.flatMap Nat.bits).length + 1 := by
  unfold lamOf
  rw [PolyTLeaf_clog_eq]
  have h1 := size_le_of_le (Nat.sub_le (maxTable T) 1)
  have h2 := PolyTLeaf_size_maxTable T
  omega

private theorem PolyTLeaf_foldrMax {α : Type} [Enc α] {l : α → List ℕ} (hl : PolyT l) :
    PolyT fun x => (l x).foldr max 0 := by
  obtain ⟨b, hb, hfb⟩ := len_bound_mem (f := fun _ (e : ℕ) => e) (by fun_prop) hl
  exact foldr_add (g := fun _ e c => max e c) hl (by fun_prop) (max' (by fun_prop) (by fun_prop))
    ⟨b, hb, fun x c e he => by
      have := hfb x e he
      rcases le_total e c with h | h
      · rw [max_eq_right h]; omega
      · rw [max_eq_left h]; omega⟩

private theorem PolyTLeaf_polyT_lamOf : PolyT lamOf := by
  have hm : PolyT maxTable := by
    unfold maxTable
    exact PolyTLeaf_foldrMax (map (f := fun _ (r : List ℕ) => r.foldr max 0)
      (PolyTLeaf_foldrMax (l := fun p : List (List ℕ) × List ℕ => p.2) (by fun_prop)) (by fun_prop))
  refine (max' (const 1) (size' (sub hm (const 1)))).congr fun T => ?_
  simp only [lamOf, PolyTLeaf_clog_eq]

private theorem PolyTLeaf_unary_lamOf {α : Type} [Enc α] {T : α → List (List ℕ)} (hT : PolyT T) :
    Unary fun x => lamOf (T x) :=
  Unary.of_le (g := fun x => ((T x).flatMap fun r => r.flatMap Nat.bits).length + 1)
    ((Unary.of_length (by fun_prop)).add (Unary.const 1)) (PolyTLeaf_polyT_lamOf.comp hT)
    fun x => PolyTLeaf_lamOf_le (T x)

/-! ### Rectangles -/

section Rect

variable {α : Type} [Enc α] {g q : α → ℕ}

private theorem PolyTLeaf_rects (hg : Unary g) : PolyT fun x => rects (g x) := by
  unfold rects
  refine flatMap (f := fun x p => (pairs (g x)).map fun p' => (p, p')) ?_ (pairs_polyT hg)
  exact map (f := fun (y : α × (ℕ × ℕ)) p' => (y.2, p')) (by fun_prop)
    (pairs_polyT (hg.comp (h := fun y : α × (ℕ × ℕ) => y.1) (by fun_prop)))

private theorem PolyTLeaf_nRect (hg : Unary g) : Unary fun x => nRect (g x) :=
  Unary.of_length (PolyTLeaf_rects hg)

private theorem PolyTLeaf_rectAt (hg : Unary g) (hq : PolyT q) : PolyT fun x => rectAt (g x) (q x) := by
  unfold rectAt
  exact getD (PolyTLeaf_rects hg) hq (const _)

private theorem PolyTLeaf_cornerN (k : ℕ) (hg : Unary g) (hq : PolyT q) :
    PolyT fun x => cornerN (g x) (q x) k := by
  have hr := PolyTLeaf_rectAt hg hq
  have hg' := hg.poly
  rcases k with _ | _ | _ | k
  · exact (add (fst (snd hr)) (mul hg' (fst (fst hr)))).congr fun x => rfl
  · exact (add (snd (snd hr)) (mul hg' (fst (fst hr)))).congr fun x => rfl
  · exact (add (fst (snd hr)) (mul hg' (snd (fst hr)))).congr fun x => rfl
  · exact (add (snd (snd hr)) (mul hg' (snd (fst hr)))).congr fun x => rfl

private theorem PolyTLeaf_cornerN_ite {o : α → Bool} (hg : Unary g) (hq : PolyT q)
    (ho : PolyT o) (k1 k2 : ℕ) :
    PolyT fun x => cornerN (g x) (q x) (if o x then k1 else k2) := by
  refine (ite' (decide_eq_true ho) (PolyTLeaf_cornerN k1 hg hq) (PolyTLeaf_cornerN k2 hg hq)).congr
    fun x => ?_
  cases o x <;> rfl

private theorem PolyTLeaf_orientN (hg : Unary g) {s : α → ℕ} (hs : PolyT s) :
    PolyT fun x => orientN (g x) (s x).testBit := by
  unfold orientN
  exact decide_le (PolyTLeaf_nRect hg).poly (mul (const 2) (length (filter
    (f := fun x i => (s x).testBit i) (by fun_prop) (range (PolyTLeaf_nRect hg)))))

private theorem PolyTLeaf_tbl {T : α → List (List ℕ)} {a b : α → ℕ} (hT : PolyT T) (ha : PolyT a)
    (hb : PolyT b) : PolyT fun x => tbl (T x) (a x) (b x) := by
  unfold tbl
  fun_prop

private theorem PolyTLeaf_d2N {T : α → List (List ℕ)} (hT : PolyT T) (hg : Unary g) (hq : PolyT q) :
    PolyT fun x => d2N (g x) (tbl (T x)) (q x) := by
  unfold d2N dcN
  exact PolyTLeaf_tbl hT (min' (PolyTLeaf_cornerN 1 hg hq) (PolyTLeaf_cornerN 2 hg hq))
    (max' (PolyTLeaf_cornerN 1 hg hq) (PolyTLeaf_cornerN 2 hg hq))

end Rect

/-! ### Amplification leaves -/

section Amp

variable {α : Type} [Enc α] {lam ℓ a b : α → ℕ}

private theorem PolyTLeaf_tauRow_ctx (hlam : Unary lam) (hℓ : PolyT ℓ) (ha : PolyT a) (hb : PolyT b) :
    PolyT fun x => tauRowN (lam x) (unrankRow (lam x) (ℓ x)) (a x) (b x) :=
  (polyT_tauRow.comp (g := fun x => (List.replicate (lam x) (), ℓ x, a x, b x))
    (prodMk hlam (prodMk hℓ (prodMk ha hb)))).congr fun x => by simp only [List.length_replicate]

private theorem PolyTLeaf_tauCol_ctx (hlam : Unary lam) (hℓ : PolyT ℓ) (ha : PolyT a) (hb : PolyT b) :
    PolyT fun x => tauColN (lam x) (unrankCol (lam x) (ℓ x)) (a x) (b x) :=
  (polyT_tauCol.comp (g := fun x => (List.replicate (lam x) (), ℓ x, a x, b x))
    (prodMk hlam (prodMk hℓ (prodMk ha hb)))).congr fun x => by simp only [List.length_replicate]

private theorem PolyTLeaf_betaRow_ctx (hlam : Unary lam) (hℓ : PolyT ℓ) (ha : PolyT a) (hb : PolyT b) :
    PolyT fun x => betaRowN (lam x) (unrankRow (lam x) (ℓ x)) (a x) (b x) :=
  (polyT_betaRow.comp (g := fun x => (List.replicate (lam x) (), ℓ x, a x, b x))
    (prodMk hlam (prodMk hℓ (prodMk ha hb)))).congr fun x => by simp only [List.length_replicate]

private theorem PolyTLeaf_betaCol_ctx (hlam : Unary lam) (hℓ : PolyT ℓ) (ha : PolyT a) (hb : PolyT b) :
    PolyT fun x => betaColN (lam x) (unrankCol (lam x) (ℓ x)) (a x) (b x) :=
  (polyT_betaCol.comp (g := fun x => (List.replicate (lam x) (), ℓ x, a x, b x))
    (prodMk hlam (prodMk hℓ (prodMk ha hb)))).congr fun x => by simp only [List.length_replicate]

private theorem PolyTLeaf_TrowN_ctx {c : α → ℕ} (hlam : Unary lam) (hℓ : PolyT ℓ) (ha : PolyT a)
    (hb : PolyT b) (hc : PolyT c) :
    PolyT fun x => TrowN (lam x) (ℓ x) (a x) (b x) (c x) :=
  (polyT_TrowN.comp (g := fun x => (List.replicate (lam x) (), ℓ x, a x, b x, c x))
    (prodMk hlam (prodMk hℓ (prodMk ha (prodMk hb hc))))).congr fun x => by
      simp only [List.length_replicate]

private theorem PolyTLeaf_TcolN_ctx {c : α → ℕ} (hlam : Unary lam) (hℓ : PolyT ℓ) (ha : PolyT a)
    (hb : PolyT b) (hc : PolyT c) :
    PolyT fun x => TcolN (lam x) (ℓ x) (a x) (b x) (c x) :=
  (polyT_TcolN.comp (g := fun x => (List.replicate (lam x) (), ℓ x, a x, b x, c x))
    (prodMk hlam (prodMk hℓ (prodMk ha (prodMk hb hc))))).congr fun x => by
      simp only [List.length_replicate]

end Amp

private abbrev PolyTLeaf_X : Type := List (List ℕ) × ℕ × List ℕ × ℕ × List ℕ

private theorem PolyTLeaf_hg : Unary fun x : PolyTLeaf_X => x.2.2.1.length :=
  Unary.of_length (w := fun x : PolyTLeaf_X => x.2.2.1) (by fun_prop)

private theorem PolyTLeaf_ho : PolyT fun x : PolyTLeaf_X => orientN x.2.2.1.length x.2.1.testBit :=
  PolyTLeaf_orientN PolyTLeaf_hg (by fun_prop)

private theorem PolyTLeaf_hlam : Unary fun x : PolyTLeaf_X => lamOf x.1 :=
  PolyTLeaf_unary_lamOf (by fun_prop)

private theorem PolyTLeaf_hcorner (k : ℕ) :
    PolyT fun x : PolyTLeaf_X => getL x.2.2.2.2 (cornerN x.2.2.1.length x.2.2.2.1 k) := by
  unfold getL
  exact getD (by fun_prop) (PolyTLeaf_cornerN k PolyTLeaf_hg (by fun_prop)) (const 0)

private theorem PolyTLeaf_hcornerO (k1 k2 : ℕ) :
    PolyT fun x : PolyTLeaf_X => getL x.2.2.2.2 (cornerN x.2.2.1.length x.2.2.2.1
      (if orientN x.2.2.1.length x.2.1.testBit then k1 else k2)) := by
  unfold getL
  exact getD (by fun_prop) (PolyTLeaf_cornerN_ite PolyTLeaf_hg (by fun_prop) PolyTLeaf_ho k1 k2) (const 0)

private theorem PolyTLeaf_hd2 : PolyT fun x : PolyTLeaf_X => d2N x.2.2.1.length (tbl x.1) x.2.2.2.1 :=
  PolyTLeaf_d2N (by fun_prop) PolyTLeaf_hg (by fun_prop)

/-- The left constraint `q` of an amplification frame at the view `w` (`T`, `s`, `pi`, `q`, `w`). -/
theorem polyT_ampL :
    PolyT fun p : List (List ℕ) × ℕ × List ℕ × ℕ × List ℕ =>
      Node.ampL p.1 p.2.1 p.2.2.1.length p.2.2.2.1 (getL p.2.2.2.2) := by
  have hℓ : PolyT fun x : PolyTLeaf_X =>
      getL x.2.2.2.2 (x.2.2.1.length * x.2.2.1.length + nRect x.2.2.1.length + x.2.2.2.1) := by
    unfold getL
    exact getD (by fun_prop) (add (add (mul PolyTLeaf_hg.poly PolyTLeaf_hg.poly)
      (PolyTLeaf_nRect PolyTLeaf_hg).poly) (by fun_prop)) (const 0)
  have ha := PolyTLeaf_hcorner 0
  have hb := PolyTLeaf_hcornerO 1 2
  have h : PolyT fun x : PolyTLeaf_X =>
      if x.2.1.testBit x.2.2.2.1 = orientN x.2.2.1.length x.2.1.testBit then
        (if orientN x.2.2.1.length x.2.1.testBit = true then
          tauRowN (lamOf x.1) (unrankRow (lamOf x.1)
            (getL x.2.2.2.2 (x.2.2.1.length * x.2.2.1.length + nRect x.2.2.1.length + x.2.2.2.1)))
            (getL x.2.2.2.2 (cornerN x.2.2.1.length x.2.2.2.1 0))
            (getL x.2.2.2.2 (cornerN x.2.2.1.length x.2.2.2.1
              (if orientN x.2.2.1.length x.2.1.testBit then 1 else 2)))
        else
          tauColN (lamOf x.1) (unrankCol (lamOf x.1)
            (getL x.2.2.2.2 (x.2.2.1.length * x.2.2.1.length + nRect x.2.2.1.length + x.2.2.2.1)))
            (getL x.2.2.2.2 (cornerN x.2.2.1.length x.2.2.2.1 0))
            (getL x.2.2.2.2 (cornerN x.2.2.1.length x.2.2.2.1
              (if orientN x.2.2.1.length x.2.1.testBit then 1 else 2))))
      else
        (if getL x.2.2.2.2 (x.2.2.1.length * x.2.2.1.length + nRect x.2.2.1.length + x.2.2.2.1) =
            getL x.2.2.2.2 (cornerN x.2.2.1.length x.2.2.2.1 0) * d2N x.2.2.1.length (tbl x.1) x.2.2.2.1 +
            getL x.2.2.2.2 (cornerN x.2.2.1.length x.2.2.2.1
              (if orientN x.2.2.1.length x.2.1.testBit then 1 else 2)) then 1 else 0) :=
    ite' (decide_eq (testBit (by fun_prop) (by fun_prop)) PolyTLeaf_ho)
      (ite' (decide_eq_true PolyTLeaf_ho) (PolyTLeaf_tauRow_ctx PolyTLeaf_hlam hℓ ha hb)
        (PolyTLeaf_tauCol_ctx PolyTLeaf_hlam hℓ ha hb))
      (ite' (decide_eq hℓ (add (mul ha PolyTLeaf_hd2) hb)) (const 1) (const 0))
  exact h.congr fun x => rfl

/-- The right constraint `q` of an amplification frame at the view `w`. -/
theorem polyT_ampR :
    PolyT fun p : List (List ℕ) × ℕ × List ℕ × ℕ × List ℕ =>
      Node.ampR p.1 p.2.1 p.2.2.1.length p.2.2.2.1 (getL p.2.2.2.2) := by
  have hℓ : PolyT fun x : PolyTLeaf_X => getL x.2.2.2.2 (x.2.2.1.length * x.2.2.1.length + x.2.2.2.1) := by
    unfold getL
    exact getD (by fun_prop) (add (mul PolyTLeaf_hg.poly PolyTLeaf_hg.poly) (by fun_prop)) (const 0)
  have ha := PolyTLeaf_hcornerO 2 1
  have hb := PolyTLeaf_hcorner 3
  have hdiv : PolyT fun x : PolyTLeaf_X =>
      getL x.2.2.2.2 (x.2.2.1.length * x.2.2.1.length + x.2.2.2.1) / d2N x.2.2.1.length (tbl x.1) x.2.2.2.1 :=
    div hℓ PolyTLeaf_hd2
  have hmod : PolyT fun x : PolyTLeaf_X =>
      getL x.2.2.2.2 (x.2.2.1.length * x.2.2.1.length + x.2.2.2.1) % d2N x.2.2.1.length (tbl x.1) x.2.2.2.1 :=
    mod hℓ PolyTLeaf_hd2
  have h : PolyT fun x : PolyTLeaf_X =>
      if x.2.1.testBit x.2.2.2.1 = orientN x.2.2.1.length x.2.1.testBit then
        (if orientN x.2.2.1.length x.2.1.testBit = true then
          betaRowN (lamOf x.1) (unrankRow (lamOf x.1)
            (getL x.2.2.2.2 (x.2.2.1.length * x.2.2.1.length + x.2.2.2.1)))
            (getL x.2.2.2.2 (cornerN x.2.2.1.length x.2.2.2.1
              (if orientN x.2.2.1.length x.2.1.testBit then 2 else 1)))
            (getL x.2.2.2.2 (cornerN x.2.2.1.length x.2.2.2.1 3))
        else
          betaColN (lamOf x.1) (unrankCol (lamOf x.1)
            (getL x.2.2.2.2 (x.2.2.1.length * x.2.2.1.length + x.2.2.2.1)))
            (getL x.2.2.2.2 (cornerN x.2.2.1.length x.2.2.2.1
              (if orientN x.2.2.1.length x.2.1.testBit then 2 else 1)))
            (getL x.2.2.2.2 (cornerN x.2.2.1.length x.2.2.2.1 3)))
      else
        (if orientN x.2.2.1.length x.2.1.testBit = true then
          TcolN (lamOf x.1)
            (getL x.2.2.2.2 (x.2.2.1.length * x.2.2.1.length + x.2.2.2.1) / d2N x.2.2.1.length (tbl x.1) x.2.2.2.1)
            (getL x.2.2.2.2 (x.2.2.1.length * x.2.2.1.length + x.2.2.2.1) % d2N x.2.2.1.length (tbl x.1) x.2.2.2.1)
            (getL x.2.2.2.2 (cornerN x.2.2.1.length x.2.2.2.1
              (if orientN x.2.2.1.length x.2.1.testBit then 2 else 1)))
            (getL x.2.2.2.2 (cornerN x.2.2.1.length x.2.2.2.1 3))
        else
          TrowN (lamOf x.1)
            (getL x.2.2.2.2 (x.2.2.1.length * x.2.2.1.length + x.2.2.2.1) / d2N x.2.2.1.length (tbl x.1) x.2.2.2.1)
            (getL x.2.2.2.2 (cornerN x.2.2.1.length x.2.2.2.1
              (if orientN x.2.2.1.length x.2.1.testBit then 2 else 1)))
            (getL x.2.2.2.2 (x.2.2.1.length * x.2.2.1.length + x.2.2.2.1) % d2N x.2.2.1.length (tbl x.1) x.2.2.2.1)
            (getL x.2.2.2.2 (cornerN x.2.2.1.length x.2.2.2.1 3))) :=
    ite' (decide_eq (testBit (by fun_prop) (by fun_prop)) PolyTLeaf_ho)
      (ite' (decide_eq_true PolyTLeaf_ho) (PolyTLeaf_betaRow_ctx PolyTLeaf_hlam hℓ ha hb)
        (PolyTLeaf_betaCol_ctx PolyTLeaf_hlam hℓ ha hb))
      (ite' (decide_eq_true PolyTLeaf_ho) (PolyTLeaf_TcolN_ctx PolyTLeaf_hlam hdiv hmod ha hb)
        (PolyTLeaf_TrowN_ctx PolyTLeaf_hlam hdiv ha hmod hb))
  exact h.congr fun x => rfl

/-! ### Read-twice leaves -/

/-- `linkedN` with the inner quantifier bounded by the number of clauses. -/
private def PolyTLeaf_linkedB (sc : List (List ℕ)) (c b : ℕ) : List ℕ :=
  (scopeL sc (min c b)).filter fun v => decide (v ∈ scopeL sc (max c b)) &&
    (List.range (min (max c b) sc.length)).all fun c'' =>
      !(decide (min c b < c'')) || !(decide (v ∈ scopeL sc c''))

private theorem PolyTLeaf_linkedN_eq (sc : List (List ℕ)) (c b : ℕ) :
    linkedN sc c b = PolyTLeaf_linkedB sc c b := by
  unfold linkedN linked PolyTLeaf_linkedB
  congr 1
  funext v
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
  refine and_congr_right fun _ => ⟨fun h c'' hc => ?_, fun h c'' hc hlt => ?_⟩
  · by_cases hl : c'' ≤ min c b
    · exact Or.inl hl
    · exact Or.inr (h c'' (lt_of_lt_of_le hc (min_le_left _ _)) (by omega))
  · by_cases hs : c'' < sc.length
    · rcases h c'' (lt_min hc hs) with h1 | h1
      · omega
      · exact h1
    · simp [scopeL, List.getElem?_eq_none (not_lt.1 hs)]

/-- `rtAgree` as a Boolean function with bounded loops. -/
private def PolyTLeaf_agreeB (sc : List (List ℕ)) (c : ℕ) (w : List ℕ) (y : ℕ) : Bool :=
  (List.range sc.length).all fun b => decide (b = c) ||
    (List.range (PolyTLeaf_linkedB sc c b).length).all fun i =>
      ((w.getD b 0).testBit i == y.testBit ((scopeL sc c).idxOf ((PolyTLeaf_linkedB sc c b).getD i 0)))

private theorem PolyTLeaf_agree_eq (sc : List (List ℕ)) (c : ℕ) (w : List ℕ) (y : ℕ) :
    rtAgree sc c (getL w) y ↔ PolyTLeaf_agreeB sc c w y = true := by
  simp only [rtAgree, PolyTLeaf_agreeB, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    decide_eq_true_eq, beq_iff_eq, getL, PolyTLeaf_linkedN_eq]
  refine ⟨fun h b hb => ?_, fun h b hb hbc => ?_⟩
  · by_cases hbc : b = c
    · exact Or.inl hbc
    · exact Or.inr (h b hb hbc)
  · exact (h b hb).resolve_left hbc

section RT

variable {β : Type} [Enc β]

private theorem PolyTLeaf_scopeL {sc : β → List (List ℕ)} {c : β → ℕ} (hsc : PolyT sc) (hc : PolyT c) :
    PolyT fun x => scopeL (sc x) (c x) := by
  unfold scopeL
  exact getD hsc hc (const [])

private theorem PolyTLeaf_linkedB_polyT {sc : β → List (List ℕ)} {c b : β → ℕ} (hsc : PolyT sc)
    (hc : PolyT c) (hb : PolyT b) : PolyT fun x => PolyTLeaf_linkedB (sc x) (c x) (b x) := by
  unfold PolyTLeaf_linkedB
  have hsc' : PolyT fun y : β × ℕ => sc y.1 := hsc.comp (by fun_prop)
  have hc' : PolyT fun y : β × ℕ => c y.1 := hc.comp (by fun_prop)
  have hb' : PolyT fun y : β × ℕ => b y.1 := hb.comp (by fun_prop)
  refine filter (f := fun x v => decide (v ∈ scopeL (sc x) (max (c x) (b x))) &&
    (List.range (min (max (c x) (b x)) (sc x).length)).all fun c'' =>
      !(decide (min (c x) (b x) < c'')) || !(decide (v ∈ scopeL (sc x) c''))) ?_
    (PolyTLeaf_scopeL hsc (min' hc hb))
  refine and' (decide_mem (by fun_prop) (PolyTLeaf_scopeL hsc' (max' hc' hb'))) ?_
  have hsc'' : PolyT fun z : (β × ℕ) × ℕ => sc z.1.1 := hsc'.comp (by fun_prop)
  refine all (f := fun (y : β × ℕ) c'' => !(decide (min (c y.1) (b y.1) < c'')) ||
      !(decide (y.2 ∈ scopeL (sc y.1) c''))) ?_
    (range (Unary.of_le (Unary.of_length hsc') (min' (max' hc' hb') (length hsc'))
      fun _ => min_le_right _ _))
  exact or' (not' (decide_lt (min' (hc'.comp (by fun_prop)) (hb'.comp (by fun_prop))) (by fun_prop)))
    (not' (decide_mem (by fun_prop) (PolyTLeaf_scopeL hsc'' (by fun_prop))))

end RT

private theorem PolyTLeaf_scopes : PolyT fun G : RCNF => G.scopes := by
  unfold RCNF.scopes
  exact map (f := fun _ (cl : List (ℕ × Bool)) => (cl.map Prod.fst).dedup)
    (dedup (map (f := fun _ (l : ℕ × Bool) => l.1) (by fun_prop) (by fun_prop))) (by fun_prop)

/-- The value of the scope assignment `y` of clause `c` at the view `w`. -/
theorem polyT_rtLeaf : PolyT fun p : RCNF × ℕ × List ℕ × ℕ => Node.rtLeaf p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  have hsc : PolyT fun p : RCNF × ℕ × List ℕ × ℕ => p.1.scopes := PolyTLeaf_scopes.comp (by fun_prop)
  have hagree : PolyT fun p : RCNF × ℕ × List ℕ × ℕ =>
      PolyTLeaf_agreeB p.1.scopes p.2.1 p.2.2.1 p.2.2.2 := by
    unfold PolyTLeaf_agreeB
    have hsc1 : PolyT fun y : (RCNF × ℕ × List ℕ × ℕ) × ℕ => y.1.1.scopes := hsc.comp (by fun_prop)
    have hL : PolyT fun y : (RCNF × ℕ × List ℕ × ℕ) × ℕ =>
        PolyTLeaf_linkedB y.1.1.scopes y.1.2.1 y.2 :=
      PolyTLeaf_linkedB_polyT hsc1 (by fun_prop) (by fun_prop)
    have hsc2 : PolyT fun z : ((RCNF × ℕ × List ℕ × ℕ) × ℕ) × ℕ => z.1.1.1.scopes := hsc1.comp (by fun_prop)
    have hL2 : PolyT fun z : ((RCNF × ℕ × List ℕ × ℕ) × ℕ) × ℕ =>
        PolyTLeaf_linkedB z.1.1.1.scopes z.1.1.2.1 z.1.2 := hL.comp (by fun_prop)
    have hin : PolyT fun y : (RCNF × ℕ × List ℕ × ℕ) × ℕ => decide (y.2 = y.1.2.1) ||
        (List.range (PolyTLeaf_linkedB y.1.1.scopes y.1.2.1 y.2).length).all fun i =>
          ((y.1.2.2.1.getD y.2 0).testBit i ==
            y.1.2.2.2.testBit ((scopeL y.1.1.scopes y.1.2.1).idxOf
              ((PolyTLeaf_linkedB y.1.1.scopes y.1.2.1 y.2).getD i 0))) := by
      have hz : PolyT fun z : ((RCNF × ℕ × List ℕ × ℕ) × ℕ) × ℕ =>
          ((z.1.1.2.2.1.getD z.1.2 0).testBit z.2 ==
            z.1.1.2.2.2.testBit ((scopeL z.1.1.1.scopes z.1.1.2.1).idxOf
              ((PolyTLeaf_linkedB z.1.1.1.scopes z.1.1.2.1 z.1.2).getD z.2 0))) :=
        beq' (testBit (by fun_prop) (by fun_prop)) (testBit (by fun_prop)
          (idxOf (getD hL2 (by fun_prop) (const 0)) (PolyTLeaf_scopeL hsc2 (by fun_prop))))
      exact or' (decide_eq (by fun_prop) (by fun_prop))
        (all (l := fun y : (RCNF × ℕ × List ℕ × ℕ) × ℕ =>
          List.range (PolyTLeaf_linkedB y.1.1.scopes y.1.2.1 y.2).length) hz (range (Unary.of_length hL)))
    exact all (l := fun p : RCNF × ℕ × List ℕ × ℕ => List.range p.1.scopes.length) hin
      (range (Unary.of_length hsc))
  have hclause : PolyT fun p : RCNF × ℕ × List ℕ × ℕ =>
      RCNF.clauseVal (p.1.getD p.2.1 []) (scopeL p.1.scopes p.2.1) p.2.2.2 := by
    unfold RCNF.clauseVal
    have hs : PolyT fun y : (RCNF × ℕ × List ℕ × ℕ) × (ℕ × Bool) => scopeL y.1.1.scopes y.1.2.1 :=
      PolyTLeaf_scopeL (hsc.comp (by fun_prop)) (by fun_prop)
    exact any (f := fun (p : RCNF × ℕ × List ℕ × ℕ) (l : ℕ × Bool) => p.2.2.2.testBit ((scopeL p.1.scopes p.2.1).idxOf l.1) == l.2)
      (beq' (testBit (by fun_prop) (idxOf (by fun_prop) hs)) (by fun_prop)) (by fun_prop)
  refine (ite' (decide_eq_true (and' hagree hclause)) (const (1 : ℤ)) (const 0)).congr fun p => ?_
  simp only [Node.rtLeaf, PolyTLeaf_agree_eq, Bool.and_eq_true]

end RingCSP.Alg
