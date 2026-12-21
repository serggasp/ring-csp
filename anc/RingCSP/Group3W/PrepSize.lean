module

public import RingCSP.Group3W.WMachDefs

@[expose] public section

namespace RingCSP.Group3W

open Groundwork RingCSPSpecGroup3 RingCSPSpecUniform

private def PrepSize_ell (a : ℕ) : ℕ := 2 * a.size + 1

private theorem PrepSize_encNats_len (l : List ℕ) : (encNats l).length = (l.map PrepSize_ell).sum := by
  simp [encNats, List.length_flatMap, encNat, Nat.size_eq_bits_len]
  induction l with
  | nil => simp
  | cons a l ih => simp [PrepSize_ell]; omega

private theorem PrepSize_len_le {α} (l : List α) (g : α → ℕ) (h : ∀ a ∈ l, 1 ≤ g a) :
    l.length ≤ (l.map g).sum := by
  have := List.sum_le_sum (f := fun _ => 1) h
  simpa using this

private theorem PrepSize_ell_pos (a : ℕ) : 1 ≤ PrepSize_ell a := by simp [PrepSize_ell]

private theorem PrepSize_size_le_self (a : ℕ) : a.size ≤ a :=
  Nat.size_le.mpr (Nat.lt_two_pow_self)

private theorem PrepSize_size_mul (a b : ℕ) : (a * b).size ≤ a.size + b.size := by
  rw [Nat.size_le, pow_add]
  exact Nat.mul_lt_mul'' (Nat.lt_size_self a) (Nat.lt_size_self b)

private theorem PrepSize_filter_sum {α} (l : List α) (p : α → Bool) (f : α → ℕ) :
    ((l.filter p).map f).sum ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.filter_cons]; split <;> simp <;> omega

private theorem PrepSize_kap (C : List WCon) :
    (kapOf C).natAbs.size ≤ (C.map fun c => (c.2.map fun z => z.natAbs.size).sum).sum + 1 := by
  induction C with
  | nil => simp [kapOf]
  | cons c C ih =>
    have hg : (c.2.getD 0 0).natAbs.size ≤ (c.2.map fun z => z.natAbs.size).sum := by
      cases c.2 <;> simp
    unfold kapOf at ih ⊢
    simp only [List.filter_cons]
    split
    · simp only [List.map_cons, List.prod_cons, Int.natAbs_mul, List.sum_cons]
      have := PrepSize_size_mul (c.2.getD 0 0).natAbs
        ((List.map (fun c : WCon => c.2.getD 0 0) (List.filter (fun c : WCon => c.1.isEmpty) C)).prod.natAbs)
      omega
    · simp only [List.map_cons, List.sum_cons]; omega

private theorem PrepSize_wEnc (s : List ℕ) (t : List ℤ) (m : ℕ) (hs : ∀ x ∈ s, x ≤ m) :
    size (wEnc s t) + 1 ≤ ((tabNats t).map PrepSize_ell).sum * (m + 3) + s.length * (m + 3) + 2 := by
  have hh : (s.head?.getD 0).size ≤ m := by
    cases s with
    | nil => simp
    | cons a s => simp; exact (PrepSize_size_le_self a).trans (hs a (by simp))
  have h2 : (List.map Nat.size s).sum ≤ (s.map fun _ => m).sum :=
    List.sum_le_sum fun x hx => (PrepSize_size_le_self x).trans (hs x hx)
  simp at h2
  simp [size, wEnc, Function.comp_def, PrepSize_encNats_len]
  have := Nat.mul_le_mul_left ((List.map PrepSize_ell (tabNats t)).sum) (show (s.head?.getD 0).size + 3 ≤ m + 3 by omega)
  nlinarith

private theorem PrepSize_tab (t : List ℤ) : ((tabNats t).map PrepSize_ell).sum =
    (t.map fun z => PrepSize_ell (if z < 0 then 1 else 0)).sum + (t.map fun z => PrepSize_ell z.natAbs).sum := by
  induction t with
  | nil => simp [tabNats]
  | cons z t ih => simp_all [tabNats]; omega

private theorem PrepSize_size_list {α} [HasSize α] (l : List α) : size l = (l.map fun x => size x + 1).sum + 1 := rfl

private theorem PrepSize_ell_sgn (z : ℤ) : PrepSize_ell (if z < 0 then 1 else 0) ≤ 3 := by
  split <;> simp [PrepSize_ell]

theorem prep_size : ∃ c e : ℕ, ∀ I : WInst, I.WellFormed →
    I.n + I.F.length + I.totalWidth + size I.F + size (ctOf I.n (toWT I).2.2) ≤
      c * ((encNats I.nats).length + 1) ^ e := by
  refine ⟨100, 2, fun I hwf => ?_⟩
  obtain ⟨_, hC⟩ := hwf
  set L := (encNats I.nats).length with hLdef
  set Fc := (I.F.map fun cl => PrepSize_ell cl.length).sum
  set Fl := (I.F.map fun cl =>
    (cl.map fun x => PrepSize_ell (2 * x.1 + if x.2 then 1 else 0)).sum).sum
  set Cn := (I.C.map fun c => PrepSize_ell c.scope.length).sum
  set Cs := (I.C.map fun c => (c.scope.map PrepSize_ell).sum).sum
  set Cg := (I.C.map fun c => (c.table.map fun z => PrepSize_ell (if z < 0 then 1 else 0)).sum).sum
  set Ca := (I.C.map fun c => (c.table.map fun z => PrepSize_ell z.natAbs).sum).sum
  have hL : I.n + Fc + Fl + Cn + Cs + Cg + Ca ≤ L := by
    rw [hLdef, PrepSize_encNats_len]
    simp [WInst.nats, List.map_flatten, List.sum_flatten, List.map_map, Function.comp_def, Fc, Fl,
      Cn, Cs, Cg, Ca]
    have : PrepSize_ell 1 = 3 := by simp [PrepSize_ell]
    rw [this]; omega
  have hFlen : I.F.length ≤ Fc := PrepSize_len_le _ _ fun _ _ => PrepSize_ell_pos _
  have hCl : I.C.length ≤ Cn := PrepSize_len_le _ _ fun _ _ => PrepSize_ell_pos _
  have hTW : I.totalWidth ≤ Cs :=
    List.sum_le_sum fun c _ => PrepSize_len_le _ _ fun _ _ => PrepSize_ell_pos _
  have hSF : size I.F ≤ 4 * Fl + 2 * Fc + 1 := by
    have h1 : (I.F.map fun cl => (cl.map fun i => i.1.size).sum).sum ≤ Fl :=
      List.sum_le_sum fun cl _ => List.sum_le_sum fun x _ => by
        have := Nat.size_le_size (show x.1 ≤ 2 * x.1 + (if x.2 then 1 else 0) by omega)
        simp only [PrepSize_ell]; omega
    have h2 : (I.F.map List.length).sum ≤ Fl :=
      List.sum_le_sum fun cl _ => PrepSize_len_le _ _ fun _ _ => PrepSize_ell_pos _
    simp [size]
    omega
  have hCt : size (ctOf I.n (toWT I).2.2) ≤ (I.n + 3) * (Cs + Cg + Ca + Cn) + I.n * (9 * I.n + 29)
      + (2 * Ca + 9) * (I.n + 3) + 3 := by
    show size (ctOf I.n (I.C.map fun c => (c.scope, c.table))) ≤ _
    rw [ctOf, PrepSize_size_list]
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil]
    set C' : List WCon := I.C.map fun c => (c.scope, c.table)
    have hA : (List.map (fun x => size x + 1)
        (List.map (fun c => wEnc c.1 c.2) (List.filter (fun c => !c.1.isEmpty) C'))).sum ≤
        (I.n + 3) * (Cs + Cg + Ca + Cn) := by
      rw [List.map_map]
      refine (PrepSize_filter_sum _ _ _).trans ?_
      simp only [C', List.map_map, Function.comp_def, Cs, Cg, Ca, Cn, ← List.sum_map_add,
        ← List.sum_map_mul_left]
      refine List.sum_le_sum fun c hc => ?_
      have := PrepSize_wEnc c.scope c.table I.n fun x hx => ((hC c hc).1 x hx).le
      rw [PrepSize_tab] at this
      have h1 : c.scope.length ≤ (c.scope.map PrepSize_ell).sum :=
        PrepSize_len_le _ _ fun _ _ => PrepSize_ell_pos _
      have h2 := PrepSize_ell_pos c.scope.length
      nlinarith
    have hB : (List.map (fun x => size x + 1)
        (List.map (fun x => wEnc [x] [1, 1]) (List.range I.n))).sum ≤ I.n * (9 * I.n + 29) := by
      rw [List.map_map]
      have : ∀ x ∈ List.range I.n, (fun x => size x + 1) (wEnc [x] [1, 1]) ≤ 9 * I.n + 29 := by
        intro x hx
        have := PrepSize_wEnc [x] [1, 1] I.n (by simp at hx ⊢; omega)
        have h8 : ((tabNats [1, 1]).map PrepSize_ell).sum = 8 := by decide
        simp only [h8, List.length_singleton] at this
        simp only; omega
      have := List.sum_le_sum (f := (fun x => size x + 1) ∘ fun x => wEnc [x] [1, 1])
        (g := fun _ => 9 * I.n + 29) this
      simpa [mul_comm] using this
    have hK : size (wEnc [I.n] [kapOf C', 0]) + 1 ≤ (2 * Ca + 9) * (I.n + 3) + 2 := by
      have := PrepSize_wEnc [I.n] [kapOf C', 0] I.n (by simp)
      have hk := PrepSize_kap C'
      have hk2 : (C'.map fun c => (c.2.map fun z => z.natAbs.size).sum).sum ≤ Ca := by
        simp only [C', List.map_map, Function.comp_def, Ca]
        exact List.sum_le_sum fun c _ => List.sum_le_sum fun z _ => by simp [PrepSize_ell]; omega
      have hs := PrepSize_ell_sgn (kapOf C')
      simp only [PrepSize_tab, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        List.length_cons, List.length_nil] at this
      have h0 : PrepSize_ell (if (0 : ℤ) < 0 then 1 else 0) = 1 := by simp [PrepSize_ell]
      have h0' : PrepSize_ell (0 : ℤ).natAbs = 1 := by simp [PrepSize_ell]
      have hka : PrepSize_ell (kapOf C').natAbs ≤ 2 * Ca + 3 := by
        simp only [PrepSize_ell]; omega
      rw [h0, h0'] at this
      have := Nat.mul_le_mul_right (I.n + 3) (show PrepSize_ell (if kapOf C' < 0 then 1 else 0) + (1 + 0) +
        (PrepSize_ell (kapOf C').natAbs + (1 + 0)) + (0 + 1) ≤ 2 * Ca + 9 by omega)
      nlinarith
    omega
  nlinarith

end RingCSP.Group3W
