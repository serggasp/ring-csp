module

public import RingCSP.Unif.UPDefs
public import RingCSP.Unif.UPTabDefs
public import ToTuring.Lib.Nat2
public import ToTuring.Lib.List2
public import ToTuring.Lib.List3
public import ToTuring.Lib.Unary
public import ToTuring.Lib.Int
public import RingCSP.Rcsp.PartHRU
public import RingCSP.Unif.PcUParts
public import RingCSP.Unif.UPTabParts

@[expose] public section

namespace RingCSP.Unif

open RingCSP.Rcsp RingCSP.Rcsp.Pc Groundwork Groundwork.PolyT

/-! ### The weight bound `Q` is unary -/

private def UPTabPolyPT_Q (cQ : ℕ) (p : List Unit × ℕ) : ℕ := QQ cQ p.1 (min p.2 p.1.length)

private theorem UPTabPolyPT_Q_le (cQ : ℕ) (p : List Unit × ℕ) :
    UPTabPolyPT_Q cQ p ≤ cQ * (Nat.log 2 p.1.length + 1) ^ 2 := min_le_right _ _

private theorem UPTabPolyPT_Q_le' (cQ : ℕ) (p : List Unit × ℕ) :
    UPTabPolyPT_Q cQ p ≤ cQ * ((p.1.length + 1) * (p.1.length + 1)) := by
  refine (UPTabPolyPT_Q_le cQ p).trans ?_
  have := Nat.log_le_self 2 p.1.length
  rw [sq]
  gcongr

private theorem UPTabPolyPT_Q_unary (cQ : ℕ) : Unary (UPTabPolyPT_Q cQ) := by
  have hL : Unary fun p : List Unit × ℕ => p.1.length + 1 :=
    Unary.add (Unary.of_length (by fun_prop)) (Unary.const 1)
  refine Unary.of_le (g := fun p => cQ * ((p.1.length + 1) * (p.1.length + 1)))
    (Unary.mul (Unary.const _) (Unary.mul hL hL)) ?_ (UPTabPolyPT_Q_le' cQ)
  have : PolyT fun p : List Unit × ℕ => min (cQ * (min p.2 p.1.length + 1) ^ 2)
      (cQ * (Nat.log2 p.1.length + 1) ^ 2) := by fun_prop
  refine this.congr fun p => ?_
  simp only [UPTabPolyPT_Q, QQ, Nat.log2_eq_log_two]

/-! ### The rows of the dynamic program (as in `UPTabParts`) -/

private theorem UPTabPolyPT_fuel_succ (k : ℕ) :
    ∀ f n, n ≤ f → partsAux (f + 1) n k = partsAux f n k := by
  intro f
  induction f generalizing k with
  | zero => intro n hn; obtain rfl : n = 0 := by omega
            simp [partsAux]
  | succ f ih =>
    intro n hn
    rw [partsAux, partsAux]
    split_ifs with h0
    · rfl
    · refine List.flatMap_congr fun i hi => ?_
      rw [ih]
      omega

private theorem UPTabPolyPT_fuel (k : ℕ) :
    ∀ f n, n ≤ f → partsAux f n k = partsAux n n k := by
  intro f
  induction f with
  | zero => intro n hn; obtain rfl : n = 0 := by omega
            rfl
  | succ f ih =>
    intro n hn
    rcases Nat.eq_or_lt_of_le hn with h | h
    · subst h; rfl
    · rw [UPTabPolyPT_fuel_succ k f n (by omega), ih n (by omega)]

private def UPTabPolyPT_row (Q j : ℕ) : PartT := (List.range (Q + 1)).map fun k => partsAux j j k

private theorem UPTabPolyPT_ptRow (Q : ℕ) (rows : List PartT) (n : ℕ) (hn : n ≤ Q)
    (h : ∀ j < n, rows.getD j [] = UPTabPolyPT_row Q j) :
    ptRow rows Q n = UPTabPolyPT_row Q n := by
  unfold ptRow UPTabPolyPT_row
  refine List.map_congr_left fun k hk => ?_
  rcases n with _ | n
  · simp [partsAux]
  · simp only [Nat.add_one_ne_zero, ite_false, partsAux]
    refine List.flatMap_congr fun i hi => ?_
    rw [List.mem_range] at hi
    rw [h _ (by omega), UPTabPolyPT_row, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range (by omega)]
    simp only [Option.map_some, Option.getD_some]
    rw [UPTabPolyPT_fuel (i + 1) n (n + 1 - (i + 1)) (by omega)]

private theorem UPTabPolyPT_rows (Q : ℕ) : ∀ m ≤ Q + 1,
    (List.range m).foldl (fun rows n => rows ++ [ptRow rows Q n]) []
      = (List.range m).map (UPTabPolyPT_row Q) := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro hm
    rw [List.range_succ, List.foldl_append, ih (by omega)]
    simp only [List.foldl_cons, List.foldl_nil, List.map_append, List.map_cons, List.map_nil]
    congr 2
    refine UPTabPolyPT_ptRow Q _ m (by omega) fun j hj => ?_
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]
    rfl

/-! ### Sizes -/

private theorem UPTabPolyPT_mem (f : ℕ) : ∀ n k, ∀ l ∈ partsAux f n k, l.sum = n ∧ ∀ i ∈ l, 0 < i := by
  induction f with
  | zero =>
    intro n k l hl
    simp only [partsAux] at hl
    split_ifs at hl with h
    · simp at hl; subst hl; simp [h]
    · simp at hl
  | succ f ih =>
    intro n k l hl
    simp only [partsAux] at hl
    split_ifs at hl with h
    · simp at hl; subst hl; simp [h]
    · simp only [List.mem_flatMap, List.mem_range, List.mem_map] at hl
      obtain ⟨i, hi, l', hl', rfl⟩ := hl
      obtain ⟨h1, h2⟩ := ih _ _ l' hl'
      refine ⟨?_, ?_⟩
      · simp only [List.sum_cons, h1]; omega
      · intro a ha
        simp only [List.mem_cons] at ha
        rcases ha with rfl | ha
        · omega
        · exact h2 a ha

private theorem UPTabPolyPT_flat_le {γ : Type} (g : ℕ → List γ) (m d : ℕ) :
    ((List.range m).flatMap g).length ≤ ((List.range (m + d)).flatMap g).length := by
  rw [List.range_add, List.flatMap_append, List.length_append]
  omega

private theorem UPTabPolyPT_length_aux (j k : ℕ) : (partsAux j j k).length ≤ pcount j := by
  rw [← length_partsL]
  unfold partsL
  rcases j with _ | j
  · simp [partsAux]
  · rw [partsAux, partsAux]
    simp only [Nat.add_one_ne_zero, ite_false, min_self]
    have h := UPTabPolyPT_flat_le (fun i => (partsAux j (j + 1 - (i + 1)) (i + 1)).map
      fun l => (i + 1) :: l) (min (j + 1) k) (j + 1 - min (j + 1) k)
    rwa [show min (j + 1) k + (j + 1 - min (j + 1) k) = j + 1 by omega] at h

private theorem UPTabPolyPT_len_list {α : Type} [Enc α] (l : List α) (B : ℕ)
    (h : ∀ a ∈ l, len a ≤ B) : len l ≤ l.length * (B + 2) + 2 := by
  rw [len_list]
  have := List.sum_le_length_nsmul (l.map fun a => len a + 2) (B + 2) (by
    intro y hy
    simp only [List.mem_map] at hy
    obtain ⟨a, ha, rfl⟩ := hy
    have := h a ha
    omega)
  simp only [List.length_map, smul_eq_mul] at this
  omega

private theorem UPTabPolyPT_len_part {l : List ℕ} {j : ℕ} (h1 : l.sum = j) (h2 : ∀ i ∈ l, 0 < i) :
    len l ≤ j * (3 * j + 4) + 2 := by
  have hl : l.length ≤ j := h1 ▸ List.length_le_sum_of_one_le l h2
  refine (UPTabPolyPT_len_list l (3 * j + 2) fun a ha => ?_).trans ?_
  · rw [len_nat]
    have : a ≤ j := h1 ▸ List.le_sum_of_mem ha
    have : Nat.size a ≤ a := Nat.size_le.2 Nat.lt_two_pow_self
    omega
  · rw [show 3 * j + 2 + 2 = 3 * j + 4 by omega]
    have := Nat.mul_le_mul_right (3 * j + 4) hl
    omega

/-- The bound on the rows, in terms of `Q` and a bound `P` on the partition counts. -/
private def UPTabPolyPT_F (Q P : ℕ) : ℕ :=
  (Q + 1) * ((Q + 1) * (P * (Q * (3 * Q + 4) + 2 + 2) + 2 + 2) + 2 + 2) + 2

private theorem UPTabPolyPT_rows_len (Q P m : ℕ) (hm : m ≤ Q + 1) (hP : ∀ j ≤ Q, pcount j ≤ P) :
    len ((List.range m).map (UPTabPolyPT_row Q)) ≤ UPTabPolyPT_F Q P := by
  unfold UPTabPolyPT_F
  refine (UPTabPolyPT_len_list _ ((Q + 1) * (P * (Q * (3 * Q + 4) + 2 + 2) + 2 + 2) + 2)
    fun r hr => ?_).trans ?_
  rotate_left
  · simp only [List.length_map, List.length_range]
    gcongr
  simp only [List.mem_map, List.mem_range] at hr
  obtain ⟨j, hj, rfl⟩ := hr
  refine (UPTabPolyPT_len_list _ (P * (Q * (3 * Q + 4) + 2 + 2) + 2) fun e he => ?_).trans ?_
  rotate_left
  · simp [UPTabPolyPT_row]
  simp only [UPTabPolyPT_row, List.mem_map, List.mem_range] at he
  obtain ⟨k, hk, rfl⟩ := he
  refine (UPTabPolyPT_len_list _ (Q * (3 * Q + 4) + 2) fun l hl => ?_).trans ?_
  · obtain ⟨h1, h2⟩ := UPTabPolyPT_mem j j k l hl
    refine (UPTabPolyPT_len_part h1 h2).trans ?_
    have : j ≤ Q := by omega
    gcongr
  · have := (UPTabPolyPT_length_aux j k).trans (hP j (by omega))
    gcongr

/-! ### Hardy–Ramanujan: the partition counts are polynomial in the pad -/

private theorem UPTabPolyPT_pcount (cQ n j : ℕ) (hj : j ≤ cQ * (Nat.log 2 n + 1) ^ 2) :
    pcount j ≤ (2 * (n + 1)) ^ (8 * (cQ + 1)) := by
  set s := Nat.log 2 n + 1 with hs
  have h2s : 2 ^ s ≤ 2 * (n + 1) := by
    rw [hs, pow_succ]
    rcases n with _ | n
    · simp
    · have := Nat.pow_log_le_self 2 (show n + 1 ≠ 0 by omega); omega
  refine le_trans ?_ (Nat.pow_le_pow_left h2s _)
  rw [← pow_mul]
  rcases Nat.eq_zero_or_pos (pcount j) with h0 | h0
  · rw [h0]; exact Nat.zero_le _
  have hR : (pcount j : ℝ) ≤ (2 : ℝ) ^ (s * (8 * (cQ + 1))) := by
    have hp : (0 : ℝ) < pcount j := by exact_mod_cast h0
    rw [← Real.log_le_log_iff hp (by positivity), Real.log_pow]
    refine (hr_upper j).trans ?_
    have hjR : (j : ℝ) ≤ cQ * (s : ℝ) ^ 2 := by exact_mod_cast hj
    have hsq : Real.sqrt (2 * j / 3) ≤ (cQ + 1) * s := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      have : (cQ : ℝ) ≤ (cQ + 1) ^ 2 := by nlinarith
      have hj0 : (0 : ℝ) ≤ j := by positivity
      nlinarith [sq_nonneg (s : ℝ)]
    have hl2 := Real.log_two_gt_d9
    have hpi := Real.pi_le_four
    have hs0 : (0 : ℝ) ≤ s := by positivity
    have hq0 : (0 : ℝ) ≤ (cQ + 1) * s := by positivity
    push_cast
    calc Real.pi * Real.sqrt (2 * j / 3) ≤ 4 * ((cQ + 1) * s) :=
          mul_le_mul hpi hsq (Real.sqrt_nonneg _) (by norm_num)
      _ ≤ (s * (8 * (cQ + 1))) * Real.log 2 := by nlinarith
  exact_mod_cast hR

/-! ### Polynomial time -/

private theorem UPTabPolyPT_ptRow_polyT {β : Type} [Enc β] {rows : β → List PartT} {Q n : β → ℕ}
    (hr : PolyT rows) (hQ : Unary Q) (hn : PolyT n) :
    PolyT fun y => ptRow (rows y) (Q y) (n y) := by
  have hR : PolyT fun y => List.range (Q y + 1) := PolyT.range (Unary.add hQ (Unary.const 1))
  have hm : Unary fun q : β × ℕ => min (min (n q.1) q.2) (List.range (Q q.1 + 1)).length :=
    unary_min_length (by fun_prop) (PolyT.comp (f := fun y => List.range (Q y + 1)) (g := fun q : β × ℕ => q.1) hR PolyT.id'.fst)
  have h1 : PolyT fun p : ((β × ℕ) × ℕ) × List ℕ => (p.1.2 + 1) :: p.2 := by fun_prop
  have h2 : PolyT fun r : (β × ℕ) × ℕ => ((rows r.1.1).getD (n r.1.1 - (r.2 + 1)) []).getD (r.2 + 1) [] := by
    fun_prop
  have hin : PolyT fun r : (β × ℕ) × ℕ =>
      (((rows r.1.1).getD (n r.1.1 - (r.2 + 1)) []).getD (r.2 + 1) []).map
        fun l => (r.2 + 1) :: l :=
    PolyT.map (f := fun (r : (β × ℕ) × ℕ) (l : List ℕ) => (r.2 + 1) :: l)
      (l := fun r : (β × ℕ) × ℕ => ((rows r.1.1).getD (n r.1.1 - (r.2 + 1)) []).getD (r.2 + 1) []) h1 h2
  have hfl : PolyT fun q : β × ℕ =>
      (List.range (min (min (n q.1) q.2) (List.range (Q q.1 + 1)).length)).flatMap fun i =>
        (((rows q.1).getD (n q.1 - (i + 1)) []).getD (i + 1) []).map fun l => (i + 1) :: l :=
    PolyT.flatMap (f := fun (q : β × ℕ) i => (((rows q.1).getD (n q.1 - (i + 1)) []).getD (i + 1) []).map
      fun l => (i + 1) :: l) hin (PolyT.range hm)
  have hd : PolyT fun q : β × ℕ => decide (n q.1 = 0) :=
    PolyT.decide_eq (f := fun q : β × ℕ => n q.1) (g := fun _ => 0) (by fun_prop) (PolyT.const 0)
  have hf : PolyT fun q : β × ℕ => if n q.1 = 0 then [[]] else
      (List.range (min (min (n q.1) q.2) (List.range (Q q.1 + 1)).length)).flatMap fun i =>
        (((rows q.1).getD (n q.1 - (i + 1)) []).getD (i + 1) []).map fun l => (i + 1) :: l :=
    PolyT.ite' (c := fun q : β × ℕ => n q.1 = 0) hd (PolyT.const _) hfl
  refine (PolyT.map (f := fun y k => if n y = 0 then [[]] else
      (List.range (min (min (n y) k) (List.range (Q y + 1)).length)).flatMap fun i =>
        (((rows y).getD (n y - (i + 1)) []).getD (i + 1) []).map fun l => (i + 1) :: l) hf hR).congr
    fun y => ?_
  unfold ptRow
  refine List.map_congr_left fun k hk => ?_
  rw [List.mem_range] at hk
  rw [List.length_range, show min (min (n y) k) (Q y + 1) = min (n y) k by omega]

private theorem UPTabPolyPT_F_mono {Q Q' P P' : ℕ} (hQ : Q ≤ Q') (hP : P ≤ P') :
    UPTabPolyPT_F Q P ≤ UPTabPolyPT_F Q' P' := by
  unfold UPTabPolyPT_F
  gcongr

private theorem UPTabPolyPT_rows_polyT (cQ : ℕ) :
    PolyT fun x : List Unit × ℕ => ptRows (UPTabPolyPT_Q cQ x) := by
  have hQ := UPTabPolyPT_Q_unary cQ
  have hl : PolyT fun x : List Unit × ℕ => List.range (UPTabPolyPT_Q cQ x + 1) :=
    PolyT.range (Unary.add hQ (Unary.const 1))
  have hrow : PolyT fun p : (List Unit × ℕ) × List PartT × ℕ =>
      ptRow p.2.1 (UPTabPolyPT_Q cQ p.1) p.2.2 :=
    UPTabPolyPT_ptRow_polyT (rows := fun p : (List Unit × ℕ) × List PartT × ℕ => p.2.1)
      (Q := fun p => UPTabPolyPT_Q cQ p.1) (n := fun p => p.2.2) (by fun_prop)
      (Unary.comp hQ (by fun_prop)) (by fun_prop)
  have hg : PolyT fun p : (List Unit × ℕ) × List PartT × ℕ =>
      p.2.1 ++ [ptRow p.2.1 (UPTabPolyPT_Q cQ p.1) p.2.2] := by fun_prop
  let e := 8 * (cQ + 1)
  have hq : PB fun N => cQ * ((N + 1) * (N + 1)) :=
    (PB.const cQ).mul ((PB.id'.add (PB.const 1)).mul (PB.id'.add (PB.const 1)))
  have hp : PB fun N => (2 * (N + 1)) ^ e := ((PB.const 2).mul (PB.id'.add (PB.const 1))).pow e
  refine PolyT.foldl (l := fun x => List.range (UPTabPolyPT_Q cQ x + 1)) (a := fun _ => [])
    (g := fun x rows n => rows ++ [ptRow rows (UPTabPolyPT_Q cQ x) n]) hl (PolyT.const _) hg
    ⟨fun N => UPTabPolyPT_F (cQ * ((N + 1) * (N + 1))) ((2 * (N + 1)) ^ e), ?_, ?_⟩
  · unfold UPTabPolyPT_F
    have h1 := hq.add (PB.const 1)
    exact (h1.mul ((h1.mul ((hp.mul ((hq.mul (((PB.const 3).mul hq).add (PB.const 4))).add
      (PB.const 2) |>.add (PB.const 2))).add (PB.const 2) |>.add (PB.const 2))).add (PB.const 2)
      |>.add (PB.const 2))).add (PB.const 2)
  · rintro ⟨pad, m⟩ k
    rw [List.take_range, UPTabPolyPT_rows _ _ (by omega)]
    refine (UPTabPolyPT_rows_len _ ((2 * (pad.length + 1)) ^ e) _ (by omega) fun j hj =>
      UPTabPolyPT_pcount cQ pad.length j (hj.trans (UPTabPolyPT_Q_le cQ _))).trans
      (UPTabPolyPT_F_mono ?_ ?_)
    · have hn : pad.length ≤ len (pad, m) := by
        rw [len_pair, len_units]; omega
      refine (UPTabPolyPT_Q_le' cQ _).trans ?_
      gcongr
    · have hn : pad.length ≤ len (pad, m) := by
        rw [len_pair, len_units]; omega
      gcongr

/-- **P10i.** -/
theorem polyT_ptab_QQ (cQ : ℕ) :
    PolyT fun p : List Unit × ℕ => ptab (QQ cQ p.1 (min p.2 p.1.length)) := by
  have hQ := UPTabPolyPT_Q_unary cQ
  have hR := UPTabPolyPT_rows_polyT cQ
  have hf : PolyT fun q : (List Unit × ℕ) × ℕ =>
      ((ptRows (UPTabPolyPT_Q cQ q.1)).getD q.2 []).getD q.2 [] := by
    have : PolyT fun q : (List Unit × ℕ) × ℕ => ptRows (UPTabPolyPT_Q cQ q.1) :=
      PolyT.comp (f := fun x => ptRows (UPTabPolyPT_Q cQ x)) (g := fun q : (List Unit × ℕ) × ℕ => q.1)
        hR PolyT.id'.fst
    fun_prop
  exact PolyT.map (f := fun x n => ((ptRows (UPTabPolyPT_Q cQ x)).getD n []).getD n [])
    (l := fun x => List.range (UPTabPolyPT_Q cQ x + 1)) hf
    (PolyT.range (Unary.add hQ (Unary.const 1)))

end RingCSP.Unif
