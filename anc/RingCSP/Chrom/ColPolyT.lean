module

public import RingCSP.Chrom.ChDefs
public import RingCSP.Value.PrepPolyT
public import RingCSP.Chrom.SelPolyT

@[expose] public section

namespace RingCSP.Chrom

open RingCSPSpec RingCSPSpecUniform RingCSPSpecValue RingCSPSpecChrom RingCSP.Value RingCSP.Unif Groundwork

open Groundwork.PolyT

private theorem ColPolyT_encNats : PolyT encNats := by
  have h1 : PolyT encNat := by
    unfold encNat
    exact append (flatMap (f := fun _ (b : Bool) => [true, b]) (by fun_prop) (bits id'))
      (by fun_prop)
  unfold encNats
  exact flatMap (f := fun _ (k : ℕ) => encNat k) (h1.comp (by fun_prop)) (by fun_prop)

private theorem ColPolyT_count_sqrt (k n : ℕ) :
    ((List.range n).filter fun i => decide (i * i ≤ k)).length = min n (Nat.sqrt k + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih]
    by_cases h : n * n ≤ k
    · have : n ≤ Nat.sqrt k := Nat.le_sqrt.2 h
      simp [h]; omega
    · have : Nat.sqrt k < n := by
        by_contra h'; exact h (Nat.le_sqrt.1 (Nat.le_of_not_lt h'))
      simp [h]; omega

private theorem ColPolyT_q0_eq (m : ℕ) : q0 m =
    ((List.range (Nat.log2 (4 + m) + 1)).filter
      fun i => decide (i * i ≤ Nat.log2 (4 + m))).length := by
  rw [ColPolyT_count_sqrt, q0, Nat.log2_eq_log_two]
  have := Nat.sqrt_le_self (Nat.log 2 (4 + m))
  omega

private theorem ColPolyT_log_le (n : ℕ) : Nat.log2 n ≤ (Nat.bits n).length := by
  rw [Nat.size_eq_bits_len]
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp
  · exact Nat.le_of_lt ((Nat.log2_lt (by omega)).2 (Nat.lt_size_self n))

private theorem ColPolyT_log_unary : Unary fun m : ℕ => Nat.log2 (4 + m) + 1 :=
  Unary.of_le (Unary.add (Unary.of_length (bits (f := fun m : ℕ => 4 + m) (by fun_prop)))
    (Unary.const 1)) (by fun_prop) fun m => by have := ColPolyT_log_le (4 + m); omega

/-- **H19a.** `q₀` is polynomial-time: `Nat.log 2 (4 + m)` is at most the bit length of `4 + m`
(unary), and `Nat.sqrt k` for unary `k` can be computed as `|{i ≤ k | i·i ≤ k}| − 1`. -/
theorem q0_polyT : PolyT q0 := by
  have hk : PolyT fun m : ℕ => Nat.log2 (4 + m) := by fun_prop
  refine (length (filter (f := fun (m : ℕ) (i : ℕ) => decide (i * i ≤ Nat.log2 (4 + m)))
    (decide_le (by fun_prop) (hk.comp (g := fun p : ℕ × ℕ => p.1) (by fun_prop)))
    (range ColPolyT_log_unary))).congr fun m => (ColPolyT_q0_eq m).symm

/-- **H19b.** -/
theorem colWord_polyT : PolyT colWord := by
  have hq0 : Unary q0 := Unary.of_le ColPolyT_log_unary q0_polyT fun m => by
    rw [ColPolyT_q0_eq]
    exact (List.length_filter_le _ _).trans (by simp)
  have hn : Unary fun a : CG × ℕ => min a.1.1 (2 * a.1.2.length) :=
    (unary_min_length (q := fun a : CG × ℕ => a.1.1) (l := fun a : CG × ℕ => a.1.2 ++ a.1.2)
      (by fun_prop) (by fun_prop)).congr fun a => by simp [two_mul]
  have hq : Unary fun a : CG × ℕ => min a.2 (q0 a.1.2.length) :=
    Unary.of_le (hq0.comp (h := fun a : CG × ℕ => a.1.2.length) (by fun_prop))
      (min' (by fun_prop) (q0_polyT.comp (by fun_prop))) fun a => min_le_right _ _
  have hqq : PolyT fun a : CG × ℕ => (List.range (min a.2 (q0 a.1.2.length) *
      min a.2 (q0 a.1.2.length))).map fun i =>
        if i % min a.2 (q0 a.1.2.length) = i / min a.2 (q0 a.1.2.length) then 0 else 1 :=
    map (f := fun (a : CG × ℕ) (i : ℕ) =>
        if i % min a.2 (q0 a.1.2.length) = i / min a.2 (q0 a.1.2.length) then 0 else 1)
      (ite' (decide_eq (mod (by fun_prop) ((Unary.poly hq).comp (by fun_prop)))
        (div (by fun_prop) ((Unary.poly hq).comp (by fun_prop)))) (const 0) (const 1))
      (range (Unary.mul hq hq))
  have hF : PolyT fun a : CG × ℕ => encNats (a.1.2.length :: (min a.1.1 (2 * a.1.2.length) ::
      ((List.range (min a.1.1 (2 * a.1.2.length))).map fun _ => min a.2 (q0 a.1.2.length)) ++
      [a.1.2.length] ++ (a.1.2.map fun e => 2 :: [e.1, e.2] ++
        (List.range (min a.2 (q0 a.1.2.length) * min a.2 (q0 a.1.2.length))).map fun i =>
          if i % min a.2 (q0 a.1.2.length) = i / min a.2 (q0 a.1.2.length) then 0 else 1).flatten)) := by
    refine ColPolyT_encNats.comp (cons' (by fun_prop) (append (append (cons' (Unary.poly hn)
      (map (f := fun (a : CG × ℕ) (_ : ℕ) => min a.2 (q0 a.1.2.length))
        ((Unary.poly hq).comp (by fun_prop)) (range hn))) (by fun_prop)) ?_))
    refine flatten (map (f := fun (a : CG × ℕ) (e : ℕ × ℕ) => 2 :: [e.1, e.2] ++
        (List.range (min a.2 (q0 a.1.2.length) * min a.2 (q0 a.1.2.length))).map fun i =>
          if i % min a.2 (q0 a.1.2.length) = i / min a.2 (q0 a.1.2.length) then 0 else 1)
      (append (by fun_prop) (hqq.comp (g := fun p : (CG × ℕ) × (ℕ × ℕ) => p.1) (by fun_prop)))
      (by fun_prop))
  refine hF.congr fun a => ?_
  simp only [colWord, colArg, colInst, vInput, VInst.nats, neqTab, List.map_map, Function.comp_def]
  simp [List.map_const']
  congr! 1

end RingCSP.Chrom
