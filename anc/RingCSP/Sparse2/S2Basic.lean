module

public import RingCSP.Sparse2.LDefs
public import RingCSP.Sparse.HashLen

@[expose] public section

namespace RingCSP.Sparse2

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecSpace2 RingCSPSpecSparsify RingCSPSpecSparsify2 RingCSP.ContSp RingCSP.WFree

theorem S2Basic_unaryM_runs {α : Type} [HasSize α] (N : α → ℕ) (a : α) :
    (RingCSP.Cont.Pack.unaryM N).Runs a (2 * N a) (2 * size a + 4 * N a + 6)
      (List.replicate (N a) ()) := by
  have S2Basic_size_nat_le (n : ℕ) : size n ≤ n + 1 := by
    have : n.size ≤ n := Nat.size_le.2 n.lt_two_pow_self
    simp only [size_nat]; omega
  have S2Basic_size_replicate' (n : ℕ) : size (List.replicate n ()) = 2 * n + 1 := by
    rw [size_list]
    simp [List.map_replicate, List.sum_replicate]
    ring
  have S2Basic_unary_fold (k : ℕ) :
      (List.range k).foldl (fun c (_ : ℕ) => () :: c) ([] : List Unit) = List.replicate k () := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Stepped.foldl_range_succ, ih]; rfl
  have h := Stepped.foldRange_runs (N := N) (M := Stepped.ofFun fun _ : α × ℕ => ())
    (g := fun acc _ _ => () :: acc) (c₀ := fun _ => ([] : List Unit)) (a := a)
    (fun _ => 1) (fun _ => ()) (2 * N a + 1) (size a + size (N a) + 2)
    (fun y hy => (Stepped.ofFun_runs _ (a, y)).mono le_rfl (by
      have := Nat.size_le_size hy.le
      simp only [size_prod, size_nat, size_unit]; omega))
    (fun k hk => by rw [S2Basic_unary_fold, S2Basic_size_replicate']; omega)
  rw [S2Basic_unary_fold] at h
  refine h.mono ?_ ?_
  · simp; omega
  · have := S2Basic_size_nat_le (N a); omega

theorem S2Basic_unaryM_isPolyT {α : Type} [Enc α] [HasSize α] [Carried α] {N : α → ℕ}
    (hN : PolyT N) : Nonempty (IsPolyT (RingCSP.Cont.Pack.unaryM N)) := by
  unfold RingCSP.Cont.Pack.unaryM
  have : IsPolyT (Stepped.ofFun fun _ : α × ℕ => ()) := IsPolyT.ofFun (by fun_prop)
  exact ⟨IsPolyT.foldRange hN (by fun_prop) (by fun_prop)⟩

theorem S2Basic_primeFrom (n : ℕ) : primeFrom (n + 1) = leastPrimeAbove n := by
  unfold primeFrom leastPrimeAbove
  rfl

theorem S2Basic_leastPrime_le (n : ℕ) (hn : 1 ≤ n) : leastPrimeAbove n ≤ 2 * n :=
  (RingCSP.Sparse.HashLen_prime n hn).2.2

theorem S2Basic_size_replicate (k : ℕ) : size (List.replicate k ()) = 2 * k + 1 := by
  rw [size_list]
  simp [List.map_replicate, List.sum_replicate]
  ring

end RingCSP.Sparse2
