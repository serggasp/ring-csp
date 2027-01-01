module

public import RingCSP.Chrom.ChDefs

@[expose] public section

namespace RingCSP.Chrom

open RingCSPSpec RingCSPSpecUniform RingCSPSpecValue RingCSPSpecChrom RingCSP.Value RingCSP.Unif Groundwork

/-- **H14.** -/
theorem bruteM_runs (s : CoreSt) :
    bruteM.Runs s (2 * s.1 ^ s.2.1.length) (4 * (size s + size (s.1 ^ s.2.1.length)) + 8)
      ((List.range (s.1 ^ s.2.1.length)).any (bruteOK s)) := by
  unfold bruteM
  set N := s.1 ^ s.2.1.length with hN
  have hM : ∀ y < N, (Stepped.ofFun fun p : CoreSt × ℕ => bruteOK p.1 p.2).Runs (s, y) 1
      (size s + size N + 2) (bruteOK s y) := by
    intro y hy
    refine (Stepped.ofFun_runs (fun p : CoreSt × ℕ => bruteOK p.1 p.2) (s, y)).mono le_rfl ?_
    have h1 : size y ≤ size N := by
      simp only [size_nat]
      have := Nat.size_le_size hy.le
      omega
    have h3 : size (bruteOK s y) = 1 := size_bool _
    have h4 : size (s, y) = size s + size y := rfl
    change max (size (s, y)) (size (bruteOK s y)) + 1 ≤ _
    rw [h3, h4]
    omega
  have hrun := Stepped.firstRange_runs (N := fun s : CoreSt => s.1 ^ s.2.1.length) (p := id)
    (a := s) (fun _ => 1) (fun y => bruteOK s y) (size s + size N + 2) hM
  have hsum : ∑ _y ∈ Finset.range N, ((1 : ℕ) + 1) = 2 * N := by
    simp [Finset.sum_const, Finset.card_range]
    ring
  have hout : Option.isSome ((List.range N).find? fun y => id (bruteOK s y))
      = (List.range N).any (bruteOK s) := by
    exact List.isSome_find?
  have hR := Stepped.mapOut_runs (f := Option.isSome) hrun
  beta_reduce at hR
  rw [hsum, hout] at hR
  refine hR.mono (le_of_eq rfl) ?_
  simp only [← hN, size_nat] at hR ⊢
  omega

end RingCSP.Chrom
