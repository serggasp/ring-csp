module

public import RingCSP.Group2.GenfunNat
public import RingCSP.Group2.GenfunCoeff
public import RingCSP.Group2.GenfunInj

@[expose] public section

namespace RingCSP.Group2

open RingCSPSpec RingCSPSpecGroup2

theorem genfun_part4 {A : Alg} {S : Shape} {T : ℝ} (hA : ComputesWithin A S T) (hS : S.Reduced)
    {s W : ℕ} (f : Fns S (MvPolynomial (Fin s) ℤ)) (hf : Bounded S s W f)
    (P : MvPolynomial (Fin s) ℤ) (hP : P ∈ Box s (S.m * W) (2 ^ (genN S s W - 1)))
    (hrun : (runSLP S (TruncRing s (genN S s W) (S.m * W))
        (fun c y => truncMap s (genN S s W) (S.m * W) (f c y)) (A S)).getLast?
          = some (truncMap s (genN S s W) (S.m * W) P)) :
    P = partitionFn S _ f := by
  have hN : 1 ≤ genN S s W := by unfold genN; omega
  have hZ := hA.2 (TruncRing s (genN S s W) (S.m * W))
    (fun c y => truncMap s (genN S s W) (S.m * W) (f c y))
  rw [← map_partitionFn (truncMap s (genN S s W) (S.m * W)) f, hrun] at hZ
  exact truncMap_injOn s (genN S s W) (S.m * W) hN hP (partitionFn_mem_box hS f hf)
    (Option.some.inj hZ)

end RingCSP.Group2
