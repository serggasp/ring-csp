module

public import RingCSP.Unif.UEmit
public import RingCSP.Unif.USem
public import RingCSP.Unif.SInstr
public import RingCSP.Unif.UNHeight
public import RingCSP.Unif.UNLocal
public import RingCSP.Unif.UNTop
public import RingCSP.Unif.UEmitLeaf
public import RingCSP.Unif.UNLeaf

@[expose] public section

namespace RingCSP.Unif

open RingCSPSpec RingCSP.Rcsp RingCSP.Alg

/-- **N17.** The emitted program computes the partition function, and all its queries are
valid. -/
theorem progU_correct (c1 : ℕ) (hc1 : C1OK c1) (x0 : ℕ) (S : Shape) (hS : S.Reduced) :
    (∀ (R : Type) [CommRing R] (f : Fns S R),
      (runSLP S R f ((progU c1 x0 (sdata S)).map (toInstr S))).getLast? =
        some (partitionFn S R f)) ∧
    ∀ i ∈ progU c1 x0 (sdata S), LeafOK S i := by
  have hh : ∀ n, (uTree c1).Reach (top x0 (sdata S)) n → (uTree c1).HeightOK n :=
    fun n _ => uTree_heightOK c1 n
  constructor
  · intro R _ f
    rw [runSLP_map_toInstr]
    have hemit := emitF_run (uTree c1) (envS S f) ((uTree c1).height (top x0 (sdata S)))
      (top x0 (sdata S)) []
    simp only [List.nil_append, List.length_nil] at hemit
    have hval := UTree.valU_eq_mean (uTree c1) (envS S f) (UNode.mean (envS S f)) (top x0 (sdata S))
      (fun n _ => localRec_all (envS S f) c1 hc1 n) hh (top x0 (sdata S)) .refl
      ((uTree c1).height (top x0 (sdata S))) le_rfl
    have hmean := mean_top (R := R) x0 S hS f
    unfold progU
    rw [hemit, hval, hmean]
  · intro i hi
    have hi' : i ∈ (uTree c1).emitF ((uTree c1).height (top x0 (sdata S)))
        (top x0 (sdata S)) 0 := hi
    cases i with
    | zero => trivial
    | one => trivial
    | neg j => trivial
    | add j k => trivial
    | mul j k => trivial
    | eval q =>
      obtain ⟨n', hn', hk, hq⟩ :=
        emitF_eval_mem (uTree c1) (top x0 (sdata S)) hh _ (top x0 (sdata S)) .refl 0 q hi'
      have hok := queryOK_of_reach c1 x0 S hS n' hn' hk
      rw [hq] at hok
      exact hok

end RingCSP.Unif
