module

public import RingCSP.Unif.UNLocLeaf
public import RingCSP.Unif.UNLocMerge
public import RingCSP.Unif.UNLocLevel
public import RingCSP.Unif.UNLocZnf

@[expose] public section

namespace RingCSP.Unif

open RingCSPSpec RingCSP.Rcsp RingCSP.Alg

variable {R : Type} [CommRing R] (env : UO → R)

/-- **N12.** -/
theorem localRec_all (c1 : ℕ) (hc1 : C1OK c1) (n : UNode) :
    (uTree c1).LocalRec env (UNode.mean env) n := by
  cases n with
  | cst v => exact localRec_cst env c1 v
  | ev q => exact localRec_ev env c1 q
  | bfAll sd => exact localRec_bfAll env c1 sd
  | bfAsg sd φ => exact localRec_bfAsg env c1 sd φ
  | root ks sd => exact localRec_root env c1 ks sd
  | znf ks ctx =>
    cases ctx with
    | nil => exact localRec_znf_bf env c1 ks [] (by intro fr ctx' h; cases h)
    | cons fr ctx' =>
      by_cases hk : ampOKU ks fr = true
      · exact localRec_znf_amp env c1 hc1 ks fr ctx' hk
      · refine localRec_znf_bf env c1 ks (fr :: ctx') ?_
        intro fr' ctx'' h
        simp only [List.cons.injEq] at h
        obtain ⟨rfl, -⟩ := h
        simpa using hk
  | ampSum ks tab ctx => exact localRec_ampSum env c1 ks tab ctx
  | sigma ks tab s ctx => exact localRec_sigma env c1 ks tab s ctx
  | bfProd y ctx => exact localRec_bfProd env c1 y ctx
  | classSum fr ctx A z => exact localRec_classSum env c1 fr ctx A z
  | classProd fr ctx A z y => exact localRec_classProd env c1 fr ctx A z y
  | lineSum fr ctx a w => exact localRec_lineSum env c1 fr ctx a w
  | lineProd fr ctx a w y => exact localRec_lineProd env c1 fr ctx a w y
  | rtSumS sd c w => exact localRec_rtSumS env c1 sd c w

end RingCSP.Unif
