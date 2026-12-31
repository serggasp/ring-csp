module

public import RingCSP.Rcsp.GridDefs

@[expose] public section

namespace RingCSP.Rcsp.Grid

variable {g : ℕ} {d : Sym2 (Cell g) → ℕ} (hd : ∀ e : Sym2 (Cell g), ¬ e.IsDiag → 0 < d e)

/-- Product of sums over a Boolean choice for each factor, expanded over all choice functions. -/
private theorem prod_add_eq_sum_ite {R : Type} [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι]
    (f g' : ι → R) :
    ∏ i, (f i + g' i) = ∑ σ : ι → Bool, ∏ i, (if σ i then f i else g' i) := by
  calc ∏ i, (f i + g' i)
      = ∏ i, ∑ b : Bool, (if b then f i else g' i) :=
        Finset.prod_congr rfl fun i _ => by rw [Fintype.sum_bool]; simp
    _ = ∑ σ : ι → Bool, ∏ i, (if σ i then f i else g' i) :=
        Fintype.prod_sum (fun i (b : Bool) => if b then f i else g' i)

theorem ZC_congr {P P' : Pieces g}
    (h : ∀ q x y u v, x < d1 d q → y < d2 d q → u < d2 d q → v < d1 d q →
      P q x y u v = P' q x y u v) :
    OVal.Eq (ZC hd P) (ZC hd P') := by
  intro R _ env
  simp only [ZC]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun c _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun q _ => ?_
  rw [h q (copyVal d (c q) 0) (copyVal d (c q) 1) (copyVal d (c q) 2) (copyVal d (c q) 3)
    (c q).1.isLt (c q).2.1.isLt (c q).2.2.1.isLt (c q).2.2.2.isLt]

theorem ZC_add (A B : Pieces g) :
    OVal.Eq (ZC hd (fun q x y u v => A q x y u v + B q x y u v))
      (OVal.sum Finset.univ fun σ : Rect g → Bool => ZC hd fun q => if σ q then A q else B q) := by
  intro R _ env
  simp only [ZC, OVal.sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [Int.cast_add]
  rw [prod_add_eq_sum_ite, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun q _ => ?_
  split_ifs <;> rfl

end RingCSP.Rcsp.Grid
