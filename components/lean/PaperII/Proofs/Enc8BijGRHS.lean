import PaperII.Spec.Batch8h
import PaperII.Proofs.Enc6Counting

/-! `enc:bijection` (Part G): the right sides. `Σ_o Z(𝒬_o^A)` over the kept outer indices is a sum
over pairs of a candidate of bounded format and a locally valid term of `ℒ_{𝔟,F,𝔛}` with
admissible and kept outer data; every summand is nonnegative; and likewise `Σ_o Z(𝒬^tr_o)` is the
number of locally valid trial terms with admissible and kept outer data (`enc:counting`). -/

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ}

/-- `Z(𝒬_o^A)` as a sum over the locally valid terms with outer data `o`. -/
lemma za_eq_sum (b : ExtBranch (keyData x C)) (X : Expo.Cand (nPV x C b))
    (o : (Lsys b (rowsOf (P := params x) b) X).OuterData) (A : (Fin x.U.card → Bool) → ℕ) :
    (Qo (b := b) ⟨X, o⟩).ZA A =
      ∑ t ∈ (univ : Finset (Lsys b (rowsOf (P := params x) b) X).Term).filter
        (fun t => (Lsys b (rowsOf (P := params x) b) X).Valid t ∧
          (Lsys b (rowsOf (P := params x) b) X).outer t = o),
        ((A ((Lsys b (rowsOf (P := params x) b) X).out t) : ℕ) : ℤ) :=
  (CountingProof.encCountingM _ (Lsys b (rowsOf (P := params x) b) X) o (fun a => (A a : ℤ))).1

/-- Every summand `Z(𝒬_o^A)` is nonnegative. -/
theorem za_nonneg {b : ExtBranch (keyData x C)} (o : OuterIdxG x C b)
    (A : (Fin x.U.card → Bool) → ℕ) : 0 ≤ (Qo o).ZA A := by
  obtain ⟨X, o'⟩ := o
  rw [za_eq_sum]
  exact Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _

/-- The pairs `(𝔛, t)` of the right side for the class `F` and the case `σE`. -/
def TRG (b : ExtBranch (keyData x C)) (F : ℕ) (σE : ℤ × ℤ) :
    Finset (Σ X : Expo.Cand (nPV x C b), (Lsys b (rowsOf (P := params x) b) X).Term) :=
  (candSetG x C b).sigma fun X =>
    (univ : Finset (Lsys b (rowsOf (P := params x) b) X).Term).filter fun t =>
      (Lsys b (rowsOf (P := params x) b) X).Valid t ∧
      (Lsys b (rowsOf (P := params x) b) X).outer t ∈ admSetM x C b X ∧
      KeptG x C b F σE ⟨X, (Lsys b (rowsOf (P := params x) b) X).outer t⟩

/-- **The right side** as a sum over the pairs `TRG`. -/
theorem rhs_eq (b : ExtBranch (keyData x C)) (F : ℕ) (σE : ℤ × ℤ)
    (A : (Fin x.U.card → Bool) → ℕ) :
    ∑ o ∈ (outerSetG x C b).filter (KeptG x C b F σE), (Qo o).ZA A =
      ∑ p ∈ TRG b F σE, ((A ((Lsys b (rowsOf (P := params x) b) p.1).out p.2) : ℕ) : ℤ) := by
  unfold outerSetG TRG
  rw [Finset.sum_filter, Finset.sum_sigma, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [← Finset.sum_filter]
  symm
  refine (Finset.sum_fiberwise_of_maps_to (g := (Lsys b (rowsOf (P := params x) b) X).outer)
    (t := (admSetM x C b X).filter fun o' => KeptG x C b F σE ⟨X, o'⟩) ?_ _).symm.trans ?_
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    exact ⟨ht.2.1, ht.2.2⟩
  · refine Finset.sum_congr rfl fun o' ho' => ?_
    rw [za_eq_sum, Finset.filter_filter]
    congr 1
    apply Finset.filter_congr
    intro t _
    simp only [Finset.mem_filter] at ho'
    constructor
    · rintro ⟨⟨h1, -, -⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; subst h2; exact ⟨⟨h1, ho'.1, ho'.2⟩, rfl⟩

/-- `Z(𝒬^tr_o)` is the number of locally valid trial terms with outer data `o`. -/
lemma z0_eq_card (b : ExtBranch (keyData x C)) (S : List (Row (keyData x C)))
    (o : (Ltr b S).OuterData) :
    Z0 (Qtr o) = (((univ : Finset (Ltr b S).Term).filter
      (fun t => (Ltr b S).Valid t ∧ (Ltr b S).outer t = o)).card : ℤ) := by
  have h := (CountingProof.encCountingM _ (Ltr b S) o (fun _ => (1 : ℤ))).1
  unfold Z0 Qtr
  refine (h.trans ?_)
  simp

/-- The trial terms of the right side for the rows `S` and the case `σE`. -/
def TRT (b : ExtBranch (keyData x C)) (S : List (Row (keyData x C))) (σE : ℤ × ℤ) :
    Finset (Ltr b S).Term :=
  (univ : Finset (Ltr b S).Term).filter fun t =>
    (Ltr b S).Valid t ∧ (Ltr b S).outer t ∈ admSetT x C b S ∧ KeptTr x C b S σE ((Ltr b S).outer t)

/-- **The trial right side** as the number of trial terms `TRT`. -/
theorem rhs_tr_eq (b : ExtBranch (keyData x C)) (S : List (Row (keyData x C))) (σE : ℤ × ℤ) :
    ∑ o ∈ (admSetT x C b S).filter (KeptTr x C b S σE), Z0 (Qtr o) = ((TRT b S σE).card : ℤ) := by
  simp_rw [z0_eq_card]
  rw [← Nat.cast_sum]
  congr 1
  unfold TRT
  rw [Finset.card_eq_sum_card_fiberwise (f := (Ltr b S).outer)
    (t := (admSetT x C b S).filter (KeptTr x C b S σE))]
  · refine Finset.sum_congr rfl fun o ho => ?_
    simp only [Finset.mem_filter] at ho
    congr 1
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩; subst h2; exact ⟨⟨h1, ho.1, ho.2⟩, rfl⟩
    · rintro ⟨⟨h1, -, -⟩, h2⟩; exact ⟨h1, h2⟩
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_coe] at ht ⊢
    exact ⟨ht.2.1, ht.2.2⟩

end

end PaperII.Batch8.G.BijG

#print axioms PaperII.Batch8.G.BijG.rhs_eq
#print axioms PaperII.Batch8.G.BijG.rhs_tr_eq
#print axioms PaperII.Batch8.G.BijG.za_nonneg
