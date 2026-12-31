import PaperII.Proofs.Enc7BijPrim
import PaperII.Proofs.Enc6Counting

/-! `enc:bijection-fixed`: the right side `Σ_o Z(𝒬_o^A)` over the kept outer indices is a sum over
pairs of a candidate and a locally valid term with admissible and kept outer data
(`enc:counting`). -/

namespace PaperII.Batch7.Proofs.Bij

open PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6 PaperII.Batch7 PaperII.Batch7.PF
open PaperII.Batch7.Proofs

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ}

/-- The pairs `(𝔛, x)` of the right side for class `F` and case `(s, E)`. -/
def TR (B C : ℕ) (x : RedInput) (F : ℕ) (s : Bool) (E : ℕ) :
    Finset (Σ X : Expo.Cand (nV x), (Lsys x C X).Term) :=
  (candSet x C).sigma fun X => (Finset.univ : Finset (Lsys x C X).Term).filter fun t =>
    (Lsys x C X).Valid t ∧ (Lsys x C X).outer t ∈ admSet x C B X ∧
      Kept x C F s E ⟨X, (Lsys x C X).outer t⟩

lemma za_eq_sum (X : Expo.Cand (nV x)) (o : (Lsys x C X).OuterData)
    (A : (Fin (k x) → Bool) → ℕ) :
    (Qo x C ⟨X, o⟩).ZA A = ∑ t ∈ (Finset.univ : Finset (Lsys x C X).Term).filter
      (fun t => (Lsys x C X).Valid t ∧ (Lsys x C X).outer t = o),
        ((A ((Lsys x C X).out t) : ℕ) : ℤ) :=
  (CountingProof.encCountingM (k x) (Lsys x C X) o (fun b => (A b : ℤ))).1

lemma za_nonneg (o : OuterIdx x C) (A : (Fin (k x) → Bool) → ℕ) : 0 ≤ (Qo x C o).ZA A := by
  obtain ⟨X, o'⟩ := o
  rw [za_eq_sum]
  exact Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _

/-- The right side as a sum over the pairs `TR`. -/
theorem rhs_eq (B : ℕ) (F : ℕ) (s : Bool) (E : ℕ) (A : (Fin (k x) → Bool) → ℕ) :
    ∑ o ∈ (outerSet x C B).filter (Kept x C F s E), (Qo x C o).ZA A =
      ∑ p ∈ TR B C x F s E, ((A ((Lsys x C p.1).out p.2) : ℕ) : ℤ) := by
  unfold outerSet TR
  rw [Finset.sum_filter, Finset.sum_sigma, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [← Finset.sum_filter]
  symm
  refine (Finset.sum_fiberwise_of_maps_to (g := (Lsys x C X).outer)
    (t := (admSet x C B X).filter fun o' => Kept x C F s E ⟨X, o'⟩) ?_ _).symm.trans ?_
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

end

end PaperII.Batch7.Proofs.Bij
