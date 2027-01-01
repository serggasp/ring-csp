module

public import Mathlib

@[expose] public section

namespace RingCSP.Cont

open Finset

/-- A permutation with a single orbit (every point reaches every point). -/
def OneOrbit {α : Type} (π : Equiv.Perm α) : Prop := ∀ x y : α, ∃ j : ℕ, (π ^ j) x = y

/-- The matchings connectivity matrix `H_{X,Y}` over `𝔽₂`. -/
noncomputable def mcMatrix (t : ℕ) :
    Matrix (Equiv.Perm (Fin (t + 1))) (Equiv.Perm (Fin (t + 1))) (ZMod 2) :=
  Matrix.of fun σ τ => by classical exact if OneOrbit (σ.symm.trans τ) then 1 else 0

/-- The cut matrix: row `σ`, column `(r, s)` (sides of `X` and `Y`), entry 1 iff the cuts are
consistent with `σ` (`r = s ∘ σ`) and `0 ∈ X` lies on side `0`. -/
noncomputable def cutMatrix (t : ℕ) :
    Matrix (Equiv.Perm (Fin (t + 1))) ((Fin (t + 1) → ZMod 2) × (Fin (t + 1) → ZMod 2)) (ZMod 2) :=
  Matrix.of fun σ rs => by
    classical exact if (∀ x, rs.1 x = rs.2 (σ x)) ∧ rs.1 0 = 0 then 1 else 0

/-- The counted set of `odd_card_cuts_iff`. -/
private noncomputable def cutSet (t : ℕ) (σ τ : Equiv.Perm (Fin (t + 1))) :
    Finset (Fin (t + 1) → ZMod 2) := by
  classical exact Finset.univ.filter fun s : Fin (t + 1) → ZMod 2 =>
      (∀ x, s (σ x) = s (τ x)) ∧ s (σ 0) = 0

private lemma inv_iff {t : ℕ} (σ τ : Equiv.Perm (Fin (t + 1))) (s : Fin (t + 1) → ZMod 2) :
    (∀ x, s (σ x) = s (τ x)) ↔ ∀ y, s ((σ.symm.trans τ) y) = s y := by
  constructor
  · intro h y
    have := h (σ.symm y)
    simp only [Equiv.apply_symm_apply] at this
    simp [this]
  · intro h x
    have := h (σ x)
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply] at this
    exact this.symm

private lemma card_one {t : ℕ} (σ τ : Equiv.Perm (Fin (t + 1)))
    (h : OneOrbit (σ.symm.trans τ)) : (cutSet t σ τ).card = 1 := by
  classical
  rw [Finset.card_eq_one]
  refine ⟨0, ?_⟩
  ext s
  simp only [cutSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨h1, h0⟩
    rw [inv_iff] at h1
    have key : ∀ j : ℕ, ∀ y, s (((σ.symm.trans τ) ^ j) y) = s y := by
      intro j
      induction j with
      | zero => intro y; simp
      | succ j ih => intro y; rw [pow_succ', Equiv.Perm.mul_apply, h1, ih]
    funext y
    obtain ⟨j, hj⟩ := h (σ 0) y
    rw [← hj, key, h0]
    rfl
  · rintro rfl
    simp

private lemma card_even {t : ℕ} (σ τ : Equiv.Perm (Fin (t + 1)))
    (h : ¬ OneOrbit (σ.symm.trans τ)) : Even (cutSet t σ τ).card := by
  classical
  set π : Equiv.Perm (Fin (t + 1)) := σ.symm.trans τ with hπ
  have hc : ∃ c, ¬ π.SameCycle c (σ 0) := by
    by_contra hne
    push Not at hne
    apply h
    intro x y
    exact ((hne x).trans (hne y).symm).exists_nat_pow_eq
  obtain ⟨c, hc⟩ := hc
  let O : Fin (t + 1) → ZMod 2 := fun z => if π.SameCycle c z then 1 else 0
  have hO : ∀ z, O (π z) = O z := by
    intro z; simp only [O, Equiv.Perm.sameCycle_apply_right]
  have hO0 : O (σ 0) = 0 := by simp [O, hc]
  have hOc : O c = 1 := by simp [O, Equiv.Perm.SameCycle.refl]
  let f : (Fin (t + 1) → ZMod 2) → (Fin (t + 1) → ZMod 2) := fun s => s + O
  have hff : ∀ s, f (f s) = s := by
    intro s; funext z
    simp only [f, Pi.add_apply, add_assoc]
    have : O z + O z = 0 := by simp only [O]; split_ifs <;> decide
    rw [this, add_zero]
  have hmem : ∀ s, s ∈ cutSet t σ τ → f s ∈ cutSet t σ τ := by
    intro s hs
    simp only [cutSet, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    rw [inv_iff] at hs ⊢
    refine ⟨fun y => ?_, ?_⟩
    · simp only [f, Pi.add_apply, hs.1]
      rw [← hπ, hO]
    · simp only [f, Pi.add_apply, hs.2, hO0, add_zero]
  have hflip : ∀ s, (f s c = 0 ↔ ¬ s c = 0) := by
    intro s
    simp only [f, Pi.add_apply, hOc]
    generalize s c = a
    revert a; decide
  rw [← Finset.card_filter_add_card_filter_not (p := fun s => s c = 0)]
  have : ((cutSet t σ τ).filter fun s => s c = 0).card =
      ((cutSet t σ τ).filter fun s => ¬ s c = 0).card := by
    apply Finset.card_nbij' f f
    · intro s hs
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hs ⊢
      exact ⟨hmem s hs.1, fun h' => ((hflip s).1 h') hs.2⟩
    · intro s hs
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hs ⊢
      exact ⟨hmem s hs.1, (hflip s).2 hs.2⟩
    · intro s _; exact hff s
    · intro s _; exact hff s
  rw [this]
  exact ⟨_, rfl⟩

theorem odd_card_cuts_iff (t : ℕ) (σ τ : Equiv.Perm (Fin (t + 1))) :
    Odd (Finset.univ.filter fun s : Fin (t + 1) → ZMod 2 =>
      (∀ x, s (σ x) = s (τ x)) ∧ s (σ 0) = 0).card ↔ OneOrbit (σ.symm.trans τ) := by
  classical
  change Odd (cutSet t σ τ).card ↔ _
  constructor
  · intro ho
    by_contra hn
    exact (Nat.not_odd_iff_even.2 (card_even σ τ hn)) ho
  · intro h
    rw [card_one σ τ h]
    exact odd_one

theorem mcMatrix_eq_mul (t : ℕ) : mcMatrix t = cutMatrix t * (cutMatrix t).transpose := by
  classical
  ext σ τ
  simp only [mcMatrix, cutMatrix, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    mul_ite, mul_one, mul_zero]
  have hsum : (∑ rs : (Fin (t + 1) → ZMod 2) × (Fin (t + 1) → ZMod 2),
      if (∀ x, rs.1 x = rs.2 (τ x)) ∧ rs.1 0 = 0 then
        (if (∀ x, rs.1 x = rs.2 (σ x)) ∧ rs.1 0 = 0 then (1 : ZMod 2) else 0) else 0) =
      ((cutSet t σ τ).card : ZMod 2) := by
    rw [← Finset.sum_filter, Finset.sum_boole, Finset.filter_filter]
    congr 1
    apply Finset.card_nbij' (fun rs => rs.2) (fun s => (fun x => s (σ x), s))
    · rintro ⟨r, s⟩ hrs
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, cutSet] at hrs ⊢
      obtain ⟨⟨h1, h2⟩, h3, _⟩ := hrs
      refine ⟨fun x => ?_, ?_⟩
      · rw [← h3 x, h1 x]
      · rw [← h3 0, h2]
    · intro s hs
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, cutSet] at hs ⊢
      exact ⟨⟨fun x => hs.1 x, hs.2⟩, fun _ => trivial, hs.2⟩
    · rintro ⟨r, s⟩ hrs
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hrs
      obtain ⟨_, h3, _⟩ := hrs
      simp only [Prod.mk.injEq, and_true]
      funext x; exact (h3 x).symm
    · intro s _; rfl
  rw [hsum]
  have hodd := odd_card_cuts_iff t σ τ
  change Odd (cutSet t σ τ).card ↔ _ at hodd
  split_ifs with h
  · exact ((ZMod.natCast_eq_one_iff_odd).2 (hodd.2 h)).symm
  · refine ((ZMod.natCast_eq_zero_iff_even).2 ?_).symm
    exact Nat.not_odd_iff_even.1 (fun ho => h (hodd.1 ho))

end RingCSP.Cont
