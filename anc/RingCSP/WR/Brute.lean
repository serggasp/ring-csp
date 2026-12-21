module

public import RingCSP.WR.OSLP

@[expose] public section

namespace RingCSP.WR

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecWRate Finset

open Groundwork.Prog

variable {Q : Type}

theorem bruteProg_computes (n : ℕ) (ψ : Fml) (w : Wts Q n) :
    OComputes (bruteProg n ψ w) (fun R _ h => ZW R h n ψ w) := by
  have hprod : ∀ σ : Fin n → Bool,
      OComputes (oprodProg (fun v => (w v (σ v)).prog) (List.finRange n))
        (fun R _ h => ((List.finRange n).map fun v => (w v (σ v)).ev h).prod) :=
    fun σ => ocomputes_oprodProg (List.finRange n) (fun v _ => ocomputes_WE_prog (w v (σ v)))
  have hs := ocomputes_osumProg
    (P := fun σ : Fin n → Bool => oprodProg (fun v => (w v (σ v)).prog) (List.finRange n))
    (v := fun σ R _ h => ((List.finRange n).map fun v => (w v (σ v)).ev h).prod)
    (univ.filter fun σ : Fin n → Bool => SatF ψ σ).toList (fun σ _ => hprod σ)
  have key : ∀ (R : Type) [CommRing R] (h : Q → R),
      (((univ.filter fun σ : Fin n → Bool => SatF ψ σ).toList).map fun σ =>
        ((List.finRange n).map fun v => (w v (σ v)).ev h).prod).sum = ZW R h n ψ w := by
    intro R _ h
    rw [Finset.sum_map_toList, Finset.sum_filter]
    unfold ZW
    refine Finset.sum_congr rfl fun σ _ => ?_
    by_cases hσ : SatF ψ σ
    · simp [hσ, uw, Fin.prod_univ_def]
    · simp [hσ]
  unfold bruteProg
  unfold OComputes
  intro R _ h
  show (runO R h (osumProg _ _)).getLast? = some (ZW R h n ψ w)
  rw [← key R h]
  exact hs R h

theorem bruteProg_correct (n ν : ℕ) (ψ : Fml) (w : Wts Q n) : WRCorrect (bruteProg n ψ w) ν n ψ w := by
  unfold WRCorrect
  intro R _ _ h
  exact bruteProg_computes n ψ w R h

theorem length_bruteProg_le (n : ℕ) (ψ : Fml) (w : Wts Q n) : (bruteProg n ψ w).length ≤ bruteCost n := by
  unfold bruteProg bruteCost
  rw [length_osumProg]
  have h1 : ∀ σ : Fin n → Bool,
      (oprodProg (fun v => (w v (σ v)).prog) (List.finRange n)).length = 2 * n + 1 := by
    intro σ
    rw [length_oprodProg]
    simp [length_WE_prog]
    omega
  have hL : ((univ.filter fun σ : Fin n → Bool => SatF ψ σ).toList).length ≤ 2 ^ n := by
    rw [Finset.length_toList]
    calc _ ≤ (univ : Finset (Fin n → Bool)).card := Finset.card_filter_le _ _
      _ = 2 ^ n := by simp
  have hA : (((univ.filter fun σ : Fin n → Bool => SatF ψ σ).toList).map fun σ =>
      (oprodProg (fun v => (w v (σ v)).prog) (List.finRange n)).length).sum ≤
      ((univ.filter fun σ : Fin n → Bool => SatF ψ σ).toList).length * (2 * n + 1) := by
    have := List.sum_le_length_nsmul
      (((univ.filter fun σ : Fin n → Bool => SatF ψ σ).toList).map fun σ =>
        (oprodProg (fun v => (w v (σ v)).prog) (List.finRange n)).length) (2 * n + 1)
      (by
        intro x hx
        obtain ⟨σ, _, rfl⟩ := List.mem_map.mp hx
        rw [h1 σ])
    rwa [List.length_map, smul_eq_mul] at this
  have hB := Nat.mul_le_mul_right (2 * n + 2) hL
  have hC : 2 ^ n * (2 * n + 2) ≤ 2 ^ n * (3 * n + 4) := Nat.mul_le_mul_left _ (by omega)
  nlinarith [hA, hB, hC, Nat.zero_le (2 ^ n * n), Nat.zero_le (((univ.filter fun σ : Fin n → Bool => SatF ψ σ).toList).length * n)]

end RingCSP.WR
