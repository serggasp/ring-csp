module

public import RingCSP.Space2.RSLP
public import RingCSP.WR.Brute

@[expose] public section

namespace RingCSP.Space2

section

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecWRate RingCSPSpecSpace RingCSPSpecSpace2 RingCSP.Space Finset
open RingCSP.WR Groundwork Groundwork.Prog PaddedDescent.F VariableBound VariableBound.Net
open ClauseBound.ParityChecks (LD Vof)
open PaddedDescent.F.Mark (qv WfL occ)

variable {Q : Type}

theorem rbruteProg_correct (n : ℕ) (ψ : Fml) (w : Wts Q n)
    (C : (R : Type) → [CommRing R] → Prop) :
    RCorrectAt (rbruteProg n ψ w) C (fun R _ h => ZW R h n ψ w) := by
  have hprod : ∀ σ : Fin n → Bool, RCorrectAt
      (rprodL (fun v : Fin n => rWE (w v (σ v))) (List.finRange n)) C
      (fun R _ h => ((List.finRange n).map fun v => (w v (σ v)).ev h).prod) :=
    fun σ => rprodL_correct (fun v : Fin n => rWE (w v (σ v))) (List.finRange n) C
      (fun v R _ h => (w v (σ v)).ev h) 1 (fun v _ => rWE_correct (w v (σ v)) C)
      (fun v _ => rWE_regs (w v (σ v)))
  have hs := rsumL_correct
    (fun σ : Fin n → Bool => rprodL (fun v : Fin n => rWE (w v (σ v))) (List.finRange n))
    (univ.filter fun σ : Fin n → Bool => SatF ψ σ).toList C
    (fun σ R _ h => ((List.finRange n).map fun v => (w v (σ v)).ev h).prod) 2
    (fun σ _ => hprod σ)
    (fun σ _ => rprodL_regs _ _ 1 (fun v _ => rWE_regs _) le_rfl)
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
  unfold rbruteProg
  have hv : (fun (R : Type) [CommRing R] (h : Q → R) => ZW R h n ψ w)
      = (fun (R : Type) [CommRing R] (h : Q → R) =>
        (((univ.filter fun σ : Fin n → Bool => SatF ψ σ).toList).map fun σ =>
          ((List.finRange n).map fun v => (w v (σ v)).ev h).prod).sum) :=
    funext fun R => funext fun _ => funext fun h => (key R h).symm
  rw [hv]
  exact hs

theorem rbruteProg_regs (n : ℕ) (ψ : Fml) (w : Wts Q n) : RRegsIn (rbruteProg n ψ w) 3 := by
  unfold rbruteProg
  exact rsumL_regs _ _ 2 (fun σ _ => rprodL_regs _ _ 1 (fun v _ => rWE_regs _) le_rfl) (by norm_num)

theorem length_rbruteProg_le (n : ℕ) (ψ : Fml) (w : Wts Q n) (r : ℕ) :
    (rbruteProg n ψ w r).length ≤ bruteCost n := by
  unfold rbruteProg bruteCost
  rw [length_rsumL]
  have h1 : ∀ σ : Fin n → Bool,
      ((rprodL (fun v : Fin n => rWE (w v (σ v))) (List.finRange n)) (r + 1)).length + 1
        = 2 * n + 2 := by
    intro σ
    rw [length_rprodL]
    simp [length_rWE]
    omega
  set L := (univ.filter fun σ : Fin n → Bool => SatF ψ σ).toList with hLdef
  have hL : L.length ≤ 2 ^ n := by
    rw [hLdef, Finset.length_toList]
    calc _ ≤ (univ : Finset (Fin n → Bool)).card := Finset.card_filter_le _ _
      _ = 2 ^ n := by simp
  have hmap : (L.map fun σ =>
      ((rprodL (fun v : Fin n => rWE (w v (σ v))) (List.finRange n)) (r + 1)).length + 1).sum
        = L.length * (2 * n + 2) := by
    rw [List.map_congr_left (fun σ _ => h1 σ), List.map_const', List.sum_replicate, smul_eq_mul]
  rw [hmap]
  have hB := Nat.mul_le_mul_right (2 * n + 2) hL
  have hC : 2 ^ n * (2 * n + 2) ≤ 2 ^ n * (3 * n + 4) := Nat.mul_le_mul_left _ (by omega)
  omega

end

end RingCSP.Space2
