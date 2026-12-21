module

public import RingCSP.WR.WRDefs

@[expose] public section

namespace RingCSP.WR

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecWRate Finset
open Groundwork Groundwork.Prog PaddedDescent.F VariableBound VariableBound.Net
open ClauseBound.ParityChecks (LD Vof)
open PaddedDescent.F.Mark (qv WfL occ)

variable {Q R : Type} [CommRing R]

/-- Two assignments agreeing on `H` give the same weight at `σ` (heavy weights at `σ`). -/
private theorem WRM4_uw_wR {n : ℕ} (h : Q → R) (H : Finset (Fin n)) (w : Wts Q n)
    (α σ : Fin n → Bool) (hα : ∀ v ∈ H, α v = σ v) :
    uw h (wR w H α) σ = uw h w σ := by
  unfold uw
  refine Finset.prod_congr rfl fun v _ => ?_
  unfold wR
  by_cases hv : v ∈ H
  · simp [hv, hα v hv]
  · simp [hv]

/-- A fixed assignment `α` with `α ≠ σ` on `H` kills the weight at `σ`. -/
private theorem WRM4_uw_zero {n : ℕ} (h : Q → R) (H : Finset (Fin n)) (w : Wts Q n)
    (α σ : Fin n → Bool) (v : Fin n) (hv : v ∈ H) (hne : α v ≠ σ v) :
    uw h (wR w H α) σ = 0 := by
  unfold uw
  refine Finset.prod_eq_zero (Finset.mem_univ v) ?_
  simp [wR, hv, WE.ev, hne.symm]

/-- The heavy literals of `α` and `σ` agree when `α = σ` on `H`. -/
private theorem WRM4_ext_eq {n : ℕ} (H : Finset (Fin n)) (α σ : Fin n → Bool)
    (hα : ∀ v ∈ H, α v = σ v) (x : ℕ) (hx : inH H x = true) :
    Mark.ext α x = Mark.ext σ x := by
  unfold inH at hx
  simp only [decide_eq_true_eq] at hx
  obtain ⟨v, hv, rfl⟩ := hx
  simp [Mark.ext, hα v hv]

/-- Fixing the heavy variables as `σ` does keeps satisfiability. -/
private theorem WRM4_satF_restr {n : ℕ} (H : Finset (Fin n)) (α σ : Fin n → Bool)
    (ψ : Fml) (hα : ∀ v ∈ H, α v = σ v) :
    SatF (restr H α ψ) σ ↔ SatF ψ σ := by
  unfold SatF restr
  constructor
  · intro hs C hC
    by_cases hP : C.any (fun l => inH H l.1 && (Mark.ext α l.1 == l.2)) = true
    · obtain ⟨l, hl, hl'⟩ := List.any_eq_true.mp hP
      simp only [Bool.and_eq_true, beq_iff_eq] at hl'
      exact ⟨l, hl, by rw [← WRM4_ext_eq H α σ hα l.1 hl'.1]; exact hl'.2⟩
    · have hPf : C.any (fun l => inH H l.1 && (Mark.ext α l.1 == l.2)) = false :=
        Bool.eq_false_iff.mpr hP
      have hP' : !(C.any (fun l => inH H l.1 && (Mark.ext α l.1 == l.2))) = true := by
        rw [hPf]; rfl
      obtain ⟨l, hl, hsat⟩ := hs (C.filter fun l => !inH H l.1)
        (List.mem_map.mpr ⟨C, List.mem_filter.mpr ⟨hC, hP'⟩, rfl⟩)
      exact ⟨l, (List.mem_filter.mp hl).1, hsat⟩
  · intro hs C' hC'
    obtain ⟨C, hC2, rfl⟩ := List.mem_map.mp hC'
    obtain ⟨hC, hP'⟩ := List.mem_filter.mp hC2
    obtain ⟨l, hl, hsat⟩ := hs C hC
    by_cases hheavy : inH H l.1 = true
    · exfalso
      have hP : C.any (fun l => inH H l.1 && (Mark.ext α l.1 == l.2)) = true := by
        rw [List.any_eq_true]
        refine ⟨l, hl, ?_⟩
        simp only [hheavy, Bool.true_and, beq_iff_eq]
        rw [WRM4_ext_eq H α σ hα l.1 hheavy]
        exact hsat
      simp [hP] at hP'
    · refine ⟨l, List.mem_filter.mpr ⟨hl, ?_⟩, hsat⟩
      simpa using hheavy

theorem zw_heavy (h : Q → R) {n : ℕ} (H : Finset (Fin n)) (ψ : Fml) (w : Wts Q n) :
    ZW R h n ψ w = ∑ α ∈ hAsg H, ZW R h n (restr H α ψ) (wR w H α) := by
  unfold ZW
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  -- the unique heavy-fixing `α0` agreeing with `σ` on `H`
  set α0 : Fin n → Bool := fun v => if v ∈ H then σ v else false with hα0def
  have hα0mem : α0 ∈ hAsg H := by
    unfold hAsg
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv => ?_⟩
    simp [hα0def, hv]
  have hα0 : ∀ v ∈ H, α0 v = σ v := fun v hv => by simp [hα0def, hv]
  have hsum : ∑ α ∈ hAsg H, (if SatF (restr H α ψ) σ then uw h (wR w H α) σ else 0)
      = if SatF (restr H α0 ψ) σ then uw h (wR w H α0) σ else 0 := by
    apply Finset.sum_eq_single α0
    · intro α hα hne
      have hex : ∃ v ∈ H, α v ≠ σ v := by
        by_contra hcon
        push Not at hcon
        apply hne
        funext v
        by_cases hv : v ∈ H
        · simp [hα0def, hv, hcon v hv]
        · have hαv := (Finset.mem_filter.mp hα).2 v hv
          simp [hα0def, hv, hαv]
      obtain ⟨v, hv, hne'⟩ := hex
      rw [WRM4_uw_zero h H w α σ v hv hne']
      simp
    · intro hn
      exact absurd hα0mem hn
  rw [hsum]
  by_cases hs : SatF ψ σ
  · rw [if_pos hs, if_pos ((WRM4_satF_restr H α0 σ ψ hα0).mpr hs),
      WRM4_uw_wR h H w α0 σ hα0]
  · rw [if_neg hs, if_neg (fun h' => hs ((WRM4_satF_restr H α0 σ ψ hα0).mp h'))]

end RingCSP.WR
