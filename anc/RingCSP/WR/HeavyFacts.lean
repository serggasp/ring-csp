module

public import RingCSP.WR.WRDefs

@[expose] public section

namespace RingCSP.WR

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecWRate Finset
open Groundwork Groundwork.Prog PaddedDescent.F VariableBound VariableBound.Net
open ClauseBound.ParityChecks (LD Vof)
open PaddedDescent.F.Mark (qv WfL occ)

variable {Q R : Type} [CommRing R]

private theorem WRM5_card_le (C : List (ℕ × Bool)) (n : ℕ) :
    (univ.filter fun v : Fin n => C.any (fun l => l.1 == v.val)).card ≤ C.length := by
  calc (univ.filter fun v : Fin n => C.any (fun l => l.1 == v.val)).card
      ≤ ((C.map Prod.fst).toFinset).card := by
        apply Finset.card_le_card_of_injOn (fun v : Fin n => v.val)
        · intro v hv
          simp only [Finset.coe_filter, Finset.mem_coe, Finset.mem_univ,
            true_and] at hv ⊢
          obtain ⟨l, hl, hlv⟩ := List.any_eq_true.mp hv
          simp only [beq_iff_eq] at hlv
          simp only [List.mem_toFinset, List.mem_map]
          exact ⟨l, hl, hlv⟩
        · intro a _ b _ hab
          exact Fin.ext hab
    _ ≤ (C.map Prod.fst).length := List.toFinset_card_le _
    _ = C.length := by simp

private theorem WRM5_sum_occ_le (n k : ℕ) : ∀ ψ : Fml, (∀ C ∈ ψ, C.length ≤ k) →
    ∑ v : Fin n, (Mark.occ ψ v.val).length ≤ k * ψ.length
  | [], _ => by simp [Mark.occ]
  | C :: ψ, hψ => by
    have ih := WRM5_sum_occ_le n k ψ (fun D hD => hψ D (List.mem_cons_of_mem _ hD))
    have hC := hψ C (List.mem_cons_self)
    have hsplit : ∀ v : Fin n, (Mark.occ (C :: ψ) v.val).length =
        (if C.any (fun l => l.1 == v.val) then 1 else 0) + (Mark.occ ψ v.val).length := by
      intro v
      unfold Mark.occ
      rw [List.filter_cons]
      split_ifs <;> simp [add_comm]
    simp only [hsplit, Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id, List.length_cons]
    have hcard := WRM5_card_le C n
    rw [Nat.mul_add, mul_one]
    omega

/-- Restriction does not increase the occurrences of a variable. -/
private theorem WRM5_occ_restr_le_occ {n : ℕ} (H : Finset (Fin n)) (α : Fin n → Bool) (ψ : Fml)
    (v : ℕ) : (Mark.occ (restr H α ψ) v).length ≤ (Mark.occ ψ v).length := by
  unfold Mark.occ restr
  rw [List.filter_map, List.length_map, List.filter_filter]
  apply List.Sublist.length_le
  apply List.monotone_filter_right ψ
  · intro C hC
    simp only [Bool.and_eq_true, Function.comp_apply] at hC
    obtain ⟨hQ, _⟩ := hC
    rw [List.any_eq_true] at hQ ⊢
    obtain ⟨l, hl, hlv⟩ := hQ
    exact ⟨l, (List.mem_filter.mp hl).1, hlv⟩

theorem occ_restr_le {k n : ℕ} (Δ : ℕ) (ψ : Fml) (hψ : WfL k n [ψ]) (α : Fin n → Bool) (v : ℕ) :
    (occ (restr (heavy n Δ ψ) α ψ) v).length ≤ Δ := by
  by_cases hcase : Δ < (occ ψ v).length
  · have hne : occ ψ v ≠ [] := by
      intro h
      rw [h] at hcase
      simp at hcase
    obtain ⟨C, hC⟩ := List.exists_mem_of_ne_nil _ hne
    have hC' := List.mem_filter.mp hC
    obtain ⟨l, hl, hlv⟩ := List.any_eq_true.mp hC'.2
    simp only [beq_iff_eq] at hlv
    have hvn : v < n := by
      have := (hψ ψ (List.mem_singleton_self ψ) C hC'.1).2.2 l hl
      omega
    have hvH : (⟨v, hvn⟩ : Fin n) ∈ heavy n Δ ψ := by
      unfold heavy
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcase⟩
    have hinH : inH (heavy n Δ ψ) v = true := by
      unfold inH
      exact decide_eq_true ⟨⟨v, hvn⟩, hvH, rfl⟩
    have hnil : occ (restr (heavy n Δ ψ) α ψ) v = [] := by
      unfold Mark.occ restr
      rw [List.filter_eq_nil_iff]
      intro C' hC' hQ
      obtain ⟨C0, _, rfl⟩ := List.mem_map.mp hC'
      simp only [List.any_eq_true, beq_iff_eq] at hQ
      obtain ⟨l', hl', hl'v⟩ := hQ
      have hnot := (List.mem_filter.mp hl').2
      rw [hl'v, hinH] at hnot
      simp at hnot
    rw [hnil]
    simp
  · have := WRM5_occ_restr_le_occ (heavy n Δ ψ) α ψ v
    omega

theorem length_restr_le {n : ℕ} (H : Finset (Fin n)) (α : Fin n → Bool) (ψ : Fml) :
    (restr H α ψ).length ≤ ψ.length := by
  unfold restr
  rw [List.length_map]
  exact List.length_filter_le _ _

theorem wfL_restr {k n : ℕ} (H : Finset (Fin n)) (α : Fin n → Bool) (ψ : Fml) (hψ : WfL k n [ψ])
    (hne : [] ∉ restr H α ψ) : WfL k n [restr H α ψ] := by
  intro L hL C hC
  rw [List.mem_singleton] at hL
  subst hL
  unfold restr at hC hne
  obtain ⟨C0, hC0, rfl⟩ := List.mem_map.mp hC
  have hC0ψ := (List.mem_filter.mp hC0).1
  have hwf := hψ ψ (List.mem_singleton_self ψ) C0 hC0ψ
  refine ⟨?_, ?_, ?_⟩
  · intro h
    apply hne
    exact List.mem_map.mpr ⟨C0, hC0, h⟩
  · exact le_trans (List.length_filter_le _ _) hwf.2.1
  · intro l hl
    exact hwf.2.2 l (List.mem_of_mem_filter hl)

theorem card_heavy_mul_le {k n : ℕ} (Δ : ℕ) (ψ : Fml) (hψ : WfL k n [ψ]) :
    (heavy n Δ ψ).card * (Δ + 1) ≤ k * ψ.length := by
  have hsum := WRM5_sum_occ_le n k ψ (fun C hC => (hψ ψ (List.mem_singleton_self ψ) C hC).2.1)
  calc (heavy n Δ ψ).card * (Δ + 1) = ∑ _v ∈ heavy n Δ ψ, (Δ + 1) := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ v ∈ heavy n Δ ψ, (Mark.occ ψ v.val).length := by
        apply Finset.sum_le_sum
        intro v hv
        have := (Finset.mem_filter.mp hv).2
        omega
    _ ≤ ∑ v : Fin n, (Mark.occ ψ v.val).length :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ ≤ k * ψ.length := hsum

theorem card_hAsg {n : ℕ} (H : Finset (Fin n)) : (hAsg H).card = 2 ^ H.card := by
  have hcard : (hAsg H).card = (Finset.univ : Finset (↥H → Bool)).card := by
    apply Finset.card_bij' (fun α _ => fun v : ↥H => α v.1)
      (fun g _ => fun v => if hv : v ∈ H then g ⟨v, hv⟩ else false)
    · intro α _
      exact Finset.mem_univ _
    · intro g _
      unfold hAsg
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv => ?_⟩
      simp [hv]
    · intro α hα
      have hα' := (Finset.mem_filter.mp hα).2
      funext v
      by_cases hv : v ∈ H
      · simp [hv]
      · simp [hv, hα' v hv]
    · intro g _
      funext v
      simp
  rw [hcard, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]

theorem zw_eq_zero_of_nil (h : Q → R) {n : ℕ} (ψ : Fml) (w : Wts Q n) (hψ : [] ∈ ψ) :
    ZW R h n ψ w = 0 := by
  unfold ZW
  refine Finset.sum_eq_zero fun σ _ => ?_
  rw [ite_eq_right_iff]
  intro hs
  obtain ⟨l, hl, _⟩ := hs [] hψ
  exact absurd hl (List.not_mem_nil)

end RingCSP.WR
