module

public import RingCSP.WR.WProduct

@[expose] public section

namespace RingCSP.WR

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecWRate Finset
open Groundwork Groundwork.Prog PaddedDescent.F VariableBound VariableBound.Net
open ClauseBound.ParityChecks (LD Vof)
open PaddedDescent.F.Mark (qv WfL occ)

variable {Q R : Type} [CommRing R]

theorem zw_chain (h : Q → R) {n : ℕ} (Φ : Fml) (w : Wts Q n) (L : List (Finset (Fin Φ.length)))
    (nb M ν : ℕ) (hX : AppVariables.Xsum (Vof (n := n) Φ) nb L = 0) (hν : 1 ≤ ν)
    (h2 : (2 : R) ^ ν = 0) (hM : ν - 1 + L.length ≤ M) :
    ZW R h n Φ w = ∑ σ : Fin n → Bool, uw h w σ *
      ((∑ S₀ ∈ (Vof (n := n) Φ σ).powerset with S₀.card ≤ nb, (-1) ^ S₀.card *
        ∑ S ∈ AppVariables.tup (Vof (n := n) Φ) L M σ, ∏ j, ParityChecks.sig (S j).card : ℤ) : R) := by
  have hsat : ∀ σ : Fin n → Bool, SatF Φ σ ↔ Vof (n := n) Φ σ = ∅ := by
    intro σ
    unfold SatF Vof
    rw [Finset.eq_empty_iff_forall_notMem]
    constructor
    · intro hS e he
      rw [Finset.mem_filter] at he
      have hmem : Φ.getD e.val [] ∈ Φ := by
        rw [List.getD_eq_getElem _ _ e.isLt]
        exact List.getElem_mem _
      obtain ⟨l, hl, hl'⟩ := hS _ hmem
      have hv := he.2
      unfold Mark.vio at hv
      rw [List.all_eq_true] at hv
      have := hv l hl
      rw [hl'] at this
      simp at this
    · intro hE C hC
      obtain ⟨i, hi, hCi⟩ := List.getElem_of_mem hC
      by_contra hn
      simp only [not_exists, not_and] at hn
      apply hE ⟨i, hi⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [List.getD_eq_getElem _ _ hi, hCi]
      unfold Mark.vio
      rw [List.all_eq_true]
      intro l hl
      simpa [bne_iff_ne] using hn l hl
  have hZ : ZW R h n Φ w = ∑ σ : Fin n → Bool,
      if Vof (n := n) Φ σ = ∅ then uw h w σ else 0 := by
    unfold ZW
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [hsat σ]
  rw [hZ, ← wprod (Vof (n := n) Φ) nb L (uw h w) hX]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Int.cast_mul, wcutoff (Vof (n := n) Φ) L hν h2 hM σ]
  congr 1
  unfold ParityChecks.eta
  push_cast
  rw [Finset.sum_mul]

end RingCSP.WR
