/-
Proof of `enc:exposure` (v) (names) (Paper II, Appendix A): `EncExposureV`.
Does not depend on `TandonHyp`.
-/
import PaperII.Proofs.Enc6Exposure4

namespace PaperII.Batch6.Exposure5

open PaperII.Batch6 Expo CentroidsProof ExpoBase Exposure4 SimpleGraph

open Classical

variable {n : ℕ} {F : Frame n} {T : SimpleGraph (Fin n)} {Be : ℕ}

lemma mem_gcomp (G : SimpleGraph (Fin n)) (x z : Fin n) : z ∈ gcomp G x ↔ G.Reachable x z := by
  simp [gcomp]

lemma gcomp_eq_of_mem (G : SimpleGraph (Fin n)) {x z : Fin n} (h : z ∈ gcomp G x) :
    gcomp G z = gcomp G x := by
  rw [mem_gcomp] at h
  ext w; rw [mem_gcomp, mem_gcomp]
  exact ⟨fun hw => h.trans hw, fun hw => h.symm.trans hw⟩

lemma nu_mem (θ : Cutoff) (x : Fin n) : nu F T Be θ x ∈ compTheta F T θ x := by
  unfold nu
  split_ifs with h
  · exact Finset.mem_of_mem_inter_left (Finset.min'_mem _ h)
  · exact Finset.min'_mem _ _

variable (hh : H0 F T)
include hh

/-- A component of `T[Π]^{>θ}` without terminal is a component of `T^{>θ}`. -/
lemma comp_no_terminal {θ : Cutoff} {P : Finset (Fin n)} (hP : IsPiece F T Be P) {x : Fin n}
    (hx : x ∈ P) (hY : comp (above F T θ) P x ∩ terminalsOf F T Be P = ∅) :
    gcomp (above F T θ) x = comp (above F T θ) P x := by
  have hpP : ∀ v ∈ P, pieceOf F T Be v = P := fun v hv => pieceOf_eq hh hP hv
  have key : ∀ {a z : Fin n} (w : (above F T θ).Walk a z), a ∈ comp (above F T θ) P x →
      z ∈ comp (above F T θ) P x := by
    intro a z w
    induction w with
    | nil => exact id
    | @cons a a1 z hadj w ih =>
      intro ha
      apply ih
      have haP := comp_subset _ _ _ ha
      have hadj' := (above_adj T θ a a1).mp hadj
      by_cases ha1 : a1 ∈ P
      · rw [mem_comp] at ha ⊢
        refine ⟨ha.1, ha.2.trans (Adj.reachable ?_)⟩
        rw [restr_adj]; exact ⟨hadj, haP, ha1⟩
      · exfalso
        have hcut : IsCut F T Be a a1 := by
          refine ⟨hadj'.1, fun he => ha1 ?_⟩
          rw [hpP a haP] at he
          rw [he]; exact (pieceOf_spec hh Be a1).2
        have : a ∈ comp (above F T θ) P x ∩ terminalsOf F T Be P :=
          Finset.mem_inter.mpr ⟨ha, Finset.mem_filter.mpr ⟨haP, a1, hcut⟩⟩
        rw [hY] at this; simp at this
  ext z
  rw [mem_gcomp]
  constructor
  · rintro ⟨w⟩; exact key w (self_mem_comp _ _ hx)
  · intro hz
    exact ((mem_comp _ _ _ _).mp hz).2.mono (restr_le _ _)

/-- **Names**, in general form. -/
theorem names (θ : Cutoff) :
    (∀ x x', compTheta F T θ x = compTheta F T θ x' → nu F T Be θ x = nu F T Be θ x') ∧
    (∀ x x', nu F T Be θ x = nu F T Be θ x' → compTheta F T θ x = compTheta F T θ x') ∧
    ∀ P x, IsPiece F T Be P → x ∈ P →
      (comp (above F T θ) P x ∩ terminalsOf F T Be P = ∅ →
        compTheta F T θ x = comp (above F T θ) P x) ∧
      ∀ t ∈ comp (above F T θ) P x ∩ terminalsOf F T Be P,
        compTheta F T θ x ∩ terminals F T Be = gcomp (extAbove F T Be θ) t ∩ terminals F T Be := by
  refine ⟨fun x x' h => ?_, fun x x' h => ?_, fun P x hP hx => ⟨comp_no_terminal hh hP hx, ?_⟩⟩
  · unfold nu
    simp only [h]
  · have h1 := nu_mem (F := F) (T := T) (Be := Be) θ x
    have h2 := nu_mem (F := F) (T := T) (Be := Be) θ x'
    rw [h] at h1
    unfold compTheta at h1 h2 ⊢
    rw [← gcomp_eq_of_mem _ h1, gcomp_eq_of_mem _ h2]
  · intro t ht
    obtain ⟨htY, htT⟩ := Finset.mem_inter.mp ht
    have htT' : IsTerminal F T Be t := (Finset.mem_filter.mp htT).2
    have hxt : (above F T θ).Reachable x t := ((mem_comp _ _ _ _).mp htY).2.mono (restr_le _ _)
    unfold compTheta
    rw [← gcomp_eq_of_mem _ ((mem_gcomp _ _ _).mpr hxt)]
    ext u
    simp only [Finset.mem_inter, mem_gcomp, terminals, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨(terminals_reach hh θ htT' h2).mp h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨(terminals_reach hh θ htT' h2).mpr h1, h2⟩

end PaperII.Batch6.Exposure5

namespace PaperII.Batch6.Exposure5

open PaperII.Batch6 Expo

/-- **enc:exposure (v)**. -/
theorem encExposureV : EncExposureV := by
  intro n F T D Be hHyp _ θ
  exact names ⟨hHyp.1, hHyp.2.2.1⟩ θ

end PaperII.Batch6.Exposure5

#print axioms PaperII.Batch6.Exposure5.encExposureV
