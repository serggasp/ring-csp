module

public import RingCSP.WR.Checks
public import RingCSP.WR.WChain
public import RingCSP.WR.WTuples
public import RingCSP.WR.WProf
public import RingCSP.WR.WVal

@[expose] public section

namespace RingCSP.WR

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecWRate Finset
open Groundwork Groundwork.Prog PaddedDescent.F VariableBound VariableBound.Net
open ClauseBound.ParityChecks (LD Vof)
open PaddedDescent.F.Mark (qv WfL occ)

variable {Q R : Type} [CommRing R]

theorem zw_sparse (h : Q → R) {k n Δ ν : ℕ} (Φ : Fml) (w : Wts Q n) (hk : 2 ≤ k)
    (hψ : WfL k n [Φ]) (hocc : ∀ v, (occ Φ v).length ≤ Δ) (hm : Φ.length ≤ Δ * n) (hΔ : 2 ≤ Δ)
    (hn : 29 * LD Δ + 19 ≤ n) (hν : 1 ≤ ν) (h2 : (2 : R) ^ ν = 0) :
    ZW R h n Φ w = ((admList k (gW n) n (nbW n Δ) (MW n Δ ν Φ) (Φ, chk n Δ Φ)).map
      fun y => VW R h (gW n) n (Φ, chk n Δ Φ) y w).sum := by
  classical
  have hC := chk_spec (k := k) Φ hψ hocc hm hΔ hn
  have hg : 0 < gW n := lt_of_lt_of_le two_pos (le_max_left _ _)
  have hlen : (chks (Φ, chk n Δ Φ)).length = (chk n Δ Φ).length := by
    simp [chks, chksD]
  have hM : ν - 1 + (chks (Φ, chk n Δ Φ)).length ≤ MW n Δ ν Φ := by
    have := hC.r_le
    unfold MW
    omega
  rw [zw_chain h Φ w (chks (Φ, chk n Δ Φ)) (nbW n Δ) (MW n Δ ν Φ) ν hC.xzero hν h2 hM]
  have hS : ∀ σ : Fin n → Bool,
      ((∑ S₀ ∈ (Vof (n := n) Φ σ).powerset with S₀.card ≤ nbW n Δ, (-1) ^ S₀.card *
        ∑ S ∈ AppVariables.tup (Vof (n := n) Φ) (chks (Φ, chk n Δ Φ)) (MW n Δ ν Φ) σ,
          ∏ j, ParityChecks.sig (S j).card : ℤ) : R) =
      ((∑ P ∈ (vset (Mark.ext σ) (Φ, chk n Δ Φ)).powerset,
        by classical exact (if Lim (nbW n Δ) (MW n Δ ν Φ) (Φ, chk n Δ Φ) true P then
          wt (Φ, chk n Δ Φ) true P else 0) : ℤ) : R) := by
    intro σ
    rw [sum_setsW hC.wf (nbW n Δ) (MW n Δ ν Φ) true σ]
    simp
  simp only [hS]
  rw [sum_prof hg hC.wf (nbW n Δ) (MW n Δ ν Φ) (uw h w)]
  congr 1
  refine List.map_congr_left fun y _ => ?_
  rw [vw_eq h y hg hC.wf w]

end RingCSP.WR
