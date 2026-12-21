module

public import RingCSP.WR.WRDefs
public import RingCSP.Group3W.WSpars
public import RingCSP.Main.Sparsify

@[expose] public section

namespace RingCSP.WR

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecWRate Finset
open Groundwork Groundwork.Prog PaddedDescent.F VariableBound VariableBound.Net
open ClauseBound.ParityChecks (LD Vof)
open PaddedDescent.F.Mark (qv WfL occ)

variable {Q R : Type} [CommRing R]

/-- Exchange of a sum over assignments with a sum over a list. -/
private theorem WRM3_swap {M α : Type} [AddCommMonoid M] {n : ℕ} (L : List α)
    (g : α → (Fin n → Bool) → M) :
    ∑ σ : Fin n → Bool, (L.map fun y => g y σ).sum = (L.map fun y => ∑ σ, g y σ).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

theorem zw_spars (h : Q → R) (k s n : ℕ) (hk : 1 ≤ k) (hs : UniformInK.s0U k ≤ s) (ψ : Fml)
    (hψ : WfL k n [ψ]) (w : Wts Q n) :
    ZW R h n ψ w = ((RingCSP.Main.spLeaves k s n ψ).map fun y => ZW R h n (RingCSP.Main.leafG y) w).sum := by
  have hψ' : ∀ cl ∈ ψ, cl ≠ [] ∧ cl.length ≤ k ∧ ∀ l ∈ cl, l.1 < n :=
    fun cl hcl => hψ ψ (List.mem_singleton_self ψ) cl hcl
  -- the evaluation of a renamed formula is the satisfaction predicate
  have hev : ∀ (G : Fml) (σ : Fin n → Bool), Front.RCNF.eval G (RingCSP.Group3W.extB σ) = true ↔ SatF G σ := by
    intro G σ
    unfold Front.RCNF.eval
    rw [List.all_eq_true]
    simp only [SatF, Front.RCNF.clauseEval, List.any_eq_true, beq_iff_eq, Mark.ext, RingCSP.Group3W.extB]
  -- pointwise identity in `ℤ`, from `wspars_sum` with the indicator of `σ₀`
  have hpt : ∀ σ₀ : Fin n → Bool,
      (if SatF ψ σ₀ then (1 : ℤ) else 0) =
        ((RingCSP.Main.spLeaves k s n ψ).map fun y => if SatF (RingCSP.Main.leafG y) σ₀ then (1 : ℤ) else 0).sum := by
    intro σ₀
    have h := RingCSP.Group3W.wspars_sum k s n hk hs ψ hψ' (fun a => if a = σ₀ then (1 : ℤ) else 0)
    have hsum : ∀ (G : Fml), (∑ a : Fin n → Bool,
        if Front.RCNF.eval G (RingCSP.Group3W.extB a) = true then (if a = σ₀ then (1 : ℤ) else 0) else 0)
        = if SatF G σ₀ then (1 : ℤ) else 0 := by
      intro G
      rw [Finset.sum_eq_single σ₀]
      · simp [hev]
      · intro b _ hb
        simp [hb]
      · intro h0; exact absurd (Finset.mem_univ σ₀) h0
    simp only [hsum] at h
    exact h
  -- multiply by the weight and exchange the sums
  -- exchange of a sum over assignments with a sum over a list
  unfold ZW
  rw [← WRM3_swap (RingCSP.Main.spLeaves k s n ψ)
    (fun y σ => if SatF (RingCSP.Main.leafG y) σ then uw h w σ else 0)]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hc : ((if SatF ψ σ then (1 : R) else 0)) =
      ((RingCSP.Main.spLeaves k s n ψ).map fun y => if SatF (RingCSP.Main.leafG y) σ then (1 : R) else 0).sum := by
    have := congrArg (Int.cast : ℤ → R) (hpt σ)
    rw [Int.cast_list_sum, List.map_map] at this
    push_cast at this
    simpa [Function.comp_def] using this
  calc (if SatF ψ σ then uw h w σ else 0) = (if SatF ψ σ then (1 : R) else 0) * uw h w σ := by
        split_ifs <;> simp
    _ = ((RingCSP.Main.spLeaves k s n ψ).map fun y => if SatF (RingCSP.Main.leafG y) σ then (1 : R) else 0).sum
          * uw h w σ := by rw [hc]
    _ = ((RingCSP.Main.spLeaves k s n ψ).map fun y => if SatF (RingCSP.Main.leafG y) σ then uw h w σ else 0).sum := by
        rw [← List.sum_map_mul_right]
        congr 1
        refine List.map_congr_left fun y _ => ?_
        split_ifs <;> simp

theorem spars_facts (k s n : ℕ) (hk : 1 ≤ k) (hs : UniformInK.s0U k ≤ s) (ψ : Fml)
    (hψ : WfL k n [ψ]) :
    (RingCSP.Main.spLeaves k s n ψ).length ≤ 2 ^ (n / 2 ^ s + 1) ∧
      ∀ y ∈ RingCSP.Main.spLeaves k s n ψ, WfL k n [RingCSP.Main.leafG y] ∧
        (RingCSP.Main.leafG y).length ≤ 2 ^ UniformInK.betaU k s * n := by
  have hψ' : ∀ cl ∈ ψ, cl ≠ [] ∧ cl.length ≤ k ∧ ∀ l ∈ cl, l.1 < n :=
    fun cl hcl => hψ ψ (List.mem_singleton_self ψ) cl hcl
  obtain ⟨h1, h2, -⟩ := RingCSP.Main.spLeaves_spec k s n hk hs ψ hψ'
  refine ⟨h1, fun y hy => ?_⟩
  obtain ⟨-, -, hwf, hcl, hlen⟩ := h2 y hy
  refine ⟨?_, hlen⟩
  intro L hL C hC
  rw [List.mem_singleton] at hL
  subst hL
  exact ⟨(hcl C hC).1, (hcl C hC).2, fun l hl => hwf C hC l hl⟩

end RingCSP.WR
