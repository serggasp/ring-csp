module

public import RingCSP.Unif.PcUParts
public import RingCSP.Rcsp.PcA1Int
public import RingCSP.Rcsp.PcA1Mem
public import RingCSP.Rcsp.PcL7Lemma9
public import RingCSP.Rcsp.PcD6Dual

@[expose] public section

namespace RingCSP.Unif

open RingCSP.Rcsp RingCSP.Rcsp.Pc
open MvPolynomial

private theorem PcUSum_fx_mem_VE (lam x : ℕ) : dualF (hch lam) (muU lam x) ∈ VE (hch lam) :=
  dualF_mem_VE _ _

private theorem PcUSum_ax_mem_Lam (lam x : ℕ) : axU lam x ∈ Lam :=
  Phi_Lam (dualF_mem_Lam _ _)

private theorem PcUSum_ax_WtLe (lam x : ℕ) : WtLe (axU lam x) (hch lam) :=
  Phi_WtLe _ _ (PcUSum_fx_mem_VE lam x)

private theorem PcUSum_bv_mem_Lam (lam v : ℕ) : bvU lam v ∈ Lam :=
  eM_mem_Lam _

private theorem PcUSum_bv_mem_VE (lam v : ℕ) : bvU lam v ∈ VE (hch lam) := by
  have h := eM_mem_VE (muU lam v).parts
  rw [Nat.Partition.parts_sum] at h
  exact h

private theorem PcUSum_hall_fx_bv (lam x v : ℕ) (hx : x < 2 ^ lam) (hv : v < 2 ^ lam) :
    hall (dualF (hch lam) (muU lam x)) (bvU lam v) = if x = v then 1 else 0 := by
  unfold bvU
  rw [hall_dualF]
  by_cases hxv : x = v
  · subst hxv
    simp
  · have hne : muU lam x ≠ muU lam v := fun h => hxv (muU_inj lam x v hx hv h)
    simp [hne, hxv]

/-- **PU02.** The pieces sum to `T`. -/
theorem ApcU_sum (lam x y u v : ℕ) (hx : x < 2 ^ lam) (hy : y < 2 ^ lam) (hu : u < 2 ^ lam)
    (hv : v < 2 ^ lam) :
    ∑ θ ∈ Finset.range (4 * hch lam + 1), ApcU lam θ x y u v =
      if x = v ∧ y = u then 1 else 0 := by
  set h := hch lam with hh
  have hbox : x < 2 ^ lam ∧ y < 2 ^ lam ∧ u < 2 ^ lam ∧ v < 2 ^ lam := ⟨hx, hy, hu, hv⟩
  have hL := (lemma9 (axU lam x) (bvU lam v) h (PcUSum_bv_mem_VE lam v) (PcUSum_ax_WtLe lam x) h (bvU lam y)
    (PcUSum_bv_mem_VE lam y)).2.2.2
  have hreidx : ∑ θ ∈ Finset.range (4 * h + 1),
      coordE h (muU lam u) (Qs (axU lam x) (bvU lam v) h (sθ lam θ) (bvU lam y)) =
      ∑ s ∈ Finset.Icc (-((h + h : ℕ) : ℤ)) ((h + h : ℕ) : ℤ),
        coordE h (muU lam u) (Qs (axU lam x) (bvU lam v) h s (bvU lam y)) := by
    refine Finset.sum_nbij' (fun θ => sθ lam θ) (fun s => (s + 2 * (h : ℤ)).toNat) ?_ ?_ ?_ ?_ ?_
    · intro θ hθ
      simp only [Finset.mem_range] at hθ
      simp only [Finset.mem_Icc, sθ, ← hh]
      push_cast; omega
    · intro s hs
      simp only [Finset.mem_Icc] at hs
      push_cast at hs
      simp only [Finset.mem_range]
      omega
    · intro θ _
      simp only [sθ, ← hh]
      omega
    · intro s hs
      simp only [Finset.mem_Icc] at hs
      push_cast at hs
      simp only [sθ, ← hh]
      omega
    · intro θ _; rfl
  have hq : ((∑ θ ∈ Finset.range (4 * h + 1), ApcU lam θ x y u v : ℤ) : ℚ) =
      ((if x = v ∧ y = u then 1 else 0 : ℤ) : ℚ) := by
    rw [Int.cast_sum]
    have : ∀ θ ∈ Finset.range (4 * h + 1), ((ApcU lam θ x y u v : ℤ) : ℚ) =
        coordE h (muU lam u) (Qs (axU lam x) (bvU lam v) h (sθ lam θ) (bvU lam y)) := by
      intro θ _
      unfold ApcU
      simp only [hbox, and_self, ↓reduceIte]
      exact toZ_coordE (Qs_mem_Lam (PcUSum_ax_mem_Lam lam x) (PcUSum_bv_mem_Lam lam v) (PcUSum_bv_mem_Lam lam y) _ _)
        _ _
    rw [Finset.sum_congr rfl this, hreidx, ← map_sum, hL]
    rw [axU, vop_Phi _ _ _ (PcUSum_fx_mem_VE lam x) (PcUSum_bv_mem_VE lam v), coeff_zero_C, PcUSum_hall_fx_bv lam x v hx hv,
      map_smul, bvU, coordE_eP]
    by_cases hxv : x = v
    · by_cases hyu : y = u
      · subst hxv hyu; simp
      · have : muU lam y ≠ muU lam u := fun e => hyu (muU_inj lam y u hy hu e)
        simp [this, hyu]
    · simp [hxv]
  exact_mod_cast hq

end RingCSP.Unif
