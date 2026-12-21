module

public import RingCSP.Rcsp.PiecesDefs
public import RingCSP.Rcsp.PcA1Int
public import RingCSP.Rcsp.PcA1Mem
public import RingCSP.Rcsp.PcL7Lemma9
public import RingCSP.Rcsp.PcT1Lemma10
public import RingCSP.Rcsp.PcB3Lam

@[expose] public section

namespace RingCSP.Rcsp.Pc

open MvPolynomial

theorem Apc_sum (lam x y u v : ℕ) (hx : x < 2 ^ lam) (hy : y < 2 ^ lam) (hu : u < 2 ^ lam)
    (hv : v < 2 ^ lam) :
    ∑ θ ∈ Finset.range (4 * hch lam + 1), Apc lam θ x y u v =
      if x = v ∧ y = u then 1 else 0 := by
  set h := hch lam with hh
  have hbox : x < 2 ^ lam ∧ y < 2 ^ lam ∧ u < 2 ^ lam ∧ v < 2 ^ lam := ⟨hx, hy, hu, hv⟩
  have hL := (lemma9 (ax lam x) (bv lam v) h (bv_mem_VE lam v) (ax_WtLe lam x) h (bv lam y)
    (bv_mem_VE lam y)).2.2.2
  have hreidx : ∑ θ ∈ Finset.range (4 * h + 1),
      coordE h (muP lam u) (Qs (ax lam x) (bv lam v) h (sθ lam θ) (bv lam y)) =
      ∑ s ∈ Finset.Icc (-((h + h : ℕ) : ℤ)) ((h + h : ℕ) : ℤ),
        coordE h (muP lam u) (Qs (ax lam x) (bv lam v) h s (bv lam y)) := by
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
  have hq : ((∑ θ ∈ Finset.range (4 * h + 1), Apc lam θ x y u v : ℤ) : ℚ) =
      ((if x = v ∧ y = u then 1 else 0 : ℤ) : ℚ) := by
    rw [Int.cast_sum]
    have : ∀ θ ∈ Finset.range (4 * h + 1), ((Apc lam θ x y u v : ℤ) : ℚ) =
        coordE h (muP lam u) (Qs (ax lam x) (bv lam v) h (sθ lam θ) (bv lam y)) := by
      intro θ _
      unfold Apc
      simp only [hbox, and_self, ↓reduceIte]
      exact toZ_coordE (Qs_mem_Lam (ax_mem_Lam lam x) (bv_mem_Lam lam v) (bv_mem_Lam lam y) _ _)
        _ _
    rw [Finset.sum_congr rfl this, hreidx, ← map_sum, hL]
    rw [ax, vop_Phi _ _ _ (fx_mem_VE lam x) (bv_mem_VE lam v), coeff_zero_C, hall_fx_bv lam x v hx hv,
      map_smul, bv, coordE_eP]
    by_cases hxv : x = v
    · by_cases hyu : y = u
      · subst hxv hyu; simp
      · have : muP lam y ≠ muP lam u := fun e => hyu (muP_inj lam y u hy hu e)
        simp [this, hyu]
    · simp [hxv]
  exact_mod_cast hq

end RingCSP.Rcsp.Pc
