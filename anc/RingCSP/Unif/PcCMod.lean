module

public import RingCSP.Unif.PcCHomO
public import RingCSP.Unif.PcCOps
public import RingCSP.Unif.PcCHch
public import RingCSP.Unif.PcCLoc
public import RingCSP.Unif.PcCVals

@[expose] public section

namespace RingCSP.Unif

open RingCSP.Rcsp RingCSP.Rcsp.Pc MvPolynomial

/-- The residue operations of the machine. -/
abbrev MOps (c1 lam : ℕ) : ROps ℕ := modOps (MC c1 lam) (invMod c1 lam)

private theorem PcCMod_MC_pos (c1 lam : ℕ) : 0 < MC c1 lam := by
  unfold MC; omega

private theorem PcCMod_bound (c1 lam : ℕ) (z : ℤ) (hb : |z| ≤ 2 ^ (2 ^ (c1 * lam))) :
    2 * |z| < (MC c1 lam : ℤ) := by
  have hh : 2 ≤ hchC lam := by rw [hchC_eq]; exact (hch_spec lam).1
  have hD : 2 ≤ DC lam := by
    unfold DC
    exact le_trans (by omega) (Nat.self_le_factorial _)
  have h1 : 2 ^ NC c1 lam ≤ DC lam ^ NC c1 lam := Nat.pow_le_pow_left hD _
  have h2 : (2 : ℕ) ^ NC c1 lam = 4 * 2 ^ (2 ^ (c1 * lam)) := by
    unfold NC; rw [pow_add]; ring
  have h3 : ((2 : ℕ) ^ (2 ^ (c1 * lam)) : ℤ) = (2 : ℤ) ^ (2 ^ (c1 * lam)) := by push_cast; rfl
  have h4 : (MC c1 lam : ℤ) ≥ 4 * (2 : ℤ) ^ (2 ^ (c1 * lam)) + 1 := by
    unfold MC
    have : (4 * 2 ^ (2 ^ (c1 * lam)) : ℕ) ≤ DC lam ^ NC c1 lam := h2 ▸ h1
    have : ((4 * 2 ^ (2 ^ (c1 * lam)) : ℕ) : ℤ) ≤ ((DC lam ^ NC c1 lam : ℕ) : ℤ) := by exact_mod_cast this
    push_cast at this ⊢
    linarith
  have h5 : (0 : ℤ) ≤ 2 ^ (2 ^ (c1 * lam)) := by positivity
  have := abs_nonneg z
  linarith

private theorem PcCMod_signed (M : ℕ) [NeZero M] (z : ℤ) (hb : 2 * |z| < (M : ℤ)) :
    signedOf M ((z : ZMod M).val) = z := by
  have hM : (0 : ℤ) < M := by have := abs_nonneg z; linarith
  have hv : ((z : ZMod M).val : ℤ) = z % (M : ℤ) := ZMod.val_intCast z
  unfold signedOf
  rcases le_or_gt 0 z with hz | hz
  · rw [abs_of_nonneg hz] at hb
    have hm : z % (M : ℤ) = z := Int.emod_eq_of_lt hz (by linarith)
    rw [hm] at hv
    have : 2 * (z : ZMod M).val < M := by omega
    rw [ite_eq_left_iff.mpr (fun h => absurd this h), hv]
  · rw [abs_of_neg hz] at hb
    have hm : z % (M : ℤ) = z + M := by
      rw [← Int.add_emod_right]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [hm] at hv
    have : ¬ 2 * (z : ZMod M).val < M := by omega
    simp only [this, ite_false]; rw [hv]; ring

private theorem PcCMod_core (c1 lam : ℕ) (z : ℤ) (hb : |z| ≤ 2 ^ (2 ^ (c1 * lam)))
    (P : ∀ {α : Type}, ROps α → List (List α) → List (List α) → α)
    (hnat : ∀ {α β : Type} (A : ROps α) (B : ROps β) (f : α → β) (K : ℕ), A.Hom B f K →
      ∀ ht et, f (P A ht et) = P B (ht.map (List.map f)) (et.map (List.map f)))
    (hQ : P QOps (hTab QOps (4 * hchC lam)) (eTab QOps (4 * hchC lam)) = (z : ℚ)) :
    signedOf (MC c1 lam) (P (MOps c1 lam) (hTab (MOps c1 lam) (4 * hchC lam))
      (eTab (MOps c1 lam) (4 * hchC lam))) = z := by
  obtain ⟨R, _, invR, ψ₁, ψ₂, hinj, hinv⟩ := common_ring c1 lam
  have : NeZero (MC c1 lam) := ⟨(PcCMod_MC_pos c1 lam).ne'⟩
  set K := 4 * hchC lam + 1
  have hK : 4 * hchC lam ≤ K := Nat.le_succ _
  have hom1 : (ringOps R invR).Hom QOps ψ₁ K :=
    ringOps_hom ψ₁ invR _ K (fun k h1 h2 => (hinv k h1 h2).1)
  have hom2 : (ringOps R invR).Hom
      (ringOps (ZMod (MC c1 lam)) (fun k => ((invMod c1 lam k : ℕ) : ZMod (MC c1 lam)))) ψ₂ K :=
    ringOps_hom ψ₂ invR _ K (fun k h1 h2 => (hinv k h1 h2).2)
  have hom3 : (ringOps (ZMod (MC c1 lam)) (fun k => ((invMod c1 lam k : ℕ) : ZMod (MC c1 lam)))).Hom
      (MOps c1 lam) ZMod.val K := by
    refine val_hom _ _ _ K (fun k _ _ => ?_)
    rw [ZMod.val_natCast]
    apply Nat.mod_eq_of_lt
    unfold invMod
    exact Nat.mod_lt _ (PcCMod_MC_pos c1 lam)
  set a := P (ringOps R invR) (hTab (ringOps R invR) (4 * hchC lam))
    (eTab (ringOps R invR) (4 * hchC lam))
  have e1 : ψ₁ a = (z : ℚ) := by
    rw [hnat _ _ _ _ hom1, hom1.map_hTab _ hK, hom1.map_eTab _ hK, hQ]
  have ea : a = (z : R) := hinj (by rw [e1, map_intCast])
  have e2 : (ψ₂ a).val = P (MOps c1 lam) (hTab (MOps c1 lam) (4 * hchC lam))
      (eTab (MOps c1 lam) (4 * hchC lam)) := by
    rw [hnat _ _ _ _ hom2, hom2.map_hTab _ hK, hom2.map_eTab _ hK, hnat _ _ _ _ hom3,
      hom3.map_hTab _ hK, hom3.map_eTab _ hK]
  rw [← e2, ea, map_intCast]
  exact PcCMod_signed _ z (PcCMod_bound c1 lam z hb)

/-- **PC16.** `A_θ`. -/
theorem signedOf_AC (c1 lam θ x y u v : ℕ) (hx : x < 2 ^ lam) (hy : y < 2 ^ lam)
    (hu : u < 2 ^ lam) (hv : v < 2 ^ lam) (hb : |ApcU lam θ x y u v| ≤ 2 ^ (2 ^ (c1 * lam))) :
    signedOf (MC c1 lam) (AC (MOps c1 lam) (hchC lam) (hTab (MOps c1 lam) (4 * hchC lam))
      (eTab (MOps c1 lam) (4 * hchC lam)) θ x y u v) = ApcU lam θ x y u v := by
  exact PcCMod_core c1 lam _ hb (fun A ht et => AC A (hchC lam) ht et θ x y u v)
    (fun _ _ _ _ hf _ _ => hf.map_AC _ _ _ _ _ _ _ _ ) (by rw [hchC_eq]; exact AC_eq lam θ x y u v hx hy hu hv)

/-- **PC16.** The row factors (left). -/
theorem signedOf_frC (c1 lam θ x y ℓ : ℕ) (hℓ : ℓ < (rowL (hch lam) (sθ lam θ)).length)
    (hx : x < 2 ^ lam) (hy : y < 2 ^ lam) (hb : |frU lam θ x y ℓ| ≤ 2 ^ (2 ^ (c1 * lam))) (hθ : θ ≤ 4 * hch lam) :
    signedOf (MC c1 lam) (frC (MOps c1 lam) (hchC lam) (hTab (MOps c1 lam) (4 * hchC lam))
      (eTab (MOps c1 lam) (4 * hchC lam)) θ x y ℓ) = frU lam θ x y ℓ := by
  exact PcCMod_core c1 lam _ hb (fun A ht et => frC A (hchC lam) ht et θ x y ℓ)
    (fun _ _ _ _ hf _ _ => hf.map_frC _ _ _ _ _ _ _ ) (by rw [hchC_eq]; exact frC_eq lam θ x y ℓ hℓ hx hy hθ)

/-- **PC16.** The row factors (right). -/
theorem signedOf_hrC (c1 lam θ u v ℓ : ℕ) (hℓ : ℓ < (rowL (hch lam) (sθ lam θ)).length)
    (hu : u < 2 ^ lam) (hv : v < 2 ^ lam) (hb : |hrU lam θ u v ℓ| ≤ 2 ^ (2 ^ (c1 * lam))) (hθ : θ ≤ 4 * hch lam) :
    signedOf (MC c1 lam) (hrC (MOps c1 lam) (hchC lam) (hTab (MOps c1 lam) (4 * hchC lam))
      (eTab (MOps c1 lam) (4 * hchC lam)) θ u v ℓ) = hrU lam θ u v ℓ := by
  exact PcCMod_core c1 lam _ hb (fun A ht et => hrC A (hchC lam) ht et θ u v ℓ)
    (fun _ _ _ _ hf _ _ => hf.map_hrC _ _ _ _ _ _ _ ) (by rw [hchC_eq]; exact hrC_eq lam θ u v ℓ hℓ hu hv hθ)

/-- **PC16.** The column factors (left). -/
theorem signedOf_fcC (c1 lam θ x u ℓ : ℕ) (hℓ : ℓ < (colL (hch lam) (sθ lam θ)).length)
    (hx : x < 2 ^ lam) (hu : u < 2 ^ lam) (hb : |fcU lam θ x u ℓ| ≤ 2 ^ (2 ^ (c1 * lam))) :
    signedOf (MC c1 lam) (fcC (MOps c1 lam) (hchC lam) (hTab (MOps c1 lam) (4 * hchC lam))
      (eTab (MOps c1 lam) (4 * hchC lam)) θ x u ℓ) = fcU lam θ x u ℓ := by
  exact PcCMod_core c1 lam _ hb (fun A ht et => fcC A (hchC lam) ht et θ x u ℓ)
    (fun _ _ _ _ hf _ _ => hf.map_fcC _ _ _ _ _ _ _ ) (by rw [hchC_eq]; exact fcC_eq lam θ x u ℓ hℓ hx hu)

/-- **PC16.** The column factors (right). -/
theorem signedOf_hcC (c1 lam θ y v ℓ : ℕ) (hℓ : ℓ < (colL (hch lam) (sθ lam θ)).length)
    (hy : y < 2 ^ lam) (hv : v < 2 ^ lam) (hb : |hcU lam θ y v ℓ| ≤ 2 ^ (2 ^ (c1 * lam))) :
    signedOf (MC c1 lam) (hcC (MOps c1 lam) (hchC lam) (hTab (MOps c1 lam) (4 * hchC lam))
      (eTab (MOps c1 lam) (4 * hchC lam)) θ y v ℓ) = hcU lam θ y v ℓ := by
  exact PcCMod_core c1 lam _ hb (fun A ht et => hcC A (hchC lam) ht et θ y v ℓ)
    (fun _ _ _ _ hf _ _ => hf.map_hcC _ _ _ _ _ _ _ ) (by rw [hchC_eq]; exact hcC_eq lam θ y v ℓ hℓ hy hv)

end RingCSP.Unif
