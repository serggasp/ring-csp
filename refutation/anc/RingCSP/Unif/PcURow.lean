module

public import RingCSP.Unif.PcUParts
public import RingCSP.Rcsp.PcA3Row

@[expose] public section

namespace RingCSP.Unif

open RingCSP.Rcsp RingCSP.Rcsp.Pc

/-- The summand indexed by `j = (i, σ)` (generic vectors). -/
private noncomputable def PcURow_G (a b f : V) (h : ℕ) (s : ℤ) (μ : Nat.Partition h)
    (j : RowIdx h s) : ℚ :=
  (-1 : ℚ) ^ (j.1 : ℕ) *
    coordE _ j.2.1 (vop (abr a h (j.1 : ℕ)) (s - h + (j.1 : ℕ)) f) *
    coordE h μ (vop b ((h : ℤ) - s - (j.1 : ℕ)) (eP j.2.1))

private theorem PcURow_swap (a b f : V) (h : ℕ) (s : ℤ) (μ : Nat.Partition h) (hf : f ∈ VE h) :
    coordE h μ (QsSwap a b h s f) = ∑ j, PcURow_G a b f h s μ j := by
  unfold QsSwap
  rw [LinearMap.sum_apply, map_sum, Finset.sum_range, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.smul_apply, LinearMap.comp_apply, map_smul, smul_eq_mul]
  set w := vop (abr a h (i : ℕ)) (s - h + (i : ℕ)) f with hw
  by_cases hsi : 0 ≤ s + ((i : ℕ) : ℤ)
  · have hwm : w ∈ VE (s + ((i : ℕ) : ℤ)).toNat := by
      have := vop_mem_VE (abr a h (i : ℕ)) (s - h + (i : ℕ)) h f hf (by omega)
      have e : (h : ℤ) + (s - h + (i : ℕ)) = s + ((i : ℕ) : ℤ) := by ring
      rwa [e] at this
    conv_lhs => rw [coordE_expand _ w hwm]
    rw [map_sum, map_sum, Finset.mul_sum]
    refine (Fintype.sum_equiv (Equiv.subtypeUnivEquiv (fun _ => hsi)).symm _ _ ?_)
    intro σ
    rw [map_smul, map_smul, smul_eq_mul]
    simp only [PcURow_G, Equiv.subtypeUnivEquiv_symm_apply]
    ring
  · rw [not_le] at hsi
    have hw0 : w = 0 := vop_eq_zero _ _ h _ hf (by omega)
    rw [hw0, map_zero, map_zero, mul_zero]
    exact (Fintype.sum_eq_zero _ fun σ => absurd σ.2 (by omega)).symm

private theorem PcURow_axU_mem_Lam (lam x : ℕ) : axU lam x ∈ Lam := Phi_Lam (dualF_mem_Lam _ _)

private theorem PcURow_axU_WtLe (lam x : ℕ) : WtLe (axU lam x) (hch lam) :=
  Phi_WtLe _ _ (dualF_mem_VE _ _)

private theorem PcURow_bvU_mem_Lam (lam v : ℕ) : bvU lam v ∈ Lam := eM_mem_Lam _

private theorem PcURow_bvU_mem_VE (lam v : ℕ) : bvU lam v ∈ VE (hch lam) := by
  have h := eM_mem_VE (muU lam v).parts
  rw [Nat.Partition.parts_sum] at h
  exact h

/-- The `RowIdx` of a member of `rowL`. -/
private noncomputable def PcURow_idx (h : ℕ) (s : ℤ) (p : ℕ × List ℕ) (hp : p ∈ rowL h s) :
    RowIdx h s :=
  ⟨⟨p.1, ((mem_rowL h s p).1 hp).1⟩, ⟨toPart _ p.2, ((mem_rowL h s p).1 hp).2.1⟩⟩

private theorem PcURow_idx_inj (h : ℕ) (s : ℤ) (p q : ℕ × List ℕ) (hp : p ∈ rowL h s)
    (hq : q ∈ rowL h s) (he : PcURow_idx h s p hp = PcURow_idx h s q hq) : p = q := by
  obtain ⟨a, l⟩ := p
  obtain ⟨b, l'⟩ := q
  have hp' := (mem_rowL h s _).1 hp
  have hq' := (mem_rowL h s _).1 hq
  simp only [PcURow_idx, Sigma.mk.injEq, Fin.mk.injEq] at he
  obtain ⟨rfl, he2⟩ := he
  have he3 := eq_of_heq he2
  simp only [Subtype.mk.injEq] at he3
  rw [toPart_injOn _ (l := l) (l' := l') hp'.2.2 hq'.2.2 he3]

private theorem PcURow_idx_congr (h : ℕ) (s : ℤ) (p q : ℕ × List ℕ) (hp : p ∈ rowL h s)
    (hq : q ∈ rowL h s) (he : p = q) : PcURow_idx h s p hp = PcURow_idx h s q hq := by
  subst he
  rfl

private theorem PcURow_term (lam θ x y u v ℓ : ℕ) (hx : x < 2 ^ lam) (hy : y < 2 ^ lam)
    (hu : u < 2 ^ lam) (hv : v < 2 ^ lam) (hℓ : ℓ < (rowL (hch lam) (sθ lam θ)).length) :
    ((frU lam θ x y ℓ * hrU lam θ u v ℓ : ℤ) : ℚ) =
      PcURow_G (axU lam x) (bvU lam v) (bvU lam y) (hch lam) (sθ lam θ) (muU lam u)
        (PcURow_idx _ _ _ (List.getElem_mem hℓ)) := by
  unfold frU hrU
  rw [if_pos ⟨hℓ, hx, hy⟩, if_pos ⟨hℓ, hu, hv⟩, List.getD_eq_getElem _ _ hℓ]
  push_cast
  rw [toZ_coordE (claim1 (abr_mem_Lam (PcURow_axU_mem_Lam lam x) _ _) _
      (PcURow_bvU_mem_Lam lam y)),
    toZ_coordE (claim1 (PcURow_bvU_mem_Lam lam v) _ (show eP _ ∈ Lam from eM_mem_Lam _))]
  rfl

/-- **PU03.** Row factorization (source (54)). -/
theorem ApcU_row (lam θ x y u v : ℕ) (hx : x < 2 ^ lam) (hy : y < 2 ^ lam) (hu : u < 2 ^ lam)
    (hv : v < 2 ^ lam) :
    ApcU lam θ x y u v = ∑ ℓ ∈ Finset.range (2 ^ crU lam θ), frU lam θ x y ℓ * hrU lam θ u v ℓ := by
  have hc : (rowL (hch lam) (sθ lam θ)).length ≤ 2 ^ crU lam θ :=
    Nat.le_pow_clog (by norm_num) _
  have key : ((ApcU lam θ x y u v : ℤ) : ℚ) =
      ((∑ ℓ ∈ Finset.range (2 ^ crU lam θ), frU lam θ x y ℓ * hrU lam θ u v ℓ : ℤ) : ℚ) := by
    unfold ApcU
    rw [if_pos ⟨hx, hy, hu, hv⟩,
      toZ_coordE (Qs_mem_Lam (PcURow_axU_mem_Lam lam x) (PcURow_bvU_mem_Lam lam v)
        (PcURow_bvU_mem_Lam lam y) _ _),
      ((lemma9 (axU lam x) (bvU lam v) (hch lam) (PcURow_bvU_mem_VE lam v)
        (PcURow_axU_WtLe lam x) (hch lam) (bvU lam y) (PcURow_bvU_mem_VE lam y)).1 _),
      PcURow_swap _ _ _ _ _ _ (PcURow_bvU_mem_VE lam y), Int.cast_sum]
    rw [← Finset.sum_subset (Finset.range_subset_range.mpr hc)]
    · symm
      refine Finset.sum_bij (fun ℓ hℓ => PcURow_idx _ _ _
        (List.getElem_mem (Finset.mem_range.mp hℓ))) ?_ ?_ ?_ ?_
      · intro ℓ _
        exact Finset.mem_univ _
      · intro ℓ₁ h₁ ℓ₂ h₂ he
        have h₁' := Finset.mem_range.mp h₁
        have h₂' := Finset.mem_range.mp h₂
        have := PcURow_idx_inj _ _ _ _ _ _ he
        exact (List.Nodup.getElem_inj_iff (rowL_nodup _ _)).1 this
      · intro j _
        obtain ⟨i, σ, hσ⟩ := j
        obtain ⟨l, hl, hlσ⟩ := toPart_surj _ σ
        have hmem : ((i : ℕ), l) ∈ rowL (hch lam) (sθ lam θ) :=
          (mem_rowL _ _ _).2 ⟨i.2, hσ, hl⟩
        obtain ⟨ℓ, hℓ, hget⟩ := List.mem_iff_getElem.1 hmem
        refine ⟨ℓ, Finset.mem_range.2 hℓ, ?_⟩
        rw [PcURow_idx_congr _ _ _ _ _ hmem hget]
        subst hlσ
        rfl
      · intro ℓ hℓ
        exact PcURow_term lam θ x y u v ℓ hx hy hu hv (Finset.mem_range.mp hℓ)
    · intro ℓ _ hℓ
      rw [Finset.mem_range, not_lt] at hℓ
      have : frU lam θ x y ℓ = 0 := by
        unfold frU
        rw [if_neg (by omega)]
      rw [this, zero_mul, Int.cast_zero]
  exact_mod_cast key

end RingCSP.Unif
