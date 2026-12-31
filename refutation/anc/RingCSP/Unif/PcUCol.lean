module

public import RingCSP.Unif.PcUParts
public import RingCSP.Rcsp.PcA3Col
public import RingCSP.Rcsp.PcA1Mem

@[expose] public section

namespace RingCSP.Unif

open RingCSP.Rcsp RingCSP.Rcsp.Pc
open MvPolynomial

private theorem PcUCol_inner (A b ey : V) (h : ℕ) (hey : ey ∈ VE h) (s : ℤ) (i : ℕ) (r : ℤ)
    (ν : Nat.Partition h) :
    coordE h ν (vop A r (vop b ((h : ℤ) - s - i) ey)) =
      ∑ σ : PZ (2 * (h : ℤ) - s - i),
        coordE h ν (vop A r (eP σ.1)) * coordE _ σ.1 (vop b ((h : ℤ) - s - i) ey) := by
  by_cases hz : 0 ≤ 2 * (h : ℤ) - s - i
  · have hmem : vop b ((h : ℤ) - s - i) ey ∈ VE (2 * (h : ℤ) - s - i).toNat := by
      have := vop_mem_VE b ((h : ℤ) - s - i) h ey hey (by omega)
      have e : (h : ℤ) + ((h : ℤ) - s - i) = 2 * (h : ℤ) - s - i := by ring
      rwa [e] at this
    conv_lhs => rw [coordE_expand _ _ hmem]
    rw [map_sum, map_sum]
    rw [← Fintype.sum_equiv (Equiv.subtypeUnivEquiv (fun _ => hz)) _ _ (fun _ => rfl)]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [map_smul, map_smul, smul_eq_mul, mul_comm]
    rfl
  · have h0 : vop b ((h : ℤ) - s - i) ey = 0 := vop_eq_zero b _ h ey hey (by omega)
    rw [h0, map_zero, map_zero]
    exact (Finset.sum_eq_zero fun σ _ => absurd σ.2 hz).symm

private theorem PcUCol_expand (a b ey : V) (h : ℕ) (hey : ey ∈ VE h) (s : ℤ)
    (ν : Nat.Partition h) :
    coordE h ν (Qs a b h s ey) = ∑ c : ColIdx h s,
      ((-1 : ℚ) ^ (c.1 : ℕ) * coordE h ν (vop (abr a h c.1) (s - h + (c.1 : ℕ)) (eP c.2.1))) *
        coordE _ c.2.1 (vop b ((h : ℤ) - s - (c.1 : ℕ)) ey) := by
  unfold Qs
  rw [LinearMap.sum_apply, map_sum, Finset.sum_range, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.smul_apply, LinearMap.comp_apply, map_smul, smul_eq_mul,
    PcUCol_inner _ _ _ h hey s i, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  ring

private theorem PcUCol_mem (h : ℕ) (s : ℤ) (ℓ : ℕ) (hℓ : ℓ < (colL h s).length) :
    (colL h s).getD ℓ (0, []) ∈ colL h s := by
  rw [List.getD_eq_getElem _ _ hℓ]
  exact List.getElem_mem hℓ

private def PcUCol_img (h : ℕ) (s : ℤ) (p : ℕ × List ℕ) (hp : p ∈ colL h s) : ColIdx h s :=
  ⟨⟨p.1, ((mem_colL h s _).1 hp).1⟩, ⟨toPart _ p.2, ((mem_colL h s _).1 hp).2.1⟩⟩

private theorem PcUCol_img_inj (h : ℕ) (s : ℤ) (p₁ p₂ : ℕ × List ℕ) (h₁ : p₁ ∈ colL h s)
    (h₂ : p₂ ∈ colL h s) (heq : PcUCol_img h s p₁ h₁ = PcUCol_img h s p₂ h₂) : p₁ = p₂ := by
  have m₁ := (mem_colL h s _).1 h₁
  have m₂ := (mem_colL h s _).1 h₂
  obtain ⟨a₁, l₁⟩ := p₁
  obtain ⟨a₂, l₂⟩ := p₂
  unfold PcUCol_img at heq
  simp only at heq m₁ m₂
  rw [Sigma.mk.inj_iff] at heq
  obtain ⟨e1, e2⟩ := heq
  have ea : a₁ = a₂ := by simpa using e1
  subst ea
  have e3 := Subtype.ext_iff.1 (eq_of_heq e2)
  simp only at e3
  rw [toPart_injOn _ m₁.2.2 m₂.2.2 e3]

private theorem PcUCol_img_eq (h : ℕ) (s : ℤ) (i : ℕ) (hi : i < 2 * h + 1) (l : List ℕ)
    (hz : 0 ≤ 2 * (h : ℤ) - s - (i : ℤ)) :
    ∀ (p : ℕ × List ℕ) (hp : p ∈ colL h s), p = (i, l) →
      PcUCol_img h s p hp = (⟨⟨i, hi⟩, ⟨toPart _ l, hz⟩⟩ : ColIdx h s) := by
  rintro p hp rfl
  rfl

private theorem PcUCol_reindex (h : ℕ) (s : ℤ)
    (G : (i : ℕ) → Nat.Partition (2 * (h : ℤ) - s - (i : ℤ)).toNat → ℚ) :
    ∑ ℓ ∈ Finset.range (colL h s).length,
      G ((colL h s).getD ℓ (0, [])).1 (toPart _ ((colL h s).getD ℓ (0, [])).2) =
    ∑ c : ColIdx h s, G c.1 c.2.1 := by
  have hm : ∀ ℓ ∈ Finset.range (colL h s).length, (colL h s).getD ℓ (0, []) ∈ colL h s :=
    fun ℓ hℓ => PcUCol_mem h s ℓ (Finset.mem_range.1 hℓ)
  refine Finset.sum_bij (fun ℓ hℓ => PcUCol_img h s _ (hm ℓ hℓ))
    (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro ℓ₁ h₁ ℓ₂ h₂ heq
    have hp := PcUCol_img_inj h s _ _ _ _ heq
    have hl₁ := Finset.mem_range.1 h₁
    have hl₂ := Finset.mem_range.1 h₂
    rw [List.getD_eq_getElem _ _ hl₁, List.getD_eq_getElem _ _ hl₂] at hp
    exact (colL_nodup h s).getElem_inj_iff.1 hp
  · rintro ⟨⟨i, hi⟩, ⟨μ, hz⟩⟩ -
    obtain ⟨l, hl, rfl⟩ := toPart_surj _ μ
    have hmem : (i, l) ∈ colL h s := (mem_colL h s _).2 ⟨hi, hz, hl⟩
    obtain ⟨ℓ, hℓ, hget⟩ := List.mem_iff_getElem.1 hmem
    refine ⟨ℓ, Finset.mem_range.2 hℓ, ?_⟩
    exact PcUCol_img_eq h s i hi l hz _ _ (by rw [List.getD_eq_getElem _ _ hℓ, hget])

private theorem PcUCol_axU_mem_Lam (lam x : ℕ) : axU lam x ∈ Lam :=
  Phi_Lam (dualF_mem_Lam _ _)

private theorem PcUCol_bvU_mem_VE (lam v : ℕ) : bvU lam v ∈ VE (hch lam) := by
  have h := eM_mem_VE (muU lam v).parts
  rw [Nat.Partition.parts_sum] at h
  exact h

/-- **PU04.** Column factorization (source (55)). -/
theorem ApcU_col (lam θ x y u v : ℕ) (hx : x < 2 ^ lam) (hy : y < 2 ^ lam) (hu : u < 2 ^ lam)
    (hv : v < 2 ^ lam) :
    ApcU lam θ x y u v = ∑ ℓ ∈ Finset.range (2 ^ ccU lam θ), fcU lam θ x u ℓ * hcU lam θ y v ℓ := by
  have hcard : (colL (hch lam) (sθ lam θ)).length ≤ 2 ^ ccU lam θ :=
    Nat.le_pow_clog one_lt_two _
  have hsub : ∑ ℓ ∈ Finset.range (2 ^ ccU lam θ), fcU lam θ x u ℓ * hcU lam θ y v ℓ =
      ∑ ℓ ∈ Finset.range (colL (hch lam) (sθ lam θ)).length,
        fcU lam θ x u ℓ * hcU lam θ y v ℓ := by
    refine (Finset.sum_subset (Finset.range_subset_range.2 hcard) fun ℓ _ hℓ => ?_).symm
    have : ¬ ℓ < (colL (hch lam) (sθ lam θ)).length := by simpa using hℓ
    unfold fcU
    rw [if_neg fun h => this h.1, zero_mul]
  rw [hsub]
  apply Int.cast_injective (α := ℚ)
  rw [Int.cast_sum]
  have key := PcUCol_reindex (hch lam) (sθ lam θ) (fun i σ =>
    ((-1 : ℚ) ^ i * coordE (hch lam) (muU lam u)
      (vop (abr (axU lam x) (hch lam) i) (sθ lam θ - hch lam + i) (eP σ))) *
    coordE _ σ (vop (bvU lam v) ((hch lam : ℤ) - sθ lam θ - i) (bvU lam y)))
  refine Eq.trans ?_ ((Finset.sum_congr rfl fun ℓ hℓ => ?_).trans key).symm
  · unfold ApcU
    rw [if_pos ⟨hx, hy, hu, hv⟩,
      toZ_coordE (Qs_mem_Lam (PcUCol_axU_mem_Lam lam x) (show bvU lam v ∈ Lam from eM_mem_Lam _)
        (show bvU lam y ∈ Lam from eM_mem_Lam _) _ _),
      PcUCol_expand _ _ _ _ (PcUCol_bvU_mem_VE lam y)]
  · have hℓ' := Finset.mem_range.1 hℓ
    rw [Int.cast_mul]
    unfold fcU hcU
    rw [if_pos ⟨hℓ', hx, hu⟩, if_pos ⟨hℓ', hy, hv⟩]
    push_cast
    rw [toZ_coordE (claim1 (abr_mem_Lam (PcUCol_axU_mem_Lam lam x) _ _) _ (show eP _ ∈ Lam from eM_mem_Lam _)),
      toZ_coordE (claim1 (show bvU lam v ∈ Lam from eM_mem_Lam _) _
        (show bvU lam y ∈ Lam from eM_mem_Lam _))]

end RingCSP.Unif
