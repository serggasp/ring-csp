module

public import RingCSP.Rcsp.PiecesDefs
public import RingCSP.Rcsp.PcL6Mono
public import RingCSP.Rcsp.PcO1Vop
public import RingCSP.Rcsp.PcN1Mono

@[expose] public section

namespace RingCSP.Rcsp.Pc

open MvPolynomial

private lemma PcL7Lemma9_coeff_add (p q : V) (m : ℕ →₀ ℕ) :
    (p + q).coeff m = p.coeff m + q.coeff m := by
  simp

private lemma PcL7Lemma9_abr_add (a a' : V) (h i : ℕ) :
    abr (a + a') h i = abr a h i + abr a' h i := by
  simp only [abr, map_add, smul_add, Finset.sum_add_distrib]

private lemma PcL7Lemma9_abr_smul (c : ℚ) (a : V) (h i : ℕ) :
    abr (c • a) h i = c • abr a h i := by
  simp only [abr, map_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

private lemma PcL7Lemma9_Qs_add_l (a a' b : V) (h : ℕ) (s : ℤ) :
    Qs (a + a') b h s = Qs a b h s + Qs a' b h s := by
  simp only [Qs, PcL7Lemma9_abr_add, vop_add, LinearMap.add_comp, smul_add,
    Finset.sum_add_distrib]

private lemma PcL7Lemma9_Qs_smul_l (c : ℚ) (a b : V) (h : ℕ) (s : ℤ) :
    Qs (c • a) b h s = c • Qs a b h s := by
  simp only [Qs, PcL7Lemma9_abr_smul, vop_smul, LinearMap.smul_comp, Finset.smul_sum]
  refine Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

private lemma PcL7Lemma9_Qs_add_r (a b b' : V) (h : ℕ) (s : ℤ) :
    Qs a (b + b') h s = Qs a b h s + Qs a b' h s := by
  simp only [Qs, vop_add, LinearMap.comp_add, smul_add, Finset.sum_add_distrib]

private lemma PcL7Lemma9_Qs_smul_r (c : ℚ) (a b : V) (h : ℕ) (s : ℤ) :
    Qs a (c • b) h s = c • Qs a b h s := by
  simp only [Qs, vop_smul, LinearMap.comp_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

private lemma PcL7Lemma9_Qsw_add_l (a a' b : V) (h : ℕ) (s : ℤ) :
    QsSwap (a + a') b h s = QsSwap a b h s + QsSwap a' b h s := by
  simp only [QsSwap, PcL7Lemma9_abr_add, vop_add, LinearMap.comp_add, smul_add,
    Finset.sum_add_distrib]

private lemma PcL7Lemma9_Qsw_smul_l (c : ℚ) (a b : V) (h : ℕ) (s : ℤ) :
    QsSwap (c • a) b h s = c • QsSwap a b h s := by
  simp only [QsSwap, PcL7Lemma9_abr_smul, vop_smul, LinearMap.comp_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

private lemma PcL7Lemma9_Qsw_add_r (a b b' : V) (h : ℕ) (s : ℤ) :
    QsSwap a (b + b') h s = QsSwap a b h s + QsSwap a b' h s := by
  simp only [QsSwap, vop_add, LinearMap.add_comp, smul_add, Finset.sum_add_distrib]

private lemma PcL7Lemma9_Qsw_smul_r (c : ℚ) (a b : V) (h : ℕ) (s : ℤ) :
    QsSwap a (c • b) h s = c • QsSwap a b h s := by
  simp only [QsSwap, vop_smul, LinearMap.smul_comp, Finset.smul_sum]
  refine Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

private lemma PcL7Lemma9_mono_eq (n : ℕ →₀ ℕ) (c : ℚ) :
    monomial n c = c • monomial n (1 : ℚ) := by
  rw [smul_monomial, smul_eq_mul, mul_one]

/-- Bilinear induction from monomials. -/
private lemma PcL7Lemma9_induct (h : ℕ) (P : V → V → Prop)
    (hal : ∀ a a' b, P a b → P a' b → P (a + a') b) (hsl : ∀ (c : ℚ) a b, P a b → P (c • a) b)
    (har : ∀ a b b', P a b → P a b' → P a (b + b')) (hsr : ∀ (c : ℚ) a b, P a b → P a (c • b))
    (h0l : ∀ b, P 0 b) (h0r : ∀ a, P a 0)
    (hmono : ∀ μ ν : Multiset ℕ, PosParts μ → PosParts ν → μ.sum ≤ h → ν.sum = h →
      P (tpowM μ) (tpowM ν)) :
    ∀ a b, WtLe a h → b ∈ VE h → P a b := by
  intro a b ha hb
  rw [mem_VE_iff] at hb
  rw [b.as_sum]
  refine Finset.sum_induction _ (P a) (har a) (h0r a) fun n hn => ?_
  rw [PcL7Lemma9_mono_eq]
  refine hsr _ _ _ ?_
  obtain ⟨hn1, hn2, hn3⟩ := monomial_one_eq_tpowM n
  rw [hn1]
  rw [a.as_sum]
  refine Finset.sum_induction _ (fun x => P x _) (fun x y hx hy => hal x y _ hx hy) (h0l _)
    fun m hm => ?_
  rw [PcL7Lemma9_mono_eq]
  refine hsl _ _ _ ?_
  obtain ⟨hm1, hm2, hm3⟩ := monomial_one_eq_tpowM m
  rw [hm1]
  exact hmono _ _ hm2 hn2 (hm3 ▸ ha m hm) (hn3.trans (hb n hn))

private lemma PcL7Lemma9_comp_mem (a b : V) (r1 r2 : ℤ) (E : ℕ) (g : V) (hg : g ∈ VE E)
    (hr : r1 + r2 = 0) : vop a r1 (vop b r2 g) ∈ VE E := by
  by_cases h2 : 0 ≤ (E : ℤ) + r2
  · have h1 := vop_mem_VE b r2 E g hg h2
    have h3 := vop_mem_VE a r1 _ _ h1 (by omega)
    have h4 : (((((E : ℤ) + r2).toNat : ℕ) : ℤ) + r1).toNat = E := by omega
    rwa [h4] at h3
  · rw [vop_eq_zero b r2 E g hg (by omega), map_zero]
    exact Submodule.zero_mem _

private lemma PcL7Lemma9_Qs_mem (a b : V) (h : ℕ) (s : ℤ) (E : ℕ) (g : V) (hg : g ∈ VE E) :
    Qs a b h s g ∈ VE E := by
  simp only [Qs, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (PcL7Lemma9_comp_mem _ _ _ _ E g hg (by ring))

private lemma PcL7Lemma9_Qsw_mem (a b : V) (h : ℕ) (s : ℤ) (E : ℕ) (g : V) (hg : g ∈ VE E) :
    QsSwap a b h s g ∈ VE E := by
  simp only [QsSwap, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (PcL7Lemma9_comp_mem _ _ _ _ E g hg (by ring))

private lemma PcL7Lemma9_coeff_zero (E : ℕ) (g : V) (hg : g ∈ VE E) (σ : ℕ →₀ ℕ)
    (hσ : mwt σ ≠ E) : g.coeff σ = 0 := by
  by_contra hc
  exact hσ ((mem_VE_iff E g).1 hg σ (mem_support_iff.mpr hc))

private lemma PcL7Lemma9_mono_mem (σ : ℕ →₀ ℕ) : monomial σ (1 : ℚ) ∈ VE (mwt σ) := by
  rw [mem_VE_iff]
  intro m hm
  rw [Finset.mem_singleton.mp (support_monomial_subset hm)]

private lemma PcL7Lemma9_swap_mono (a b : V) (h : ℕ) (hb : b ∈ VE h) (ha : WtLe a h)
    (s : ℤ) (σ' : ℕ →₀ ℕ) :
    Qs a b h s (monomial σ' 1) = QsSwap a b h s (monomial σ' 1) := by
  ext σ
  by_cases hσ : mwt σ = mwt σ'
  · refine PcL7Lemma9_induct h
      (fun a b => (Qs a b h s (monomial σ' 1)).coeff σ = (QsSwap a b h s (monomial σ' 1)).coeff σ)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ a b ha hb
    · intro a a' b h1 h2
      simp only [PcL7Lemma9_Qs_add_l, PcL7Lemma9_Qsw_add_l, LinearMap.add_apply, PcL7Lemma9_coeff_add, h1, h2]
    · intro c a b h1
      simp only [PcL7Lemma9_Qs_smul_l, PcL7Lemma9_Qsw_smul_l, LinearMap.smul_apply, coeff_smul, h1]
    · intro a b b' h1 h2
      simp only [PcL7Lemma9_Qs_add_r, PcL7Lemma9_Qsw_add_r, LinearMap.add_apply, PcL7Lemma9_coeff_add, h1, h2]
    · intro c a b h1
      simp only [PcL7Lemma9_Qs_smul_r, PcL7Lemma9_Qsw_smul_r, LinearMap.smul_apply, coeff_smul, h1]
    · intro b
      have e1 := PcL7Lemma9_Qs_smul_l 0 0 b h s
      have e2 := PcL7Lemma9_Qsw_smul_l 0 0 b h s
      simp only [zero_smul] at e1 e2
      simp [e1, e2]
    · intro a
      have e1 := PcL7Lemma9_Qs_smul_r 0 a 0 h s
      have e2 := PcL7Lemma9_Qsw_smul_r 0 a 0 h s
      simp only [zero_smul] at e1 e2
      simp [e1, e2]
    · intro μ ν hμ hν hμh hνh
      subst hνh
      exact lemma9_mono_swap μ ν hμ hν hμh σ σ' hσ s
  · rw [PcL7Lemma9_coeff_zero _ _ (PcL7Lemma9_Qs_mem a b h s _ _ (PcL7Lemma9_mono_mem σ')) σ hσ,
      PcL7Lemma9_coeff_zero _ _ (PcL7Lemma9_Qsw_mem a b h s _ _ (PcL7Lemma9_mono_mem σ')) σ hσ]

private lemma PcL7Lemma9_sum_mono (a b : V) (h : ℕ) (hb : b ∈ VE h) (ha : WtLe a h)
    (σ' : ℕ →₀ ℕ) :
    ∑ s ∈ Finset.Icc (-((mwt σ' + h : ℕ) : ℤ)) ((mwt σ' + h : ℕ) : ℤ),
        Qs a b h s (monomial σ' 1) =
      (vop a (-(h : ℤ)) b).coeff 0 • monomial σ' 1 := by
  ext σ
  rw [coeff_sum, coeff_smul, coeff_monomial]
  by_cases hσ : mwt σ = mwt σ'
  · have key := PcL7Lemma9_induct h
      (fun a b => ∑ s ∈ Finset.Icc (-((mwt σ' + h : ℕ) : ℤ)) ((mwt σ' + h : ℕ) : ℤ),
        (Qs a b h s (monomial σ' 1)).coeff σ =
          if σ = σ' then (vop a (-(h : ℤ)) b).coeff 0 else 0)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ a b ha hb
    · rw [key]
      by_cases e : σ = σ'
      · subst e; simp
      · simp [e, Ne.symm e]
    · intro a a' b h1 h2
      simp only [PcL7Lemma9_Qs_add_l, LinearMap.add_apply, PcL7Lemma9_coeff_add, Finset.sum_add_distrib,
        h1, h2, vop_add]
      split_ifs <;> simp
    · intro c a b h1
      simp only [PcL7Lemma9_Qs_smul_l, LinearMap.smul_apply, coeff_smul, ← Finset.mul_sum,
        h1, vop_smul, smul_eq_mul]
      split_ifs <;> simp
    · intro a b b' h1 h2
      simp only [PcL7Lemma9_Qs_add_r, LinearMap.add_apply, PcL7Lemma9_coeff_add, Finset.sum_add_distrib,
        h1, h2, map_add]
      split_ifs <;> simp
    · intro c a b h1
      simp only [PcL7Lemma9_Qs_smul_r, LinearMap.smul_apply, coeff_smul, ← Finset.mul_sum,
        h1, map_smul, smul_eq_mul]
      split_ifs <;> simp
    · intro b
      have e1 : ∀ s, Qs 0 b h s = 0 := fun s => by
        simpa using PcL7Lemma9_Qs_smul_l 0 0 b h s
      have e2 : vop 0 (-(h : ℤ)) = 0 := by simpa using vop_smul 0 0 (-(h : ℤ))
      simp [e1, e2]
    · intro a
      have e1 : ∀ s, Qs a 0 h s = 0 := fun s => by
        simpa using PcL7Lemma9_Qs_smul_r 0 a 0 h s
      simp [e1]
    · intro μ ν hμ hν hμh hνh
      subst hνh
      exact lemma9_mono_sum μ ν hμ hν hμh σ σ' hσ
  · have e : ¬ σ' = σ := fun e => hσ (e ▸ rfl)
    simp only [e, ite_false, smul_zero]
    exact Finset.sum_eq_zero fun s _ =>
      PcL7Lemma9_coeff_zero _ _ (PcL7Lemma9_Qs_mem a b h s _ _ (PcL7Lemma9_mono_mem σ')) σ hσ

theorem lemma9 (a b : V) (h : ℕ) (hb : b ∈ VE h) (ha : WtLe a h) (E : ℕ) (f : V)
    (hf : f ∈ VE E) :
    (∀ s : ℤ, Qs a b h s f = QsSwap a b h s f) ∧
      (∀ s : ℤ, ((E + h : ℕ) : ℤ) < s → Qs a b h s f = 0) ∧
      (∀ s : ℤ, s < -((E + h : ℕ) : ℤ) → QsSwap a b h s f = 0) ∧
      ∑ s ∈ Finset.Icc (-((E + h : ℕ) : ℤ)) ((E + h : ℕ) : ℤ), Qs a b h s f =
        (vop a (-(h : ℤ)) b).coeff 0 • f := by
  refine ⟨fun s => ?_, fun s hs => ?_, fun s hs => ?_, ?_⟩
  · have key : Qs a b h s = QsSwap a b h s := by
      refine (basisMonomials ℕ ℚ).ext fun m => ?_
      rw [coe_basisMonomials]
      exact PcL7Lemma9_swap_mono a b h hb ha s m
    rw [key]
  · simp only [Qs, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.comp_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [vop_eq_zero b _ E f hf (by push_cast at hs; omega), map_zero, smul_zero]
  · simp only [QsSwap, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.comp_apply]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    rw [vop_eq_zero _ _ E f hf (by push_cast at hs; omega), map_zero, smul_zero]
  · rw [mem_VE_iff] at hf
    have key : ∀ σ' ∈ f.support,
        ∑ s ∈ Finset.Icc (-((E + h : ℕ) : ℤ)) ((E + h : ℕ) : ℤ),
          Qs a b h s (monomial σ' (f.coeff σ')) =
          (vop a (-(h : ℤ)) b).coeff 0 • monomial σ' (f.coeff σ') := by
      intro σ' hσ'
      rw [PcL7Lemma9_mono_eq]
      simp only [map_smul]
      rw [← Finset.smul_sum, smul_comm, ← hf σ' hσ', PcL7Lemma9_sum_mono a b h hb ha σ']
    rw [f.as_sum]
    simp only [map_sum]
    rw [Finset.sum_comm, Finset.smul_sum]
    exact Finset.sum_congr rfl key

end RingCSP.Rcsp.Pc
