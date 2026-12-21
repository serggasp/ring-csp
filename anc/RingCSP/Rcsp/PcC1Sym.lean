module

public import RingCSP.Rcsp.PiecesDefs
public import RingCSP.Rcsp.PcO0Nord
public import RingCSP.Rcsp.PcO0Wt
public import RingCSP.Rcsp.PcD3PerpLam
public import RingCSP.Rcsp.PcB3Lam
public import RingCSP.Rcsp.PcN3Lam

@[expose] public section

namespace RingCSP.Rcsp.Pc

open MvPolynomial

private theorem PcC1Sym_wcast (d : ℕ →₀ ℕ) :
    (d.sum fun i n => n • ((i : ℤ) + 1)) = ((Finsupp.weight wt d : ℕ) : ℤ) := by
  rw [Finsupp.weight_apply]
  simp only [Finsupp.sum, wt, smul_eq_mul, nsmul_eq_mul]
  push_cast
  rfl

private theorem PcC1Sym_aeval_hom (φ : ℕ → Sym) (w' : ℕ → ℤ) (c : ℤ)
    (hφ : ∀ i, IsWeightedHomogeneous swt (φ i) (w' i))
    (hw : ∀ d : ℕ →₀ ℕ, (d.sum fun i n => n • w' i) = c * ((Finsupp.weight wt d : ℕ) : ℤ))
    {p : V} {a : ℕ} (hp : IsWeightedHomogeneous wt p a) :
    IsWeightedHomogeneous swt (aeval φ p) (c * a) := by
  rw [p.as_sum, map_sum]
  have : ∀ d ∈ p.support, aeval φ (monomial d (p.coeff d)) ∈
      weightedHomogeneousSubmodule ℚ swt (c * a) := by
    intro d hd
    rw [mem_weightedHomogeneousSubmodule, aeval_monomial, algebraMap_eq]
    have hda : Finsupp.weight wt d = a := hp (mem_support_iff.mp hd)
    have h1 : IsWeightedHomogeneous swt (d.prod fun i k => φ i ^ k) (d.sum fun i n => n • w' i) :=
      IsWeightedHomogeneous.prod _ _ _ fun i _ => (hφ i).pow _
    rw [hw, hda] at h1
    exact h1.C_mul _
  exact Submodule.sum_mem _ this

private theorem PcC1Sym_mulSym_hom {p : V} {a : ℕ} (hp : IsWeightedHomogeneous wt p a) :
    IsWeightedHomogeneous swt (mulSym p) (a : ℤ) := by
  have := PcC1Sym_aeval_hom (fun i => X (Sum.inl i)) (fun i => (i : ℤ) + 1) 1
    (fun i => by simpa [swt] using isWeightedHomogeneous_X ℚ swt (Sum.inl i))
    (fun d => by rw [PcC1Sym_wcast, one_mul]) hp
  rwa [one_mul] at this

private theorem PcC1Sym_perpSym_hom {p : V} {a : ℕ} (hp : IsWeightedHomogeneous wt p a) :
    IsWeightedHomogeneous swt (perpSym p) (-(a : ℤ)) := by
  have := PcC1Sym_aeval_hom (fun i => ((i : ℚ) + 1) • X (Sum.inr i)) (fun i => -((i : ℤ) + 1)) (-1)
    (fun i => by
      rw [smul_eq_C_mul]
      exact IsWeightedHomogeneous.C_mul (by simpa [swt] using isWeightedHomogeneous_X ℚ swt (Sum.inr i)) _)
    (fun d => by
      rw [← PcC1Sym_wcast]
      simp only [Finsupp.sum, nsmul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring) hp
  rwa [neg_one_mul] at this

private theorem PcC1Sym_mem_Jtr {E T : ℕ} {y : Sym} :
    y ∈ Jtr E T ↔ ∀ m ∈ y.support, E < dWt m ∨ T < tWt m := by
  have hset : {y : Sym | ∃ m : ℕ ⊕ ℕ →₀ ℕ, (E < dWt m ∨ T < tWt m) ∧ y = monomial m 1} =
      (fun s => monomial s (1 : ℚ)) '' {m | E < dWt m ∨ T < tWt m} := by
    ext y
    constructor
    · rintro ⟨m, hm, rfl⟩; exact ⟨m, hm, rfl⟩
    · rintro ⟨m, hm, rfl⟩; exact ⟨m, hm, rfl⟩
  rw [Jtr, hset, mem_ideal_span_monomial_image]
  constructor
  · intro h m hm
    obtain ⟨s, hs, hsm⟩ := h m hm
    obtain ⟨c, rfl⟩ := le_iff_exists_add.mp hsm
    have h1 : dWt (s + c) = dWt s + dWt c := by simp [dWt, map_add]
    have h2 : tWt (s + c) = tWt s + tWt c := by simp [tWt, map_add]
    rcases hs with hs | hs
    · left; omega
    · right; omega
  · intro h m hm
    exact ⟨m, h m hm, le_rfl⟩

private theorem PcC1Sym_swt (m : ℕ ⊕ ℕ →₀ ℕ) :
    Finsupp.weight swt m = (tWt m : ℤ) - (dWt m : ℤ) := by
  induction m using Finsupp.induction_linear with
  | zero => simp [tWt, dWt]
  | add f g hf hg =>
    simp only [tWt, dWt, map_add] at hf hg ⊢
    push_cast
    rw [hf, hg]; ring
  | single x n =>
    rcases x with x | x
    · simp [Finsupp.weight_single, tWt, dWt, swt, wt]
    · simp [Finsupp.weight_single, tWt, dWt, swt, wt]; ring

private theorem PcC1Sym_e_add (a b : ℕ ⊕ ℕ →₀ ℕ) :
    Finsupp.sumFinsuppEquivProdFinsupp (a + b) =
      Finsupp.sumFinsuppEquivProdFinsupp a + Finsupp.sumFinsuppEquivProdFinsupp b := by
  ext x <;> simp

private theorem PcC1Sym_dWt (m : ℕ ⊕ ℕ →₀ ℕ) :
    dWt m = Finsupp.weight wt (Finsupp.sumFinsuppEquivProdFinsupp m).2 := by
  induction m using Finsupp.induction_linear with
  | zero =>
    have : Finsupp.sumFinsuppEquivProdFinsupp (0 : ℕ ⊕ ℕ →₀ ℕ) = 0 := by ext x <;> simp
    simp [dWt, this]
  | add f g hf hg =>
    rw [PcC1Sym_e_add, Prod.snd_add, map_add, ← hf, ← hg]
    simp [dWt, map_add]
  | single x n =>
    rcases x with x | x
    · have : Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.single (Sum.inl x) n : ℕ ⊕ ℕ →₀ ℕ) =
          (Finsupp.single x n, 0) := by ext y <;> simp [Finsupp.single_apply]
      rw [this]; simp [dWt, Finsupp.weight_single]
    · have : Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.single (Sum.inr x) n : ℕ ⊕ ℕ →₀ ℕ) =
          (0, Finsupp.single x n) := by ext y <;> simp [Finsupp.single_apply]
      rw [this]; simp [dWt, Finsupp.weight_single]

/-- `A` lowers the weight of every monomial by exactly `a`. -/
private def PcC1Sym_Good (A : Module.End ℚ V) (a : ℕ) : Prop :=
  ∀ (f : V) (N : ℕ), (∀ γ ∈ f.support, Finsupp.weight wt γ = N) →
    ∀ γ ∈ (A f).support, Finsupp.weight wt γ + a = N

private theorem PcC1Sym_good_one : PcC1Sym_Good 1 0 := by
  intro f N hf γ hγ
  simpa using hf γ hγ

private theorem PcC1Sym_good_mul {A B : Module.End ℚ V} {a b : ℕ} (hA : PcC1Sym_Good A a)
    (hB : PcC1Sym_Good B b) : PcC1Sym_Good (A * B) (a + b) := by
  intro f N hf γ hγ
  rw [mul_apply_eq_comp] at hγ
  have hBf := hB f N hf
  by_cases h0 : B f = 0
  · rw [h0, map_zero] at hγ; simp at hγ
  · obtain ⟨γ0, hγ0⟩ := support_nonempty.mpr h0
    have h1 := hBf γ0 hγ0
    have := hA (B f) (N - b) (fun δ hδ => by have := hBf δ hδ; omega) γ hγ
    omega

private theorem PcC1Sym_good_pd (i : ℕ) : PcC1Sym_Good (pd i) (i + 1) := by
  intro f N hf γ hγ
  have hpd : pd i f = pderiv i f := rfl
  rw [hpd, f.as_sum, map_sum] at hγ
  obtain ⟨s, hs, hγs⟩ := Finset.mem_biUnion.mp (support_sum hγ)
  rw [pderiv_monomial] at hγs
  have hne : s i ≠ 0 := by
    intro h; simp [h] at hγs
  have hγ' : γ = s - Finsupp.single i 1 := by
    by_contra hc
    rw [mem_support_iff, coeff_monomial, ite_eq_right (fun h => absurd h.symm hc)] at hγs
    exact hγs rfl
  have hle : Finsupp.single i 1 ≤ s := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hne)
  have hsplit : s = (s - Finsupp.single i 1) + Finsupp.single i 1 := (tsub_add_cancel_of_le hle).symm
  have := hf s hs
  rw [hsplit, map_add, Finsupp.weight_single] at this
  rw [hγ']
  simpa [wt] using this

open IsMulCommutative in
private theorem PcC1Sym_dOp_X (i : ℕ) : dOp (X i) = pd i := by
  simp [dOp, dAlg]

private theorem PcC1Sym_good_dOp (β : ℕ →₀ ℕ) :
    PcC1Sym_Good (dOp (monomial β 1)) (Finsupp.weight wt β) := by
  induction β using Finsupp.induction_linear with
  | zero => simpa using PcC1Sym_good_one
  | add f g hf hg =>
    rw [← mul_one (1 : ℚ), ← monomial_mul_monomial, map_mul, map_add]
    exact PcC1Sym_good_mul hf hg
  | single x n =>
    rw [← X_pow_eq_monomial, map_pow, PcC1Sym_dOp_X, Finsupp.weight_single]
    induction n with
    | zero => simpa using PcC1Sym_good_one
    | succ n ih =>
      rw [pow_succ, succ_nsmul]
      exact PcC1Sym_good_mul ih (by simpa [wt] using PcC1Sym_good_pd x)

private theorem PcC1Sym_Nord_monomial (m : ℕ ⊕ ℕ →₀ ℕ) (c : ℚ) :
    Nord (monomial m c) = c • (LinearMap.mulLeft ℚ
      (monomial (Finsupp.sumFinsuppEquivProdFinsupp m).1 (1 : ℚ)) *
      dOp (monomial (Finsupp.sumFinsuppEquivProdFinsupp m).2 1)) := by
  have : (monomial m c : Sym) = c • basisMonomials (ℕ ⊕ ℕ) ℚ m := by
    rw [coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]
  rw [this, map_smul, Nord, Module.Basis.constr_basis]

private theorem PcC1Sym_Nord_zero (E : ℕ) (m : ℕ ⊕ ℕ →₀ ℕ) (c : ℚ) (hm : E < dWt m)
    {f : V} (hf : f ∈ VE E) : Nord (monomial m c) f = 0 := by
  rw [PcC1Sym_Nord_monomial]
  have hz : dOp (monomial (Finsupp.sumFinsuppEquivProdFinsupp m).2 1) f = 0 := by
    rw [← support_eq_empty, Finset.eq_empty_iff_forall_notMem]
    intro γ hγ
    have hf' : ∀ γ ∈ f.support, Finsupp.weight wt γ = E := by
      intro γ hγ
      rw [VE, mem_weightedHomogeneousSubmodule] at hf
      exact hf (mem_support_iff.mp hγ)
    have := PcC1Sym_good_dOp _ f E hf' γ hγ
    rw [← PcC1Sym_dWt] at this
    omega
  rw [LinearMap.smul_apply, mul_apply_eq_comp, hz, map_zero, smul_zero]

theorem one_mem_LamHat : (1 : Sym) ∈ LamHat :=
  Submodule.subset_span ⟨1, one_mem_Lam, 1, one_mem_Lam, by simp⟩

theorem LamHat_mul {y y' : Sym} (hy : y ∈ LamHat) (hy' : y' ∈ LamHat) : y * y' ∈ LamHat := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f, hf, g, hg, rfl⟩ := hx
    induction hy' using Submodule.span_induction with
    | mem x' hx' =>
      obtain ⟨f', hf', g', hg', rfl⟩ := hx'
      refine Submodule.subset_span ⟨f * f', Lam_mul hf hf', g * g', Lam_mul hg hg', ?_⟩
      rw [map_mul, map_mul]; ring
    | zero => rw [mul_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
    | smul n a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ n ha
  | zero => rw [zero_mul]; exact zero_mem _
  | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb
  | smul n a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ n ha

theorem scomp_LamHat (r : ℤ) {y : Sym} (hy : y ∈ LamHat) : scomp r y ∈ LamHat := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f, hf, g, hg, rfl⟩ := hx
    have ef : f = ∑ a ∈ (weightedHomogeneousComponent_finsupp (w := wt) f).toFinset, wcomp a f := by
      unfold wcomp
      rw [← finsum_eq_sum _ (weightedHomogeneousComponent_finsupp f),
        sum_weightedHomogeneousComponent]
    have eg : g = ∑ b ∈ (weightedHomogeneousComponent_finsupp (w := wt) g).toFinset, wcomp b g := by
      unfold wcomp
      rw [← finsum_eq_sum _ (weightedHomogeneousComponent_finsupp g),
        sum_weightedHomogeneousComponent]
    rw [ef, eg, map_sum, map_sum, Finset.sum_mul_sum, map_sum]
    refine Submodule.sum_mem _ fun a _ => ?_
    rw [map_sum]
    refine Submodule.sum_mem _ fun b _ => ?_
    have hab : IsWeightedHomogeneous swt (mulSym (wcomp a f) * perpSym (wcomp b g))
        ((a : ℤ) + -(b : ℤ)) :=
      (PcC1Sym_mulSym_hom (weightedHomogeneousComponent_isWeightedHomogeneous a f)).mul
        (PcC1Sym_perpSym_hom (weightedHomogeneousComponent_isWeightedHomogeneous b g))
    have hmem : mulSym (wcomp a f) * perpSym (wcomp b g) ∈ LamHat :=
      Submodule.subset_span ⟨_, wcomp_mem_Lam a hf, _, wcomp_mem_Lam b hg, rfl⟩
    by_cases hr : r = (a : ℤ) + -(b : ℤ)
    · subst hr
      rw [scomp, hab.weightedHomogeneousComponent_same]
      exact hmem
    · rw [scomp, hab.weightedHomogeneousComponent_ne _ hr]
      exact zero_mem _
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul n a _ ha => rw [map_zsmul]; exact Submodule.smul_mem _ n ha

theorem Nord_LamHat {y : Sym} (hy : y ∈ LamHat) {f : V} (hf : f ∈ Lam) : Nord y f ∈ Lam := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, hg, g', hg', rfl⟩ := hx
    rw [Nord_mulSym_perpSym]
    exact Lam_mul hg (perp_mem_Lam hg' hf)
  | zero => rw [map_zero, LinearMap.zero_apply]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add, LinearMap.add_apply]; exact add_mem ha hb
  | smul n a _ ha => rw [map_zsmul, LinearMap.smul_apply]; exact Submodule.smul_mem _ n ha

theorem scomp_Jtr (E T : ℕ) (r : ℤ) {y : Sym} (hy : y ∈ Jtr E T) : scomp r y ∈ Jtr E T := by
  classical
  rw [PcC1Sym_mem_Jtr] at hy ⊢
  intro m hm
  rw [scomp, support_weightedHomogeneousComponent, Finset.mem_filter] at hm
  exact hy m hm.1

theorem Nord_scomp_Jtr (E T : ℕ) (r : ℤ) (hT : (E : ℤ) + r ≤ T) {y : Sym} (hy : y ∈ Jtr E T)
    {f : V} (hf : f ∈ VE E) : Nord (scomp r y) f = 0 := by
  classical
  have hJ := (PcC1Sym_mem_Jtr).mp (scomp_Jtr E T r hy)
  rw [(scomp r y).as_sum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun m hm => ?_
  apply PcC1Sym_Nord_zero E m _ _ hf
  have hw : Finsupp.weight swt m = r := by
    have hm' := hm
    rw [scomp, support_weightedHomogeneousComponent, Finset.mem_filter] at hm'
    exact hm'.2
  rw [PcC1Sym_swt] at hw
  rcases hJ m hm with h | h
  · exact h
  · omega

end RingCSP.Rcsp.Pc
