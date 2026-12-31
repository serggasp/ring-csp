module

public import RingCSP.Rcsp.PiecesDefs
public import RingCSP.Rcsp.PcL3Plus
public import RingCSP.Rcsp.PcL3Minus
public import RingCSP.Rcsp.PcO1Vop
public import RingCSP.Rcsp.PcO3Comm

@[expose] public section

namespace RingCSP.Rcsp.Pc

open MvPolynomial

private noncomputable def PcL4Loc_D : Module.End ℚ (ℤ →₀ ℚ) :=
  LinearMap.id - Finsupp.lmapDomain ℚ ℚ (fun k : ℤ => k + 1)

private noncomputable def PcL4Loc_ev : (ℤ →₀ ℚ) →ₗ[ℚ] ℚ := Finsupp.lsum ℚ fun _ => LinearMap.id

private noncomputable def PcL4Loc_Lz : (ℤ →₀ ℚ) →ₗ[ℚ] LaurentSeries ℚ :=
  Finsupp.lsum ℚ fun k => HahnSeries.single.linearMap k

private noncomputable def PcL4Loc_Lw : (ℤ →₀ ℚ) →ₗ[ℚ] LaurentSeries ℚ :=
  Finsupp.lsum ℚ fun k => HahnSeries.single.linearMap (-k)

private theorem PcL4Loc_sl (k : ℤ) (c : ℚ) :
    HahnSeries.single.linearMap (R := ℚ) k c = HahnSeries.single k c := rfl

private theorem PcL4Loc_ev_eq (P : ℤ →₀ ℚ) : (P.sum fun _ q => q) = PcL4Loc_ev P := by
  rw [PcL4Loc_ev, Finsupp.lsum_apply]; rfl

private theorem PcL4Loc_Lz_eq (P : ℤ →₀ ℚ) : lpz P = PcL4Loc_Lz P := by
  rw [PcL4Loc_Lz, Finsupp.lsum_apply]; rfl

private theorem PcL4Loc_Lw_eq (P : ℤ →₀ ℚ) : lpw P = PcL4Loc_Lw P := by
  rw [PcL4Loc_Lw, Finsupp.lsum_apply]; rfl

private theorem PcL4Loc_Lz_D (P : ℤ →₀ ℚ) :
    PcL4Loc_Lz (PcL4Loc_D P) = (1 - zV) * PcL4Loc_Lz P := by
  have h : PcL4Loc_Lz ∘ₗ PcL4Loc_D = LinearMap.mulLeft ℚ (1 - zV) ∘ₗ PcL4Loc_Lz := by
    refine Finsupp.lhom_ext fun k c => ?_
    simp only [PcL4Loc_D, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
      Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, map_sub, PcL4Loc_Lz,
      Finsupp.lsum_single, LinearMap.mulLeft_apply, PcL4Loc_sl, zV,
      sub_mul, one_mul, HahnSeries.single_mul_single]
    rw [add_comm]
  exact congrArg (fun f => f P) h

private theorem PcL4Loc_Lw_D (P : ℤ →₀ ℚ) :
    PcL4Loc_Lw (PcL4Loc_D P) = (1 - HahnSeries.single (-1 : ℤ) (1 : ℚ)) * PcL4Loc_Lw P := by
  have h : PcL4Loc_Lw ∘ₗ PcL4Loc_D =
      LinearMap.mulLeft ℚ (1 - HahnSeries.single (-1 : ℤ) (1 : ℚ)) ∘ₗ PcL4Loc_Lw := by
    refine Finsupp.lhom_ext fun k c => ?_
    simp only [PcL4Loc_D, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
      Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, map_sub, PcL4Loc_Lw,
      Finsupp.lsum_single, LinearMap.mulLeft_apply, PcL4Loc_sl,
      sub_mul, one_mul, HahnSeries.single_mul_single]
    rw [show -(k + 1) = -1 + -k by ring]
  exact congrArg (fun f => f P) h

private theorem PcL4Loc_ev_D (P : ℤ →₀ ℚ) : PcL4Loc_ev (PcL4Loc_D P) = 0 := by
  have h : PcL4Loc_ev ∘ₗ PcL4Loc_D = 0 := by
    refine Finsupp.lhom_ext fun k c => ?_
    simp only [PcL4Loc_D, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
      Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, map_sub, PcL4Loc_ev,
      Finsupp.lsum_single, sub_self, LinearMap.zero_apply]
  exact congrArg (fun f => f P) h

private theorem PcL4Loc_Lz_Dpow (n : ℕ) (P : ℤ →₀ ℚ) :
    PcL4Loc_Lz ((PcL4Loc_D ^ n) P) = (1 - zV) ^ n * PcL4Loc_Lz P := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_apply_eq_comp, PcL4Loc_Lz_D, ih, pow_succ', mul_assoc]

private theorem PcL4Loc_Lw_Dpow (n : ℕ) (P : ℤ →₀ ℚ) :
    PcL4Loc_Lw ((PcL4Loc_D ^ n) P) =
      (1 - HahnSeries.single (-1 : ℤ) (1 : ℚ)) ^ n * PcL4Loc_Lw P := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_apply_eq_comp, PcL4Loc_Lw_D, ih, pow_succ', mul_assoc]

private theorem PcL4Loc_ev_Dpow (n : ℕ) (hn : 1 ≤ n) (P : ℤ →₀ ℚ) :
    PcL4Loc_ev ((PcL4Loc_D ^ n) P) = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [pow_succ', mul_apply_eq_comp, PcL4Loc_ev_D]

private theorem PcL4Loc_one_sub_ne : (1 : LaurentSeries ℚ) - zV ≠ 0 := by
  intro h
  have := congrArg (fun f : LaurentSeries ℚ => f.coeff 0) h
  simp [zV, HahnSeries.coeff_single] at this

private theorem PcL4Loc_vop_vac (ν : Multiset ℕ) (hν0 : ν ≠ 0) :
    vop (tpowM ν) 0 (monomial 0 1) = 0 := by
  rw [vop_monomial, opMono]
  have hY : Yhat (mwt 0) (((mwt (0 : ℕ →₀ ℕ) : ℤ) + 0).toNat) (tpowM ν) = 0 := by
    have h0 : mwt (0 : ℕ →₀ ℕ) = 0 := by simp [mwt]
    rw [h0, tpowM, map_multiset_prod, Multiset.map_map]
    obtain ⟨p, hp⟩ := Multiset.exists_mem_of_ne_zero hν0
    apply Multiset.prod_eq_zero
    refine Multiset.mem_map.mpr ⟨p, hp, ?_⟩
    simp [Yhat, t, Jhat]
  rw [hY, map_zero, map_zero, LinearMap.zero_apply]

private theorem PcL4Loc_sum_pos (ν : Multiset ℕ) (hν : PosParts ν) (h0 : ν ≠ 0) : 1 ≤ ν.sum := by
  obtain ⟨p, hp⟩ := Multiset.exists_mem_of_ne_zero h0
  have := Multiset.le_sum_of_mem hp
  have := hν p hp
  omega

private theorem PcL4Loc_base (ν : Multiset ℕ) (hν : PosParts ν) :
    ∃ c, LocProp 0 ν c := by
  refine ⟨if ν = 0 then 1 else 0, fun σ σ' => ?_⟩
  set d : ℤ := (mwt σ : ℤ) - mwt σ' with hd
  set x : ℚ := (vop (tpowM ν) d (monomial σ' 1)).coeff σ with hx
  have ht0 : tpowM (0 : Multiset ℕ) = 1 := by simp [tpowM]
  have hP : phiP (tpowM 0) (tpowM ν) ν.sum σ σ' = HahnSeries.single (d - ν.sum) x := by
    ext k
    rw [phiP_coeff, ht0, vop_one, HahnSeries.coeff_single]
    by_cases hk : k = d - ν.sum
    · subst hk
      rw [if_pos (by omega), if_pos rfl, LinearMap.id_apply, hx]
      simp only [sub_add_cancel]
    · rw [if_neg (by omega), if_neg hk]
      simp
  have hM : phiM (tpowM 0) (tpowM ν) ν.sum σ σ' = HahnSeries.single (ν.sum - d) x := by
    ext k
    rw [phiM_coeff, ht0, vop_one, HahnSeries.coeff_single]
    by_cases hk : k = ν.sum - d
    · subst hk
      rw [if_pos (by omega), if_pos rfl, LinearMap.id_apply, hx]
      simp only [sub_sub_cancel]
    · rw [if_neg (by omega), if_neg hk]
      simp
  refine ⟨(PcL4Loc_D ^ ν.sum) (Finsupp.single (d - ν.sum) x), ?_, ?_, ?_, ?_⟩
  · rw [PcL4Loc_Lz_eq, PcL4Loc_Lz_Dpow, hP, Multiset.sum_zero, zero_add, PcL4Loc_Lz,
      Finsupp.lsum_single, PcL4Loc_sl]
  · rw [PcL4Loc_Lw_eq, PcL4Loc_Lw_Dpow, hM, Multiset.sum_zero, zero_add, PcL4Loc_Lw,
      Finsupp.lsum_single, PcL4Loc_sl, neg_sub]
  · intro hw
    rw [PcL4Loc_ev_eq]
    by_cases h0 : ν = 0
    · subst h0
      have hd0 : d = 0 := by omega
      simp only [Multiset.sum_zero, pow_zero, Module.End.one_apply, if_true]
      simp only [PcL4Loc_ev, Finsupp.lsum_single, LinearMap.id_apply, hx, hd0, ht0, vop_one,
        if_true, LinearMap.id_apply, coeff_monomial]
      by_cases hs : σ = σ'
      · subst hs; simp
      · rw [if_neg (Ne.symm hs), if_neg hs]
    · rw [PcL4Loc_ev_Dpow _ (PcL4Loc_sum_pos ν hν h0), if_neg h0]
      simp
  · intro hs hs'
    subst hs hs'
    have hd0 : d = 0 := by simp [hd, mwt]
    by_cases h0 : ν = 0
    · subst h0
      simp [hx, hd0, ht0, vop_one]
    · have hx0 : x = 0 := by
        rw [hx, hd0, PcL4Loc_vop_vac ν h0]
        simp
      rw [hx0, if_neg h0]
      simp

private theorem PcL4Loc_main (μ : Multiset ℕ) :
    PosParts μ → ∀ ν, PosParts ν → ∃ c, LocProp μ ν c := by
  induction μ using Multiset.induction_on with
  | empty => intro _ ν hν; exact PcL4Loc_base ν hν
  | cons n μ ih =>
    intro hμ ν hν
    have hn : 1 ≤ n := hμ n (Multiset.mem_cons_self _ _)
    have hμ' : PosParts μ := fun p hp => hμ p (Multiset.mem_cons_of_mem hp)
    have IH := ih hμ'
    have IH1 : ∀ ν : Multiset ℕ, ∃ c : ℚ, PosParts ν → LocProp μ ν c := by
      intro ν
      by_cases h : PosParts ν
      · obtain ⟨c, hc⟩ := IH ν h
        exact ⟨c, fun _ => hc⟩
      · exact ⟨0, fun h' => absurd h' h⟩
    choose cf hcf using IH1
    have IH2 : ∀ (ν : Multiset ℕ) (σ σ' : ℕ →₀ ℕ), ∃ P : ℤ →₀ ℚ, PosParts ν →
        ((1 - zV) ^ (μ.sum + ν.sum) * phiP (tpowM μ) (tpowM ν) ν.sum σ σ' = lpz P ∧
        (1 - HahnSeries.single (-1 : ℤ) (1 : ℚ)) ^ (μ.sum + ν.sum) *
          phiM (tpowM μ) (tpowM ν) ν.sum σ σ' = lpw P ∧
        (mwt σ = mwt σ' → (P.sum fun _ q => q) = if σ = σ' then cf ν else 0) ∧
        (σ = 0 → σ' = 0 → P = Finsupp.single 0 (cf ν))) := by
      intro ν σ σ'
      by_cases h : PosParts ν
      · obtain ⟨P, hP⟩ := hcf ν h σ σ'
        exact ⟨P, fun _ => hP⟩
      · exact ⟨0, fun h' => absurd h' h⟩
    choose Pf hPf using IH2
    have hνe : ∀ p ∈ ν, PosParts (ν.erase p) :=
      fun p _ q hq => hν q (Multiset.mem_of_mem_erase hq)
    refine ⟨(ν.map fun p => Gam n p * cf (ν.erase p)).sum, fun σ σ' => ?_⟩
    refine ⟨∑ i ∈ σ.support, ((i.choose (n - 1) : ℚ)) •
          (PcL4Loc_D ^ n) (Pf ν (σ - Finsupp.single i 1) σ') +
        ∑ i ∈ σ'.support,
          ((-1 : ℚ) ^ (n - 1) * ((i + n).choose (n - 1) : ℚ) * ((i : ℚ) + 1) * (σ' i : ℚ)) •
            (PcL4Loc_D ^ n) (Pf ν σ (σ' - Finsupp.single i 1)) +
        (ν.map fun p => Gam n p • Pf (ν.erase p) σ σ').sum, ?_, ?_, ?_, ?_⟩
    · rw [lstep_plus n hn μ ν hμ' hν σ σ', PcL4Loc_Lz_eq, map_add, map_add, map_sum, map_sum,
        map_multiset_sum, Multiset.map_map, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum,
        ← Multiset.sum_map_mul_left, Multiset.sum_cons]
      congr 1
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, PcL4Loc_Lz_Dpow, ← PcL4Loc_Lz_eq, ← (hPf ν _ σ' hν).1, mul_smul_comm]
        congr 1
        ring
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, PcL4Loc_Lz_Dpow, ← PcL4Loc_Lz_eq, ← (hPf ν σ _ hν).1, mul_smul_comm]
        congr 1
        ring
      · refine congrArg _ (Multiset.map_congr rfl fun p hp => ?_)
        simp only [Function.comp_apply]
        rw [map_smul, ← PcL4Loc_Lz_eq, ← (hPf _ σ σ' (hνe p hp)).1, mul_smul_comm]
        congr 1
        rw [← Multiset.sum_erase hp,
          show n + μ.sum + (p + (ν.erase p).sum) = (n + p) + (μ.sum + (ν.erase p).sum) by omega,
          pow_add]
        have key : (1 - zV) ^ (n + p) * (1 - zV)⁻¹ ^ (n + p) = 1 := by
          rw [← mul_pow, mul_inv_cancel₀ PcL4Loc_one_sub_ne, one_pow]
        calc (1 - zV) ^ (n + p) * (1 - zV) ^ (μ.sum + (ν.erase p).sum) *
              ((1 - zV)⁻¹ ^ (n + p) * phiP (tpowM μ) (tpowM (ν.erase p)) (ν.erase p).sum σ σ')
            = ((1 - zV) ^ (n + p) * (1 - zV)⁻¹ ^ (n + p)) * ((1 - zV) ^ (μ.sum + (ν.erase p).sum) *
              phiP (tpowM μ) (tpowM (ν.erase p)) (ν.erase p).sum σ σ') := by ring
          _ = _ := by rw [key, one_mul]
    · rw [lstep_minus n hn μ ν hμ' hν σ σ', PcL4Loc_Lw_eq, map_add, map_add, map_sum, map_sum,
        map_multiset_sum, Multiset.map_map, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum,
        ← Multiset.sum_map_mul_left, Multiset.sum_cons]
      congr 1
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, PcL4Loc_Lw_Dpow, ← PcL4Loc_Lw_eq, ← (hPf ν _ σ' hν).2.1, mul_smul_comm]
        congr 1
        ring
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, PcL4Loc_Lw_Dpow, ← PcL4Loc_Lw_eq, ← (hPf ν σ _ hν).2.1, mul_smul_comm]
        congr 1
        ring
      · refine congrArg _ (Multiset.map_congr rfl fun p hp => ?_)
        simp only [Function.comp_apply]
        rw [map_smul, ← PcL4Loc_Lw_eq, ← (hPf _ σ σ' (hνe p hp)).2.1, mul_smul_comm]
        congr 1
        rw [← Multiset.sum_erase hp,
          show n + μ.sum + (p + (ν.erase p).sum) = (n + p) + (μ.sum + (ν.erase p).sum) by omega,
          pow_add]
        have hs : HahnSeries.single (-1 : ℤ) (1 : ℚ) * zV = 1 := by
          rw [zV, HahnSeries.single_mul_single]
          simp
        have key : (1 - HahnSeries.single (-1 : ℤ) (1 : ℚ)) ^ (n + p) *
            (-zV * (1 - zV)⁻¹) ^ (n + p) = 1 := by
          rw [← mul_pow]
          have : (1 - HahnSeries.single (-1 : ℤ) (1 : ℚ)) * (-zV * (1 - zV)⁻¹) =
              (1 - zV) * (1 - zV)⁻¹ := by
            rw [← mul_assoc]
            congr 1
            linear_combination hs
          rw [this, mul_inv_cancel₀ PcL4Loc_one_sub_ne, one_pow]
        calc (1 - HahnSeries.single (-1 : ℤ) (1 : ℚ)) ^ (n + p) *
              (1 - HahnSeries.single (-1 : ℤ) (1 : ℚ)) ^ (μ.sum + (ν.erase p).sum) *
              ((-zV * (1 - zV)⁻¹) ^ (n + p) *
                phiM (tpowM μ) (tpowM (ν.erase p)) (ν.erase p).sum σ σ')
            = ((1 - HahnSeries.single (-1 : ℤ) (1 : ℚ)) ^ (n + p) *
              (-zV * (1 - zV)⁻¹) ^ (n + p)) *
              ((1 - HahnSeries.single (-1 : ℤ) (1 : ℚ)) ^ (μ.sum + (ν.erase p).sum) *
                phiM (tpowM μ) (tpowM (ν.erase p)) (ν.erase p).sum σ σ') := by ring
          _ = _ := by rw [key, one_mul]
    · intro hw
      rw [PcL4Loc_ev_eq, map_add, map_add, map_sum, map_sum, map_multiset_sum, Multiset.map_map]
      simp only [map_smul, PcL4Loc_ev_Dpow n hn, smul_zero, Finset.sum_const_zero, zero_add]
      have : ∀ p ∈ ν, ((PcL4Loc_ev ∘ fun p => Gam n p • Pf (ν.erase p) σ σ') p) =
          Gam n p * (if σ = σ' then cf (ν.erase p) else 0) := by
        intro p hp
        simp only [Function.comp_apply, map_smul, ← PcL4Loc_ev_eq,
          (hPf _ σ σ' (hνe p hp)).2.2.1 hw, smul_eq_mul]
      rw [Multiset.map_congr rfl this]
      split_ifs <;> simp
    · intro hs hs'
      subst hs hs'
      simp only [Finsupp.support_zero, Finset.sum_empty, zero_add]
      have : ∀ p ∈ ν, (Gam n p • Pf (ν.erase p) 0 0) =
          Finsupp.singleAddHom (0 : ℤ) (Gam n p * cf (ν.erase p)) := by
        intro p hp
        rw [(hPf _ 0 0 (hνe p hp)).2.2.2 rfl rfl, Finsupp.smul_single, smul_eq_mul]
        rfl
      rw [Multiset.map_congr rfl this]
      show (Multiset.map ((Finsupp.singleAddHom (0:ℤ)) ∘ fun p => Gam n p * cf (ν.erase p)) ν).sum = _
      rw [← Multiset.map_map, ← map_multiset_sum]
      rfl

theorem lloc (μ ν : Multiset ℕ) (hμ : PosParts μ) (hν : PosParts ν) :
    ∃ c : ℚ, LocProp μ ν c :=
  PcL4Loc_main μ hμ ν hν

end RingCSP.Rcsp.Pc
