module

public import RingCSP.SpecSteps
public import RingCSP.Rcsp.PcL4Loc
public import RingCSP.Rcsp.PcL5Const
public import RingCSP.Rcsp.PcL3Plus
public import RingCSP.Rcsp.PcL1Series
public import RingCSP.Rcsp.PcN1Mono
public import RingCSP.Rcsp.PcO1Vop

@[expose] public section

namespace RingCSP.Steps

open Finset MvPolynomial RingCSPSpecSteps RingCSP.Rcsp RingCSP.Rcsp.Pc

/-! ### Finitely supported Laurent polynomials (copied from `PcL4Loc`, `PcL6Mono`) -/

private noncomputable def S06_D : Module.End ℚ (ℤ →₀ ℚ) :=
  LinearMap.id - Finsupp.lmapDomain ℚ ℚ (fun k : ℤ => k + 1)

private noncomputable def S06_ev : (ℤ →₀ ℚ) →ₗ[ℚ] ℚ := Finsupp.lsum ℚ fun _ => LinearMap.id

private noncomputable def S06_Lz : (ℤ →₀ ℚ) →ₗ[ℚ] LaurentSeries ℚ :=
  Finsupp.lsum ℚ fun k => HahnSeries.single.linearMap k

private noncomputable def S06_Lw : (ℤ →₀ ℚ) →ₗ[ℚ] LaurentSeries ℚ :=
  Finsupp.lsum ℚ fun k => HahnSeries.single.linearMap (-k)

private theorem S06_sl (k : ℤ) (c : ℚ) :
    HahnSeries.single.linearMap (R := ℚ) k c = HahnSeries.single k c := rfl

private theorem S06_ev_eq (P : ℤ →₀ ℚ) : (P.sum fun _ q => q) = S06_ev P := by
  rw [S06_ev, Finsupp.lsum_apply]; rfl

private theorem S06_Lz_eq (P : ℤ →₀ ℚ) : lpz P = S06_Lz P := by
  rw [S06_Lz, Finsupp.lsum_apply]; rfl

private theorem S06_Lw_eq (P : ℤ →₀ ℚ) : lpw P = S06_Lw P := by
  rw [S06_Lw, Finsupp.lsum_apply]; rfl

private theorem S06_Lz_D (P : ℤ →₀ ℚ) :
    S06_Lz (S06_D P) = (1 - zV) * S06_Lz P := by
  have h : S06_Lz ∘ₗ S06_D = LinearMap.mulLeft ℚ (1 - zV) ∘ₗ S06_Lz := by
    refine Finsupp.lhom_ext fun k c => ?_
    simp only [S06_D, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
      Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, map_sub, S06_Lz,
      Finsupp.lsum_single, LinearMap.mulLeft_apply, S06_sl, zV,
      sub_mul, one_mul, HahnSeries.single_mul_single]
    rw [add_comm]
  exact congrArg (fun f => f P) h

private theorem S06_Lw_D (P : ℤ →₀ ℚ) :
    S06_Lw (S06_D P) = (1 - HahnSeries.single (-1 : ℤ) (1 : ℚ)) * S06_Lw P := by
  have h : S06_Lw ∘ₗ S06_D =
      LinearMap.mulLeft ℚ (1 - HahnSeries.single (-1 : ℤ) (1 : ℚ)) ∘ₗ S06_Lw := by
    refine Finsupp.lhom_ext fun k c => ?_
    simp only [S06_D, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
      Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, map_sub, S06_Lw,
      Finsupp.lsum_single, LinearMap.mulLeft_apply, S06_sl,
      sub_mul, one_mul, HahnSeries.single_mul_single]
    rw [show -(k + 1) = -1 + -k by ring]
  exact congrArg (fun f => f P) h

private theorem S06_ev_D (P : ℤ →₀ ℚ) : S06_ev (S06_D P) = 0 := by
  have h : S06_ev ∘ₗ S06_D = 0 := by
    refine Finsupp.lhom_ext fun k c => ?_
    simp only [S06_D, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
      Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, map_sub, S06_ev,
      Finsupp.lsum_single, sub_self, LinearMap.zero_apply]
  exact congrArg (fun f => f P) h

private theorem S06_Lz_Dpow (n : ℕ) (P : ℤ →₀ ℚ) :
    S06_Lz ((S06_D ^ n) P) = (1 - zV) ^ n * S06_Lz P := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_apply_eq_comp, S06_Lz_D, ih, pow_succ', mul_assoc]

private theorem S06_ev_Dpow (n : ℕ) (hn : 1 ≤ n) (P : ℤ →₀ ℚ) :
    S06_ev ((S06_D ^ n) P) = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [pow_succ', mul_apply_eq_comp, S06_ev_D]

private theorem S06_one_sub_ne : (1 : LaurentSeries ℚ) - zV ≠ 0 := by
  intro h
  have := congrArg (fun f : LaurentSeries ℚ => f.coeff 0) h
  simp [zV] at this

private theorem S06_lpz_coeff (P : ℤ →₀ ℚ) (n : ℤ) : (lpz P).coeff n = P n := by
  classical
  rw [lpz, Finsupp.sum, HahnSeries.coeff_sum]
  have : ∀ x ∈ P.support, (HahnSeries.single x (P x)).coeff n = if n = x then P x else 0 :=
    fun x _ => by rw [HahnSeries.coeff_single]; congr 1
  rw [Finset.sum_congr rfl this]
  simp only [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · exact (Finsupp.notMem_support_iff.mp h).symm

private theorem S06_lpw_coeff (P : ℤ →₀ ℚ) (n : ℤ) : (lpw P).coeff n = P (-n) := by
  classical
  rw [lpw, Finsupp.sum, HahnSeries.coeff_sum]
  have : ∀ x ∈ P.support, (HahnSeries.single (-x) (P x)).coeff n = if -n = x then P x else 0 := by
    intro x _
    rw [HahnSeries.coeff_single]
    congr 1
    exact propext ⟨fun h => by omega, fun h => by omega⟩
  rw [Finset.sum_congr rfl this]
  simp only [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · exact (Finsupp.notMem_support_iff.mp h).symm

private theorem S06_lpz_inj (P P' : ℤ →₀ ℚ) (h : lpz P = lpz P') : P = P' := by
  ext n
  rw [← S06_lpz_coeff, h, S06_lpz_coeff]

private theorem S06_pow_coeff (e : ℤ) (H : ℕ) (f : LaurentSeries ℚ) (k : ℤ) :
    ((1 - HahnSeries.single e (1:ℚ)) ^ H * f).coeff k =
      ∑ i ∈ Finset.range (H + 1), (-1 : ℚ) ^ i * (H.choose i : ℚ) * f.coeff (k - i * e) := by
  have hy : (1 - HahnSeries.single e (1:ℚ)) = HahnSeries.single e (-1 : ℚ) + 1 := by
    rw [HahnSeries.single_neg]; abel
  rw [hy, add_pow, Finset.sum_mul, HahnSeries.coeff_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [one_pow, mul_one, HahnSeries.single_pow, ← map_natCast (HahnSeries.C (Γ := ℤ) (R := ℚ)),
    HahnSeries.C_apply, HahnSeries.single_mul_single, add_zero, HahnSeries.coeff_single_mul]
  simp

/-- Division by `1 - z`: `P = D R + P(1) δ₀`. -/
private theorem S06_div (P : ℤ →₀ ℚ) : ∃ R, P = S06_D R + Finsupp.single 0 (S06_ev P) := by
  have hs : ∀ (c : ℚ) (k : ℤ), ∃ R, Finsupp.single k c = S06_D R + Finsupp.single 0 c := by
    intro c k
    induction k using Int.induction_on with
    | zero => exact ⟨0, by simp⟩
    | succ k ih =>
      obtain ⟨R, hR⟩ := ih
      refine ⟨R - Finsupp.single (k : ℤ) c, ?_⟩
      have : S06_D (Finsupp.single (k : ℤ) c) =
          Finsupp.single (k : ℤ) c - Finsupp.single ((k : ℤ) + 1) c := by
        simp [S06_D]
      rw [map_sub, this, hR]
      abel
    | pred k ih =>
      obtain ⟨R, hR⟩ := ih
      refine ⟨R + Finsupp.single (-(k : ℤ) - 1) c, ?_⟩
      have : S06_D (Finsupp.single (-(k : ℤ) - 1) c) =
          Finsupp.single (-(k : ℤ) - 1) c - Finsupp.single (-(k : ℤ)) c := by
        simp [S06_D]
      rw [map_add, this, hR]
      abel
  induction P using Finsupp.induction_linear with
  | zero => exact ⟨0, by simp⟩
  | add f g hf hg =>
    obtain ⟨R, hR⟩ := hf
    obtain ⟨R', hR'⟩ := hg
    refine ⟨R + R', ?_⟩
    rw [map_add, map_add, Finsupp.single_add]
    conv_lhs => rw [hR, hR']
    abel
  | single k c =>
    obtain ⟨R, hR⟩ := hs c k
    refine ⟨R, ?_⟩
    simp only [S06_ev, Finsupp.lsum_single, LinearMap.id_apply]
    exact hR

/-! ### `P(1) = 0` between monomials of different weights -/

private theorem S06_base (ν : Multiset ℕ) (hν : PosParts ν) (σ σ' : ℕ →₀ ℕ)
    (hw : mwt σ ≠ mwt σ') (P : ℤ →₀ ℚ)
    (hP : (1 - zV) ^ ((0 : Multiset ℕ).sum + ν.sum) *
      phiP (tpowM 0) (tpowM ν) ν.sum σ σ' = lpz P) : S06_ev P = 0 := by
  set d : ℤ := (mwt σ : ℤ) - mwt σ' with hd
  set x : ℚ := (vop (tpowM ν) d (monomial σ' 1)).coeff σ with hx
  have ht0 : tpowM (0 : Multiset ℕ) = 1 := by simp [tpowM]
  have hphi : phiP (tpowM 0) (tpowM ν) ν.sum σ σ' = HahnSeries.single (d - ν.sum) x := by
    ext k
    rw [phiP_coeff, ht0, vop_one, HahnSeries.coeff_single]
    by_cases hk : k = d - ν.sum
    · subst hk
      rw [if_pos (by omega), if_pos rfl, LinearMap.id_apply, hx]
      simp only [sub_add_cancel]
    · rw [if_neg (by omega), if_neg hk]
      simp
  have hPe : P = (S06_D ^ ν.sum) (Finsupp.single (d - ν.sum) x) := by
    apply S06_lpz_inj
    rw [← hP, S06_Lz_eq, S06_Lz_Dpow, hphi, Multiset.sum_zero, zero_add, S06_Lz,
      Finsupp.lsum_single, S06_sl]
  rw [hPe]
  by_cases h0 : ν = 0
  · subst h0
    have hx0 : x = 0 := by
      rw [hx, ht0, vop_one, if_neg (by omega)]
      simp
    simp [hx0]
  · obtain ⟨p, hp⟩ := Multiset.exists_mem_of_ne_zero h0
    have := Multiset.le_sum_of_mem hp
    have := hν p hp
    exact S06_ev_Dpow _ (by omega) _

private theorem S06_main (μ : Multiset ℕ) : PosParts μ → ∀ ν, PosParts ν →
    ∀ σ σ' : ℕ →₀ ℕ, mwt σ ≠ mwt σ' → ∀ P : ℤ →₀ ℚ,
      (1 - zV) ^ (μ.sum + ν.sum) * phiP (tpowM μ) (tpowM ν) ν.sum σ σ' = lpz P →
      S06_ev P = 0 := by
  induction μ using Multiset.induction_on with
  | empty => intro _ ν hν σ σ' hw P hP; exact S06_base ν hν σ σ' hw P hP
  | cons n μ ih =>
    intro hμ ν hν σ σ' hw P0 hP0
    have hn : 1 ≤ n := hμ n (Multiset.mem_cons_self _ _)
    have hμ' : PosParts μ := fun p hp => hμ p (Multiset.mem_cons_of_mem hp)
    have IH2 : ∀ (ν : Multiset ℕ) (σ σ' : ℕ →₀ ℕ), ∃ P : ℤ →₀ ℚ, PosParts ν →
        (1 - zV) ^ (μ.sum + ν.sum) * phiP (tpowM μ) (tpowM ν) ν.sum σ σ' = lpz P := by
      intro ν σ σ'
      by_cases h : PosParts ν
      · obtain ⟨c, hc⟩ := lloc μ ν hμ' h
        obtain ⟨P, hP, -⟩ := hc σ σ'
        exact ⟨P, fun _ => hP⟩
      · exact ⟨0, fun h' => absurd h' h⟩
    choose Pf hPf using IH2
    have hνe : ∀ p ∈ ν, PosParts (ν.erase p) :=
      fun p _ q hq => hν q (Multiset.mem_of_mem_erase hq)
    have hEq : P0 = ∑ i ∈ σ.support, ((i.choose (n - 1) : ℚ)) •
          (S06_D ^ n) (Pf ν (σ - Finsupp.single i 1) σ') +
        ∑ i ∈ σ'.support,
          ((-1 : ℚ) ^ (n - 1) * ((i + n).choose (n - 1) : ℚ) * ((i : ℚ) + 1) * (σ' i : ℚ)) •
            (S06_D ^ n) (Pf ν σ (σ' - Finsupp.single i 1)) +
        (ν.map fun p => Gam n p • Pf (ν.erase p) σ σ').sum := by
      apply S06_lpz_inj
      rw [← hP0]
      rw [lstep_plus n hn μ ν hμ' hν σ σ', S06_Lz_eq, map_add, map_add, map_sum, map_sum,
        map_multiset_sum, Multiset.map_map, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum,
        ← Multiset.sum_map_mul_left, Multiset.sum_cons]
      congr 1
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, S06_Lz_Dpow, ← S06_Lz_eq, ← hPf ν _ σ' hν, mul_smul_comm]
        congr 1
        ring
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, S06_Lz_Dpow, ← S06_Lz_eq, ← hPf ν σ _ hν, mul_smul_comm]
        congr 1
        ring
      · refine congrArg _ (Multiset.map_congr rfl fun p hp => ?_)
        simp only [Function.comp_apply]
        rw [map_smul, ← S06_Lz_eq, ← hPf _ σ σ' (hνe p hp), mul_smul_comm]
        congr 1
        rw [← Multiset.sum_erase hp,
          show n + μ.sum + (p + (ν.erase p).sum) = (n + p) + (μ.sum + (ν.erase p).sum) by omega,
          pow_add]
        have key : (1 - zV) ^ (n + p) * (1 - zV)⁻¹ ^ (n + p) = 1 := by
          rw [← mul_pow, mul_inv_cancel₀ S06_one_sub_ne, one_pow]
        calc (1 - zV) ^ (n + p) * (1 - zV) ^ (μ.sum + (ν.erase p).sum) *
              ((1 - zV)⁻¹ ^ (n + p) * phiP (tpowM μ) (tpowM (ν.erase p)) (ν.erase p).sum σ σ')
            = ((1 - zV) ^ (n + p) * (1 - zV)⁻¹ ^ (n + p)) * ((1 - zV) ^ (μ.sum + (ν.erase p).sum) *
              phiP (tpowM μ) (tpowM (ν.erase p)) (ν.erase p).sum σ σ') := by ring
          _ = _ := by rw [key, one_mul]
    rw [hEq, map_add, map_add, map_sum, map_sum, map_multiset_sum, Multiset.map_map]
    simp only [map_smul, S06_ev_Dpow n hn, smul_zero, Finset.sum_const_zero, zero_add]
    have : ∀ p ∈ ν, ((S06_ev ∘ fun p => Gam n p • Pf (ν.erase p) σ σ') p) = 0 := by
      intro p hp
      simp only [Function.comp_apply, map_smul,
        ih hμ' _ (hνe p hp) σ σ' hw _ (hPf _ σ σ' (hνe p hp)), smul_zero]
    rw [Multiset.map_congr rfl this]
    simp

/-! ### The formal delta: the two expansions of `P / (1 - z)` -/

private theorem S06_delta (φp φm : LaurentSeries ℚ) (R0 : ℤ →₀ ℚ) (N : ℕ)
    (h1 : (1 - zV) ^ (N + 1) * φp = lpz R0)
    (h2 : (1 - HahnSeries.single (-1 : ℤ) (1 : ℚ)) ^ (N + 1) * φm = lpw R0) (Q : ℤ) :
    ((1 - zV) ^ N * φp).coeff Q -
        ((1 - HahnSeries.single (-1 : ℤ) (1 : ℚ)) ^ N * φm).coeff (-Q) = S06_ev R0 := by
  obtain ⟨R, hR⟩ := S06_div R0
  generalize S06_ev R0 = e at hR ⊢
  subst hR
  set u : LaurentSeries ℚ := 1 - HahnSeries.single (-1 : ℤ) (1 : ℚ) with hu
  set W : LaurentSeries ℚ := -zV * (1 - zV)⁻¹ with hW
  have huW : u * W = 1 := by
    have hs : HahnSeries.single (-1 : ℤ) (1 : ℚ) * zV = 1 := by
      rw [zV, HahnSeries.single_mul_single]
      simp
    have : u * W = (1 - zV) * (1 - zV)⁻¹ := by
      rw [hu, hW, ← mul_assoc]
      congr 1
      linear_combination hs
    rw [this, mul_inv_cancel₀ S06_one_sub_ne]
  have hune : u ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at huW
    exact zero_ne_one huW
  have hA : (1 - zV) ^ N * φp = lpz R + HahnSeries.single 0 e * (1 - zV)⁻¹ := by
    apply mul_left_cancel₀ S06_one_sub_ne
    rw [← mul_assoc, ← pow_succ', h1, S06_Lz_eq, map_add, S06_Lz_D, S06_Lz, Finsupp.lsum_single,
      S06_sl, mul_add, ← S06_Lz, ← S06_Lz_eq]
    congr 1
    rw [mul_comm (HahnSeries.single 0 e), ← mul_assoc, mul_inv_cancel₀ S06_one_sub_ne, one_mul]
  have hB : u ^ N * φm = lpw R + HahnSeries.single 0 e * W := by
    apply mul_left_cancel₀ hune
    rw [← mul_assoc, ← pow_succ', h2, S06_Lw_eq, map_add, S06_Lw_D, S06_Lw, Finsupp.lsum_single,
      S06_sl, mul_add, ← S06_Lw, ← S06_Lw_eq, neg_zero]
    congr 1
    rw [mul_comm (HahnSeries.single 0 e), ← mul_assoc, huW, one_mul]
  rw [hA, hB, HahnSeries.coeff_add, HahnSeries.coeff_add, S06_lpz_coeff, S06_lpw_coeff,
    HahnSeries.coeff_single_mul, HahnSeries.coeff_single_mul, sub_zero, sub_zero, neg_neg]
  have g1 := coeff_geom_pow 1 le_rfl Q
  have g2 := coeff_epsM_pow 1 le_rfl (-Q)
  rw [pow_one] at g1 g2
  rw [g1, show W.coeff (-Q) = _ from g2]
  split_ifs <;> first | omega | simp

/-! ### Matrix elements of `locL`, `locR` -/

private theorem S06_hom (a b : V) (r1 r2 : ℤ) (σ σ' : ℕ →₀ ℕ)
    (h : (mwt σ : ℤ) ≠ mwt σ' + r2 + r1) :
    (vop a r1 (vop b r2 (monomial σ' 1))).coeff σ = 0 := by
  have hm : monomial σ' (1 : ℚ) ∈ VE (mwt σ') := by
    rw [VE, mem_weightedHomogeneousSubmodule]
    exact isWeightedHomogeneous_monomial _ _ _ rfl
  by_cases h2 : (mwt σ' : ℤ) + r2 < 0
  · rw [vop_eq_zero b r2 _ _ hm h2, map_zero]; simp
  have hb := vop_mem_VE b r2 _ _ hm (by omega)
  by_cases h3 : (((mwt σ' : ℤ) + r2).toNat : ℤ) + r1 < 0
  · rw [vop_eq_zero a r1 _ _ hb h3]; simp
  have ha := vop_mem_VE a r1 _ _ hb (by omega)
  rw [mem_VE_iff] at ha
  by_contra hne
  have := ha σ (mem_support_iff.mpr hne)
  omega

private theorem S06_locL_zero (N : ℕ) (a : V) (h' : ℕ) (b : V) (h : ℕ) (P Q : ℤ)
    (hN : (N : ℤ) = h' + h - 1) (σ σ' : ℕ →₀ ℕ) (hd : (mwt σ : ℤ) - mwt σ' ≠ P + Q + 1) :
    (locL N a h' b h P Q (monomial σ' 1)).coeff σ = 0 ∧
      (locR N a h' b h P Q (monomial σ' 1)).coeff σ = 0 := by
  constructor
  · rw [locL, LinearMap.sum_apply, coeff_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [LinearMap.smul_apply, LinearMap.comp_apply, coeff_smul, S06_hom _ _ _ _ _ _ (by omega),
      smul_zero]
  · rw [locR, LinearMap.sum_apply, coeff_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [LinearMap.smul_apply, LinearMap.comp_apply, coeff_smul, S06_hom _ _ _ _ _ _ (by omega),
      smul_zero]

private theorem S06_locL_coeff (N : ℕ) (a : V) (h' : ℕ) (b : V) (h : ℕ) (P Q : ℤ)
    (hN : (N : ℤ) = h' + h - 1) (σ σ' : ℕ →₀ ℕ) (hd : (mwt σ : ℤ) - mwt σ' = P + Q + 1) :
    (locL N a h' b h P Q (monomial σ' 1)).coeff σ = ((1 - zV) ^ N * phiP a b h σ σ').coeff Q := by
  rw [zV, S06_pow_coeff, locL, LinearMap.sum_apply, coeff_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.smul_apply, LinearMap.comp_apply, coeff_smul, smul_eq_mul, phiP_coeff]
  have e1 : (mwt σ : ℤ) - mwt σ' - h - (Q - i * 1) = P - ((N : ℤ) - i) + h' := by omega
  have e2 : Q - i * 1 + h = Q - i + h := by ring
  rw [e1, e2]

private theorem S06_locR_coeff (N : ℕ) (a : V) (h' : ℕ) (b : V) (h : ℕ) (P Q : ℤ)
    (hN : (N : ℤ) = h' + h - 1) (σ σ' : ℕ →₀ ℕ) (hd : (mwt σ : ℤ) - mwt σ' = P + Q + 1) :
    (locR N a h' b h P Q (monomial σ' 1)).coeff σ =
      ((1 - HahnSeries.single (-1 : ℤ) (1 : ℚ)) ^ N * phiM a b h σ σ').coeff (-Q) := by
  rw [S06_pow_coeff, locR, LinearMap.sum_apply, coeff_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.smul_apply, LinearMap.comp_apply, coeff_smul, smul_eq_mul, phiM_coeff]
  have e1 : (-Q - i * (-1)) + mwt σ - mwt σ' - h = P - ((N : ℤ) - i) + h' := by omega
  have e2 : (h : ℤ) - (-Q - i * (-1)) = Q - i + h := by ring
  rw [e1, e2]

theorem loc_mono_delta (μ ν : Multiset ℕ) (hμ : PosParts μ) (hν : PosParts ν)
    (h1 : 1 ≤ μ.sum + ν.sum) (P Q : ℤ) :
    locL (μ.sum + ν.sum - 1) (tpowM μ) μ.sum (tpowM ν) ν.sum P Q -
        locR (μ.sum + ν.sum - 1) (tpowM μ) μ.sum (tpowM ν) ν.sum P Q =
      if P + Q = -1 then (vop (tpowM μ) (-(ν.sum : ℤ)) (tpowM ν)).coeff 0 • LinearMap.id else 0 := by
  obtain ⟨c, hc⟩ := lloc μ ν hμ hν
  rw [← lconst μ ν hμ hν c hc]
  have hN : ((μ.sum + ν.sum - 1 : ℕ) : ℤ) = (μ.sum : ℤ) + ν.sum - 1 := by omega
  refine (basisMonomials ℕ ℚ).ext fun σ' => ?_
  rw [coe_basisMonomials]
  ext σ
  rw [LinearMap.sub_apply, coeff_sub]
  by_cases hd : (mwt σ : ℤ) - mwt σ' = P + Q + 1
  · obtain ⟨R0, h1, h2, h3, -⟩ := hc σ σ'
    rw [S06_locL_coeff _ _ _ _ _ P Q hN σ σ' hd, S06_locR_coeff _ _ _ _ _ P Q hN σ σ' hd]
    have hH : μ.sum + ν.sum = (μ.sum + ν.sum - 1) + 1 := by omega
    rw [hH] at h1 h2
    rw [S06_delta _ _ R0 _ h1 h2 Q]
    split_ifs with hPQ
    · have hw : mwt σ = mwt σ' := by omega
      rw [← S06_ev_eq, h3 hw, LinearMap.smul_apply, LinearMap.id_apply, coeff_smul,
        coeff_monomial, smul_eq_mul]
      by_cases hs : σ = σ'
      · subst hs; simp
      · rw [if_neg hs, if_neg (Ne.symm hs), mul_zero]
    · have hw : mwt σ ≠ mwt σ' := by omega
      rw [← hH] at h1
      rw [S06_main μ hμ ν hν σ σ' hw R0 h1]
      simp
  · obtain ⟨hL, hR⟩ := S06_locL_zero _ (tpowM μ) _ (tpowM ν) _ P Q hN σ σ' hd
    rw [hL, hR, sub_zero]
    split_ifs with hPQ
    · have hs : σ ≠ σ' := by
        rintro rfl
        omega
      rw [LinearMap.smul_apply, LinearMap.id_apply, coeff_smul, coeff_monomial, if_neg (Ne.symm hs),
        smul_zero]
    · simp

end RingCSP.Steps
