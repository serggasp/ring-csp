module

public import RingCSP.WR.SparseVal
public import RingCSP.WR.NetCSP
public import RingCSP.WR.NetShape
public import RingCSP.WR.NodeProg
public import RingCSP.WR.OSubst
public import RingCSP.Group2.G2Mono

@[expose] public section

namespace RingCSP.WR

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecWRate Finset
open Groundwork Groundwork.Prog PaddedDescent.F VariableBound VariableBound.Net
open ClauseBound.ParityChecks (LD Vof)
open PaddedDescent.F.Mark (qv WfL occ)

private theorem WRS2_prof_ok {Q : Type} (A₀ : Alg) (g n : ℕ) (D : Dat) (y : ℕ) (w : Wts Q n)
    (hA : ∀ (R : Type) [CommRing R] (f : Fns (netShape g n D y) R),
      (runSLP _ R f (A₀ (netShape g n D y))).getLast? = some (partitionFn _ R f)) :
    OComputes (profProg A₀ g n D y w) (fun R _ h => VW R h g n D y w) := by
  classical
  have hP : OComputes ((A₀ (netShape g n D y)).map (ofInstr _))
      (fun R _ h => partitionFn (netShape g n D y) R (fun c θ => h ⟨c, θ⟩)) := by
    intro R _ h
    have := RingCSP.Prog.runO_map_ofInstr (netShape g n D y) R (fun c θ => h ⟨c, θ⟩) (A₀ _)
    exact this ▸ hA R _
  have key := ocomputes_oSubst (nodeProg g n D y w)
    (univ : Finset (EvalIdx (netShape g n D y))).toList
    _ (fun q R _ h => nodeVal R h g n D y w q.1 q.2) _ (fun q _ => nodeProg_computes g n D y w q)
    (fun q _ => by simp) hP
  intro R _ h
  unfold profProg
  convert key R h using 2
  exact (partitionFn_netShape h g n D y w).symm

private theorem WRS2_maxWidth (S : Shape) (h : S.Reduced) : 1 ≤ S.maxWidth := by
  obtain ⟨hm, hne, hdom, -⟩ := h
  let c : Fin S.m := ⟨0, hm⟩
  obtain ⟨x, hx⟩ := hne c
  have h1 : 1 ≤ S.width x := by
    unfold Shape.width
    rw [← Real.logb_self_eq_one (b := 2) (by norm_num)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hdom x)
  have h0 : ∀ y, 0 ≤ S.width y := fun y =>
    Real.logb_nonneg (by norm_num) (by exact_mod_cast S.dom_pos y)
  have h2 : S.width x ≤ S.cwidth c := Finset.single_le_sum (fun y _ => h0 y) hx
  have h3 : S.cwidth c ≤ S.maxWidth := le_ciSup (Set.finite_range _).bddAbove c
  linarith

private theorem WRS2_totalWidth (S : Shape) : 0 ≤ S.totalWidth :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun y _ =>
    Real.logb_nonneg (by norm_num) (by exact_mod_cast S.dom_pos y)

private theorem WRS2_prof_len {Q : Type} (A₀ : Alg) (c₀ : ℝ) (hc₀ : 0 < c₀)
    (hA : ∀ S : Shape, S.Reduced → ComputesWithin A₀ S
      ((2 : ℝ) ^ (c₀ * S.totalWidth / Real.sqrt (Real.logb 2 (2 + S.totalWidth / S.maxWidth)))))
    {k n Δ ν : ℕ} (Φ : Fml) (w : Wts Q n) (hk : 2 ≤ k) (hψ : WfL k n [Φ])
    (hocc : ∀ v, (occ Φ v).length ≤ Δ) (hm : Φ.length ≤ Δ * n) (hΔ : 2 ≤ Δ)
    (hn : 29 * LD Δ + 19 ≤ n) (hν : 1 ≤ ν) (hC : ChkOK k n Δ Φ) (y : ℕ)
    (hy : admD k (gW n) n (nbW n Δ) (MW n Δ ν Φ) (Φ, chk n Δ Φ) true y = true) :
    ((profProg A₀ (gW n) n (Φ, chk n Δ Φ) y w).length : ℝ) + 2 ≤ profCost c₀ k n Δ ν := by
  classical
  obtain ⟨hred, hL, hB, hP, hcard, hW⟩ := netShape_sizes (ν := ν) Φ hk hψ hocc hm hΔ hn hν hC y hy
  set S := netShape (gW n) n (Φ, chk n Δ Φ) y with hS
  have hsum : ((univ : Finset (EvalIdx S)).toList.map
      fun q => (nodeProg (gW n) n (Φ, chk n Δ Φ) y w q).length).sum ≤
      nValW n Δ * nodeCost k n Δ ν := by
    rw [Finset.sum_map_toList]
    calc ∑ q : EvalIdx S, (nodeProg (gW n) n (Φ, chk n Δ Φ) y w q).length
        ≤ ∑ _q : EvalIdx S, nodeCost k n Δ ν := by
          refine Finset.sum_le_sum fun q _ => ?_
          refine (length_nodeProg_le (gW n) n _ y w q (BD k (13 * n + ν)) (PW n Δ)
            (fun z => hW q.1 z) (hP q.1)).trans ?_
          unfold nodeCost
          gcongr <;> omega
      _ = Fintype.card (EvalIdx S) * nodeCost k n Δ ν := by simp
      _ ≤ nValW n Δ * nodeCost k n Δ ν := Nat.mul_le_mul_right _ hcard
  have hAl := (hA S hred).1
  have hB1 := WRS2_maxWidth S hred
  have hL0 := WRS2_totalWidth S
  have hrate : c₀ * S.totalWidth / Real.sqrt (Real.logb 2 (2 + S.totalWidth / S.maxWidth)) ≤
      c₀ * RingCSP.Group2.rate ((UW k n Δ ν + gW n ^ 2 : ℕ) : ℝ) ((PW n Δ + gW n : ℕ) : ℝ) := by
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hc₀.le
    have e1 := RingCSP.Group2.rate_mono_L hL0 hL (by linarith : (0 : ℝ) < S.maxWidth)
    have e2 := RingCSP.Group2.rate_mono_B (L := ((UW k n Δ ν + gW n ^ 2 : ℕ) : ℝ))
      (by positivity) (by linarith : (0 : ℝ) < S.maxWidth) hB
    exact (le_of_eq rfl).trans (e1.trans e2)
  have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hrate
  have hpcEq : profCost c₀ k n Δ ν = (nValW n Δ : ℝ) * ((nodeCost k n Δ ν : ℝ) + 1) + 1 +
      (2 : ℝ) ^ (c₀ * RingCSP.Group2.rate ((UW k n Δ ν + gW n ^ 2 : ℕ) : ℝ) ((PW n Δ + gW n : ℕ) : ℝ)) +
      2 * (nValW n Δ : ℝ) + 2 := by
    unfold profCost; push_cast; ring
  have hsumR : ((((univ : Finset (EvalIdx S)).toList.map
      fun q => (nodeProg (gW n) n (Φ, chk n Δ Φ) y w q).length).sum : ℕ) : ℝ) ≤
      (nValW n Δ : ℝ) * (nodeCost k n Δ ν : ℝ) := by exact_mod_cast hsum
  unfold profProg
  rw [length_oSubst, List.length_map, Nat.cast_add, Nat.cast_add, Nat.cast_one, hpcEq]
  have : (0 : ℝ) ≤ nValW n Δ := by positivity
  linarith

/-- The length of `sparseProg`, with one instruction to spare (used by WR-K1). -/
theorem WRS2_sparseProg_len {Q : Type} (A₀ : Alg) (c₀ : ℝ) (hc₀ : 0 < c₀)
    (hA : ∀ S : Shape, S.Reduced → ComputesWithin A₀ S
      ((2 : ℝ) ^ (c₀ * S.totalWidth / Real.sqrt (Real.logb 2 (2 + S.totalWidth / S.maxWidth)))))
    {k n Δ ν : ℕ} (Φ : Fml) (w : Wts Q n) (hk : 2 ≤ k) (hψ : WfL k n [Φ])
    (hocc : ∀ v, (occ Φ v).length ≤ Δ) (hm : Φ.length ≤ Δ * n) (hΔ : 2 ≤ Δ)
    (hn : 29 * LD Δ + 19 ≤ n) (hν : 1 ≤ ν) :
    ((sparseProg A₀ k n Δ ν Φ w).length : ℝ) + 1 ≤ sparseCost c₀ k n Δ ν := by
  classical
  have hC := chk_spec (k := k) Φ hψ hocc hm hΔ hn
  have hmem : ∀ y ∈ admList k (gW n) n (nbW n Δ) (MW n Δ ν Φ) (Φ, chk n Δ Φ),
      admD k (gW n) n (nbW n Δ) (MW n Δ ν Φ) (Φ, chk n Δ Φ) true y = true := by
    intro y hy
    simpa [admList] using (List.mem_filter.mp hy).2
  set l := admList k (gW n) n (nbW n Δ) (MW n Δ ν Φ) (Φ, chk n Δ Φ) with hl
  have hlen : l.length ≤ nPrW n Δ := length_admList_le Φ hC
  have hpc : 2 ≤ profCost c₀ k n Δ ν := by
    unfold profCost
    have a : (0 : ℝ) ≤ ((nValW n Δ * (nodeCost k n Δ ν + 1) + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have b : (0 : ℝ) ≤ (2 : ℝ) ^ (c₀ * RingCSP.Group2.rate ((UW k n Δ ν + gW n ^ 2 : ℕ) : ℝ)
      ((PW n Δ + gW n : ℕ) : ℝ)) := by positivity
    have c : (0 : ℝ) ≤ nValW n Δ := Nat.cast_nonneg _
    linarith
  have hnP : (1 : ℝ) ≤ nPrW n Δ := by
    have : 1 ≤ nPrW n Δ := by unfold nPrW; exact Nat.one_le_pow _ _ (Nat.succ_pos _)
    exact_mod_cast this
  have hle : (l.map fun y => ((profProg A₀ (gW n) n (Φ, chk n Δ Φ) y w).length : ℝ)).sum ≤
      l.length • (profCost c₀ k n Δ ν - 2) := by
    refine (List.sum_le_length_nsmul _ (profCost c₀ k n Δ ν - 2) fun x hx => ?_).trans
      (by simp)
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    have := WRS2_prof_len A₀ c₀ hc₀ hA Φ w hk hψ hocc hm hΔ hn hν hC y (hmem y hy)
    linarith
  unfold sparseProg sparseCost
  rw [length_osumProg]
  push_cast
  rw [nsmul_eq_mul] at hle
  have hlenR : (l.length : ℝ) ≤ nPrW n Δ := by exact_mod_cast hlen
  have h1 : (l.length : ℝ) * (profCost c₀ k n Δ ν - 1) ≤ nPrW n Δ * (profCost c₀ k n Δ ν - 1) :=
    mul_le_mul_of_nonneg_right hlenR (by linarith)
  simp only [List.map_map, Function.comp_def] at hle ⊢
  nlinarith

theorem sparseProg_ok {Q : Type} (A₀ : Alg) (c₀ : ℝ) (hc₀ : 0 < c₀)
    (hA : ∀ S : Shape, S.Reduced → ComputesWithin A₀ S
      ((2 : ℝ) ^ (c₀ * S.totalWidth / Real.sqrt (Real.logb 2 (2 + S.totalWidth / S.maxWidth)))))
    {k n Δ ν : ℕ} (Φ : Fml) (w : Wts Q n) (hk : 2 ≤ k) (hψ : WfL k n [Φ])
    (hocc : ∀ v, (occ Φ v).length ≤ Δ) (hm : Φ.length ≤ Δ * n) (hΔ : 2 ≤ Δ)
    (hn : 29 * LD Δ + 19 ≤ n) (hν : 1 ≤ ν) :
    WRCorrect (sparseProg A₀ k n Δ ν Φ w) ν n Φ w ∧
      ((sparseProg A₀ k n Δ ν Φ w).length : ℝ) ≤ sparseCost c₀ k n Δ ν := by
  classical
  have hC := chk_spec (k := k) Φ hψ hocc hm hΔ hn
  have hmem : ∀ y ∈ admList k (gW n) n (nbW n Δ) (MW n Δ ν Φ) (Φ, chk n Δ Φ),
      admD k (gW n) n (nbW n Δ) (MW n Δ ν Φ) (Φ, chk n Δ Φ) true y = true := by
    intro y hy
    simpa [admList] using (List.mem_filter.mp hy).2
  refine ⟨?_, ?_⟩
  · intro R _ h2 h
    have hsum := ocomputes_osumProg (P := fun y => profProg A₀ (gW n) n (Φ, chk n Δ Φ) y w)
      (v := fun y R _ h => VW R h (gW n) n (Φ, chk n Δ Φ) y w)
      (admList k (gW n) n (nbW n Δ) (MW n Δ ν Φ) (Φ, chk n Δ Φ)) (fun y hy => by
        obtain ⟨hred, -⟩ := netShape_sizes (ν := ν) Φ hk hψ hocc hm hΔ hn hν hC y (hmem y hy)
        exact WRS2_prof_ok A₀ _ _ _ y w (hA _ hred).2)
    unfold sparseProg
    rw [hsum R h, zw_sparse h Φ w hk hψ hocc hm hΔ hn hν h2]
  · have := WRS2_sparseProg_len A₀ c₀ hc₀ hA Φ w hk hψ hocc hm hΔ hn hν
    linarith

end RingCSP.WR
