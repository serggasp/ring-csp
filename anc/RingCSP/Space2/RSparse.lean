module

public import RingCSP.Space2.RNode

@[expose] public section

namespace RingCSP.Space2

section

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecWRate RingCSPSpecSpace RingCSPSpecSpace2 RingCSP.Space Finset
open RingCSP.WR Groundwork Groundwork.Prog PaddedDescent.F VariableBound VariableBound.Net
open ClauseBound.ParityChecks (LD Vof)
open PaddedDescent.F.Mark (qv WfL occ)

variable {Q : Type}

private theorem W3_numRegs_le {Q' : Type} (P : List (RInstr Q')) (Sp : ℕ)
    (h : ∀ ins ∈ P, ∀ i ∈ ins.regs, i < Sp) : rNumRegs P ≤ Sp := by
  have key : ∀ l : List ℕ, (∀ x ∈ l, x ≤ Sp) → l.foldr max 0 ≤ Sp := by
    intro l hl
    induction l with
    | nil => simp
    | cons x l ih =>
      simp only [List.foldr_cons]
      exact max_le (hl x (by simp)) (ih fun y hy => hl y (by simp [hy]))
  unfold rNumRegs
  refine key _ fun x hx => ?_
  simp only [List.mem_map, List.mem_flatMap] at hx
  obtain ⟨i, ⟨ins, hins, hi⟩, rfl⟩ := hx
  exact h ins hins i hi

private theorem W3_maxWidth (S : Shape) (h : S.Reduced) : 1 ≤ S.maxWidth := by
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

private theorem W3_totalWidth (S : Shape) : 0 ≤ S.totalWidth :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun y _ =>
    Real.logb_nonneg (by norm_num) (by exact_mod_cast S.dom_pos y)

/-- The length of `rsparseProg`, with one instruction to spare (used by W4). -/
theorem rsparseProg_len_succ (A₀ : RAlg) (c₀ : ℝ) (hc₀ : 0 < c₀) (a d : ℕ)
    (hA : ∀ S : Shape, S.Reduced → RComputesWithin A₀ S
      ((2 : ℝ) ^ (c₀ * S.totalWidth / Real.sqrt (Real.logb 2 (2 + S.totalWidth / S.maxWidth))))
      ((a : ℝ) * (S.totalWidth + 1) ^ d))
    {k n Δ ν : ℕ} (Φ : Fml) (w : Wts Q n) (hk : 2 ≤ k) (hψ : WfL k n [Φ])
    (hocc : ∀ v, (occ Φ v).length ≤ Δ) (hm : Φ.length ≤ Δ * n) (hΔ : 2 ≤ Δ)
    (hn : 29 * LD Δ + 19 ≤ n) (hν : 1 ≤ ν) :
    ∀ r, ((rsparseProg A₀ k n Δ ν Φ w r).length : ℝ) + 1 ≤ rsparseCost c₀ a d k n Δ ν := by
  classical
  intro r
  have hC := chk_spec (k := k) Φ hψ hocc hm hΔ hn
  set l := admList k (gW n) n (nbW n Δ) (MW n Δ ν Φ) (Φ, chk n Δ Φ) with hl
  have hmem : ∀ y ∈ l,
      admD k (gW n) n (nbW n Δ) (MW n Δ ν Φ) (Φ, chk n Δ Φ) true y = true := by
    intro y hy
    simpa [hl, admList] using (List.mem_filter.mp hy).2
  set N := UW k n Δ ν + gW n ^ 2 with hN
  set E := (2 : ℝ) ^ (c₀ * RingCSP.Group2.rate ((UW k n Δ ν + gW n ^ 2 : ℕ) : ℝ)
    ((PW n Δ + gW n : ℕ) : ℝ)) with hE
  have hE0 : 0 ≤ E := by positivity
  have hprof : ∀ y ∈ l, ∀ r', ((rprofProg A₀ (gW n) n (Φ, chk n Δ Φ) y w r').length : ℝ) + 1 ≤
      rprofCost c₀ a d k n Δ ν := by
    intro y hy r'
    obtain ⟨hred, hL, hB, hP, -, hW⟩ :=
      netShape_sizes (ν := ν) Φ hk hψ hocc hm hΔ hn hν hC y (hmem y hy)
    set S := netShape (gW n) n (Φ, chk n Δ Φ) y with hS
    obtain ⟨hAl, hR, -⟩ := hA S hred
    have hlen := length_rprofProg_le A₀ (gW n) n (Φ, chk n Δ Φ) y w (2 * nodeCost k n Δ ν)
      (fun q r'' => by
        refine (length_rnodeProg_le (gW n) n _ y w q (BD k (13 * n + ν)) (PW n Δ)
          (fun z => hW q.1 z) (hP q.1) r'').trans ?_
        unfold nodeCost
        have : 6 * BD k (13 * n + ν) + 2 * qv (gW n) n + 30 ≤
            2 * (4 * BD k (13 * n + ν) + 2 * qv (gW n) n + 20) := by omega
        nlinarith [Nat.mul_le_mul_left (2 ^ PW n Δ) this]) r'
    -- registers
    have hL0 := W3_totalWidth S
    have hregs : (rNumRegs (A₀ S) : ℝ) ≤ (a : ℝ) * ((N : ℝ) + 1) ^ d := by
      have h2 : (a : ℝ) * (S.totalWidth + 1) ^ d ≤ (a : ℝ) * ((N : ℝ) + 1) ^ d := by gcongr
      have : rNumRegs (A₀ S) ≤ a * (N + 1) ^ d := by
        refine W3_numRegs_le _ _ fun ins hins i hi => ?_
        have h1 := hR ins hins i hi
        have : (i : ℝ) < ((a * (N + 1) ^ d : ℕ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
      have := (Nat.cast_le (α := ℝ)).mpr this
      push_cast at this
      exact this
    -- program length
    have hB1 := W3_maxWidth S hred
    have hrate : c₀ * S.totalWidth / Real.sqrt (Real.logb 2 (2 + S.totalWidth / S.maxWidth)) ≤
        c₀ * RingCSP.Group2.rate ((UW k n Δ ν + gW n ^ 2 : ℕ) : ℝ) ((PW n Δ + gW n : ℕ) : ℝ) := by
      rw [mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hc₀.le
      have e1 := RingCSP.Group2.rate_mono_L hL0 hL (by linarith : (0 : ℝ) < S.maxWidth)
      have e2 := RingCSP.Group2.rate_mono_B (L := ((UW k n Δ ν + gW n ^ 2 : ℕ) : ℝ))
        (by positivity) (by linarith : (0 : ℝ) < S.maxWidth) hB
      exact (le_of_eq rfl).trans (e1.trans e2)
    have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hrate
    have hAlE : ((A₀ S).length : ℝ) ≤ E := hAl.trans hpow
    have hlenR := (Nat.cast_le (α := ℝ)).mpr hlen
    push_cast at hlenR
    have hnc : (0 : ℝ) ≤ nodeCost k n Δ ν := Nat.cast_nonneg _
    have hm1 : ((A₀ S).length : ℝ) * (2 * (nodeCost k n Δ ν : ℝ) + 2) ≤
        E * (2 * (nodeCost k n Δ ν : ℝ) + 4) := by
      have : ((A₀ S).length : ℝ) * (2 * (nodeCost k n Δ ν : ℝ) + 2) ≤
          E * (2 * (nodeCost k n Δ ν : ℝ) + 2) := by gcongr
      nlinarith
    have hcost : rprofCost c₀ a d k n Δ ν =
        (a : ℝ) * ((N : ℝ) + 1) ^ d + 2 + E * (2 * (nodeCost k n Δ ν : ℝ) + 4) := by
      unfold rprofCost; rw [hN, hE]
    rw [hcost]
    linarith
  have hlen : l.length ≤ nPrW n Δ := length_admList_le Φ hC
  have hnP : (1 : ℝ) ≤ nPrW n Δ := by
    have : 1 ≤ nPrW n Δ := by unfold nPrW; exact Nat.one_le_pow _ _ (Nat.succ_pos _)
    exact_mod_cast this
  have hpc0 : 0 ≤ rprofCost c₀ a d k n Δ ν := by
    unfold rprofCost; positivity
  have hle : (l.map fun y =>
      (((rprofProg A₀ (gW n) n (Φ, chk n Δ Φ) y w (r + 1)).length : ℝ) + 1)).sum ≤
      l.length • rprofCost c₀ a d k n Δ ν := by
    refine (List.sum_le_length_nsmul _ (rprofCost c₀ a d k n Δ ν) fun x hx => ?_).trans
      (by simp)
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact hprof y hy (r + 1)
  rw [nsmul_eq_mul] at hle
  have hlenR : (l.length : ℝ) ≤ nPrW n Δ := by exact_mod_cast hlen
  have h1 : (l.length : ℝ) * rprofCost c₀ a d k n Δ ν ≤ nPrW n Δ * rprofCost c₀ a d k n Δ ν :=
    mul_le_mul_of_nonneg_right hlenR hpc0
  unfold rsparseProg rsparseCost
  rw [length_rsumL]
  push_cast
  simp only [List.map_map, Function.comp_def] at hle ⊢
  rw [← hl]
  simp only [Nat.cast_add, Nat.cast_one] at hle ⊢
  linarith

theorem rsparseProg_ok (A₀ : RAlg) (c₀ : ℝ) (hc₀ : 0 < c₀) (a d : ℕ)
    (hA : ∀ S : Shape, S.Reduced → RComputesWithin A₀ S
      ((2 : ℝ) ^ (c₀ * S.totalWidth / Real.sqrt (Real.logb 2 (2 + S.totalWidth / S.maxWidth))))
      ((a : ℝ) * (S.totalWidth + 1) ^ d))
    {k n Δ ν : ℕ} (Φ : Fml) (w : Wts Q n) (hk : 2 ≤ k) (hψ : WfL k n [Φ])
    (hocc : ∀ v, (occ Φ v).length ≤ Δ) (hm : Φ.length ≤ Δ * n) (hΔ : 2 ≤ Δ)
    (hn : 29 * LD Δ + 19 ≤ n) (hν : 1 ≤ ν) :
    RCorrectAt (rsparseProg A₀ k n Δ ν Φ w) (fun R _ => (2 : R) ^ ν = 0)
        (fun R _ h => ZW R h n Φ w) ∧
      RRegsIn (rsparseProg A₀ k n Δ ν Φ w) (a * (UW k n Δ ν + gW n ^ 2 + 1) ^ d + 7) ∧
      ∀ r, ((rsparseProg A₀ k n Δ ν Φ w r).length : ℝ) ≤ rsparseCost c₀ a d k n Δ ν := by
  classical
  have hC := chk_spec (k := k) Φ hψ hocc hm hΔ hn
  set l := admList k (gW n) n (nbW n Δ) (MW n Δ ν Φ) (Φ, chk n Δ Φ) with hl
  have hmem : ∀ y ∈ l,
      admD k (gW n) n (nbW n Δ) (MW n Δ ν Φ) (Φ, chk n Δ Φ) true y = true := by
    intro y hy
    simpa [hl, admList] using (List.mem_filter.mp hy).2
  set N := UW k n Δ ν + gW n ^ 2 with hN
  -- registers of one profile
  have hregs : ∀ y ∈ l, rNumRegs (A₀ (netShape (gW n) n (Φ, chk n Δ Φ) y)) ≤ a * (N + 1) ^ d := by
    intro y hy
    obtain ⟨hred, hL, -⟩ := netShape_sizes (ν := ν) Φ hk hψ hocc hm hΔ hn hν hC y (hmem y hy)
    obtain ⟨-, hR, -⟩ := hA _ hred
    refine W3_numRegs_le _ _ fun ins hins i hi => ?_
    have h1 := hR ins hins i hi
    have hL0 := W3_totalWidth (netShape (gW n) n (Φ, chk n Δ Φ) y)
    have h2 : (a : ℝ) * ((netShape (gW n) n (Φ, chk n Δ Φ) y).totalWidth + 1) ^ d ≤
        (a : ℝ) * ((N : ℝ) + 1) ^ d := by
      gcongr
    have : (i : ℝ) < ((a * (N + 1) ^ d : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  refine ⟨?_, ?_, ?_⟩
  · have hsum := rsumL_correct (fun y => rprofProg A₀ (gW n) n (Φ, chk n Δ Φ) y w) l
      (fun R _ => (2 : R) ^ ν = 0) (fun y R _ h => VW R h (gW n) n (Φ, chk n Δ Φ) y w)
      (a * (N + 1) ^ d + 6)
      (fun y hy => by
        obtain ⟨hred, -⟩ := netShape_sizes (ν := ν) Φ hk hψ hocc hm hΔ hn hν hC y (hmem y hy)
        exact rprofProg_correct A₀ _ _ _ y w _ (hA _ hred).2.2)
      (fun y hy => (rprofProg_regs A₀ _ _ _ y w).mono (by have := hregs y hy; omega))
    intro r R _ h2 h regs
    unfold rsparseProg
    rw [hsum r R h2 h regs]
    beta_reduce
    rw [zw_sparse h Φ w hk hψ hocc hm hΔ hn hν h2]
  · exact rsumL_regs _ l _
      (fun y hy => (rprofProg_regs A₀ _ _ _ y w).mono (by have := hregs y hy; omega))
      (by omega)
  · intro r
    have := rsparseProg_len_succ A₀ c₀ hc₀ a d hA Φ w hk hψ hocc hm hΔ hn hν r
    linarith

end

end RingCSP.Space2
