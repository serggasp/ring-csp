module

public import RingCSP.Circ.Shape
public import RingCSP.Circ.Parse
public import RingCSP.Group2.G2Mono
public import RingCSP.Group2.G2Width
public import RingCSP.Circ.MapHom

@[expose] public section

namespace RingCSP.Circ

open RingCSPSpec RingCSPSpecUniform RingCSPSpecCircuits RingCSPSpecHamSparse RingCSP.Unif RingCSP.Value RingCSP.Cont RingCSP.Rcsp Groundwork
theorem circExp_nonneg (k m : ℕ) : 0 ≤ circExp k m := by
  unfold circExp
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Real.sqrt_nonneg _)

/-- Every qubit of a gate is active, so an empty `actQ` means no gate has a qubit. -/
private theorem X1_keptG_nil {α : Type} (C : Circ α) (h : actQ C = []) : keptG C = [] := by
  unfold keptG
  rw [List.filter_eq_nil_iff]
  intro j hjmem hj
  have hjl : j < C.gates.length := List.mem_range.1 hjmem
  have hmem : gateAt C j ∈ C.gates := M4_gateAt_mem C j hjl
  cases hqs : (gateAt C j).qubits with
  | nil => simp [hqs] at hj
  | cons q qs =>
    have hq : q ∈ actQ C := (M4_mem_actQ C q).2 ⟨gateAt C j, hmem, by simp [hqs]⟩
    rw [h] at hq
    simp at hq

private theorem X1_m_nil {α : Type} (C : Circ α) (h : actQ C = []) : (cShape C).m = 0 := by
  rw [cShape_m]
  unfold cScopes
  rw [X1_keptG_nil C h, h]
  simp

private theorem X1_L_nil {α : Type} (C : Circ α) (h : actQ C = []) :
    (cShape C).totalWidth = 0 := by
  unfold RingCSPSpec.Shape.totalWidth
  apply Finset.sum_eq_zero
  intro c _
  have hm := X1_m_nil C h
  exact absurd c.isLt (by omega)

private theorem X1_map_shape {α β : Type} (f : α → β) (C : Circ α) (hC : C.Shape) :
    (C.map f).Shape := by
  unfold Circ.Shape at hC ⊢
  obtain ⟨h1, h2, h3⟩ := hC
  refine ⟨h1, h2, fun g hg => ?_⟩
  obtain ⟨g0, hg0, rfl⟩ : ∃ g0 ∈ C.gates, g0.map f = g := by
    simpa [Circ.map] using hg
  obtain ⟨a, b, c⟩ := h3 g0 hg0
  exact ⟨a, b, by simpa [Gate.map, Gate.arity] using c⟩

private theorem X1_map_arity {α β : Type} (f : α → β) (C : Circ α) (k : ℕ)
    (hk : C.ArityLE k) : (C.map f).ArityLE k := by
  unfold Circ.ArityLE at hk ⊢
  intro g hg
  obtain ⟨g0, hg0, rfl⟩ : ∃ g0 ∈ C.gates, g0.map f = g := by
    simpa [Circ.map] using hg
  exact hk g0 hg0

private theorem X1_map_m {α β : Type} (f : α → β) (C : Circ α) : (C.map f).m = C.m := by
  simp [Circ.m, Circ.map]

private theorem X1_map_actQ {α β : Type} (f : α → β) (C : Circ α) :
    actQ (C.map f) = actQ C := by
  unfold actQ
  simp [Circ.map, Gate.map, List.flatMap_map]

theorem cirLam_le (c : ℝ) (hc : 0 < c) (φ : Polynomial ℤ) (hd : 1 ≤ φ.natDegree)
    (C : Circ (List ℚ)) (k : ℕ) (hC : C.Shape) (hcl : CoordsLen φ.natDegree C)
    (hk : C.ArityLE k) (h1 : 1 ≤ k) (hm : 1 ≤ C.m) :
    cirLam c φ.natDegree (redOf φ) (exactInput C) ≤
      ⌈(2 : ℝ) ^ (4 * c * circExp k C.m)⌉₊ := by
  have hcp : cParse φ.natDegree (exactInput C) = toParsed C :=
    cParse_exactInput φ.natDegree hd C hC hcl
  have hx0 : 0 ≤ 4 * c * circExp k C.m :=
    mul_nonneg (by linarith) (circExp_nonneg k C.m)
  have hone : (1 : ℝ) ≤ (2 : ℝ) ^ (4 * c * circExp k C.m) :=
    Real.one_le_rpow (by norm_num) hx0
  unfold cirLam
  rw [hcp]
  split
  · calc (1 : ℕ) = ⌈(1 : ℝ)⌉₊ := Nat.ceil_one.symm
      _ ≤ ⌈(2 : ℝ) ^ (4 * c * circExp k C.m)⌉₊ := Nat.ceil_le_ceil hone
  · have hS : cShape (toParsed C) = cShape C := cShape_map _ C
    rw [hS]
    by_cases hA : actQ C = []
    · have hL0 : (cShape C).totalWidth = 0 := X1_L_nil C hA
      have hT : TsqU c (cShape C) = 1 := by
        unfold TsqU
        rw [hL0]
        simp
      rw [hT]
      exact Nat.ceil_le_ceil hone
    · have hDS := X1_map_shape (fun _ : List ℚ => (0 : ℤ)) C hC
      have hDk := X1_map_arity (fun _ : List ℚ => (0 : ℤ)) C k hk
      have hDshape : cShape (C.map (fun _ : List ℚ => (0 : ℤ))) = cShape C :=
        cShape_map _ C
      have hDm := X1_map_m (fun _ : List ℚ => (0 : ℤ)) C
      have hDA : actQ (C.map (fun _ : List ℚ => (0 : ℤ))) ≠ [] := by
        rw [X1_map_actQ]
        exact hA
      have hTW := cShape_totalWidth_le (C.map (fun _ : List ℚ => (0 : ℤ))) k hDS hDk h1
      obtain ⟨hB1, hB2⟩ := cShape_maxWidth_le (C.map (fun _ : List ℚ => (0 : ℤ))) k hDS hDk h1 hDA
      rw [hDshape, hDm] at hTW
      rw [hDshape] at hB1 hB2
      generalize cShape C = S at hTW hB1 hB2 ⊢
      have hL0 : 0 ≤ S.totalWidth := RingCSP.Group2.totalWidth_nonneg S
      have hBpos : 0 < S.maxWidth := by linarith
      have hk0 : (k : ℝ) ≠ 0 := by
        have : (1 : ℝ) ≤ k := by exact_mod_cast h1
        linarith
      have hm0 : (0 : ℝ) ≤ (C.m : ℝ) := Nat.cast_nonneg _
      have hTsq : TsqU c S = (2 : ℝ) ^ (c * RingCSP.Group2.rate S.totalWidth S.maxWidth) := by
        unfold TsqU RingCSP.Group2.rate
        rw [mul_div_assoc]
      have hR1 : RingCSP.Group2.rate S.totalWidth S.maxWidth
          ≤ RingCSP.Group2.rate (4 * (k : ℝ) * (C.m : ℝ)) S.maxWidth :=
        RingCSP.Group2.rate_mono_L hL0 hTW hBpos
      have hR2 : RingCSP.Group2.rate (4 * (k : ℝ) * (C.m : ℝ)) S.maxWidth
          ≤ RingCSP.Group2.rate (4 * (k : ℝ) * (C.m : ℝ)) (2 * (k : ℝ)) :=
        RingCSP.Group2.rate_mono_B (by positivity) hBpos hB2
      have hR3 : RingCSP.Group2.rate (4 * (k : ℝ) * (C.m : ℝ)) (2 * (k : ℝ))
          = 4 * (k : ℝ) * (C.m : ℝ) / Real.sqrt (Real.logb 2 (2 + 2 * (C.m : ℝ))) := by
        unfold RingCSP.Group2.rate
        rw [show 4 * (k : ℝ) * (C.m : ℝ) / (2 * (k : ℝ)) = 2 * (C.m : ℝ) by
          rw [div_eq_iff (mul_ne_zero two_ne_zero hk0)]
          ring]
      have hlog : Real.logb 2 (2 + (C.m : ℝ)) ≤ Real.logb 2 (2 + 2 * (C.m : ℝ)) :=
        Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)
      have hsq : Real.sqrt (Real.logb 2 (2 + (C.m : ℝ)))
          ≤ Real.sqrt (Real.logb 2 (2 + 2 * (C.m : ℝ))) := Real.sqrt_le_sqrt hlog
      have hpos' : 0 < Real.sqrt (Real.logb 2 (2 + (C.m : ℝ))) :=
        Real.sqrt_pos.mpr (by linarith [RingCSP.Group2.one_le_logb_two_add hm0])
      have hR4 : 4 * (k : ℝ) * (C.m : ℝ) / Real.sqrt (Real.logb 2 (2 + 2 * (C.m : ℝ)))
          ≤ 4 * (k : ℝ) * (C.m : ℝ) / Real.sqrt (Real.logb 2 (2 + (C.m : ℝ))) :=
        div_le_div_of_nonneg_left (by positivity) hpos' hsq
      have hcirc : 4 * (k : ℝ) * (C.m : ℝ) / Real.sqrt (Real.logb 2 (2 + (C.m : ℝ)))
          = 4 * circExp k C.m := by
        unfold circExp
        ring
      have hrate : RingCSP.Group2.rate S.totalWidth S.maxWidth ≤ 4 * circExp k C.m :=
        calc RingCSP.Group2.rate S.totalWidth S.maxWidth
            ≤ RingCSP.Group2.rate (4 * (k : ℝ) * (C.m : ℝ)) S.maxWidth := hR1
          _ ≤ RingCSP.Group2.rate (4 * (k : ℝ) * (C.m : ℝ)) (2 * (k : ℝ)) := hR2
          _ = 4 * (k : ℝ) * (C.m : ℝ) / Real.sqrt (Real.logb 2 (2 + 2 * (C.m : ℝ))) := hR3
          _ ≤ 4 * (k : ℝ) * (C.m : ℝ) / Real.sqrt (Real.logb 2 (2 + (C.m : ℝ))) := hR4
          _ = 4 * circExp k C.m := hcirc
      have hexp : c * RingCSP.Group2.rate S.totalWidth S.maxWidth ≤ 4 * c * circExp k C.m :=
        calc c * RingCSP.Group2.rate S.totalWidth S.maxWidth ≤ c * (4 * circExp k C.m) :=
              mul_le_mul_of_nonneg_left hrate hc.le
          _ = 4 * c * circExp k C.m := by ring
      rw [hTsq]
      exact Nat.ceil_le_ceil (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp)

end RingCSP.Circ
