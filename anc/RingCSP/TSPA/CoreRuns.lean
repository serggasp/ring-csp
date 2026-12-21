module

public import RingCSP.TSPA.BodyRuns

@[expose] public section

namespace RingCSP.TSPA

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecCont RingCSP.Unif RingCSP.Cont RingCSP.Cont.TM RingCSP.WFree

private theorem CoreRuns_size_mono {x y : ℕ} (h : x ≤ y) : size x ≤ size y := by
  simp only [size_nat]; have := Nat.size_le_size h; omega

private theorem CoreRuns_size_mul (a b : ℕ) : size (a * b) ≤ size a + size b := by
  simp only [size_nat]
  have ha := Nat.lt_size_self a
  have hb := Nat.lt_size_self b
  have : a * b < 2 ^ (a.size + b.size) := by
    rw [pow_add]; exact Nat.mul_lt_mul'' ha hb
  have := Nat.size_le.2 this
  omega

private theorem CoreRuns_rep_size (k : ℕ) : size (List.replicate k ()) ≤ 2 * k + 1 := by
  have := size_list_le' (List.replicate k ()) k 1 (by simp)
    (fun x hx => by rw [List.eq_of_mem_replicate hx]; simp)
  omega

private theorem CoreRuns_sum_range (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ y ∈ Finset.range n, f y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

private theorem CoreRuns_sum_pow_le (f : ℕ → ℕ) (k : ℕ) (hk : k ≠ 0) (N : ℕ) :
    ∑ y ∈ Finset.range N, f y ^ k ≤ (∑ y ∈ Finset.range N, f y) ^ k := by
  induction N with
  | zero => simp [zero_pow hk]
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    exact le_trans (Nat.add_le_add_right ih _) (pow_add_pow_le (Nat.zero_le _) (Nat.zero_le _) hk)

/-- An option value bounded by `N` (or none). -/
private def CoreRuns_OptBound (N : ℕ) (o : Option ℕ) : Prop := o = none ∨ ∃ v, v ≤ N ∧ o = some v

private theorem CoreRuns_optBound_min {N : ℕ} {a b : Option ℕ} (ha : CoreRuns_OptBound N a)
    (hb : CoreRuns_OptBound N b) : CoreRuns_OptBound N (optMin a b) := by
  rcases ha with rfl | ⟨v, hv, rfl⟩ <;> rcases hb with rfl | ⟨w, hw, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨w, hw, rfl⟩
  · exact Or.inr ⟨v, hv, rfl⟩
  · exact Or.inr ⟨min v w, le_trans (min_le_left _ _) hv, rfl⟩

private theorem CoreRuns_foldl_optBound (N : ℕ) (l : List ℕ) (v : ℕ → Option ℕ)
    (hv : ∀ i, CoreRuns_OptBound N (v i)) (b : Option ℕ) (hb : CoreRuns_OptBound N b) :
    CoreRuns_OptBound N (l.foldl (fun acc i => optMin acc (v i)) b) := by
  induction l generalizing b with
  | nil => exact hb
  | cons i l ih => exact ih _ (CoreRuns_optBound_min hb (hv i))

private theorem CoreRuns_optBound_size {N : ℕ} {o : Option ℕ} (h : CoreRuns_OptBound N o) :
    size o ≤ size N + 1 := by
  rcases h with rfl | ⟨v, hv, rfl⟩
  · simp
  · simp only [size_some]
    have := CoreRuns_size_mono hv
    omega

private theorem CoreRuns_aVal_bound (G : Digraph) (i : ℕ) : CoreRuns_OptBound (G.n * G.W) (aVal G i) := by
  unfold aVal
  cases hm : alsxMask G i with
  | none => exact Or.inl rfl
  | some mask =>
    simp only [Option.bind_some]
    cases hf : firstNZ (subDig G mask).hamCounts with
    | none => exact Or.inl rfl
    | some w =>
      right
      refine ⟨w, ?_, rfl⟩
      have := ((firstNZ_eq_some _ _).1 hf).1
      simp [Digraph.hamCounts, subDig] at this
      omega

/-- `(n n)^r` has at most `2 n²` binary digits for `r ≤ n`. -/
private theorem CoreRuns_size_idx (n r : ℕ) (hn1 : 1 ≤ n) (hr : r ≤ n) : size ((n * n) ^ r) ≤ 2 * n * n + 1 := by
  simp only [size_nat]
  suffices h : (n * n) ^ r < 2 ^ (2 * n * n) by have := Nat.size_le.2 h; omega
  have hn : 0 < n := hn1
  have h1 : n < 2 ^ n := Nat.lt_two_pow_self
  have h2 : n * n < 2 ^ (2 * n) := by
    rw [two_mul, pow_add]; exact Nat.mul_lt_mul'' h1 h1
  have h3 : (n * n) ^ r ≤ (n * n) ^ n := Nat.pow_le_pow_right (Nat.mul_pos hn hn) hr
  have h4 : (n * n) ^ n < (2 ^ (2 * n)) ^ n := Nat.pow_lt_pow_left h2 (by omega)
  rw [← pow_mul] at h4
  have : 2 * n * n = 2 * n * n := rfl
  omega

theorem minCoreA_runs (c1 : ℕ) (hc1 : C1OK c1) (cp : ℕ) :
    ∃ x0 : ℕ, 1 ≤ x0 ∧ ∃ c' : ℝ, 0 < c' ∧ ∃ c e : ℕ, ∀ t : DigT, (toDig t).WellFormed → 2 ≤ t.1 →
      ∃ T S : ℕ, (minCoreA c1 cp x0).Runs (t, List.replicate (wPadLen t) ()) T S
          (minRefA (toDig t)) ∧
        T ≤ c * (aLam c' (toDig t) * (size t + t.1 * t.2.1 + 2)) ^ e ∧
        S ≤ c * (size t + t.1 + 2) ^ e := by
  obtain ⟨x0, hx0, c', hc', c, e, hB⟩ := bodyA_runs c1 hc1 cp
  refine ⟨x0, hx0, c', hc', c * 3 ^ e + c + 20, 2 * e + 2, ?_⟩
  intro t hwf h2
  choose T S hrun hT hS using hB t hwf h2
  set G := toDig t with hG
  set pad := List.replicate (wPadLen t) () with hpad
  set N := (t.1 * t.1) ^ rA t.1 with hNdef
  set X := size t + t.1 * t.2.1 + 2 with hX
  set Z := size t + t.1 + 2 with hZ
  have hGW : G.W = t.2.1 := rfl
  have hrn : rA t.1 ≤ t.1 := rA_le t.1
  have hNa : aIdx (t, pad) = N := by
    unfold aIdx
    simp only [hpad, List.length_replicate, wPadLen]
    rw [min_eq_left (by omega)]
  have hsN : size N ≤ 2 * t.1 * t.1 + 1 := CoreRuns_size_idx t.1 (rA t.1) (by omega) hrn
  have hsnW : size (t.1 * t.2.1) ≤ size t := by
    have := CoreRuns_size_mul t.1 t.2.1
    have : size t = size t.1 + (size t.2.1 + size t.2.2) := rfl
    omega
  -- uniform space of the body
  set Sm := c * (size t + size N + t.1 + 2) ^ e with hSm
  have hM : ∀ y < aIdx (t, pad), (bodyA c1 cp x0).Runs ((t, pad), y) (T y) Sm (aVal G y) := by
    intro y hy
    rw [hNa] at hy
    refine Stepped.Runs.mono (hrun y) le_rfl ?_
    refine le_trans (hS y) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))
    have := CoreRuns_size_mono hy.le
    omega
  have hc : ∀ k ≤ aIdx (t, pad), size ((List.range k).foldl
      (fun acc y => (fun acc _ v => optMin acc v) acc y (aVal G y)) ((fun _ => (none : Option ℕ)) (t, pad)))
      ≤ size (t.1 * t.2.1) + 1 := by
    intro k _
    have := CoreRuns_foldl_optBound (t.1 * t.2.1) (List.range k) (aVal G)
      (fun i => CoreRuns_aVal_bound G i) none (Or.inl rfl)
    exact CoreRuns_optBound_size this
  have hR := Stepped.foldRange_runs (N := aIdx) (M := bodyA c1 cp x0)
    (g := fun acc _ v => optMin acc v) (c₀ := fun _ => (none : Option ℕ)) (a := (t, pad))
    T (aVal G) (size (t.1 * t.2.1) + 1) Sm hM hc
  rw [hNa] at hR
  have hval : (List.range N).foldl (fun acc y => optMin acc (aVal G y)) none = minRefA G := by
    unfold minRefA
    rw [List.foldl_map]
    rfl
  -- facts
  have hZ1 : 1 ≤ Z := by omega
  set A : ℕ → ℕ := fun i => 16 * (t.1 + 1) ^ (8 * rA t.1) + aCnt c' G i + 1 with hA
  have hAL : aLam c' G = ∑ y ∈ Finset.range N, A y := by
    unfold aLam
    exact CoreRuns_sum_range _ _
  have hX1 : 1 ≤ X := by omega
  rw [hval] at hR
  refine ⟨_, _, hR, ?_, ?_⟩
  · -- time
    have hTy : ∀ y ∈ Finset.range N, T y + 1 ≤ c * (A y * X) ^ (e + 1) + 1 := by
      intro y _
      have h1 : T y ≤ c * (A y * X) ^ e := hT y
      have hAX : 1 ≤ A y * X := Nat.one_le_iff_ne_zero.mpr (by positivity)
      have : (A y * X) ^ e ≤ (A y * X) ^ (e + 1) := Nat.pow_le_pow_right hAX (by omega)
      have := Nat.mul_le_mul_left c this
      omega
    have hsum := Finset.sum_le_sum hTy
    have hsplit : ∑ y ∈ Finset.range N, (c * (A y * X) ^ (e + 1) + 1) =
        c * ∑ y ∈ Finset.range N, (A y * X) ^ (e + 1) + N := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]; simp
    rw [hsplit] at hsum
    have hpw := CoreRuns_sum_pow_le (fun y => A y * X) (e + 1) (by omega) N
    rw [← Finset.sum_mul, ← hAL] at hpw
    set L := aLam c' G * X with hL
    have hNL : N ≤ L := by
      have : N ≤ aLam c' G := by
        rw [hAL]
        calc N = ∑ y ∈ Finset.range N, 1 := by simp
          _ ≤ ∑ y ∈ Finset.range N, A y := Finset.sum_le_sum (fun y _ => by simp [hA])
      exact le_trans this (Nat.le_mul_of_pos_right _ hX1)
    have hL1 : L ≤ L ^ (2 * e + 2) := by
      rcases Nat.eq_zero_or_pos L with h | h
      · rw [h]; simp
      · exact Nat.le_self_pow (by omega) _
    have hLe : L ^ (e + 1) ≤ L ^ (2 * e + 2) := by
      rcases Nat.eq_zero_or_pos L with h | h
      · rw [h, zero_pow (by omega), zero_pow (by omega)]
      · exact Nat.pow_le_pow_right h (by omega)
    calc _ ≤ c * L ^ (e + 1) + N := le_trans hsum (by
            have := Nat.mul_le_mul_left c hpw; omega)
      _ ≤ c * L ^ (2 * e + 2) + L ^ (2 * e + 2) := by
            have := Nat.mul_le_mul_left c hLe; omega
      _ ≤ (c * 3 ^ e + c + 20) * L ^ (2 * e + 2) := by
            rw [add_mul, add_mul]; omega
  · -- space
    have hpS : size (t, pad) ≤ size t + 4 * t.1 + 5 := by
      have := CoreRuns_rep_size (wPadLen t)
      have hw : wPadLen t = 2 * t.1 + 2 := rfl
      rw [size_prod]
      change size t + size (List.replicate (wPadLen t) ()) ≤ _
      omega
    have hZ2 : Z ≤ Z ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left _ hZ1
    have hnn : 2 * t.1 * t.1 + 1 ≤ 2 * Z ^ 2 := by
      have : t.1 * t.1 < Z ^ 2 := by rw [sq]; exact Nat.mul_lt_mul'' (by omega) (by omega)
      have h22 : 2 * t.1 * t.1 = 2 * (t.1 * t.1) := by ring
      omega
    have hbase : size t + size N + t.1 + 2 ≤ 3 * Z ^ 2 := by
      have hZ2' := hZ2
      have hnn' := hnn
      generalize Z ^ 2 = Q at hZ2' hnn' ⊢
      omega
    have hSm : Sm ≤ c * 3 ^ e * Z ^ (2 * e + 2) := by
      rw [hSm]
      calc c * (size t + size N + t.1 + 2) ^ e ≤ c * (3 * Z ^ 2) ^ e :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase _)
        _ = c * 3 ^ e * Z ^ (2 * e) := by rw [mul_pow, ← pow_mul]; ring
        _ ≤ c * 3 ^ e * Z ^ (2 * e + 2) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hZ1 (by omega))
    have hZE : Z ^ 2 ≤ Z ^ (2 * e + 2) := Nat.pow_le_pow_right hZ1 (by omega)
    have : size (t.1 * t.2.1) + 1 ≤ Z := by omega
    nlinarith

end RingCSP.TSPA
