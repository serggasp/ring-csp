module

public import RingCSP.TspRand.RMDefs
public import RingCSP.TspRand.RFirstOddRuns
public import RingCSP.WFree.WMin

@[expose] public section

namespace RingCSP.TspRand

open Finset Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecCont RingCSP.Cont RingCSP.ContSp RingCSP.Cont.TM RingCSP.WFree
  RingCSP.Unif RingCSP.UnifSeg RingCSP.Cont.Y

private theorem RCoreRuns_size_mono {x y : ℕ} (h : x ≤ y) : size x ≤ size y := by
  simp only [size_nat]; have := Nat.size_le_size h; omega

private theorem RCoreRuns_size_mul (a b : ℕ) : size (a * b) ≤ size a + size b := by
  simp only [size_nat]
  have ha := Nat.lt_size_self a
  have hb := Nat.lt_size_self b
  have : a * b < 2 ^ (a.size + b.size) := by
    rw [pow_add]; exact Nat.mul_lt_mul'' ha hb
  have := Nat.size_le.2 this
  omega

private theorem RCoreRuns_size_succ (a : ℕ) : size (a + 1) ≤ size a + 1 := by
  simp only [size_nat]
  have ha := Nat.lt_size_self a
  have : a + 1 < 2 ^ (a.size + 1) := by rw [pow_succ]; omega
  have := Nat.size_le.2 this
  omega

private theorem RCoreRuns_size_t (t : DigT) : size t = size t.1 + (size t.2.1 + size t.2.2) := by
  rw [show t = (t.1, t.2.1, t.2.2) from rfl]; rfl

private theorem RCoreRuns_size_nW (t : DigT) : size (t.1 * t.2.1) ≤ size t := by
  have := RCoreRuns_size_mul t.1 t.2.1
  have := RCoreRuns_size_t t
  omega
private theorem RCoreRuns_rep_size (k : ℕ) : size (List.replicate k ()) ≤ 2 * k + 1 := by
  have := size_list_le' (List.replicate k ()) k 1 (by simp)
    (fun x hx => by rw [List.eq_of_mem_replicate hx]; simp)
  omega
private theorem RCoreRuns_optMin_none_left (b : Option ℕ) : optMin none b = b := rfl

private theorem RCoreRuns_optMin_none_right (a : Option ℕ) : optMin a none = a := by
  cases a <;> rfl

private theorem RCoreRuns_optMin_assoc (a b c : Option ℕ) :
    optMin (optMin a b) c = optMin a (optMin b c) := by
  cases a <;> cases b <;> cases c <;> simp [optMin, min_assoc]

private theorem RCoreRuns_foldl_optMin (l : List ℕ) (v : ℕ → Option ℕ) (b : Option ℕ) :
    l.foldl (fun acc i => optMin acc (v i)) b =
      optMin b (l.foldl (fun acc i => optMin acc (v i)) none) := by
  induction l generalizing b with
  | nil => simp [RCoreRuns_optMin_none_right]
  | cons i l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih (optMin b (v i)), ih (optMin none (v i)),
      RCoreRuns_optMin_none_left, ← RCoreRuns_optMin_assoc]

/-- An option value bounded by `N` (or none). -/
private def RCoreRuns_OptBound (N : ℕ) (o : Option ℕ) : Prop := o = none ∨ ∃ v, v ≤ N ∧ o = some v

private theorem RCoreRuns_optBound_min {N : ℕ} {a b : Option ℕ} (ha : RCoreRuns_OptBound N a)
    (hb : RCoreRuns_OptBound N b) : RCoreRuns_OptBound N (optMin a b) := by
  rcases ha with rfl | ⟨v, hv, rfl⟩ <;> rcases hb with rfl | ⟨w, hw, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨w, hw, rfl⟩
  · exact Or.inr ⟨v, hv, rfl⟩
  · exact Or.inr ⟨min v w, le_trans (min_le_left _ _) hv, rfl⟩

private theorem RCoreRuns_foldl_optBound {α : Type} (N : ℕ) (l : List α) (v : α → Option ℕ)
    (hv : ∀ i, RCoreRuns_OptBound N (v i)) (b : Option ℕ) (hb : RCoreRuns_OptBound N b) :
    RCoreRuns_OptBound N (l.foldl (fun acc i => optMin acc (v i)) b) := by
  induction l generalizing b with
  | nil => exact hb
  | cons i l ih => exact ih _ (RCoreRuns_optBound_min hb (hv i))

private theorem RCoreRuns_optBound_size {N : ℕ} {o : Option ℕ} (h : RCoreRuns_OptBound N o) :
    size o ≤ size N + 1 := by
  rcases h with rfl | ⟨v, hv, rfl⟩
  · simp
  · simp only [size_some]
    have := RCoreRuns_size_mono hv
    omega

private theorem RCoreRuns_length_le_size {α : Type} [HasSize α] (l : List α) : l.length ≤ size l := by
  rw [size_list]
  induction l with
  | nil => simp
  | cons a t ih => simp only [List.length_cons, List.map_cons, List.sum_cons]; omega

private theorem RCoreRuns_size_le_size_of_mem {α : Type} [HasSize α] (l : List α) (a : α) (h : a ∈ l) :
    size a ≤ size l := by
  rw [size_list]
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun x => size x + 1) h)
  omega
private theorem RCoreRuns_firstOdd_bound (H : Digraph) :
    RCoreRuns_OptBound (H.n * H.W) (firstOddSpec H) := by
  unfold firstOddSpec
  cases hh : (List.range (H.n * H.W + 1)).find? (fun j => decide (rCoef H j % 2 = 1)) with
  | none => exact Or.inl rfl
  | some i =>
    right
    refine ⟨i, ?_, rfl⟩
    have := List.mem_range.1 (List.mem_of_find?_eq_some hh)
    omega

private theorem RCoreRuns_restr_size (t : DigT) (A : Finset ℕ) :
    size (ofDig (restrictG (toDig t) A)) ≤ (size t + 2) ^ 2 := by
  have hσ := RCoreRuns_size_t t
  have hsa : size t.2.2 ≤ size t := by omega
  have hk : (restrictG (toDig t) A).arcs.length ≤ t.2.2.length := by
    unfold restrictG
    simp only [toDig, List.length_map]
    exact (List.length_filter_le _ _).trans (by simp)
  have helem : ∀ a ∈ (restrictG (toDig t) A).arcs, size a ≤ size t.2.2 := by
    intro a ha
    unfold restrictG at ha
    simp only [toDig, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq] at ha
    obtain ⟨i, ⟨hi, -⟩, rfl⟩ := ha
    rw [List.getD_eq_getElem _ _ hi]
    exact RCoreRuns_size_le_size_of_mem _ _ (List.getElem_mem _)
  have harcs : size (restrictG (toDig t) A).arcs ≤
      t.2.2.length * (size t.2.2 + 1) + 1 :=
    size_list_le' _ _ _ hk helem
  have hlen : t.2.2.length ≤ size t.2.2 := RCoreRuns_length_le_size _
  have hsz : size (ofDig (restrictG (toDig t) A)) =
      size t.1 + (size t.2.1 + size (restrictG (toDig t) A).arcs) := rfl
  rw [hsz]
  nlinarith

/-- The body on one container (any listing `L`). -/
private theorem RCoreRuns_body_runs (c1 cp x0 : ℕ) (c' : ℝ) (κ ε : ℕ)
    (hcnt : ∀ t : DigT, (toDig t).WellFormed → 2 ≤ t.1 →
      ∃ T S : ℕ, (firstOddW c1 cp x0).Runs (t, List.replicate (wPadLen t) ()) T S
          (firstOddSpec (toDig t)) ∧
        T ≤ κ * (rCountLam c' (toDig t) * (size t + t.1 * t.2.1 + 2)) ^ ε ∧
        S ≤ κ * (size t + t.1 + 2) ^ ε)
    (t : DigT) (hWF : (toDig t).WellFormed) (h2 : 2 ≤ t.1) (L : List ℕ) (M Q Qs : ℕ)
    (hM : ∀ i < t.2.2.length,
      rCountLam c' (restrictG (toDig t) (insert i L.toFinset)) ≤ M)
    (hQ : (size t + 2) ^ 2 + t.1 * t.2.1 + 2 ≤ Q) (hQs : (size t + 2) ^ 2 + t.1 + 2 ≤ Qs) :
    (rBodyW c1 cp x0).Runs ((t, List.replicate (wPadLen t) ()), L)
        (t.2.2.length * (κ * (M * Q) ^ ε + 1))
        (size (((t, List.replicate (wPadLen t) ()), L) : MQ) + (t.2.2.length + 1) +
          ((size t + 1) + κ * Qs ^ ε) + 1)
        ((List.range t.2.2.length).foldl
          (fun acc i => optMin acc
            (firstOddSpec (restrictG (toDig t) (insert i L.toFinset)))) none) := by
  set B0 := κ * (M * Q) ^ ε with hB0
  set Bs := κ * Qs ^ ε with hBs
  have hstep : ∀ y < t.2.2.length,
      (Stepped.mapIn restrictCtx (firstOddW c1 cp x0)).Runs
        (((t, List.replicate (wPadLen t) ()), L), y) B0 Bs
        (firstOddSpec (restrictG (toDig t) (insert y L.toFinset))) := by
    intro y hy
    have hWFy : (toDig (ofDig (restrictG (toDig t) (insert y L.toFinset)))).WellFormed :=
      (restrictG_wellFormed (toDig t) hWF _).1
    have h2y : 2 ≤ (ofDig (restrictG (toDig t) (insert y L.toFinset))).1 := h2
    obtain ⟨T, S, hr, hT, hS⟩ := hcnt _ hWFy h2y
    have hsz := RCoreRuns_restr_size t (insert y L.toFinset)
    have hQy : size (ofDig (restrictG (toDig t) (insert y L.toFinset))) +
        (ofDig (restrictG (toDig t) (insert y L.toFinset))).1 *
          (ofDig (restrictG (toDig t) (insert y L.toFinset))).2.1 + 2 ≤ Q := by
      have : (ofDig (restrictG (toDig t) (insert y L.toFinset))).1 *
          (ofDig (restrictG (toDig t) (insert y L.toFinset))).2.1 = t.1 * t.2.1 := rfl
      rw [this]
      omega
    have hQsy : size (ofDig (restrictG (toDig t) (insert y L.toFinset))) +
        (ofDig (restrictG (toDig t) (insert y L.toFinset))).1 + 2 ≤ Qs := by
      have : (ofDig (restrictG (toDig t) (insert y L.toFinset))).1 = t.1 := rfl
      rw [this]
      omega
    have hboundT : κ * (rCountLam c' (toDig (ofDig (restrictG (toDig t)
        (insert y L.toFinset)))) *
        (size (ofDig (restrictG (toDig t) (insert y L.toFinset))) +
          (ofDig (restrictG (toDig t) (insert y L.toFinset))).1 *
          (ofDig (restrictG (toDig t) (insert y L.toFinset))).2.1 + 2)) ^ ε ≤ B0 := by
      rw [hB0]
      apply Nat.mul_le_mul_left
      apply Nat.pow_le_pow_left
      exact Nat.mul_le_mul (hM y hy) hQy
    have hboundS : κ * (size (ofDig (restrictG (toDig t) (insert y L.toFinset))) +
          (ofDig (restrictG (toDig t) (insert y L.toFinset))).1 + 2) ^ ε ≤ Bs := by
      rw [hBs]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hQsy _)
    have hrun := Stepped.mapIn_runs (f := restrictCtx)
      (a := (((t, List.replicate (wPadLen t) ()), L), y)) hr
    exact Stepped.Runs.mono hrun (le_trans hT hboundT) (le_trans hS hboundS)
  have hv : ∀ i, RCoreRuns_OptBound (t.1 * t.2.1)
      (firstOddSpec (restrictG (toDig t) (insert i L.toFinset))) :=
    fun i => RCoreRuns_firstOdd_bound (restrictG (toDig t) (insert i L.toFinset))
  have hsN := RCoreRuns_size_nW t
  have hc : ∀ k ≤ t.2.2.length,
      size ((List.range k).foldl (fun acc i => optMin acc
        (firstOddSpec (restrictG (toDig t) (insert i L.toFinset)))) none) ≤
        size t + 1 := by
    intro k _
    have := RCoreRuns_optBound_size (RCoreRuns_foldl_optBound (t.1 * t.2.1) (List.range k) _ hv none
      (Or.inl rfl))
    omega
  have hrun := Stepped.foldRange_runs (N := fun q : MQ => (mG q).arcs.length)
    (M := Stepped.mapIn restrictCtx (firstOddW c1 cp x0))
    (g := fun acc _ v => optMin acc v) (c₀ := fun _ => none)
    (a := ((t, List.replicate (wPadLen t) ()), L)) (fun _ => B0)
    (fun y => firstOddSpec (restrictG (toDig t) (insert y L.toFinset)))
    (size t + 1) Bs (fun y hy => hstep y hy) hc
  unfold rBodyW
  refine Stepped.Runs.mono hrun ?_ ?_
  · rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    exact Nat.mul_le_mul_right _ (le_refl _)
  · have hNs : size ((mG (((t, List.replicate (wPadLen t) ()), L) : MQ)).arcs.length) ≤
        t.2.2.length + 1 := size_nat_le' _
    omega

private theorem RCoreRuns_le_rMinLam (c : ℝ) (G : Digraph) (K : Finset ℕ)
    (hK : K ∈ contsSpec G.arcs.length (hEll G.n) (hD G.n) (memH G)) (i : ℕ)
    (hi : i < G.arcs.length) :
    rCountLam c (restrictG G (insert i K)) ≤ rMinLam c G := by
  unfold rMinLam
  have h1 : rCountLam c (restrictG G (insert i K)) ≤
      ((List.range G.arcs.length).map fun i => rCountLam c (restrictG G (insert i K))).sum :=
    List.le_sum_of_mem (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)
  have h2 : ((List.range G.arcs.length).map fun i =>
      rCountLam c (restrictG G (insert i K))).sum ≤
      (List.map (fun K => ((List.range G.arcs.length).map fun i =>
        rCountLam c (restrictG G (insert i K))).sum)
        (contsSpec G.arcs.length (hEll G.n) (hD G.n) (memH G))).sum :=
    List.le_sum_of_mem (List.mem_map.2 ⟨K, hK, rfl⟩)
  omega

private theorem RCoreRuns_rMinLam_facts (c : ℝ) (G : Digraph) :
    1 ≤ rMinLam c G ∧ (dfsList G.arcs.length (hEll G.n) (memH G)).length + 1 ≤ rMinLam c G ∧
    G.arcs.length + hEll G.n + hD G.n + 2 ≤ rMinLam c G ∧
    (G.arcs.length + 2) ^ (2 * hEll G.n + 2) ≤ rMinLam c G := by
  have hP : ((dfsList G.arcs.length (hEll G.n) (memH G)).length + 1) *
      (G.arcs.length + hEll G.n + hD G.n + 2) * (G.arcs.length + 2) ^ (2 * hEll G.n + 2) ≤
      rMinLam c G := by
    unfold rMinLam
    exact Nat.le_add_right _ _
  have hq : 1 ≤ ((dfsList G.arcs.length (hEll G.n) (memH G)).length + 1) *
      (G.arcs.length + 2) ^ (2 * hEll G.n + 2) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hr : 1 ≤ G.arcs.length + hEll G.n + hD G.n + 2 := by omega
  have hs : 1 ≤ (dfsList G.arcs.length (hEll G.n) (memH G)).length + 1 := by omega
  have hpw : 1 ≤ (G.arcs.length + 2) ^ (2 * hEll G.n + 2) := Nat.one_le_pow _ _ (by omega)
  have hA : G.arcs.length + hEll G.n + hD G.n + 2 ≤
      ((dfsList G.arcs.length (hEll G.n) (memH G)).length + 1) *
      (G.arcs.length + hEll G.n + hD G.n + 2) * (G.arcs.length + 2) ^ (2 * hEll G.n + 2) := by
    nlinarith
  have hB : (dfsList G.arcs.length (hEll G.n) (memH G)).length + 1 ≤
      ((dfsList G.arcs.length (hEll G.n) (memH G)).length + 1) *
      (G.arcs.length + hEll G.n + hD G.n + 2) * (G.arcs.length + 2) ^ (2 * hEll G.n + 2) := by
    nlinarith
  have hC : (G.arcs.length + 2) ^ (2 * hEll G.n + 2) ≤
      ((dfsList G.arcs.length (hEll G.n) (memH G)).length + 1) *
      (G.arcs.length + hEll G.n + hD G.n + 2) * (G.arcs.length + 2) ^ (2 * hEll G.n + 2) := by
    nlinarith
  exact ⟨by omega, by omega, by omega, by omega⟩

private theorem RCoreRuns_contsSpec_sub (u ℓ d : ℕ) (mem : Finset ℕ → Bool) (hdc : DownClosed u mem)
    (hℓ : 1 ≤ ℓ) (K : Finset ℕ) (hK : K ∈ contsSpec u ℓ d mem) : ∀ x ∈ K, x < u := by
  rw [← contsL_dfs u ℓ d mem hdc hℓ] at hK
  obtain ⟨K', hK', rfl⟩ := List.mem_map.1 hK
  intro x hx
  exact contsL_lt u ℓ d _ K' hK' x (List.mem_toFinset.1 hx)

private theorem RCoreRuns_pow_le {W : ℕ} (hW : 1 ≤ W) {a b : ℕ} (h : a ≤ b) : W ^ a ≤ W ^ b :=
  Nat.pow_le_pow_right hW h

private theorem RCoreRuns_Q_le (σ P : ℕ) : (σ + 2) ^ 2 + P + 2 ≤ 2 * (σ + P + 2) ^ 2 := by
  have h1 : (σ + 2) ^ 2 ≤ (σ + P + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h2 : σ + P + 2 ≤ (σ + P + 2) ^ 2 := by
    rw [sq]; exact Nat.le_mul_of_pos_left _ (by omega)
  omega

/-- The space arithmetic. -/
private theorem RCoreRuns_space_arith (αk βm κ ε Z SX m ℓ d nW Q : ℕ) (hZ : 1 ≤ Z)
    (hSX : SX ≤ 2 * Z) (hm : m ≤ Z) (hℓ : ℓ ≤ Z) (hd : d ≤ 72 * Z ^ 2) (hnW : nW ≤ Z ^ 2)
    (hQ : Q ≤ 2 * Z ^ 2) :
    αk * (SX + βm * (SX + (ℓ * (m + 1) + 1) + 2) ^ βm +
        (SX + (m * (m + 1) + 1) + (m + 1) + ((nW + 2) + κ * Q ^ ε) + 1) + (nW + 2) +
        (m + ℓ + d + 2) ^ αk) ≤
      αk * (10 + βm + κ) * 100 ^ (βm + ε + αk + 1) * Z ^ (2 * (βm + ε + αk + 1)) := by
  set W := 100 * Z ^ 2 with hWdef
  set E := βm + ε + αk + 1 with hE
  have hZ2 : Z ≤ Z ^ 2 := by nlinarith
  have hW1 : 1 ≤ W := by nlinarith
  have hWE : W ^ E = 100 ^ E * Z ^ (2 * E) := by rw [hWdef, mul_pow, ← pow_mul]
  have hb1 : SX + (ℓ * (m + 1) + 1) + 2 ≤ W := by nlinarith
  have hb2 : m + ℓ + d + 2 ≤ W := by nlinarith
  have hb3 : Q ≤ W := by nlinarith
  have hb4 : SX + (m * (m + 1) + 1) + (m + 1) + (nW + 2) + 1 + (nW + 2) + SX ≤ 9 * W := by
    nlinarith
  have hWW : W ≤ W ^ E := by
    calc W = W ^ 1 := (pow_one W).symm
      _ ≤ W ^ E := RCoreRuns_pow_le hW1 (by omega)
  have t1 : βm * (SX + (ℓ * (m + 1) + 1) + 2) ^ βm ≤ βm * W ^ E :=
    Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hb1 _).trans (RCoreRuns_pow_le hW1 (by omega)))
  have t2 : κ * Q ^ ε ≤ κ * W ^ E :=
    Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hb3 _).trans (RCoreRuns_pow_le hW1 (by omega)))
  have t3 : (m + ℓ + d + 2) ^ αk ≤ W ^ E :=
    (Nat.pow_le_pow_left hb2 _).trans (RCoreRuns_pow_le hW1 (by omega))
  have hin : SX + βm * (SX + (ℓ * (m + 1) + 1) + 2) ^ βm +
        (SX + (m * (m + 1) + 1) + (m + 1) + ((nW + 2) + κ * Q ^ ε) + 1) + (nW + 2) +
        (m + ℓ + d + 2) ^ αk ≤ (10 + βm + κ) * W ^ E := by
    have e : (10 + βm + κ) * W ^ E = 10 * W ^ E + βm * W ^ E + κ * W ^ E := by ring
    rw [e]
    have : 9 * W ≤ 9 * W ^ E := Nat.mul_le_mul_left _ hWW
    linarith
  calc _ ≤ αk * ((10 + βm + κ) * W ^ E) := Nat.mul_le_mul_left _ hin
    _ = αk * (10 + βm + κ) * 100 ^ E * Z ^ (2 * E) := by rw [hWE]; ring

/-- The time arithmetic. -/
private theorem RCoreRuns_time_arith (αk βm κ ε V D m ℓ d tO Ln B0 : ℕ) (hV : 1 ≤ V)
    (hD : D + 1 ≤ V) (hmd : m + ℓ + d + 2 ≤ V) (htO : tO ≤ βm * V) (hL : Ln ≤ V) (hm : m ≤ V)
    (hB0 : B0 ≤ κ * 2 ^ ε * V ^ (2 * ε)) :
    αk * (D + 1) ^ 2 * (m + ℓ + d + 2) ^ αk * (tO + 1) + αk * (Ln * (m * (B0 + 1) + 1)) ≤
      (αk * (βm + 1) + αk * (κ * 2 ^ ε + 2)) * V ^ (αk + 2 * ε + 3) := by
  set E := αk + 2 * ε + 3
  have h1 : αk * (D + 1) ^ 2 * (m + ℓ + d + 2) ^ αk * (tO + 1) ≤
      αk * (βm + 1) * V ^ E := by
    have hp : (D + 1) ^ 2 * (m + ℓ + d + 2) ^ αk * (tO + 1) ≤ V ^ 2 * V ^ αk * ((βm + 1) * V) := by
      gcongr; nlinarith
    have e : V ^ 2 * V ^ αk * ((βm + 1) * V) = (βm + 1) * V ^ (αk + 3) := by ring
    have hle : V ^ (αk + 3) ≤ V ^ E := RCoreRuns_pow_le hV (by omega)
    calc αk * (D + 1) ^ 2 * (m + ℓ + d + 2) ^ αk * (tO + 1)
        = αk * ((D + 1) ^ 2 * (m + ℓ + d + 2) ^ αk * (tO + 1)) := by ring
      _ ≤ αk * ((βm + 1) * V ^ (αk + 3)) := by rw [← e]; exact Nat.mul_le_mul_left _ hp
      _ ≤ αk * ((βm + 1) * V ^ E) := by gcongr
      _ = αk * (βm + 1) * V ^ E := by ring
  have h2 : Ln * (m * (B0 + 1) + 1) ≤ (κ * 2 ^ ε + 2) * V ^ E := by
    have hp1 : 1 ≤ V ^ (2 * ε) := Nat.one_le_pow _ _ hV
    have hB : B0 + 1 ≤ (κ * 2 ^ ε + 1) * V ^ (2 * ε) := by nlinarith
    have hmB : m * (B0 + 1) + 1 ≤ (κ * 2 ^ ε + 2) * V ^ (2 * ε + 1) := by
      have h := Nat.mul_le_mul hm hB
      have e : V * ((κ * 2 ^ ε + 1) * V ^ (2 * ε)) = (κ * 2 ^ ε + 1) * V ^ (2 * ε + 1) := by ring
      have hp2 : 1 ≤ V ^ (2 * ε + 1) := Nat.one_le_pow _ _ hV
      nlinarith
    have h := Nat.mul_le_mul hL hmB
    have e : V * ((κ * 2 ^ ε + 2) * V ^ (2 * ε + 1)) = (κ * 2 ^ ε + 2) * V ^ (2 * ε + 2) := by ring
    have hle : V ^ (2 * ε + 2) ≤ V ^ E := RCoreRuns_pow_le hV (by omega)
    calc Ln * (m * (B0 + 1) + 1) ≤ (κ * 2 ^ ε + 2) * V ^ (2 * ε + 2) := by omega
      _ ≤ (κ * 2 ^ ε + 2) * V ^ E := Nat.mul_le_mul_left _ hle
  have h2' := Nat.mul_le_mul_left αk h2
  calc _ ≤ αk * (βm + 1) * V ^ E + αk * ((κ * 2 ^ ε + 2) * V ^ E) := by omega
    _ = _ := by ring

set_option maxHeartbeats 800000 in
/-- **R06.** -/
theorem rCoreW_runs (c1 : ℕ) (hc1 : RingCSP.Unif.C1OK c1) (cp : ℕ) :
    ∃ x0 : ℕ, 1 ≤ x0 ∧ ∃ c' : ℝ, 0 < c' ∧ ∃ c e : ℕ, ∀ t : DigT, (toDig t).WellFormed →
      2 ≤ t.1 →
      ∃ T S : ℕ, (rCoreW c1 cp x0).Runs (t, List.replicate (wPadLen t) ()) T S
          (rMinSpec (toDig t)) ∧
        T ≤ c * (rMinLam c' (toDig t) ^ 2 * (size t + t.1 * t.2.1 + 2)) ^ e ∧
        S ≤ c * (size t + t.1 + 2) ^ e := by
  obtain ⟨x0, hx0, c', hc', κ, ε, hcnt⟩ := firstOddW_runs c1 hc1 cp
  obtain ⟨αk, hK⟩ := contFoldSM_runs
  obtain ⟨βm, hmM⟩ := memHM_runs
  refine ⟨x0, hx0, c', hc', (αk * (βm + 1) + αk * (κ * 2 ^ ε + 2)) +
    αk * (10 + βm + κ) * 100 ^ (βm + ε + αk + 1) * 2 ^ (2 * (βm + ε + αk + 1)),
    (αk + 2 * ε + 3) + 2 * (βm + ε + αk + 1), ?_⟩
  intro t hWF h2
  have hℓ : 1 ≤ hEll t.1 := by unfold hEll; exact Nat.le_add_left 1 _
  have hF := RCoreRuns_rMinLam_facts c' (toDig t)
  rw [show (toDig t).arcs.length = t.2.2.length from rfl, show (toDig t).n = t.1 from rfl] at hF
  obtain ⟨hM1, hDM, hmdM, hpowM⟩ := hF
  have hdc : DownClosed t.2.2.length (memH (toDig t)) := memH_downClosed (toDig t) hWF
  have hPdef : wPadLen t = 2 * t.1 + 2 := rfl
  have hσdef : size (t, List.replicate (wPadLen t) ()) =
      size t + size (List.replicate (wPadLen t) ()) := size_prod _
  have hrep : size (List.replicate (wPadLen t) ()) ≤ 2 * wPadLen t + 1 := RCoreRuns_rep_size _
  have hmσ : t.2.2.length ≤ size t := by
    have h1 := RCoreRuns_length_le_size t.2.2
    have h2 := RCoreRuns_size_t t
    omega
  have hℓn : hEll t.1 ≤ t.1 + 1 := by unfold hEll; have := Nat.div_le_self t.1 (hLog t.1 ^ 2); omega
  have hdn : hD t.1 ≤ 72 * (t.1 + 1) ^ 2 := by
    unfold hD
    have := Nat.div_le_self t.1 (hEll t.1)
    have : (t.1 / hEll t.1 + 1) ^ 2 ≤ (t.1 + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have hsN := RCoreRuns_size_nW t
  -- the abbreviations
  set M := rMinLam c' (toDig t) with hMdef
  set D := (dfsList t.2.2.length (hEll t.1) (memH (toDig t))).length with hDdef
  set m := t.2.2.length with hmdef
  set ℓ := hEll t.1 with hℓdef
  set d := hD t.1 with hddef
  set σ := size t with hσdef'
  set nW := t.1 * t.2.1 with hnWdef
  set P := wPadLen t with hPdef'
  set Z := σ + P + 2 with hZdef
  set Zs := σ + t.1 + 2 with hZsdef
  set Zt := σ + nW + 2 with hZtdef
  set V := M ^ 2 * Zt with hVdef
  set Q := (σ + 2) ^ 2 + nW + 2 with hQdef
  set Qs := (σ + 2) ^ 2 + P + 2 with hQsdef
  set B0 := κ * (M * Q) ^ ε with hB0def
  set SX := size (t, List.replicate P ()) with hSXdef
  have hZ1 : 1 ≤ Z := by omega
  have hZt1 : 1 ≤ Zt := by omega
  have hMM : M ≤ M ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left M hM1
  have hV1 : 1 ≤ V := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hMZ : M * Zt ≤ V := by rw [hVdef]; exact Nat.mul_le_mul_right _ hMM
  have hMV : M ≤ V := le_trans (Nat.le_mul_of_pos_right M hZt1) hMZ
  have hZV : Zt ≤ V := le_trans (Nat.le_mul_of_pos_left Zt hM1) hMZ
  have hSX : SX ≤ 2 * Z := by omega
  have hmZ : m ≤ Z := by omega
  have hnZ : t.1 + 1 ≤ Z := by omega
  have hℓZ : ℓ ≤ Z := by omega
  have hdZ : d ≤ 72 * Z ^ 2 := le_trans hdn (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hnZ 2))
  have hσZ : σ ≤ Z ^ 2 := by
    have : Z ≤ Z ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left _ hZ1
    omega
  have hQ2 : Q ≤ 2 * Zt ^ 2 := RCoreRuns_Q_le σ nW
  have hQs2 : Qs ≤ 2 * Z ^ 2 := RCoreRuns_Q_le σ P
  have hMQ : M * Q ≤ 2 * V ^ 2 := by
    calc M * Q ≤ M * (2 * Zt ^ 2) := Nat.mul_le_mul_left _ hQ2
      _ = 2 * ((M * Zt) * Zt) := by ring
      _ ≤ 2 * (V * V) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul hMZ hZV)
      _ = 2 * V ^ 2 := by ring
  have hB0 : B0 ≤ κ * 2 ^ ε * V ^ (2 * ε) := by
    have h1 : (M * Q) ^ ε ≤ (2 * V ^ 2) ^ ε := Nat.pow_le_pow_left hMQ ε
    have h2' : (2 * V ^ 2) ^ ε = 2 ^ ε * V ^ (2 * ε) := by rw [mul_pow, ← pow_mul]
    rw [hB0def]
    calc κ * (M * Q) ^ ε ≤ κ * (2 ^ ε * V ^ (2 * ε)) := by
          rw [← h2']; exact Nat.mul_le_mul_left _ h1
      _ = κ * 2 ^ ε * V ^ (2 * ε) := by ring
  -- the per-container body
  set vB : Finset ℕ → Option ℕ := fun K => (List.range m).foldl
    (fun acc i => optMin acc (firstOddSpec (restrictG (toDig t) (insert i K)))) none
    with hvBdef
  have hB : ∀ K ∈ contsSpec m ℓ d (memH (toDig t)), ∀ L : List ℕ, L.Nodup → L.toFinset = K →
      (rBodyW c1 cp x0).Runs ((t, List.replicate P ()), L) (m * (B0 + 1))
        (SX + (m * (m + 1) + 1) + (m + 1) + ((σ + 2) + κ * Qs ^ ε) + 1) (vB K) := by
    intro K hK L hnd hLK
    have hsub := RCoreRuns_contsSpec_sub m ℓ d _ hdc hℓ K hK
    have hLlen : L.length ≤ m := by
      rw [← List.toFinset_card_of_nodup hnd, hLK]
      calc K.card ≤ (Finset.range m).card :=
            Finset.card_le_card (fun x hx => Finset.mem_range.2 (hsub x hx))
        _ = m := Finset.card_range m
    have hLs : size L ≤ m * (m + 1) + 1 :=
      size_list_le' L m m hLlen (fun x hx => size_nat_le (hsub x (hLK ▸ List.mem_toFinset.2 hx)))
    have hM' : ∀ i < m, rCountLam c' (restrictG (toDig t) (insert i L.toFinset)) ≤ M := by
      intro i hi
      rw [hLK]
      exact RCoreRuns_le_rMinLam c' (toDig t) K hK i hi
    have hr : (rBodyW c1 cp x0).Runs ((t, List.replicate P ()), L) (m * (B0 + 1))
        (SX + size L + (m + 1) + ((σ + 1) + κ * Qs ^ ε) + 1) (vB L.toFinset) :=
      RCoreRuns_body_runs c1 cp x0 c' κ ε hcnt t hWF h2 L M Q Qs hM' le_rfl
        (by show (σ + 2) ^ 2 + t.1 + 2 ≤ (σ + 2) ^ 2 + P + 2; omega)
    rw [hLK] at hr
    refine Stepped.Runs.mono hr le_rfl ?_
    omega
  have hO : ∀ q : List ℕ, q.length ≤ ℓ → (∀ y ∈ q, y < m) →
      memHM.Runs ((t, List.replicate P ()), q) (βm * (m + 2) ^ (2 * ℓ + 2))
        (βm * (SX + (ℓ * (m + 1) + 1) + 2) ^ βm) (memH (toDig t) q.toFinset) := by
    intro q hql hqy
    obtain ⟨T', S', hr, hT', hS'⟩ := hmM (t, List.replicate P ()) q hWF (fun i hi => hqy i hi)
    rw [memHB_eq] at hr
    have hq := size_list_le' q ℓ m hql (fun y hy => size_nat_le (hqy y hy))
    refine Stepped.Runs.mono hr ?_ ?_
    · exact le_trans hT' (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))
    · exact le_trans hS' (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  have hvb : ∀ K, RCoreRuns_OptBound nW (vB K) := fun K =>
    RCoreRuns_foldl_optBound _ (List.range m) _
      (fun i => RCoreRuns_firstOdd_bound (restrictG (toDig t) (insert i K))) none (Or.inl rfl)
  have hc : ∀ l, l <+: contsSpec m ℓ d (memH (toDig t)) →
      size (l.foldl (fun a K => optMin a (vB K)) none) ≤ σ + 2 := by
    intro l _
    have := RCoreRuns_optBound_size (RCoreRuns_foldl_optBound _ l vB hvb none (Or.inl rfl))
    omega
  have hvS : ∀ K ∈ contsSpec m ℓ d (memH (toDig t)),
      size (vB K) ≤ SX + (m * (m + 1) + 1) + (m + 1) + ((σ + 2) + κ * Qs ^ ε) + 1 := by
    intro K _
    have := RCoreRuns_optBound_size (hvb K)
    omega
  obtain ⟨T, S, hrun, hTb, hSb⟩ := hK memHM (rBodyW c1 cp x0) optMin (fun _ => none)
    (t, List.replicate P ()) m ℓ d (memH (toDig t)) (βm * (m + 2) ^ (2 * ℓ + 2))
    (βm * (SX + (ℓ * (m + 1) + 1) + 2) ^ βm)
    (SX + (m * (m + 1) + 1) + (m + 1) + ((σ + 2) + κ * Qs ^ ε) + 1) (σ + 2)
    (fun _ => m * (B0 + 1)) vB hℓ hdc hO hB hvS hc
  have key : (rCoreW c1 cp x0).Runs (t, List.replicate P ()) T S (rMinSpec (toDig t)) := by
    exact Stepped.mapIn_runs hrun
  simp only [List.map_const', List.sum_replicate, smul_eq_mul] at hTb
  have hLn : (contsSpec m ℓ d (memH (toDig t))).length ≤ D := by
    unfold contsSpec
    rw [List.length_map]
    exact List.length_filter_le _ _
  have hmV : m ≤ V := by omega
  have hA := RCoreRuns_time_arith αk βm κ ε V D m ℓ d (βm * (m + 2) ^ (2 * ℓ + 2))
    (contsSpec m ℓ d (memH (toDig t))).length B0 hV1 (hDM.trans hMV) (hmdM.trans hMV)
    (Nat.mul_le_mul_left _ (hpowM.trans hMV)) (by omega) hmV hB0
  have hS := RCoreRuns_space_arith αk βm κ ε Z SX m ℓ d σ Qs hZ1 hSX hmZ hℓZ hdZ hσZ hQs2
  have hZZs : Z ≤ 2 * Zs := by omega
  have hZs1 : 1 ≤ Zs := by omega
  refine ⟨T, S, key, ?_, ?_⟩
  · calc T ≤ _ := hTb
      _ ≤ _ := hA
      _ ≤ ((αk * (βm + 1) + αk * (κ * 2 ^ ε + 2)) +
            αk * (10 + βm + κ) * 100 ^ (βm + ε + αk + 1) * 2 ^ (2 * (βm + ε + αk + 1))) *
            V ^ ((αk + 2 * ε + 3) + 2 * (βm + ε + αk + 1)) :=
          Nat.mul_le_mul (Nat.le_add_right _ _) (RCoreRuns_pow_le hV1 (by omega))
  · set E := 2 * (βm + ε + αk + 1) with hE
    set Cs := αk * (10 + βm + κ) * 100 ^ (βm + ε + αk + 1) with hCs
    have hZE : Z ^ E ≤ 2 ^ E * Zs ^ E := by
      rw [← mul_pow]; exact Nat.pow_le_pow_left hZZs E
    calc S ≤ _ := hSb
      _ ≤ _ := hS
      _ ≤ Cs * (2 ^ E * Zs ^ E) := Nat.mul_le_mul_left _ hZE
      _ = Cs * 2 ^ E * Zs ^ E := by ring
      _ ≤ ((αk * (βm + 1) + αk * (κ * 2 ^ ε + 2)) + Cs * 2 ^ E) *
            Zs ^ ((αk + 2 * ε + 3) + E) :=
          Nat.mul_le_mul (Nat.le_add_left _ _) (RCoreRuns_pow_le hZs1 (by omega))

end RingCSP.TspRand
