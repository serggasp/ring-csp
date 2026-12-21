module

public import RingCSP.Cont.TMDefs
public import RingCSP.Cont.TMCountRuns
public import RingCSP.Cont.TMMemRuns
public import RingCSP.Cont.TMLink
public import RingCSP.Cont.KMFoldRuns
public import RingCSP.Cont.KMConts
public import RingCSP.Cont.HSparsify
public import RingCSP.Cont.HMember
public import RingCSP.Cont.HDown
public import RingCSP.Unif.UNodeMean

@[expose] public section

namespace RingCSP.Cont.TM

open Finset RingCSPSpecCont RingCSP.Cont Groundwork RingCSP.Unif

private theorem optMin_none_left (b : Option ℕ) : optMin none b = b := rfl

private theorem optMin_none_right (a : Option ℕ) : optMin a none = a := by
  cases a <;> rfl

private theorem optMin_assoc (a b c : Option ℕ) :
    optMin (optMin a b) c = optMin a (optMin b c) := by
  cases a <;> cases b <;> cases c <;> simp [optMin, min_assoc]

private theorem foldl_optMin (l : List ℕ) (v : ℕ → Option ℕ) (b : Option ℕ) :
    l.foldl (fun acc i => optMin acc (v i)) b =
      optMin b (l.foldl (fun acc i => optMin acc (v i)) none) := by
  induction l generalizing b with
  | nil => simp [optMin_none_right]
  | cons i l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih (optMin b (v i)), ih (optMin none (v i)),
      optMin_none_left, ← optMin_assoc]

private theorem foldl_range_getD {β : Type} (f : β → List ℕ → β) (L : List (List ℕ)) (c : β) :
    (List.range L.length).foldl (fun a y => f a (L.getD y [])) c = L.foldl f c := by
  have key : ∀ k, k ≤ L.length →
      (List.range k).foldl (fun a y => f a (L.getD y [])) c = (L.take k).foldl f c := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.foldl_append, ih (by omega), List.take_add_one, List.foldl_append]
      have hk' : k < L.length := by omega
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk']
  have := key L.length le_rfl
  rwa [List.take_length] at this

/-- An option value bounded by `N` (or none). -/
private def OptBound (N : ℕ) (o : Option ℕ) : Prop := o = none ∨ ∃ v, v ≤ N ∧ o = some v

private theorem optBound_min {N : ℕ} {a b : Option ℕ} (ha : OptBound N a) (hb : OptBound N b) :
    OptBound N (optMin a b) := by
  rcases ha with rfl | ⟨v, hv, rfl⟩ <;> rcases hb with rfl | ⟨w, hw, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨w, hw, rfl⟩
  · exact Or.inr ⟨v, hv, rfl⟩
  · exact Or.inr ⟨min v w, le_trans (min_le_left _ _) hv, rfl⟩

private theorem foldl_optBound (N : ℕ) (l : List ℕ) (v : ℕ → Option ℕ)
    (hv : ∀ i, OptBound N (v i)) :
    OptBound N (l.foldl (fun acc i => optMin acc (v i)) none) := by
  induction l using List.reverseRecOn with
  | nil => exact Or.inl rfl
  | append_singleton l i ih =>
    rw [List.foldl_append]
    exact optBound_min ih (hv i)

private theorem optBound_size {N : ℕ} {o : Option ℕ} (h : OptBound N o) : size o ≤ N + 2 := by
  rcases h with rfl | ⟨v, hv, rfl⟩
  · simp
  · simp only [size_some, size_nat]
    have := size_nat_le' v
    rw [size_nat] at this
    omega

private theorem length_le_size' {α : Type} [HasSize α] (l : List α) : l.length ≤ size l := by
  rw [size_list]
  induction l with
  | nil => simp
  | cons a t ih => simp only [List.length_cons, List.map_cons, List.sum_cons]; omega

private theorem size_le_size_of_mem {α : Type} [HasSize α] (l : List α) (a : α) (h : a ∈ l) :
    size a ≤ size l := by
  rw [size_list]
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun x => size x + 1) h)
  omega

private theorem firstNZ_bound (H : Digraph) : OptBound (H.n * H.W) (firstNZ (tspCountL H)) := by
  unfold firstNZ
  have hl : (tspCountL H).length ≤ H.n * H.W + 1 := by
    unfold tspCountL; rw [List.length_take]; exact min_le_left _ _
  cases hh : (tspCountL H).findIdx? (· ≠ 0) with
  | none => exact Or.inl rfl
  | some i =>
    right
    refine ⟨i, ?_, rfl⟩
    obtain ⟨hi, -⟩ := List.findIdx?_eq_some_iff_getElem.1 hh
    omega

private theorem restr_size (t : DigT) (A : Finset ℕ) :
    size (ofDig (restrictG (toDig t) A)) ≤ (size t + 2) ^ 2 := by
  have hsa : size t.2.2 ≤ size t := by
    have : size t = size t.1 + (size t.2.1 + size t.2.2) := by
      rw [show t = (t.1, t.2.1, t.2.2) from rfl]; rfl
    omega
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
    exact size_le_size_of_mem _ _ (List.getElem_mem _)
  have harcs : size (restrictG (toDig t) A).arcs ≤
      t.2.2.length * (size t.2.2 + 1) + 1 :=
    size_list_le' _ _ _ hk helem
  have hlen : t.2.2.length ≤ size t.2.2 := length_le_size' _
  have hsz : size (ofDig (restrictG (toDig t) A)) =
      size t.1 + (size t.2.1 + size (restrictG (toDig t) A).arcs) := rfl
  have hσ : size t = size t.1 + (size t.2.1 + size t.2.2) := by
    rw [show t = (t.1, t.2.1, t.2.2) from rfl]; rfl
  rw [hsz]
  nlinarith

private theorem body_runs (c1 cp x0 : ℕ) (c' : ℝ) (κ ε : ℕ)
    (hcnt : ∀ t : DigT, (toDig t).WellFormed → 2 ≤ t.1 →
      ∃ T S : ℕ, (countM c1 cp x0).Runs (t, List.replicate (tPadLen t) ()) T S (tspCountL (toDig t)) ∧
        T ≤ κ * (tCountLam c' (padG (toDig t)) * (size t + tPadLen t + 2)) ^ ε ∧
        S ≤ κ * (tCountLam c' (padG (toDig t)) * (size t + tPadLen t + 2)) ^ ε)
    (t : DigT) (hWF : (toDig t).WellFormed) (h2 : 2 ≤ t.1) (K : List ℕ)
    (hKl : K.length ≤ 2 * t.2.2.length) (hKv : ∀ x ∈ K, x < t.2.2.length)
    (M Q : ℕ)
    (hM : ∀ i < t.2.2.length, tCountLam c' (padG (restrictG (toDig t) (insert i K.toFinset))) ≤ M)
    (hQ : (size t + 2) ^ 2 + tPadLen t + 2 ≤ Q) :
    (bodyM c1 cp x0).Runs ((t, List.replicate (tPadLen t) ()), K)
        (t.2.2.length * (κ * (M * Q) ^ ε + 1))
        (size (t, List.replicate (tPadLen t) ()) + (2 * t.2.2.length * (t.2.2.length + 1) + 1) +
          (t.2.2.length + 1) + ((t.1 * t.2.1 + 2) + κ * (M * Q) ^ ε) + 1)
        ((List.range t.2.2.length).foldl
          (fun acc i => optMin acc (firstNZ (tspCountL (restrictG (toDig t) (insert i K.toFinset)))))
          none) := by
  set B0 := κ * (M * Q) ^ ε with hB0
  have hstep : ∀ y < t.2.2.length,
      (Stepped.mapIn restrictCtx (Stepped.mapOut (countM c1 cp x0) firstNZ)).Runs
        (((t, List.replicate (tPadLen t) ()), K), y) B0 B0
        (firstNZ (tspCountL (restrictG (toDig t) (insert y K.toFinset)))) := by
    intro y hy
    have hWFy : (toDig (ofDig (restrictG (toDig t) (insert y K.toFinset)))).WellFormed :=
      (restrictG_wellFormed (toDig t) hWF _).1
    have h2y : 2 ≤ (ofDig (restrictG (toDig t) (insert y K.toFinset))).1 := h2
    obtain ⟨T, S, hr, hT, hS⟩ := hcnt _ hWFy h2y
    have hsz := restr_size t (insert y K.toFinset)
    have hQy : size (ofDig (restrictG (toDig t) (insert y K.toFinset))) +
        tPadLen (ofDig (restrictG (toDig t) (insert y K.toFinset))) + 2 ≤ Q := by
      have : tPadLen (ofDig (restrictG (toDig t) (insert y K.toFinset))) = tPadLen t := rfl
      rw [this]
      omega
    have hbound : κ * (tCountLam c' (padG (toDig (ofDig (restrictG (toDig t) (insert y K.toFinset))))) *
        (size (ofDig (restrictG (toDig t) (insert y K.toFinset))) +
          tPadLen (ofDig (restrictG (toDig t) (insert y K.toFinset))) + 2)) ^ ε ≤ B0 := by
      rw [hB0]
      apply Nat.mul_le_mul_left
      apply Nat.pow_le_pow_left
      apply Nat.mul_le_mul (hM y hy) hQy
    have hr2 := Stepped.mapOut_runs (f := firstNZ) hr
    have hrun := Stepped.mapIn_runs (f := restrictCtx) (a := (((t, List.replicate (tPadLen t) ()), K), y))
      hr2
    exact Stepped.Runs.mono hrun (le_trans hT hbound) (le_trans hS hbound)
  have hv : ∀ i, OptBound (t.1 * t.2.1)
      (firstNZ (tspCountL (restrictG (toDig t) (insert i K.toFinset)))) :=
    fun i => firstNZ_bound (restrictG (toDig t) (insert i K.toFinset))
  have hc : ∀ k ≤ t.2.2.length,
      size ((List.range k).foldl (fun acc i => optMin acc
        (firstNZ (tspCountL (restrictG (toDig t) (insert i K.toFinset))))) none) ≤ t.1 * t.2.1 + 2 :=
    fun k _ => optBound_size (foldl_optBound (t.1 * t.2.1) (List.range k) _ hv)
  have hrun := Stepped.foldRange_runs (N := fun q : MQ => (mG q).arcs.length)
    (M := Stepped.mapIn restrictCtx (Stepped.mapOut (countM c1 cp x0) firstNZ))
    (g := fun acc _ v => optMin acc v) (c₀ := fun _ => none)
    (a := ((t, List.replicate (tPadLen t) ()), K)) (fun _ => B0)
    (fun y => firstNZ (tspCountL (restrictG (toDig t) (insert y K.toFinset))))
    (t.1 * t.2.1 + 2) B0 (fun y hy => hstep y hy) hc
  unfold bodyM
  refine Stepped.Runs.mono hrun ?_ ?_
  · rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    exact Nat.mul_le_mul_right _ (le_refl _)
  · have hKs : size K ≤ 2 * t.2.2.length * (t.2.2.length + 1) + 1 :=
      size_list_le' K (2 * t.2.2.length) t.2.2.length hKl (fun x hx => size_nat_le (hKv x hx))
    have hsa : size (((t, List.replicate (tPadLen t) ()), K) : MQ) =
        size (t, List.replicate (tPadLen t) ()) + size K := size_prod _
    have hNs : size ((mG (((t, List.replicate (tPadLen t) ()), K) : MQ)).arcs.length) ≤
        t.2.2.length + 1 := size_nat_le' _
    omega

private theorem le_tMinLam (c : ℝ) (G : Digraph) (K : Finset ℕ)
    (hK : K ∈ contsSpec G.arcs.length (hEll G.n) (hD G.n) (memH G)) (i : ℕ) (hi : i < G.arcs.length) :
    tCountLam c (padG (restrictG G (insert i K))) ≤ tMinLam c G := by
  unfold tMinLam
  have h1 : tCountLam c (padG (restrictG G (insert i K))) ≤
      ((List.range G.arcs.length).map fun i => tCountLam c (padG (restrictG G (insert i K)))).sum :=
    List.le_sum_of_mem (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)
  have h2 : ((List.range G.arcs.length).map fun i => tCountLam c (padG (restrictG G (insert i K)))).sum ≤
      (List.map (fun K => ((List.range G.arcs.length).map fun i =>
        tCountLam c (padG (restrictG G (insert i K)))).sum)
        (contsSpec G.arcs.length (hEll G.n) (hD G.n) (memH G))).sum :=
    List.le_sum_of_mem (List.mem_map.2 ⟨K, hK, rfl⟩)
  omega

private theorem contsL_facts (u ℓ d : ℕ) (mem : Finset ℕ → Bool) (K : List ℕ)
    (hK : K ∈ contsL u ℓ d ((dfsList u ℓ mem).map sortL)) :
    K.length ≤ 2 * u ∧ ∀ x ∈ K, x < u := by
  refine ⟨?_, fun x hx => contsL_lt u ℓ d _ K hK x hx⟩
  unfold contsL at hK
  obtain ⟨X, -, rfl⟩ := List.mem_map.1 hK
  exact contOfL_length_le u ℓ d _ X

private theorem toFinset_mem_contsSpec (u ℓ d : ℕ) (mem : Finset ℕ → Bool)
    (hdc : DownClosed u mem) (hℓ : 1 ≤ ℓ) (K : List ℕ)
    (hK : K ∈ contsL u ℓ d ((dfsList u ℓ mem).map sortL)) : K.toFinset ∈ contsSpec u ℓ d mem := by
  rw [← contsL_dfs u ℓ d mem hdc hℓ]
  exact List.mem_map_of_mem hK

/-! ## Arithmetic -/

theorem pow_mul_helper (Y β : ℕ) : (Y * Y) ^ β = Y ^ (2 * β) := by
  rw [← pow_two, ← pow_mul, mul_comm]

/-- The bounds of the minimisation core, as polynomials in `Y`. -/
theorem main_arith (α β κ ε Y m ℓ d D L n W σx B0 : ℕ) (hY : 1 ≤ Y)
    (hD : D + 1 ≤ Y) (hmd : m + ℓ + d + 2 ≤ Y) (hpow : (m + 2) ^ (2 * ℓ + 2) ≤ Y) (hL : L ≤ D)
    (hσ : σx ≤ 2 * Y) (hℓ : ℓ ≤ Y) (hm : m + 2 ≤ Y) (hnW : n * W ≤ Y * Y)
    (hB0 : B0 ≤ κ * 2 ^ ε * Y ^ (2 * ε)) :
    α * (D + 1) * (m + ℓ + d + 2) ^ α * (β * (m + 2) ^ (2 * ℓ + 2) + 1) + L * (m * (B0 + 1) + 1) ≤
        (α * (β + 1) + κ * 2 ^ ε + 2) * Y ^ (α + 2 * β + 2 * ε + 4) ∧
    α * (σx + β * (σx + (ℓ * (m + 1) + 1) + 2) ^ β +
        (σx + (2 * m * (m + 1) + 1) + (m + 1) + ((n * W + 2) + B0) + 1) +
        (n * W + 2) + (D + 1) * (m + ℓ + d + 2) ^ α) ≤
      (α * (β * 6 ^ β + 18 + κ * 2 ^ ε)) * Y ^ (α + 2 * β + 2 * ε + 4) := by
  -- basic powers
  have hE1 : ∀ a, a ≤ α + 2 * β + 2 * ε + 4 → Y ^ a ≤ Y ^ (α + 2 * β + 2 * ε + 4) :=
    fun a ha => Nat.pow_le_pow_right hY ha
  have hYm : m ≤ Y := by omega
  have hYℓ1 : m + 1 ≤ Y := by omega
  have hA : (m + ℓ + d + 2) ^ α ≤ Y ^ α := Nat.pow_le_pow_left hmd α
  have hpY : 1 ≤ Y ^ (2 * ε) := Nat.one_le_pow _ _ hY
  have hpY1 : 1 ≤ Y ^ (2 * ε + 1) := Nat.one_le_pow _ _ hY
  constructor
  · -- the time bound
    have hB : β * (m + 2) ^ (2 * ℓ + 2) + 1 ≤ (β + 1) * Y := by
      have := Nat.mul_le_mul_left β hpow
      nlinarith
    have hT1 : α * (D + 1) * (m + ℓ + d + 2) ^ α * (β * (m + 2) ^ (2 * ℓ + 2) + 1) ≤
        α * (β + 1) * Y ^ (α + 2) := by
      calc α * (D + 1) * (m + ℓ + d + 2) ^ α * (β * (m + 2) ^ (2 * ℓ + 2) + 1)
          ≤ α * Y * Y ^ α * ((β + 1) * Y) := by gcongr
        _ = α * (β + 1) * Y ^ (α + 2) := by ring
    have hB0' : B0 + 1 ≤ (κ * 2 ^ ε + 1) * Y ^ (2 * ε) := by nlinarith
    have hmB : m * (B0 + 1) + 1 ≤ (κ * 2 ^ ε + 2) * Y ^ (2 * ε + 1) := by
      have h1 : m * (B0 + 1) ≤ Y * ((κ * 2 ^ ε + 1) * Y ^ (2 * ε)) :=
        Nat.mul_le_mul hYm hB0'
      have h2 : Y * ((κ * 2 ^ ε + 1) * Y ^ (2 * ε)) = (κ * 2 ^ ε + 1) * Y ^ (2 * ε + 1) := by ring
      nlinarith
    have hT2 : L * (m * (B0 + 1) + 1) ≤ (κ * 2 ^ ε + 2) * Y ^ (2 * ε + 2) := by
      have h1 : L * (m * (B0 + 1) + 1) ≤ Y * ((κ * 2 ^ ε + 2) * Y ^ (2 * ε + 1)) :=
        Nat.mul_le_mul (by omega) hmB
      have h2 : Y * ((κ * 2 ^ ε + 2) * Y ^ (2 * ε + 1)) = (κ * 2 ^ ε + 2) * Y ^ (2 * ε + 2) := by
        ring
      omega
    have hE2 := hE1 (α + 2) (by omega)
    have hE3 := hE1 (2 * ε + 2) (by omega)
    have hX : α * (β + 1) * Y ^ (α + 2) ≤ α * (β + 1) * Y ^ (α + 2 * β + 2 * ε + 4) :=
      Nat.mul_le_mul_left _ hE2
    have hY2 : (κ * 2 ^ ε + 2) * Y ^ (2 * ε + 2) ≤
        (κ * 2 ^ ε + 2) * Y ^ (α + 2 * β + 2 * ε + 4) := Nat.mul_le_mul_left _ hE3
    calc α * (D + 1) * (m + ℓ + d + 2) ^ α * (β * (m + 2) ^ (2 * ℓ + 2) + 1) + L * (m * (B0 + 1) + 1)
        ≤ α * (β + 1) * Y ^ (α + 2 * β + 2 * ε + 4) + (κ * 2 ^ ε + 2) * Y ^ (α + 2 * β + 2 * ε + 4) := by
          omega
      _ = (α * (β + 1) + κ * 2 ^ ε + 2) * Y ^ (α + 2 * β + 2 * ε + 4) := by ring
  · have hℓm : ℓ * (m + 1) ≤ Y * Y := Nat.mul_le_mul hℓ hYℓ1
    have hSO0 : σx + (ℓ * (m + 1) + 1) + 2 ≤ 6 * (Y * Y) := by nlinarith
    have hYY : Y * Y ≤ Y ^ (2 * ε + 2) := by
      calc Y * Y = Y ^ 2 := by ring
        _ ≤ Y ^ (2 * ε + 2) := Nat.pow_le_pow_right hY (by omega)
    have hYle : Y ≤ Y ^ (2 * ε + 2) := by nlinarith
    have hYA : Y ≤ Y ^ (α + 2 * β + 2 * ε + 4) := by
      calc Y = Y ^ 1 := (pow_one Y).symm
        _ ≤ Y ^ (α + 2 * β + 2 * ε + 4) := Nat.pow_le_pow_right hY (by omega)
    have hYB : Y ^ (2 * ε + 2) ≤ Y ^ (α + 2 * β + 2 * ε + 4) := Nat.pow_le_pow_right hY (by omega)
    have hYβ : Y ^ (2 * β) ≤ Y ^ (α + 2 * β + 2 * ε + 4) := Nat.pow_le_pow_right hY (by omega)
    have hYα : Y ^ (α + 1) ≤ Y ^ (α + 2 * β + 2 * ε + 4) := Nat.pow_le_pow_right hY (by omega)
    have hSO : β * (σx + (ℓ * (m + 1) + 1) + 2) ^ β ≤ β * 6 ^ β * Y ^ (2 * β) := by
      have h1 : (σx + (ℓ * (m + 1) + 1) + 2) ^ β ≤ (6 * (Y * Y)) ^ β :=
        Nat.pow_le_pow_left hSO0 β
      have h2 : (6 * (Y * Y)) ^ β = 6 ^ β * Y ^ (2 * β) := by
        rw [mul_pow, pow_mul_helper]
      rw [h2] at h1
      calc β * (σx + (ℓ * (m + 1) + 1) + 2) ^ β ≤ β * (6 ^ β * Y ^ (2 * β)) :=
            Nat.mul_le_mul_left _ h1
        _ = β * 6 ^ β * Y ^ (2 * β) := by ring
    have hB0Y : B0 ≤ κ * 2 ^ ε * Y ^ (2 * ε + 2) :=
      hB0.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hY (by omega)))
    have hmm : m * (m + 1) ≤ Y * Y := Nat.mul_le_mul hYm hYℓ1
    have hS2 : σx + (2 * m * (m + 1) + 1) + (m + 1) + ((n * W + 2) + B0) + 1 ≤
        (12 + κ * 2 ^ ε) * Y ^ (2 * ε + 2) := by
      have e1 : 2 * m * (m + 1) = 2 * (m * (m + 1)) := by ring
      have e2 : (12 + κ * 2 ^ ε) * Y ^ (2 * ε + 2) =
          12 * Y ^ (2 * ε + 2) + κ * 2 ^ ε * Y ^ (2 * ε + 2) := by ring
      rw [e2, e1]
      omega
    have hDA : (D + 1) * (m + ℓ + d + 2) ^ α ≤ Y ^ (α + 1) := by
      calc (D + 1) * (m + ℓ + d + 2) ^ α ≤ Y * Y ^ α := Nat.mul_le_mul hD hA
        _ = Y ^ (α + 1) := by ring
    have hNW : n * W + 2 ≤ 3 * Y ^ (2 * ε + 2) := by omega
    have f1 : β * 6 ^ β * Y ^ (2 * β) ≤ β * 6 ^ β * Y ^ (α + 2 * β + 2 * ε + 4) :=
      Nat.mul_le_mul_left _ hYβ
    have f2 : (12 + κ * 2 ^ ε) * Y ^ (2 * ε + 2) ≤
        (12 + κ * 2 ^ ε) * Y ^ (α + 2 * β + 2 * ε + 4) := Nat.mul_le_mul_left _ hYB
    have hinner : σx + β * (σx + (ℓ * (m + 1) + 1) + 2) ^ β +
        (σx + (2 * m * (m + 1) + 1) + (m + 1) + ((n * W + 2) + B0) + 1) +
        (n * W + 2) + (D + 1) * (m + ℓ + d + 2) ^ α ≤
        (β * 6 ^ β + 18 + κ * 2 ^ ε) * Y ^ (α + 2 * β + 2 * ε + 4) := by
      have g1 : β * 6 ^ β * Y ^ (2 * β) ≤ β * 6 ^ β * Y ^ (α + 2 * β + 2 * ε + 4) := f1
      have g2 : (n * W + 2) ≤ 3 * Y ^ (α + 2 * β + 2 * ε + 4) := by
        have := Nat.mul_le_mul_left 3 hYB
        omega
      have g3 : Y ^ (α + 1) ≤ Y ^ (α + 2 * β + 2 * ε + 4) := hYα
      have g4 : σx ≤ 2 * Y ^ (α + 2 * β + 2 * ε + 4) := by omega
      have g5 : (12 + κ * 2 ^ ε) * Y ^ (2 * ε + 2) ≤ (12 + κ * 2 ^ ε) * Y ^ (α + 2 * β + 2 * ε + 4) := f2
      have e3 : β * (σx + (ℓ * (m + 1) + 1) + 2) ^ β ≤ β * 6 ^ β * Y ^ (α + 2 * β + 2 * ε + 4) := by
        have := hSO
        calc β * (σx + (ℓ * (m + 1) + 1) + 2) ^ β ≤ β * 6 ^ β * Y ^ (2 * β) := hSO
          _ ≤ _ := g1
      have e4 : (σx + (2 * m * (m + 1) + 1) + (m + 1) + ((n * W + 2) + B0) + 1) ≤
          (12 + κ * 2 ^ ε) * Y ^ (α + 2 * β + 2 * ε + 4) := le_trans hS2 g5
      have e5 : (D + 1) * (m + ℓ + d + 2) ^ α ≤ Y ^ (α + 2 * β + 2 * ε + 4) := le_trans hDA g3
      have e6 : (β * 6 ^ β + 18 + κ * 2 ^ ε) * Y ^ (α + 2 * β + 2 * ε + 4) =
          β * 6 ^ β * Y ^ (α + 2 * β + 2 * ε + 4) + 18 * Y ^ (α + 2 * β + 2 * ε + 4) +
            κ * 2 ^ ε * Y ^ (α + 2 * β + 2 * ε + 4) := by ring
      have e7 : (12 + κ * 2 ^ ε) * Y ^ (α + 2 * β + 2 * ε + 4) =
          12 * Y ^ (α + 2 * β + 2 * ε + 4) + κ * 2 ^ ε * Y ^ (α + 2 * β + 2 * ε + 4) := by ring
      rw [e6]
      rw [e7] at e4
      omega
    calc α * (σx + β * (σx + (ℓ * (m + 1) + 1) + 2) ^ β +
        (σx + (2 * m * (m + 1) + 1) + (m + 1) + ((n * W + 2) + B0) + 1) +
        (n * W + 2) + (D + 1) * (m + ℓ + d + 2) ^ α)
        ≤ α * ((β * 6 ^ β + 18 + κ * 2 ^ ε) * Y ^ (α + 2 * β + 2 * ε + 4)) := Nat.mul_le_mul_left _ hinner
      _ = (α * (β * 6 ^ β + 18 + κ * 2 ^ ε)) * Y ^ (α + 2 * β + 2 * ε + 4) := by ring

private theorem tMinLam_facts (c : ℝ) (G : Digraph) :
    1 ≤ tMinLam c G ∧ (dfsList G.arcs.length (hEll G.n) (memH G)).length + 1 ≤ tMinLam c G ∧
    G.arcs.length + hEll G.n + hD G.n + 2 ≤ tMinLam c G ∧
    (G.arcs.length + 2) ^ (2 * hEll G.n + 2) ≤ tMinLam c G := by
  have hP : ((dfsList G.arcs.length (hEll G.n) (memH G)).length + 1) *
      (G.arcs.length + hEll G.n + hD G.n + 2) * (G.arcs.length + 2) ^ (2 * hEll G.n + 2) ≤
      tMinLam c G := by
    unfold tMinLam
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

private theorem out_eq (G : Digraph) (hWF : G.WellFormed) (hℓ : 1 ≤ hEll G.n) :
    (List.range (contsL G.arcs.length (hEll G.n) (hD G.n)
        ((dfsList G.arcs.length (hEll G.n) (memH G)).map sortL)).length).foldl
      (fun a y => optMin a
        ((List.range G.arcs.length).foldl (fun acc i => optMin acc
          (firstNZ (tspCountL (restrictG G (insert i
            ((contsL G.arcs.length (hEll G.n) (hD G.n)
              ((dfsList G.arcs.length (hEll G.n) (memH G)).map sortL)).getD y []).toFinset))))) none))
      none = tspMinL G := by
  have hfun : memHOracle G = memH G := funext (memHOracle_eq G)
  have hcs := contsL_dfs G.arcs.length (hEll G.n) (hD G.n) (memH G) (memH_downClosed G hWF) hℓ
  rw [foldl_range_getD (fun a K => optMin a
    ((List.range G.arcs.length).foldl (fun acc i => optMin acc
      (firstNZ (tspCountL (restrictG G (insert i K.toFinset))))) none))]
  unfold tspMinL
  rw [hfun, ← hcs, List.flatMap_map, List.foldl_flatMap]
  congr 1
  funext a K
  rw [List.foldl_map]
  exact (foldl_optMin _ (fun i => firstNZ (tspCountL (restrictG G (insert i K.toFinset)))) a).symm

private theorem pad_le_n (n W : ℕ) : n ≤ (2 * n + 2) * (W + 1) ∧ W ≤ (2 * n + 2) * (W + 1) := by
  constructor <;> nlinarith

private theorem Q_le_aux (σ P : ℕ) :
    (σ + 2) ^ 2 + P + 2 ≤ 2 * (σ + P + 2) * (σ + P + 2) := by
  nlinarith

theorem minCoreM_runs (c1 : ℕ) (hc1 : C1OK c1) (cp : ℕ) :
    ∃ x0 : ℕ, ∃ c' : ℝ, 0 < c' ∧ ∃ c e : ℕ, ∀ t : DigT, (toDig t).WellFormed → 2 ≤ t.1 →
      ∃ T S : ℕ, (minCoreM c1 cp x0).Runs (t, List.replicate (tPadLen t) ()) T S (tspMinL (toDig t)) ∧
        T ≤ c * (tMinLam c' (toDig t) * (size t + tPadLen t + 2)) ^ e ∧
        S ≤ c * (tMinLam c' (toDig t) * (size t + tPadLen t + 2)) ^ e := by
  obtain ⟨x0, c', hc', κ, ε, hcnt⟩ := countM_runs c1 hc1 cp
  obtain ⟨αk, hK⟩ := RingCSP.Cont.contFoldM_runs
  obtain ⟨βm, hmM⟩ := memHM_runs
  refine ⟨x0, c', hc', αk * (βm * 6 ^ βm + 18 + κ * 2 ^ ε) + (αk * (βm + 1) + κ * 2 ^ ε + 2),
    αk + 2 * βm + 2 * ε + 4, ?_⟩
  intro t hWF h2
  have hℓ : 1 ≤ hEll t.1 := by unfold hEll; exact Nat.le_add_left 1 _
  have hF := tMinLam_facts c' (toDig t)
  rw [show (toDig t).arcs.length = t.2.2.length from rfl, show (toDig t).n = t.1 from rfl] at hF
  obtain ⟨hM1, hDM, hmdM, hpowM⟩ := hF
  have hPdef : tPadLen t = (2 * t.1 + 2) * (t.2.1 + 1) := rfl
  have hσdef : size (t, List.replicate (tPadLen t) ()) = size t + size (List.replicate (tPadLen t) ()) :=
    size_prod _
  have hrep : size (List.replicate (tPadLen t) ()) ≤ 2 * tPadLen t + 1 := by
    have := size_list_le' (List.replicate (tPadLen t) ()) (tPadLen t) 1 (by simp)
      (fun x hx => by rw [List.eq_of_mem_replicate hx]; simp)
    omega
  have hL : (contsL t.2.2.length (hEll t.1) (hD t.1)
      ((dfsList t.2.2.length (hEll t.1) (memH (toDig t))).map sortL)).length ≤
      (dfsList t.2.2.length (hEll t.1) (memH (toDig t))).length := by
    have := contsL_length_le t.2.2.length (hEll t.1) (hD t.1)
      ((dfsList t.2.2.length (hEll t.1) (memH (toDig t))).map sortL)
    simpa using this
  -- the abbreviations
  set M := tMinLam c' (toDig t) with hMdef
  set D := (dfsList t.2.2.length (hEll t.1) (memH (toDig t))).length with hDdef
  set m := t.2.2.length with hmdef
  set ℓ := hEll t.1 with hℓdef
  set d := hD t.1 with hddef
  set σ := size t with hσdef'
  set P := tPadLen t with hPdef'
  set Z := σ + P + 2 with hZdef
  set Y := M * Z with hYdef
  set Q := (σ + 2) ^ 2 + P + 2 with hQdef
  set L := contsL m ℓ d ((dfsList m ℓ (memH (toDig t))).map sortL) with hLdef
  set B0 := κ * (M * Q) ^ ε with hB0def
  set SX := size (t, List.replicate P ()) with hSXdef
  have hZ1 : 1 ≤ Z := by omega
  have hY1 : 1 ≤ Y := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hMY : M ≤ Y := by rw [hYdef]; nlinarith
  have hZY : Z ≤ Y := by rw [hYdef]; nlinarith
  have hSX : SX ≤ 2 * Y := by omega
  have hℓY : ℓ ≤ Y := by omega
  have hmY : m + 2 ≤ Y := by omega
  have hDY : D + 1 ≤ Y := by omega
  have hmdY : m + ℓ + d + 2 ≤ Y := by omega
  have hpowY : (m + 2) ^ (2 * ℓ + 2) ≤ Y := by omega
  have hPZ : P ≤ Y := by omega
  have hnY : t.1 ≤ Y := by
    have : t.1 ≤ P := by rw [hPdef]; exact (pad_le_n _ _).1
    omega
  have hWY : t.2.1 ≤ Y := by
    have : t.2.1 ≤ P := by rw [hPdef]; exact (pad_le_n _ _).2
    omega
  have hnW : t.1 * t.2.1 ≤ Y * Y := Nat.mul_le_mul hnY hWY
  have hQ2 : Q ≤ 2 * Z * Z := by rw [hQdef, hZdef]; exact Q_le_aux σ P
  have hMQ : M * Q ≤ 2 * (Y * Y) := by
    calc M * Q ≤ M * (2 * Z * Z) := Nat.mul_le_mul_left _ hQ2
      _ = 2 * Y * Z := by rw [hYdef]; ring
      _ ≤ 2 * (Y * Y) := by rw [mul_assoc]; exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left Y hZY)
  have hB0 : B0 ≤ κ * 2 ^ ε * Y ^ (2 * ε) := by
    have h1 : (M * Q) ^ ε ≤ (2 * (Y * Y)) ^ ε := Nat.pow_le_pow_left hMQ ε
    have h2' : (2 * (Y * Y)) ^ ε = 2 ^ ε * Y ^ (2 * ε) := by rw [mul_pow, pow_mul_helper]
    rw [hB0def]
    calc κ * (M * Q) ^ ε ≤ κ * (2 ^ ε * Y ^ (2 * ε)) := by rw [← h2']; exact Nat.mul_le_mul_left _ h1
      _ = κ * 2 ^ ε * Y ^ (2 * ε) := by ring
  -- the per-container body
  set vB : List ℕ → Option ℕ := fun K => (List.range m).foldl
    (fun acc i => optMin acc (firstNZ (tspCountL (restrictG (toDig t) (insert i K.toFinset))))) none
    with hvBdef
  have hbody : ∀ K ∈ L, (bodyM c1 cp x0).Runs ((t, List.replicate P ()), K)
      (m * (B0 + 1)) (SX + (2 * m * (m + 1) + 1) + (m + 1) + ((t.1 * t.2.1 + 2) + B0) + 1) (vB K) := by
    intro K hKm
    have hKf := contsL_facts m ℓ d (memH (toDig t)) K hKm
    have hM' : ∀ i < t.2.2.length, tCountLam c' (padG (restrictG (toDig t) (insert i K.toFinset))) ≤ M :=
      fun i hi => le_tMinLam c' (toDig t) K.toFinset
        (toFinset_mem_contsSpec m ℓ d (memH (toDig t)) (memH_downClosed _ hWF) hℓ K hKm) i hi
    exact body_runs c1 cp x0 c' κ ε hcnt t hWF h2 K hKf.1 hKf.2 M Q hM' (le_refl _)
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
  have hvbound : ∀ K : List ℕ, OptBound (t.1 * t.2.1) (vB K) := fun K =>
    foldl_optBound (t.1 * t.2.1) (List.range m)
      (fun i => firstNZ (tspCountL (restrictG (toDig t) (insert i K.toFinset))))
      (fun i => firstNZ_bound (restrictG (toDig t) (insert i K.toFinset)))
  have hc : ∀ k ≤ L.length, size ((List.range k).foldl (fun a y => optMin a (vB (L.getD y []))) none)
      ≤ t.1 * t.2.1 + 2 :=
    fun k _ => optBound_size (foldl_optBound (t.1 * t.2.1) (List.range k)
      (fun y => vB (L.getD y [])) (fun y => hvbound _))
  obtain ⟨T, S, hrun, hTb, hSb⟩ := hK memHM (bodyM c1 cp x0) (fun acc _ v => optMin acc v)
    (fun _ => none) (t, List.replicate P ()) m ℓ d (memH (toDig t)) (βm * (m + 2) ^ (2 * ℓ + 2))
    (βm * (SX + (ℓ * (m + 1) + 1) + 2) ^ βm)
    (SX + (2 * m * (m + 1) + 1) + (m + 1) + ((t.1 * t.2.1 + 2) + B0) + 1) (t.1 * t.2.1 + 2)
    (fun _ => m * (B0 + 1)) vB hO hbody hc
  have hout := out_eq (toDig t) hWF hℓ
  have key : (minCoreM c1 cp x0).Runs (t, List.replicate P ()) T S (tspMinL (toDig t)) := by
    rw [← hout]
    exact Stepped.mapIn_runs hrun
  simp only [List.map_const', List.sum_replicate, smul_eq_mul] at hTb
  have hA := main_arith αk βm κ ε Y m ℓ d D L.length t.1 t.2.1 SX B0 hY1 hDY hmdY hpowY hL hSX
    hℓY hmY hnW hB0
  refine ⟨T, S, key, ?_, ?_⟩
  · exact le_trans hTb (le_trans hA.1 (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)))
  · exact le_trans hSb (le_trans hA.2 (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))

end RingCSP.Cont.TM
