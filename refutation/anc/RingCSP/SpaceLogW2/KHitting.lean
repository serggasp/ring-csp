module

public import RingCSP.SpecSpaceLogW2
public import RingCSP.SpaceLogW.LinRateLogW

@[expose] public section

namespace RingCSP.SpaceLogW2

open RingCSPSpec RingCSPSpecSpace RingCSPSpecSpace2 RingCSPSpecWRate RingCSPSpecSpaceLogW RingCSPSpecSpaceLogW2

/-- The clauses of a hitting set instance: one positive clause per set. -/
def KHitting_form {n : ℕ} (Fs : List (List (Fin n))) : Clauses n :=
  Fs.map fun s => s.map fun v => (v, true)

theorem KHitting_len {n d : ℕ} {Fs : List (List (Fin n))} (hFs : ∀ s ∈ Fs, s.length ≤ d)
    (k : ℕ) (hk : d ≤ k) : ∀ cl ∈ KHitting_form Fs, cl.length ≤ k := by
  intro cl hcl
  unfold KHitting_form at hcl
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hcl
  simp only [List.length_map]
  exact le_trans (hFs s hs) hk

theorem KHitting_sat {n : ℕ} (Fs : List (List (Fin n))) (φ : Fin n → Bool) :
    (∀ cl ∈ KHitting_form Fs, ∃ l ∈ cl, φ l.1 = l.2) ↔ ∀ s ∈ Fs, ∃ v ∈ s, φ v = true := by
  unfold KHitting_form
  constructor
  · intro H s hs
    obtain ⟨l, hl, hφ⟩ := H (s.map fun v => (v, true)) (List.mem_map.2 ⟨s, hs, rfl⟩)
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hl
    exact ⟨v, hv, hφ⟩
  · intro H cl hcl
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hcl
    obtain ⟨v, hv, hφ⟩ := H s hs
    exact ⟨(v, true), List.mem_map.2 ⟨v, hv, rfl⟩, hφ⟩

/-- The single-row target: the value `min a (nW)`. -/
def KHitting_tgt (n W a : ℕ) : Fin 1 → Fin (n * W + 1) :=
  fun _ => ⟨min a (n * W), Nat.lt_succ_of_le (min_le_right a (n * W))⟩

theorem KHitting_wSum {n W : ℕ} (w : Fin n → Fin (W + 1)) (φ : Fin n → Bool) :
    wSum w (Finset.univ.filter fun i => φ i = true) = ∑ i, if φ i = true then (w i : ℕ) else 0 := by
  unfold wSum
  rw [Finset.sum_filter]

theorem KHitting_count {n W : ℕ} (Fs : List (List (Fin n))) (w : Fin n → Fin (W + 1))
    (a : ℕ) (ha : a ≤ n * W) :
    numV (KHitting_form Fs) (fun _ : Fin 1 => w) (KHitting_tgt n W a) = hsCount Fs w a := by
  classical
  unfold numV hsCount
  have hcond : ∀ φ : Fin n → Bool,
      ((∀ j : Fin 1, (∑ i, if φ i = true then ((fun _ : Fin 1 => w) j i : ℕ) else 0) =
          ((KHitting_tgt n W a j : Fin (n * W + 1)) : ℕ))) ↔
        (∑ i, if φ i = true then (w i : ℕ) else 0) = a := by
    intro φ
    rw [Fin.forall_fin_one]
    simp [KHitting_tgt, min_eq_left ha]
  refine Finset.card_nbij' (fun φ => Finset.univ.filter fun i => φ i = true)
    (fun X i => decide (i ∈ X)) ?_ ?_ ?_ ?_
  · intro φ hφ
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hφ ⊢
    refine ⟨(KHitting_sat Fs φ).1 hφ.1, ?_⟩
    rw [KHitting_wSum]
    exact (hcond φ).1 hφ.2
  · intro X hX
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hX ⊢
    have hf : Finset.univ.filter (fun i => decide (i ∈ X) = true) = X := by
      ext i; simp
    have hS : ∀ s ∈ Fs, ∃ v ∈ s, (fun i => decide (i ∈ X)) v = true :=
      fun s hs => (hX.1 s hs).imp fun v h => ⟨h.1, by simpa using h.2⟩
    refine ⟨(KHitting_sat Fs (fun i => decide (i ∈ X))).2 hS, ?_⟩
    have key := KHitting_wSum w (fun i => decide (i ∈ X))
    rw [hf] at key
    exact (hcond (fun i => decide (i ∈ X))).2 (by rw [← key]; exact hX.2)
  · intro φ _
    funext i
    cases h : φ i <;> simp [h]
  · intro X _
    ext i
    simp

/-- The clauses of Min-Ones `k`-SAT with the count `moCount` read as a `numV`. -/
theorem KHitting_count_mo {n W : ℕ} (F : Clauses n) (w : Fin n → Fin (W + 1)) (a : ℕ)
    (ha : a ≤ n * W) :
    numV F (fun _ : Fin 1 => w) (KHitting_tgt n W a) = moCount F w a := by
  classical
  unfold numV moCount
  congr 1
  apply Finset.filter_congr
  intro φ _
  simp [KHitting_tgt, min_eq_left ha]

/-- The sum of the costs over the targets `a ≤ nW` is at most the sum over all targets. -/
theorem KHitting_time {n W : ℕ} (c : ℝ) (g : (Fin 1 → Fin (n * W + 1)) → ℝ)
    (hg : ∀ v, 0 ≤ g v) (hsum : ∑ v, g v ≤ linBound c n 1 W) :
    ∑ a ∈ Finset.range (n * W + 1), g (KHitting_tgt n W a) ≤ linBound c n 1 W := by
  have hinj : Set.InjOn (KHitting_tgt n W) (Finset.range (n * W + 1) : Set ℕ) := by
    intro a ha a' ha' h
    rw [Finset.mem_coe, Finset.mem_range] at ha ha'
    have h0 : min a (n * W) = min a' (n * W) :=
      congrArg (fun v : Fin 1 → Fin (n * W + 1) => (v 0 : ℕ)) h
    rw [min_eq_left (by omega : a ≤ n * W), min_eq_left (by omega : a' ≤ n * W)] at h0
    exact h0
  calc ∑ a ∈ Finset.range (n * W + 1), g (KHitting_tgt n W a)
      = ∑ v ∈ (Finset.range (n * W + 1)).image (KHitting_tgt n W), g v := by
        rw [Finset.sum_image hinj]
    _ ≤ ∑ v, g v :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun v _ _ => hg v)
    _ ≤ linBound c n 1 W := hsum

/-- **K2.** Row (K): `d`-Hitting Set with element weights. -/
theorem tabKHittingLogW : TabKHittingLogW := by
  unfold TabKHittingLogW
  intro d _hd
  obtain ⟨c, hc, A₀, hA⟩ := RingCSP.SpaceLogW.corLinearRateLogW (max d 2) (le_max_right d 2)
  refine ⟨c, hc, fun n W Fs a => A₀ n 1 W (KHitting_form Fs) (KHitting_tgt n W a), ?_⟩
  intro n W Fs hW hFs
  obtain ⟨hcorr, hsum, hspace⟩ :=
    hA n 1 W (KHitting_form Fs) le_rfl hW (KHitting_len hFs (max d 2) (le_max_left d 2))
  refine ⟨?_, ?_, ?_⟩
  · intro w f hf a ha
    obtain ⟨u, hu1, hu2⟩ := hcorr (fun _ => w) f hf (KHitting_tgt n W a)
    exact ⟨u, hu1, by rw [hu2, KHitting_count Fs w a ha]⟩
  · exact KHitting_time c (fun v => ((gCost (n + 1) (betaFor 1 (n * W))
      (A₀ n 1 W (KHitting_form Fs) v) : ℕ) : ℝ)) (fun _ => Nat.cast_nonneg _) hsum
  · intro a _
    exact hspace (KHitting_tgt n W a)

/-- **K2.** Row (K): Min-Ones `k`-SAT with variable weights. -/
theorem tabKMinOnesLogW : TabKMinOnesLogW := by
  unfold TabKMinOnesLogW
  intro k hk
  obtain ⟨c, hc, A₀, hA⟩ := RingCSP.SpaceLogW.corLinearRateLogW k hk
  refine ⟨c, hc, fun n W F a => A₀ n 1 W F (KHitting_tgt n W a), ?_⟩
  intro n W F hW hF
  obtain ⟨hcorr, hsum, hspace⟩ := hA n 1 W F le_rfl hW hF
  refine ⟨?_, ?_, ?_⟩
  · intro w f hf a ha
    obtain ⟨u, hu1, hu2⟩ := hcorr (fun _ => w) f hf (KHitting_tgt n W a)
    exact ⟨u, hu1, by rw [hu2, KHitting_count_mo F w a ha]⟩
  · exact KHitting_time c (fun v => ((gCost (n + 1) (betaFor 1 (n * W))
      (A₀ n 1 W F v) : ℕ) : ℝ)) (fun _ => Nat.cast_nonneg _) hsum
  · intro a _
    exact hspace (KHitting_tgt n W a)

end RingCSP.SpaceLogW2
