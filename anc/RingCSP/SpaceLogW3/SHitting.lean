module

public import RingCSP.SpaceLogW3.W3Defs
public import RingCSP.SpaceLogW3.CorWideLin

@[expose] public section

namespace RingCSP.SpaceLogW3

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecSpace RingCSPSpecSpace2 RingCSPSpecSpace4 RingCSPSpecWRate RingCSPSpecSpaceLogW
  RingCSPSpecSpaceLogW2 RingCSPSpecSpaceLogW3

/-- The clauses of a hitting set instance: one positive clause per set, on its distinct elements. -/
def SHitting_form {n : ℕ} (Fs : List (List (Fin n))) : Clauses n :=
  Fs.map fun s => s.dedup.map fun v => (v, true)

theorem SHitting_long {n : ℕ} (k : ℕ) (Fs : List (List (Fin n))) :
    longCount k (SHitting_form Fs) = (Fs.filter fun s => decide (k < s.dedup.length)).length := by
  unfold longCount SHitting_form
  rw [List.filter_map]
  simp [Function.comp_def, List.length_map]

theorem SHitting_sat {n : ℕ} (Fs : List (List (Fin n))) (φ : Fin n → Bool) :
    (∀ cl ∈ SHitting_form Fs, ∃ l ∈ cl, φ l.1 = l.2) ↔ ∀ s ∈ Fs, ∃ v ∈ s, φ v = true := by
  unfold SHitting_form
  constructor
  · intro H s hs
    obtain ⟨l, hl, hφ⟩ := H (s.dedup.map fun v => (v, true)) (List.mem_map.2 ⟨s, hs, rfl⟩)
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hl
    exact ⟨v, List.mem_dedup.1 hv, hφ⟩
  · intro H cl hcl
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hcl
    obtain ⟨v, hv, hφ⟩ := H s hs
    exact ⟨(v, true), List.mem_map.2 ⟨v, List.mem_dedup.2 hv, rfl⟩, hφ⟩

theorem SHitting_wSum {n W : ℕ} (w : Fin n → Fin (W + 1)) (φ : Fin n → Bool) :
    wSum w (Finset.univ.filter fun i => φ i = true) = ∑ i, if φ i = true then (w i : ℕ) else 0 := by
  unfold wSum
  rw [Finset.sum_filter]

theorem SHitting_count {n W : ℕ} (Fs : List (List (Fin n))) (w : Fin n → Fin (W + 1)) (a : ℕ) :
    moCount (SHitting_form Fs) w a = hsCount Fs w a := by
  classical
  unfold moCount hsCount
  refine Finset.card_nbij' (fun φ => Finset.univ.filter fun i => φ i = true)
    (fun X i => decide (i ∈ X)) ?_ ?_ ?_ ?_
  · intro φ hφ
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hφ ⊢
    refine ⟨(SHitting_sat Fs φ).1 hφ.1, ?_⟩
    rw [SHitting_wSum]
    exact hφ.2
  · intro X hX
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hX ⊢
    have hf : Finset.univ.filter (fun i => decide (i ∈ X) = true) = X := by
      ext i; simp
    have hS : ∀ s ∈ Fs, ∃ v ∈ s, (fun i => decide (i ∈ X)) v = true :=
      fun s hs => (hX.1 s hs).imp fun v h => ⟨h.1, by simpa using h.2⟩
    refine ⟨(SHitting_sat Fs (fun i => decide (i ∈ X))).2 hS, ?_⟩
    have key := SHitting_wSum w (fun i => decide (i ∈ X))
    rw [hf] at key
    rw [← key]
    exact hX.2
  · intro φ _
    funext i
    cases h : φ i <;> simp [h]
  · intro X _
    ext i
    simp

/-- **Row (S).** Hitting Set with element weights and at most `A n` sets with more than `k`
distinct elements. -/
theorem tabSHittingLogW : TabSHittingLogW := by
  intro k hk A hA δ hδ
  obtain ⟨c, hc, Alg, hAlg⟩ :=
    corWideLinLogW (max k 2) (le_max_right k 2) A hA δ hδ
  refine ⟨c, hc, fun n W Fs a => Alg n W (SHitting_form Fs) a, ?_⟩
  intro n W Fs hW hFs
  have hlong : longCount (max k 2) (SHitting_form Fs) ≤ A * n := by
    rw [SHitting_long]
    refine le_trans ?_ hFs
    refine (List.monotone_filter_right Fs (fun s hs => ?_)).length_le
    exact decide_eq_true (lt_of_le_of_lt (le_max_left k 2) (of_decide_eq_true hs))
  obtain ⟨hcorr, hsum, hspace⟩ := hAlg n W (SHitting_form Fs) hW hlong
  refine ⟨?_, hsum, hspace⟩
  intro w f hf a ha
  obtain ⟨u, hu1, hu2⟩ := hcorr w f hf a ha
  exact ⟨u, hu1, by rw [hu2, SHitting_count Fs w a]⟩

end RingCSP.SpaceLogW3
