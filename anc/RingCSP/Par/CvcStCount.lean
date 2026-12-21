module

public import RingCSP.Par.BaseSat
public import RingCSP.Par.ColourCount

@[expose] public section

namespace RingCSP.Par

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecWRate RingCSPSpecParity

private def ccBuild {n : ℕ} (X : Finset (Fin n)) (c : Fin n → Bool) : Fin (2 * n) → Bool :=
  fun i => if h : i.val < n then decide ((⟨i.val, h⟩ : Fin n) ∈ X)
    else c ⟨i.val - n, by have := i.isLt; omega⟩

private theorem ccBuild_x {n : ℕ} (X : Finset (Fin n)) (c : Fin n → Bool) (v : Fin n) :
    ccBuild X c (vIdx 2 0 (by norm_num) v) = decide (v ∈ X) := by
  simp [ccBuild, vIdx]

private theorem ccBuild_c {n : ℕ} (X : Finset (Fin n)) (c : Fin n → Bool) (v : Fin n) :
    ccBuild X c (vIdx 2 1 (by norm_num) v) = c v := by
  simp [ccBuild, vIdx]

private theorem assign_ext2 {n : ℕ} (φ ψ : Fin (2 * n) → Bool)
    (h0 : ∀ v, φ (vIdx 2 0 (by norm_num) v) = ψ (vIdx 2 0 (by norm_num) v))
    (h1 : ∀ v, φ (vIdx 2 1 (by norm_num) v) = ψ (vIdx 2 1 (by norm_num) v)) : φ = ψ := by
  funext i
  have hi := i.isLt
  by_cases a : i.val < n
  · have := h0 ⟨i.val, a⟩
    simpa [vIdx] using this
  · have := h1 ⟨i.val - n, by omega⟩
    have e : (vIdx 2 1 (by norm_num) (⟨i.val - n, by omega⟩ : Fin n)) = i := by
      ext; simp [vIdx]; omega
    rwa [e] at this

private theorem sat_iff2 {n : ℕ} (G : SimpleGraph (Fin n)) (r : Fin n) (X : Finset (Fin n))
    (E : List (List (Fin (2 * n) × Bool))) (P : Prop)
    (hE : ∀ φ : Fin (2 * n) → Bool, (∀ v, φ (vIdx 2 0 (by norm_num) v) = decide (v ∈ X)) →
      ((∀ cl ∈ E, ∃ l ∈ cl, φ l.1 = l.2) ↔ P))
    (φ : Fin (2 * n) → Bool) (hx : ∀ v, φ (vIdx 2 0 (by norm_num) v) = decide (v ∈ X)) :
    (∀ cl ∈ baseClauses 2 le_rfl G r ++ E, ∃ l ∈ cl, φ l.1 = l.2) ↔
      (r ∈ X ∧ ((∀ v, v ∉ X → φ (vIdx 2 1 (by norm_num) v) = false) ∧
        φ (vIdx 2 1 (by norm_num) r) = false ∧
        ∀ u v, u ∈ X → v ∈ X → G.Adj u v →
          φ (vIdx 2 1 (by norm_num) u) = φ (vIdx 2 1 (by norm_num) v))) ∧ P := by
  simp only [List.mem_append, or_imp, forall_and]
  rw [sat_baseClauses 2 le_rfl G r φ, hE φ hx]
  simp only [hx, decide_eq_true_eq, decide_eq_false_iff_not]
  constructor
  · rintro ⟨⟨h1, h2, h3, h4⟩, h5⟩
    exact ⟨⟨h1, fun v hv => h3 v hv, h2, fun u v hu hv huv => h4 u v huv hu hv⟩, h5⟩
  · rintro ⟨⟨h1, h3, h2, h4⟩, h5⟩
    exact ⟨⟨h1, h2, fun v hv => h3 v hv, fun u v huv hu hv => h4 u v hu hv huv⟩, h5⟩

open Classical in
private theorem ext2_card {n : ℕ} (G : SimpleGraph (Fin n)) (r : Fin n) (X : Finset (Fin n))
    (E : List (List (Fin (2 * n) × Bool))) (P : Prop)
    (hE : ∀ φ : Fin (2 * n) → Bool, (∀ v, φ (vIdx 2 0 (by norm_num) v) = decide (v ∈ X)) →
      ((∀ cl ∈ E, ∃ l ∈ cl, φ l.1 = l.2) ↔ P)) :
    (Finset.univ.filter fun φ : Fin (2 * n) → Bool =>
      (∀ v, φ (vIdx 2 0 (by norm_num) v) = decide (v ∈ X)) ∧
        ∀ cl ∈ baseClauses 2 le_rfl G r ++ E, ∃ l ∈ cl, φ l.1 = l.2).card =
      if r ∈ X ∧ P then 2 ^ (ccount G X - 1) else 0 := by
  split_ifs with hr
  · rw [← card_colourings G X r hr.1]
    refine Finset.card_bij' (fun φ _ => fun v => φ (vIdx 2 1 (by norm_num) v))
      (fun c _ => ccBuild X c) ?_ ?_ ?_ ?_
    · intro φ hφ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hφ
      obtain ⟨hx, hs⟩ := hφ
      obtain ⟨⟨-, hc⟩, -⟩ := (sat_iff2 G r X E P hE φ hx).1 hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hc
    · intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
      have hx : ∀ v, ccBuild X c (vIdx 2 0 (by norm_num) v) = decide (v ∈ X) :=
        ccBuild_x X c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hx, (sat_iff2 G r X E P hE _ hx).2 ⟨⟨hr.1, ?_⟩, hr.2⟩⟩
      simpa only [ccBuild_c] using hc
    · intro φ hφ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hφ
      apply assign_ext2
      · intro v; rw [ccBuild_x, hφ.1]
      · intro v; rw [ccBuild_c]
    · intro c _
      funext v
      rw [ccBuild_c]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro φ - ⟨hx, hs⟩
    have h := (sat_iff2 G r X E P hE φ hx).1 hs
    exact hr ⟨h.1.1, h.2⟩

open Classical in
theorem extCount_cvc {n : ℕ} (G : SimpleGraph (Fin n)) (r : Fin n) (X : Finset (Fin n)) :
    (kForm G r .cvc).extCount X =
      if r ∈ X ∧ ∀ u v, G.Adj u v → u ∈ X ∨ v ∈ X then 2 ^ (ccount G X - 1) else 0 := by
  have hE : ∀ φ : Fin (2 * n) → Bool, (∀ v, φ (vIdx 2 0 (by norm_num) v) = decide (v ∈ X)) →
      ((∀ cl ∈ (adjPairs G).map fun p =>
          [(vIdx 2 0 (by norm_num) p.1, true), (vIdx 2 0 (by norm_num) p.2, true)],
          ∃ l ∈ cl, φ l.1 = l.2) ↔ ∀ u v, G.Adj u v → u ∈ X ∨ v ∈ X) := by
    intro φ hx
    constructor
    · intro h u v huv
      obtain ⟨l, hl, hφ⟩ := h _ (List.mem_map.2 ⟨(u, v), (mem_adjPairs G _).2 huv, rfl⟩)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · left; simpa [hx] using hφ
      · right; simpa [hx] using hφ
    · intro h cl hcl
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hcl
      rcases h p.1 p.2 ((mem_adjPairs G p).1 hp) with h1 | h1
      · exact ⟨(vIdx 2 0 (by norm_num) p.1, true), by simp, by simp [hx, h1]⟩
      · exact ⟨(vIdx 2 0 (by norm_num) p.2, true), by simp, by simp [hx, h1]⟩
  have key := ext2_card G r X ((adjPairs G).map fun p =>
    [(vIdx 2 0 (by norm_num) p.1, true), (vIdx 2 0 (by norm_num) p.2, true)])
    (∀ u v, G.Adj u v → u ∈ X ∨ v ∈ X) hE
  unfold PInst.extCount PInst.Sat
  by_cases h : r ∈ X ∧ ∀ u v, G.Adj u v → u ∈ X ∨ v ∈ X
  · rw [if_pos h] at key ⊢
    refine Eq.trans ?_ key
    congr 1
    exact Finset.filter_congr_decidable _ _ _
  · rw [if_neg h] at key ⊢
    refine Eq.trans ?_ key
    congr 1
    exact Finset.filter_congr_decidable _ _ _

open Classical in
theorem extCount_steiner {n : ℕ} (G : SimpleGraph (Fin n)) (R : Finset (Fin n)) (r : Fin n)
    (X : Finset (Fin n)) :
    (kForm G r (.steiner R)).extCount X =
      if r ∈ X ∧ R ⊆ X then 2 ^ (ccount G X - 1) else 0 := by
  have hE : ∀ φ : Fin (2 * n) → Bool, (∀ v, φ (vIdx 2 0 (by norm_num) v) = decide (v ∈ X)) →
      ((∀ cl ∈ ((List.finRange n).filter (· ∈ R)).map fun v =>
          [(vIdx 2 0 (by norm_num) v, true)], ∃ l ∈ cl, φ l.1 = l.2) ↔ R ⊆ X) := by
    intro φ hx
    constructor
    · intro h v hv
      obtain ⟨l, hl, hφ⟩ := h _ (List.mem_map.2
        ⟨v, List.mem_filter.2 ⟨List.mem_finRange v, by simpa using hv⟩, rfl⟩)
      simp only [List.mem_singleton] at hl
      subst hl
      simpa [hx] using hφ
    · intro h cl hcl
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hcl
      have hv2 : v ∈ R := by simpa using (List.mem_filter.1 hv).2
      exact ⟨(vIdx 2 0 (by norm_num) v, true), by simp, by simp [hx, h hv2]⟩
  have key := ext2_card G r X (((List.finRange n).filter (· ∈ R)).map fun v =>
    [(vIdx 2 0 (by norm_num) v, true)]) (R ⊆ X) hE
  unfold PInst.extCount PInst.Sat
  by_cases h : r ∈ X ∧ R ⊆ X
  · rw [if_pos h] at key ⊢
    refine Eq.trans ?_ key
    congr 1
    exact Finset.filter_congr_decidable _ _ _
  · rw [if_neg h] at key ⊢
    refine Eq.trans ?_ key
    congr 1
    exact Finset.filter_congr_decidable _ _ _

end RingCSP.Par
