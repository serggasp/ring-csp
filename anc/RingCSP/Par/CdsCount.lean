module

public import RingCSP.Par.BaseSat
public import RingCSP.Par.ColourCount
public import RingCSP.Par.DomCount

@[expose] public section

namespace RingCSP.Par

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecWRate RingCSPSpecParity

private def cdsBuild {n : ℕ} (X : Finset (Fin n)) (c d : Fin n → Bool) : Fin (3 * n) → Bool :=
  fun i => if h : i.val < n then decide ((⟨i.val, h⟩ : Fin n) ∈ X)
    else if h2 : i.val < 2 * n then c ⟨i.val - n, by omega⟩
    else d ⟨i.val - 2 * n, by have := i.isLt; omega⟩

private theorem cdsBuild_x {n : ℕ} (X : Finset (Fin n)) (c d : Fin n → Bool) (v : Fin n) :
    cdsBuild X c d (vIdx 3 0 (by norm_num) v) = decide (v ∈ X) := by
  simp [cdsBuild, vIdx]

private theorem cdsBuild_c {n : ℕ} (X : Finset (Fin n)) (c d : Fin n → Bool) (v : Fin n) :
    cdsBuild X c d (vIdx 3 1 (by norm_num) v) = c v := by
  simp [cdsBuild, vIdx]
  intro h; have := v.isLt; omega

private theorem cdsBuild_d {n : ℕ} (X : Finset (Fin n)) (c d : Fin n → Bool) (v : Fin n) :
    cdsBuild X c d (vIdx 3 2 (by norm_num) v) = d v := by
  simp [cdsBuild, vIdx]
  intro h; have := v.isLt; omega

private theorem assign_ext {n : ℕ} (φ ψ : Fin (3 * n) → Bool)
    (h0 : ∀ v, φ (vIdx 3 0 (by norm_num) v) = ψ (vIdx 3 0 (by norm_num) v))
    (h1 : ∀ v, φ (vIdx 3 1 (by norm_num) v) = ψ (vIdx 3 1 (by norm_num) v))
    (h2 : ∀ v, φ (vIdx 3 2 (by norm_num) v) = ψ (vIdx 3 2 (by norm_num) v)) : φ = ψ := by
  funext i
  have hi := i.isLt
  by_cases a : i.val < n
  · have := h0 ⟨i.val, a⟩
    simpa [vIdx] using this
  · by_cases b : i.val < 2 * n
    · have := h1 ⟨i.val - n, by omega⟩
      have e : (vIdx 3 1 (by norm_num) (⟨i.val - n, by omega⟩ : Fin n)) = i := by
        ext; simp [vIdx]; omega
      rwa [e] at this
    · have := h2 ⟨i.val - 2 * n, by omega⟩
      have e : (vIdx 3 2 (by norm_num) (⟨i.val - 2 * n, by omega⟩ : Fin n)) = i := by
        ext; simp [vIdx]; omega
      rwa [e] at this

private theorem sat_cds_iff {n : ℕ} (G : SimpleGraph (Fin n)) (r : Fin n) (X : Finset (Fin n))
    (φ : Fin (3 * n) → Bool) (hx : ∀ v, φ (vIdx 3 0 (by norm_num) v) = decide (v ∈ X)) :
    (∀ cl ∈ cdsClauses G r, ∃ l ∈ cl, φ l.1 = l.2) ↔
      r ∈ X ∧ ((∀ v, v ∉ X → φ (vIdx 3 1 (by norm_num) v) = false) ∧
        φ (vIdx 3 1 (by norm_num) r) = false ∧
        ∀ u v, u ∈ X → v ∈ X → G.Adj u v →
          φ (vIdx 3 1 (by norm_num) u) = φ (vIdx 3 1 (by norm_num) v)) ∧
      (∀ v, Dominated G X v → φ (vIdx 3 2 (by norm_num) v) = false) := by
  unfold cdsClauses
  simp only [List.mem_append, or_imp, forall_and]
  rw [sat_baseClauses 3 (by norm_num) G r φ]
  simp only [hx, decide_eq_true_eq, decide_eq_false_iff_not]
  have hd : (∀ cl ∈ (closedPairs G).map (fun p => [(vIdx 3 0 (by norm_num) p.1, false),
      (vIdx 3 2 (by norm_num) p.2, false)]), ∃ l ∈ cl, φ l.1 = l.2) ↔
      (∀ v, Dominated G X v → φ (vIdx 3 2 (by norm_num) v) = false) := by
    simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
      List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, hx,
      decide_eq_false_iff_not]
    constructor
    · rintro h v (hv | ⟨u, hu, huv⟩)
      · exact (h (v, v) ((mem_closedPairs G _).2 (Or.inl rfl))).resolve_left (not_not.2 hv)
      · exact (h (u, v) ((mem_closedPairs G _).2 (Or.inr huv))).resolve_left (not_not.2 hu)
    · intro h p hp
      by_cases hu : p.1 ∈ X
      · right; apply h
        rcases (mem_closedPairs G _).1 hp with e | e
        · left; rw [← e]; exact hu
        · exact Or.inr ⟨p.1, hu, e⟩
      · left; exact hu
  rw [hd]
  constructor
  · rintro ⟨⟨h1, h2, h3, h4⟩, h5⟩
    refine ⟨h1, ⟨fun v hv => h3 v hv, h2, fun u v hu hv huv => h4 u v huv hu hv⟩, h5⟩
  · rintro ⟨h1, ⟨h3, h2, h4⟩, h5⟩
    exact ⟨⟨h1, h2, fun v hv => h3 v hv, fun u v huv hu hv => h4 u v hu hv huv⟩, h5⟩

open Classical in
private theorem cds_card {n : ℕ} (G : SimpleGraph (Fin n)) (r : Fin n) (X : Finset (Fin n)) :
    (Finset.univ.filter fun φ : Fin (3 * n) → Bool =>
      (∀ v, φ (vIdx 3 0 (by norm_num) v) = decide (v ∈ X)) ∧
        ∀ cl ∈ cdsClauses G r, ∃ l ∈ cl, φ l.1 = l.2).card =
      if r ∈ X then 2 ^ undom G X * 2 ^ (ccount G X - 1) else 0 := by
  split_ifs with hr
  · rw [← card_colourings G X r hr, ← card_domChoices G X, ← Finset.card_product]
    refine Finset.card_bij' (fun φ _ => (fun v => φ (vIdx 3 2 (by norm_num) v),
        fun v => φ (vIdx 3 1 (by norm_num) v))) (fun p _ => cdsBuild X p.2 p.1) ?_ ?_ ?_ ?_
    · intro φ hφ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hφ
      obtain ⟨hx, hs⟩ := hφ
      obtain ⟨-, hc, hd⟩ := (sat_cds_iff G r X φ hx).1 hs
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hd, hc⟩
    · rintro ⟨d, c⟩ hp
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hx : ∀ v, cdsBuild X c d (vIdx 3 0 (by norm_num) v) = decide (v ∈ X) :=
        cdsBuild_x X c d
      refine ⟨hx, (sat_cds_iff G r X _ hx).2 ⟨hr, ?_, ?_⟩⟩
      · simpa only [cdsBuild_c] using hp.2
      · simpa only [cdsBuild_d] using hp.1
    · intro φ hφ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hφ
      apply assign_ext
      · intro v; rw [cdsBuild_x, hφ.1]
      · intro v; rw [cdsBuild_c]
      · intro v; rw [cdsBuild_d]
    · rintro ⟨d, c⟩ _
      simp only [cdsBuild_c, cdsBuild_d]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro φ - ⟨hx, hs⟩
    exact hr ((sat_cds_iff G r X φ hx).1 hs).1

theorem extCount_cds {n : ℕ} (G : SimpleGraph (Fin n)) (r : Fin n) (X : Finset (Fin n)) :
    (kForm G r .cds).extCount X =
      if r ∈ X then 2 ^ undom G X * 2 ^ (ccount G X - 1) else 0 := by
  unfold PInst.extCount PInst.Sat
  refine Eq.trans ?_ (cds_card G r X)
  congr 1
  exact Finset.filter_congr_decidable _ _ _

end RingCSP.Par
