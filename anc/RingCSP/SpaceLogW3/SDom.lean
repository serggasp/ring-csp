module

public import RingCSP.SpaceLogW3.W3Defs
public import RingCSP.SpaceLogW3.CorWideLin

@[expose] public section

namespace RingCSP.SpaceLogW3

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecSpace RingCSPSpecSpace2 RingCSPSpecSpace4 RingCSPSpecWRate RingCSPSpecSpaceLogW
  RingCSPSpecSpaceLogW2 RingCSPSpecSpaceLogW3

open Classical in
/-- The clause of the closed (`c` true: `v` included) or open neighbourhood of `v`, all positive. -/
noncomputable def SDom_nbh {n : ℕ} (G : SimpleGraph (Fin n)) (c : Prop) (v : Fin n) :
    List (Fin n × Bool) :=
  (Finset.univ.filter fun u => (c ∧ u = v) ∨ G.Adj u v).toList.map fun u => (u, true)

open Classical in
/-- The two-literal clauses `[(u, false), (v, false)]` for the adjacent pairs. -/
noncomputable def SDom_pairs {n : ℕ} (G : SimpleGraph (Fin n)) : Clauses n :=
  (Finset.univ.filter fun p : Fin n × Fin n => G.Adj p.1 p.2).toList.map fun p =>
    [(p.1, false), (p.2, false)]

/-- The formula of `(G, P)`: the neighbourhood clauses (`n` of them), plus the pair clauses for
the independent sets. -/
noncomputable def SDom_form {n : ℕ} (G : SimpleGraph (Fin n)) : DProb → Clauses n
  | .dom => (List.finRange n).map (SDom_nbh G True)
  | .indep => (List.finRange n).map (SDom_nbh G True) ++ SDom_pairs G
  | .total => (List.finRange n).map (SDom_nbh G False)

theorem SDom_nbh_sat {n : ℕ} (G : SimpleGraph (Fin n)) (c : Prop) (v : Fin n)
    (φ : Fin n → Bool) :
    (∃ l ∈ SDom_nbh G c v, φ l.1 = l.2) ↔ ∃ u, ((c ∧ u = v) ∨ G.Adj u v) ∧ φ u = true := by
  classical
  constructor
  · rintro ⟨l, hl, hφ⟩
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hl
    rw [Finset.mem_toList, Finset.mem_filter] at ha
    exact ⟨a, ha.2, hφ⟩
  · rintro ⟨u, hu, hφ⟩
    refine ⟨(u, true), List.mem_map.2 ⟨u, ?_, rfl⟩, hφ⟩
    rw [Finset.mem_toList, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hu⟩

theorem SDom_nb_all {n : ℕ} (G : SimpleGraph (Fin n)) (c : Prop) (φ : Fin n → Bool) :
    (∀ cl ∈ (List.finRange n).map (SDom_nbh G c), ∃ l ∈ cl, φ l.1 = l.2) ↔
      ∀ v, ∃ u, ((c ∧ u = v) ∨ G.Adj u v) ∧ φ u = true := by
  constructor
  · intro H v
    exact (SDom_nbh_sat G c v φ).1 (H _ (List.mem_map.2 ⟨v, List.mem_finRange v, rfl⟩))
  · intro H cl hcl
    obtain ⟨v, -, rfl⟩ := List.mem_map.1 hcl
    exact (SDom_nbh_sat G c v φ).2 (H v)

theorem SDom_pairs_sat {n : ℕ} (G : SimpleGraph (Fin n)) (φ : Fin n → Bool) :
    (∀ cl ∈ SDom_pairs G, ∃ l ∈ cl, φ l.1 = l.2) ↔
      ∀ u v, G.Adj u v → (φ u = false ∨ φ v = false) := by
  classical
  constructor
  · intro H u v huv
    obtain ⟨l, hl, hφ⟩ := H [(u, false), (v, false)]
      (List.mem_map.2 ⟨(u, v), by simp [huv], rfl⟩)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact Or.inl hφ
    · exact Or.inr hφ
  · intro H cl hcl
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hcl
    have hp' : G.Adj p.1 p.2 := by simpa using hp
    rcases H p.1 p.2 hp' with h | h
    · exact ⟨(p.1, false), by simp, h⟩
    · exact ⟨(p.2, false), by simp, h⟩

theorem SDom_dom_shape {n : ℕ} (G : SimpleGraph (Fin n)) (φ : Fin n → Bool) :
    (∀ v, ∃ u, ((True ∧ u = v) ∨ G.Adj u v) ∧ φ u = true) ↔
      ∀ v, φ v = true ∨ ∃ u, φ u = true ∧ G.Adj u v := by
  constructor
  · intro H v
    obtain ⟨u, hu, hφ⟩ := H v
    rcases hu with ⟨-, rfl⟩ | hadj
    · exact Or.inl hφ
    · exact Or.inr ⟨u, hφ, hadj⟩
  · intro H v
    rcases H v with hφ | ⟨u, hφ, hadj⟩
    · exact ⟨v, Or.inl ⟨trivial, rfl⟩, hφ⟩
    · exact ⟨u, Or.inr hadj, hφ⟩

theorem SDom_total_shape {n : ℕ} (G : SimpleGraph (Fin n)) (φ : Fin n → Bool) :
    (∀ v, ∃ u, ((False ∧ u = v) ∨ G.Adj u v) ∧ φ u = true) ↔
      ∀ v, ∃ u, φ u = true ∧ G.Adj u v := by
  constructor
  · intro H v
    obtain ⟨u, hu, hφ⟩ := H v
    rcases hu with ⟨h, -⟩ | hadj
    · exact h.elim
    · exact ⟨u, hφ, hadj⟩
  · intro H v
    obtain ⟨u, hφ, hadj⟩ := H v
    exact ⟨u, Or.inr hadj, hφ⟩

theorem SDom_sat {n : ℕ} (G : SimpleGraph (Fin n)) (P : DProb) (φ : Fin n → Bool) :
    (∀ cl ∈ SDom_form G P, ∃ l ∈ cl, φ l.1 = l.2) ↔
      P.Holds G (Finset.univ.filter fun i => φ i = true) := by
  classical
  cases P with
  | dom =>
    simp only [SDom_form]
    refine (SDom_nb_all G True φ).trans ((SDom_dom_shape G φ).trans ?_)
    simp only [DProb.Holds, Finset.mem_filter, Finset.mem_univ, true_and]
  | indep =>
    simp only [SDom_form]
    have hd := (SDom_nb_all G True φ).trans (SDom_dom_shape G φ)
    have hp := SDom_pairs_sat G φ
    simp only [DProb.Holds, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro H
      refine ⟨hd.1 (fun cl hcl => H cl (List.mem_append_left _ hcl)), ?_⟩
      intro u hu v hv huv
      rcases (hp.1 (fun cl hcl => H cl (List.mem_append_right _ hcl))) u v huv with h | h
      · rw [hu] at h
        cases h
      · rw [hv] at h
        cases h
    · rintro ⟨hdom, hind⟩ cl hcl
      rcases List.mem_append.1 hcl with h | h
      · exact hd.2 hdom cl h
      · refine (hp.2 ?_) cl h
        intro u v huv
        cases hu : φ u
        · exact Or.inl rfl
        · cases hv : φ v
          · exact Or.inr rfl
          · exact absurd huv (hind u hu v hv)
  | total =>
    simp only [SDom_form]
    refine (SDom_nb_all G False φ).trans ((SDom_total_shape G φ).trans ?_)
    simp only [DProb.Holds, Finset.mem_filter, Finset.mem_univ, true_and]

theorem SDom_wSum {n W : ℕ} (w : Fin n → Fin (W + 1)) (φ : Fin n → Bool) :
    wSum w (Finset.univ.filter fun i => φ i = true) =
      ∑ i, if φ i = true then (w i : ℕ) else 0 := by
  unfold wSum
  rw [Finset.sum_filter]

theorem SDom_count {n W : ℕ} (G : SimpleGraph (Fin n)) (P : DProb) (w : Fin n → Fin (W + 1))
    (a : ℕ) : moCount (SDom_form G P) w a = dCount G P w a := by
  classical
  unfold moCount dCount
  refine Finset.card_nbij' (fun φ => Finset.univ.filter fun i => φ i = true)
    (fun X i => decide (i ∈ X)) ?_ ?_ ?_ ?_
  · intro φ hφ
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hφ ⊢
    refine ⟨(SDom_sat G P φ).1 hφ.1, ?_⟩
    rw [SDom_wSum]
    exact hφ.2
  · intro X hX
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hX ⊢
    have hf : Finset.univ.filter (fun i => decide (i ∈ X) = true) = X := by
      ext i; simp
    refine ⟨(SDom_sat G P (fun i => decide (i ∈ X))).2 (by rw [hf]; exact hX.1), ?_⟩
    have key := SDom_wSum w (fun i => decide (i ∈ X))
    rw [hf] at key
    rw [← key]
    exact hX.2
  · intro φ _
    funext i
    cases h : φ i <;> simp [h]
  · intro X _
    ext i
    simp

theorem SDom_long {n : ℕ} (G : SimpleGraph (Fin n)) (P : DProb) :
    longCount 2 (SDom_form G P) ≤ 1 * n := by
  have hnb : ∀ c : Prop,
      (((List.finRange n).map (SDom_nbh G c)).filter fun cl => decide (2 < cl.length)).length ≤ n := by
    intro c
    refine (List.length_filter_le _ _).trans ?_
    simp
  have hpairs : ((SDom_pairs G).filter fun cl => decide (2 < cl.length)) = [] := by
    apply List.filter_eq_nil_iff.2
    intro cl hcl
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 hcl
    simp
  cases P with
  | dom => simp only [SDom_form, longCount, one_mul]; exact hnb True
  | indep =>
    simp only [SDom_form, longCount, List.filter_append, List.length_append, hpairs,
      List.length_nil, one_mul, add_zero]
    exact hnb True
  | total => simp only [SDom_form, longCount, one_mul]; exact hnb False

/-- Row (S) Dominating Set, also independent and total. -/
theorem tabSDomLogW : TabSDomLogW := by
  intro δ hδ
  obtain ⟨c, hc, Alg, hAlg⟩ := corWideLinLogW 2 le_rfl 1 le_rfl δ hδ
  refine ⟨c, hc, fun n W G P a => Alg n W (SDom_form G P) a, ?_⟩
  intro n W G P hW
  obtain ⟨hcorr, hsum, hspace⟩ := hAlg n W (SDom_form G P) hW (SDom_long G P)
  refine ⟨?_, hsum, fun a ha => hspace a ha⟩
  intro w f hf a ha
  obtain ⟨u, hu1, hu2⟩ := hcorr w f hf a ha
  exact ⟨u, hu1, by rw [hu2, SDom_count G P w a]⟩

end RingCSP.SpaceLogW3
