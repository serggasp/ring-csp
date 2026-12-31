module

public import RingCSP.Sparse.QRRun

@[expose] public section

namespace RingCSP.Sparse

open Finset RingCSPSpecSparsify

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The elements `u ∉ S` of degree `> Δ` in `H`: the queryable elements of a state `(S, H)`. -/
def HGDegRule_Q (Δ : ℕ) (S : Finset V) (H : Hyp V) : Finset V :=
  univ.filter fun u => u ∉ S ∧ Δ < deg H u

theorem HGDegRule_link_mem (v : V) (H : Hyp V) (F : Finset V) :
    F ∈ link {v} H ↔ ∃ E0 ∈ H, v ∈ E0 ∧ E0 ≠ {v} ∧ F = E0 \ {v} := by
  unfold link
  simp only [Finset.mem_image, Finset.mem_filter, Finset.singleton_subset_iff]
  constructor
  · rintro ⟨E0, ⟨hE0, hv, hne⟩, rfl⟩
    exact ⟨E0, hE0, hv, hne, rfl⟩
  · rintro ⟨E0, hE0, hv, hne, rfl⟩
    exact ⟨E0, ⟨hE0, hv, hne⟩, rfl⟩

theorem HGDegRule_link_ne (v : V) (E0 : Finset V) (hv : v ∈ E0) (hne : E0 ≠ {v}) :
    (E0 \ {v}).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro h
  apply hne
  exact Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp h)
    (Finset.singleton_subset_iff.mpr hv)

theorem HGDegRule_link_notmem (v : V) (H : Hyp V) (E : Finset V) (hE : E ∈ link {v} H) :
    v ∉ E := by
  obtain ⟨E0, -, -, -, rfl⟩ := (HGDegRule_link_mem v H E).mp hE
  simp

/-- The map of the yes-case: an edge `E` of `minH (H ∪ ∂_v H)` is an edge of `H`, or `E0 \ {v}`
for an edge `E0 ∋ v` of `H`; in both cases `E ⊆ φ E ∈ H` for `φ E = E` resp. `insert v E`. -/
theorem HGDegRule_yes_map (v : V) (H : Hyp V) (E : Finset V)
    (hE : E ∈ minH (H ∪ link {v} H)) :
    (if E ∈ H then E else insert v E) ∈ H ∧ E ⊆ (if E ∈ H then E else insert v E) := by
  rw [minH, Finset.mem_filter] at hE
  by_cases hEH : E ∈ H
  · rw [if_pos hEH]
    exact ⟨hEH, subset_rfl⟩
  · rw [if_neg hEH]
    have hlink : E ∈ link {v} H := (Finset.mem_union.mp hE.1).resolve_left hEH
    obtain ⟨E0, hE0, hv, -, rfl⟩ := (HGDegRule_link_mem v H _).mp hlink
    rw [Finset.sdiff_singleton_eq_erase, Finset.insert_erase hv]
    exact ⟨hE0, Finset.erase_subset v E0⟩

theorem HGDegRule_yes_inj (v : V) (H : Hyp V) :
    Set.InjOn (fun E : Finset V => if E ∈ H then E else insert v E)
      ↑(minH (H ∪ link {v} H)) := by
  intro E hE E' hE' heq
  have hE1 := Finset.mem_coe.mp hE
  have hE2 := Finset.mem_coe.mp hE'
  rw [minH, Finset.mem_filter] at hE1 hE2
  by_cases hEH : E ∈ H <;> by_cases hE'H : E' ∈ H
  · simp only [if_pos hEH, if_pos hE'H] at heq
    exact heq
  · -- `E ∈ H`, `E' ∉ H`: `E = insert v E'`, and `E' ⊆ E` forces `E' = E`
    simp only [if_pos hEH, if_neg hE'H] at heq
    have hlink : E' ∈ link {v} H := (Finset.mem_union.mp hE2.1).resolve_left hE'H
    have hvE' : v ∉ E' := HGDegRule_link_notmem v H E' hlink
    have hsub : E' ⊆ E := by
      rw [heq]
      exact Finset.subset_insert v E'
    have hEq : E' = E := hE1.2 E' hE2.1 hsub
    have hvE : v ∈ E' := by
      rw [hEq, heq]
      exact Finset.mem_insert_self v E'
    exact absurd hvE hvE'
  · -- `E ∉ H`, `E' ∈ H`: symmetric
    simp only [if_neg hEH, if_pos hE'H] at heq
    have hlink : E ∈ link {v} H := (Finset.mem_union.mp hE1.1).resolve_left hEH
    have hvE : v ∉ E := HGDegRule_link_notmem v H E hlink
    have hsub : E ⊆ E' := by
      rw [← heq]
      exact Finset.subset_insert v E
    have hEq : E = E' := hE2.2 E hE1.1 hsub
    have hvE2 : v ∈ E' := by
      rw [← heq]
      exact Finset.mem_insert_self v E
    have hvE3 : v ∈ E := by
      rw [hEq]
      exact hvE2
    exact absurd hvE3 hvE
  · simp only [if_neg hEH, if_neg hE'H] at heq
    have hlink : E ∈ link {v} H := (Finset.mem_union.mp hE1.1).resolve_left hEH
    have hlink' : E' ∈ link {v} H := (Finset.mem_union.mp hE2.1).resolve_left hE'H
    have hvE : v ∉ E := HGDegRule_link_notmem v H E hlink
    have hvE' : v ∉ E' := HGDegRule_link_notmem v H E' hlink'
    have hcongr := congrArg (fun s => Finset.erase s v) heq
    simp only [Finset.erase_insert hvE, Finset.erase_insert hvE'] at hcongr
    exact hcongr

theorem HGDegRule_yes_card (v : V) (H : Hyp V) :
    (minH (H ∪ link {v} H)).card ≤ H.card := by
  refine Finset.card_le_card_of_injOn (fun E : Finset V => if E ∈ H then E else insert v E)
    ?_ (HGDegRule_yes_inj v H)
  intro E hE
  exact Finset.mem_coe.mpr (HGDegRule_yes_map v H E (Finset.mem_coe.mp hE)).1

theorem HGDegRule_yes_deg (v : V) (H : Hyp V) (u : V) :
    deg (minH (H ∪ link {v} H)) u ≤ deg H u := by
  unfold deg
  refine Finset.card_le_card_of_injOn (fun E : Finset V => if E ∈ H then E else insert v E)
    ?_ ?_
  · intro E hE
    have hE' := Finset.mem_filter.mp (Finset.mem_coe.mp hE)
    obtain ⟨hφ, hEφ⟩ := HGDegRule_yes_map v H E hE'.1
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hφ, hEφ hE'.2⟩)
  · exact Set.InjOn.mono
      (fun E hE => Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hE)).1)
      (HGDegRule_yes_inj v H)

theorem HGDegRule_no_card (v : V) (H : Hyp V) :
    (minH (H ∪ {({v} : Finset V)})).card ≤ H.card + 1 := by
  have h1 : (minH (H ∪ {({v} : Finset V)})).card ≤ (H ∪ {({v} : Finset V)}).card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  have h2 : (H ∪ {({v} : Finset V)}).card ≤ H.card + 1 := by
    have h3 := Finset.card_union_le H {({v} : Finset V)}
    rw [Finset.card_singleton] at h3
    exact h3
  omega

theorem HGDegRule_no_deg_ne (v : V) (H : Hyp V) (u : V) (hu : u ≠ v) :
    deg (minH (H ∪ {({v} : Finset V)})) u ≤ deg H u := by
  unfold deg
  refine Finset.card_le_card ?_
  intro E hE
  rw [Finset.mem_filter] at hE ⊢
  obtain ⟨hE1, huE⟩ := hE
  have hK := hE1
  rw [minH, Finset.mem_filter] at hK
  refine ⟨?_, huE⟩
  rcases Finset.mem_union.mp hK.1 with hEH | hEs
  · exact hEH
  · rw [Finset.mem_singleton.mp hEs, Finset.mem_singleton] at huE
    exact absurd huE hu

theorem HGDegRule_no_deg_v (v : V) (H : Hyp V) :
    deg (minH (H ∪ {({v} : Finset V)})) v ≤ 1 := by
  unfold deg
  have hsub : (minH (H ∪ {({v} : Finset V)})).filter (fun E => v ∈ E) ⊆
      {({v} : Finset V)} := by
    intro E hE
    rw [Finset.mem_filter] at hE
    obtain ⟨hE1, hvE⟩ := hE
    have hK := hE1
    rw [minH, Finset.mem_filter] at hK
    rw [Finset.mem_singleton]
    exact (hK.2 {v} (Finset.mem_union_right _ (Finset.mem_singleton_self ({v} : Finset V)))
      (Finset.singleton_subset_iff.mpr hvE)).symm
  exact (Finset.card_le_card hsub).trans (le_of_eq (Finset.card_singleton _))

theorem HGDegRule_Q_lt (Δ : ℕ) (S S' : Finset V) (H H' : Hyp V) (v : V) (hvS : v ∉ S)
    (hvΔ : Δ < deg H v) (hmono : ∀ u, deg H' u ≤ deg H u) (hsub : S ⊆ S')
    (hne : ∀ u, u ∉ S' → Δ < deg H' u → u ≠ v) :
    (HGDegRule_Q Δ S' H').card < (HGDegRule_Q Δ S H).card := by
  have hvQ : v ∈ HGDegRule_Q Δ S H := by
    unfold HGDegRule_Q
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvS, hvΔ⟩
  have hsub' : HGDegRule_Q Δ S' H' ⊆ (HGDegRule_Q Δ S H).erase v := by
    intro u hu
    unfold HGDegRule_Q at hu ⊢
    obtain ⟨-, hu1, hu2⟩ := Finset.mem_filter.mp hu
    exact Finset.mem_erase.mpr ⟨hne u hu1 hu2,
      Finset.mem_filter.mpr ⟨Finset.mem_univ u, fun h => hu1 (hsub h),
        lt_of_lt_of_le hu2 (hmono u)⟩⟩
  have h1 := Finset.card_le_card hsub'
  have h2 := Finset.card_erase_of_mem hvQ
  have h3 : 0 < (HGDegRule_Q Δ S H).card := Finset.card_pos.mpr ⟨v, hvQ⟩
  omega

theorem HGDegRule_Q_eq_empty (Δ : ℕ) (R : QueryRule V) (hR : IsDegRule Δ R) (S : Finset V)
    (H : Hyp V) (h : R S H = none) : HGDegRule_Q Δ S H = ∅ := by
  unfold HGDegRule_Q
  rw [Finset.filter_eq_empty_iff]
  intro u _ hu
  exact absurd ((hR S H).1.mp h u hu.1) (not_le.mpr hu.2)

/-- One step of a run of a degree rule, from a state `p = (S, H)` satisfying the invariants. -/
theorem HGDegRule_step (Δ : ℕ) (hΔ : 1 ≤ Δ) (R : QueryRule V) (hR : IsDegRule Δ R)
    (X : Finset V) (G : Hyp V) (p : Finset V × Hyp V)
    (hI1 : ∀ E ∈ p.2, E.Nonempty ∧ ∃ E' ∈ G, E ⊆ E')
    (hI2 : ∀ u, deg p.2 u ≤ deg G u) (hI3 : ∀ w ∈ p.1, Δ < deg G w) :
    (∀ E ∈ (runStep R X p).2, E.Nonempty ∧ ∃ E' ∈ G, E ⊆ E') ∧
    (∀ u, deg (runStep R X p).2 u ≤ deg p.2 u) ∧
    (∀ w ∈ (runStep R X p).1, Δ < deg G w) ∧
    (runStep R X p).2.card + (HGDegRule_Q Δ (runStep R X p).1 (runStep R X p).2).card ≤
      p.2.card + (HGDegRule_Q Δ p.1 p.2).card ∧
    (R p.1 p.2 = none → runStep R X p = p) ∧
    (R p.1 p.2 ≠ none →
      (HGDegRule_Q Δ (runStep R X p).1 (runStep R X p).2).card <
        (HGDegRule_Q Δ p.1 p.2).card) := by
  by_cases hnone : R p.1 p.2 = none
  · have hid : runStep R X p = p := by
      simp only [runStep, hnone]
    rw [hid]
    exact ⟨hI1, fun u => le_rfl, hI3, le_rfl, fun _ => rfl, fun h => absurd hnone h⟩
  · obtain ⟨⟨Q, F⟩, hRp⟩ : ∃ x, R p.1 p.2 = some x := Option.ne_none_iff_exists'.mp hnone
    obtain ⟨v, hvS, hvΔ, rfl, rfl⟩ := (hR p.1 p.2).2 Q F hRp
    have hst : runStep R X p = if ({v} : Finset V) ⊆ X then
        (p.1 ∪ {v}, minH (p.2 ∪ link {v} p.2))
        else (p.1, minH (p.2 ∪ {({v} : Finset V)})) := by
      simp only [runStep, hRp]
    rw [hst]
    by_cases hX : ({v} : Finset V) ⊆ X
    · rw [if_pos hX]
      dsimp only
      have hI1' : ∀ E ∈ minH (p.2 ∪ link {v} p.2), E.Nonempty ∧ ∃ E' ∈ G, E ⊆ E' := by
        intro E hE
        obtain ⟨hφ, hEφ⟩ := HGDegRule_yes_map v p.2 E hE
        obtain ⟨-, E', hE', hsub⟩ := hI1 _ hφ
        refine ⟨?_, E', hE', hEφ.trans hsub⟩
        by_cases hEH : E ∈ p.2
        · exact (hI1 E hEH).1
        · have hE' := hE
          rw [minH, Finset.mem_filter] at hE'
          have hlink : E ∈ link {v} p.2 := (Finset.mem_union.mp hE'.1).resolve_left hEH
          obtain ⟨E0, -, hv0, hne0, hEq⟩ := (HGDegRule_link_mem v p.2 E).mp hlink
          rw [hEq]
          exact HGDegRule_link_ne v E0 hv0 hne0
      have hmono : ∀ u, deg (minH (p.2 ∪ link {v} p.2)) u ≤ deg p.2 u :=
        fun u => HGDegRule_yes_deg v p.2 u
      have hcard := HGDegRule_yes_card v p.2
      have hlt := HGDegRule_Q_lt Δ p.1 (p.1 ∪ {v}) p.2 (minH (p.2 ∪ link {v} p.2)) v hvS hvΔ
        hmono (fun x hx => Finset.mem_union_left _ hx)
        (fun u hu _ huv => hu (Finset.mem_union.mpr (Or.inr (Finset.mem_singleton.mpr huv))))
      refine ⟨hI1', fun u => hmono u, ?_, ?_,
        fun h => absurd (hRp.symm.trans h) (Option.some_ne_none _), fun _ => hlt⟩
      · intro w hw
        rcases Finset.mem_union.mp hw with hw | hw
        · exact hI3 w hw
        · rw [Finset.mem_singleton.mp hw]
          exact lt_of_lt_of_le hvΔ (hI2 v)
      · omega
    · rw [if_neg hX]
      dsimp only
      have hI1' : ∀ E ∈ minH (p.2 ∪ {({v} : Finset V)}), E.Nonempty ∧ ∃ E' ∈ G, E ⊆ E' := by
        intro E hE
        have hE' := hE
        rw [minH, Finset.mem_filter] at hE'
        rcases Finset.mem_union.mp hE'.1 with hEH | hEs
        · exact hI1 E hEH
        · have hpos : 0 < deg p.2 v := by omega
          have hne : (p.2.filter fun E => v ∈ E).Nonempty := by
            apply Finset.card_pos.mp
            unfold deg at hpos
            exact hpos
          obtain ⟨E0, hE0⟩ := hne
          obtain ⟨hE0H, hvE0⟩ := Finset.mem_filter.mp hE0
          obtain ⟨-, E', hE'', hsub⟩ := hI1 E0 hE0H
          rw [Finset.mem_singleton.mp hEs]
          exact ⟨Finset.singleton_nonempty v, E', hE'', Finset.singleton_subset_iff.mpr (hsub hvE0)⟩
      have hmono : ∀ u, deg (minH (p.2 ∪ {({v} : Finset V)})) u ≤ deg p.2 u := by
        intro u
        by_cases hu : u = v
        · rw [hu]
          have := HGDegRule_no_deg_v v p.2
          omega
        · exact HGDegRule_no_deg_ne v p.2 u hu
      have hcard := HGDegRule_no_card v p.2
      have hlt := HGDegRule_Q_lt Δ p.1 p.1 p.2 (minH (p.2 ∪ {({v} : Finset V)})) v hvS hvΔ
        hmono (Finset.Subset.refl _)
        (fun u _ hlt' huv => by
          rw [huv] at hlt'
          have := HGDegRule_no_deg_v v p.2
          omega)
      refine ⟨hI1', fun u => hmono u, hI3, ?_,
        fun h => absurd (hRp.symm.trans h) (Option.some_ne_none _), fun _ => hlt⟩
      omega

/-- The invariant of the runs of a degree rule on `G`: the edges stay inside edges of `G`, the
degrees do not exceed those of `G`, the fingerprint lies in the high-degree elements of `G`, and
`|H_t| + |Q_t| ≤ |G| + |{v : deg_G v > Δ}|`; and either a stop happened by time `t`, or
`|Q_t| + t ≤ |{v : deg_G v > Δ}|`. -/
theorem HGDegRule_inv (Δ : ℕ) (hΔ : 1 ≤ Δ) (R : QueryRule V) (hR : IsDegRule Δ R)
    (G : Hyp V) (hG : ∀ E ∈ G, E.Nonempty) (X : Finset V) (t : ℕ) :
    (∀ E ∈ (runN R G X t).2, E.Nonempty ∧ ∃ E' ∈ G, E ⊆ E') ∧
    (∀ u, deg (runN R G X t).2 u ≤ deg G u) ∧
    (∀ v ∈ (runN R G X t).1, Δ < deg G v) ∧
    (runN R G X t).2.card + (HGDegRule_Q Δ (runN R G X t).1 (runN R G X t).2).card ≤
      G.card + (univ.filter fun v => Δ < deg G v).card ∧
    ((∃ s ≤ t, R (runN R G X s).1 (runN R G X s).2 = none) ∨
      (HGDegRule_Q Δ (runN R G X t).1 (runN R G X t).2).card + t ≤
        (univ.filter fun v => Δ < deg G v).card) := by
  induction t with
  | zero =>
    have h0 : runN R G X 0 = (∅, G) := rfl
    have hQ0 : HGDegRule_Q Δ ∅ G = univ.filter fun v => Δ < deg G v := by
      unfold HGDegRule_Q
      simp
    rw [h0]
    dsimp only
    rw [hQ0]
    refine ⟨fun E hE => ⟨hG E hE, E, hE, subset_rfl⟩, fun u => le_rfl, ?_, le_rfl, Or.inr ?_⟩
    · intro v hv
      simp at hv
    · omega
  | succ t ih =>
    obtain ⟨hI1, hI2, hI3, hpot, hstop⟩ := ih
    obtain ⟨s1, s2, s3, s4, s5, s6⟩ :=
      HGDegRule_step Δ hΔ R hR X G (runN R G X t) hI1 hI2 hI3
    rw [QRRun_succ]
    by_cases hnone : R (runN R G X t).1 (runN R G X t).2 = none
    · have hid := s5 hnone
      rw [hid]
      exact ⟨hI1, hI2, hI3, hpot, Or.inl ⟨t, Nat.le_succ t, hnone⟩⟩
    · have hlt := s6 hnone
      refine ⟨s1, fun u => (s2 u).trans (hI2 u), s3, ?_, ?_⟩
      · omega
      · rcases hstop with ⟨s, hs, hsn⟩ | hq
        · exact Or.inl ⟨s, by omega, hsn⟩
        · exact Or.inr (by omega)

/-- A run of a degree rule stops within `|V|` steps. -/
theorem HGDegRule_stop (Δ : ℕ) (hΔ : 1 ≤ Δ) (R : QueryRule V) (hR : IsDegRule Δ R)
    (G : Hyp V) (hG : ∀ E ∈ G, E.Nonempty) (X : Finset V) :
    R (runN R G X (Fintype.card V)).1 (runN R G X (Fintype.card V)).2 = none := by
  rcases (HGDegRule_inv Δ hΔ R hR G hG X (Fintype.card V)).2.2.2.2 with ⟨s, hs, hsn⟩ | hq
  · rw [QRRun_stop R G X s hsn (Fintype.card V) hs]
    exact hsn
  · have hle : (univ.filter fun v => Δ < deg G v).card ≤ Fintype.card V :=
      Finset.card_le_univ _
    refine (hR _ _).1.mpr (fun v hv => ?_)
    by_contra hlt
    push_neg at hlt
    have hmem : v ∈ HGDegRule_Q Δ (runN R G X (Fintype.card V)).1
        (runN R G X (Fintype.card V)).2 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv, hlt⟩
    have hpos := Finset.card_pos.mpr ⟨v, hmem⟩
    omega

theorem HGDegRule_is (Δ : ℕ) : IsDegRule Δ (degRule (V := V) Δ) := by
  unfold IsDegRule degRule
  intro S G
  by_cases h : ∃ v, v ∉ S ∧ Δ < deg G v
  · rw [dif_pos h]
    refine ⟨⟨fun hh => absurd hh (Option.some_ne_none _), fun hall => ?_⟩, ?_⟩
    · obtain ⟨v, hv1, hv2⟩ := h
      exact absurd (hall v hv1) (not_le.mpr hv2)
    · intro Q F hQF
      simp only [Option.some.injEq, Prod.mk.injEq] at hQF
      obtain ⟨rfl, rfl⟩ := hQF
      exact ⟨Classical.choose h, (Classical.choose_spec h).1, (Classical.choose_spec h).2,
        rfl, rfl⟩
  · rw [dif_neg h]
    push_neg at h
    refine ⟨⟨fun _ => h, fun _ => rfl⟩, ?_⟩
    intro Q F hQF
    simp at hQF

theorem HGDegRule_run (Δ : ℕ) (hΔ : 1 ≤ Δ) (R : QueryRule V) (hR : IsDegRule Δ R) (G : Hyp V)
    (hG : ∀ E ∈ G, E.Nonempty) :
    R.Valid ∧ StopsWithin R G (Fintype.card V) ∧
    ∀ X : Finset V,
      (runN R G X (Fintype.card V)).1 ⊆ univ.filter (fun v => Δ < deg G v) ∧
      (runN R G X (Fintype.card V)).2.card ≤
        G.card + (univ.filter fun v => Δ < deg G v).card ∧
      (∀ v, v ∉ (runN R G X (Fintype.card V)).1 →
        deg (runN R G X (Fintype.card V)).2 v ≤ Δ) ∧
      (∀ E ∈ (runN R G X (Fintype.card V)).2, E.Nonempty ∧ ∃ E' ∈ G, E ⊆ E') := by
  refine ⟨?_, fun X => HGDegRule_stop Δ hΔ R hR G hG X, fun X => ?_⟩
  · unfold QueryRule.Valid
    intro S H Q F h
    obtain ⟨v, -, -, rfl, rfl⟩ := (hR S H).2 Q F h
    exact ⟨Finset.singleton_nonempty v, subset_rfl⟩
  · have hinv := HGDegRule_inv Δ hΔ R hR G hG X (Fintype.card V)
    have hstop := HGDegRule_stop Δ hΔ R hR G hG X
    have hQe := HGDegRule_Q_eq_empty Δ R hR _ _ hstop
    refine ⟨fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ v, hinv.2.2.1 v hv⟩, ?_,
      (hR _ _).1.mp hstop, hinv.1⟩
    have h4 := hinv.2.2.2.1
    rw [hQe, Finset.card_empty] at h4
    omega

end RingCSP.Sparse
