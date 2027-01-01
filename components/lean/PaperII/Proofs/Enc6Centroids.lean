/-
Proof of `enc:centroids` (Paper II, Appendix A): `EncCentroidsM`. Does not depend on `TandonHyp`.
Also general facts on restricted graphs and components (`Expo.restr`, `Expo.comp`) for later use.
-/
import PaperII.Spec.Batch6

namespace PaperII.Batch6.CentroidsProof

open PaperII.Batch6 Expo

open Classical

variable {n : ℕ}

/-! ### Restricted graphs and components -/

lemma restr_adj (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (u v : Fin n) :
    (restr G S).Adj u v ↔ G.Adj u v ∧ u ∈ S ∧ v ∈ S := by
  unfold restr
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · exact ⟨h.1.symm, h.2.2, h.2.1⟩
  · intro h; exact ⟨h.1.ne, Or.inl h⟩

lemma restr_mono (G : SimpleGraph (Fin n)) {S S' : Finset (Fin n)} (h : S ⊆ S') :
    restr G S ≤ restr G S' := by
  intro u v huv
  rw [restr_adj] at huv ⊢
  exact ⟨huv.1, h huv.2.1, h huv.2.2⟩

lemma restr_le (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : restr G S ≤ G := by
  intro u v huv; exact ((restr_adj G S u v).mp huv).1

lemma reach_mem (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) {a b : Fin n}
    (h : (restr G S).Reachable a b) (ha : a ∈ S) : b ∈ S := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact ha
  | cons hadj _ ih => exact ih ((restr_adj G S _ _).mp hadj).2.2

lemma mem_comp (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (y z : Fin n) :
    z ∈ comp G S y ↔ y ∈ S ∧ (restr G S).Reachable y z := by
  unfold comp
  split_ifs with hy
  · simp only [Finset.mem_filter, hy, true_and]
    exact ⟨fun h => h.2, fun h => ⟨reach_mem G S h hy, h⟩⟩
  · simp [hy]

lemma comp_subset (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (y : Fin n) : comp G S y ⊆ S := by
  intro z hz
  rw [mem_comp] at hz
  exact reach_mem G S hz.2 hz.1

lemma self_mem_comp (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) {y : Fin n} (hy : y ∈ S) :
    y ∈ comp G S y := (mem_comp G S y y).mpr ⟨hy, SimpleGraph.Reachable.refl _⟩

lemma comp_eq_of_mem (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) {y z : Fin n}
    (h : z ∈ comp G S y) : comp G S z = comp G S y := by
  rw [mem_comp] at h
  have hz := reach_mem G S h.2 h.1
  ext w
  rw [mem_comp, mem_comp]
  constructor
  · rintro ⟨_, hw⟩; exact ⟨h.1, h.2.trans hw⟩
  · rintro ⟨_, hw⟩; exact ⟨hz, h.2.symm.trans hw⟩

lemma comp_disj (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) {y y' : Fin n}
    (h : comp G S y ≠ comp G S y') : Disjoint (comp G S y) (comp G S y') := by
  rw [Finset.disjoint_left]
  intro z hz hz'
  exact h ((comp_eq_of_mem G S hz).symm.trans (comp_eq_of_mem G S hz'))

lemma reach_in_comp_aux (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (a : Fin n) {u b : Fin n}
    (p : (restr G S).Walk u b) : u ∈ comp G S a → (restr G (comp G S a)).Reachable u b := by
  induction p with
  | nil => intro _; exact SimpleGraph.Reachable.refl _
  | @cons u v w hadj p' ih =>
    intro hu
    have hv : v ∈ comp G S a := by
      rw [mem_comp] at hu ⊢
      exact ⟨hu.1, hu.2.trans hadj.reachable⟩
    have := ih hv
    refine SimpleGraph.Reachable.trans ?_ this
    apply SimpleGraph.Adj.reachable
    rw [restr_adj]
    exact ⟨((restr_adj G S u v).mp hadj).1, hu, hv⟩

lemma reach_in_comp (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) {a b : Fin n} (ha : a ∈ S)
    (h : (restr G S).Reachable a b) : (restr G (comp G S a)).Reachable a b := by
  obtain ⟨p⟩ := h
  exact reach_in_comp_aux G S a p (self_mem_comp G S ha)

/-- Leaving a vertex: a walk of `T[S]` from `c` to `y ≠ c` gives a neighbour `c'` of `c` in
`S \ {c}` joined to `y` in `T[S] - c`. -/
lemma exit_lemma (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (c : Fin n) {a y : Fin n}
    (p : (restr G S).Walk a y) (hy : y ≠ c) :
    (∃ c', G.Adj c c' ∧ c' ∈ S.erase c ∧ (restr G (S.erase c)).Reachable c' y) ∨
      (a ≠ c ∧ (restr G (S.erase c)).Reachable a y) := by
  induction p with
  | nil => exact Or.inr ⟨hy, SimpleGraph.Reachable.refl _⟩
  | @cons a b y' hadj p' ih =>
    rcases ih hy with h | ⟨hb, hR⟩
    · exact Or.inl h
    · have hab := (restr_adj G S a b).mp hadj
      by_cases ha : a = c
      · subst ha
        exact Or.inl ⟨b, hab.1, Finset.mem_erase.mpr ⟨hb, hab.2.2⟩, hR⟩
      · refine Or.inr ⟨ha, SimpleGraph.Reachable.trans ?_ hR⟩
        apply SimpleGraph.Adj.reachable
        rw [restr_adj]
        exact ⟨hab.1, Finset.mem_erase.mpr ⟨ha, hab.2.1⟩, Finset.mem_erase.mpr ⟨hb, hab.2.2⟩⟩

/-- Removing two adjacent vertices of a tree: the side of `c` (in `T[S] - c'`) and the side of
`c'` (in `T[S] - c`) are disjoint. -/
lemma bridge_disj (T : SimpleGraph (Fin n)) (hT : T.IsAcyclic) (S : Finset (Fin n)) {c c' : Fin n}
    (hadj : T.Adj c c') : Disjoint (comp T (S.erase c') c) (comp T (S.erase c) c') := by
  rw [Finset.disjoint_left]
  intro w h1 h2
  rw [mem_comp] at h1 h2
  have hle : ∀ v, restr T (S.erase v) ≤ T.deleteEdges {s(c, c')} ∨ True := fun _ => Or.inr trivial
  clear hle
  have hle1 : restr T (S.erase c') ≤ T.deleteEdges {s(c, c')} := by
    intro u v huv
    rw [restr_adj] at huv
    rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
    refine ⟨huv.1, fun he => ?_⟩
    rcases Sym2.eq_iff.mp he with ⟨_, rfl⟩ | ⟨rfl, _⟩
    · exact (Finset.mem_erase.mp huv.2.2).1 rfl
    · exact (Finset.mem_erase.mp huv.2.1).1 rfl
  have hle2 : restr T (S.erase c) ≤ T.deleteEdges {s(c, c')} := by
    intro u v huv
    rw [restr_adj] at huv
    rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
    refine ⟨huv.1, fun he => ?_⟩
    rcases Sym2.eq_iff.mp he with ⟨rfl, _⟩ | ⟨_, rfl⟩
    · exact (Finset.mem_erase.mp huv.2.1).1 rfl
    · exact (Finset.mem_erase.mp huv.2.2).1 rfl
  have hbr := SimpleGraph.isAcyclic_iff_forall_isBridge.mp hT (show s(c, c') ∈ T.edgeSet from hadj)
  rw [SimpleGraph.isBridge_iff] at hbr
  exact hbr ((h1.2.mono hle1).trans (h2.2.mono hle2).symm)

/-! ### Masses -/

variable (F : Frame n)

lemma massOf_mono {A B : Finset (Fin n)} (h : A ⊆ B) : F.massOf A ≤ F.massOf B :=
  Finset.sum_le_sum_of_subset h

lemma massOf_sdiff {A B : Finset (Fin n)} (h : A ⊆ B) :
    F.massOf (B \ A) + F.massOf A = F.massOf B := Finset.sum_sdiff h

lemma massOf_insert {A : Finset (Fin n)} {a : Fin n} (h : a ∉ A) :
    F.massOf (insert a A) = F.mass a + F.massOf A := Finset.sum_insert h

lemma massOf_erase {A : Finset (Fin n)} {a : Fin n} (h : a ∈ A) :
    F.massOf (A.erase a) + F.mass a = F.massOf A := Finset.sum_erase_add _ _ h

/-! ### The tree lemmas -/

variable (T : SimpleGraph (Fin n))

/-- A vertex `w` of `S` outside the component `Y` of `T[S] - c` containing `c'` is joined to `c`
in `T[S] - c'`. -/
lemma lout {S : Finset (Fin n)} (hS : IsSubtree T S) {c c' w : Fin n} (hc : c ∈ S)
    (hc' : c' ∈ S.erase c) (hw : w ∈ S) (hwY : w ∉ comp T (S.erase c) c') :
    w ∈ comp T (S.erase c') c := by
  have hcS' : c ∈ S.erase c' := Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp hc').1 h.symm, hc⟩
  by_cases hwc : w = c
  · subst hwc; exact self_mem_comp _ _ hcS'
  obtain ⟨p⟩ := hS.2 c hc w hw
  rcases exit_lemma T S c p hwc with ⟨c'', hadj, hc'', hR⟩ | ⟨h, _⟩
  · -- `c''` lies in the component of `w`, which is not `Y`
    have hmem : w ∈ comp T (S.erase c) c'' := (mem_comp _ _ _ _).mpr ⟨hc'', hR⟩
    have hne : comp T (S.erase c) c'' ≠ comp T (S.erase c) c' := by
      intro he; rw [he] at hmem; exact hwY hmem
    have hdisj := comp_disj T (S.erase c) hne
    have hc'Y : c' ∈ comp T (S.erase c) c' := self_mem_comp _ _ hc'
    have hsub : comp T (S.erase c) c'' ⊆ S.erase c' := by
      intro v hv
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_of_mem_erase (comp_subset _ _ _ hv)⟩
      rintro rfl
      exact Finset.disjoint_left.mp hdisj hv hc'Y
    have hc''S : c'' ∈ S.erase c' := hsub (self_mem_comp _ _ hc'')
    have h1 : (restr T (S.erase c')).Reachable c c'' := by
      apply SimpleGraph.Adj.reachable
      rw [restr_adj]; exact ⟨hadj, hcS', hc''S⟩
    have h2 : (restr T (S.erase c')).Reachable c'' w :=
      (reach_in_comp T (S.erase c) hc'' hR).mono (restr_mono T hsub)
    exact (mem_comp _ _ _ _).mpr ⟨hcS', h1.trans h2⟩
  · exact absurd rfl h

/-- For a neighbour `c'` of `c` in the component `Y` of `T[S] - c`, every component of `T[S] - c'`
not containing `c` lies in `Y \ {c'}`. -/
lemma other_comp_sub {S : Finset (Fin n)} (hS : IsSubtree T S) {c c' z : Fin n} (hc : c ∈ S)
    (hc' : c' ∈ S.erase c) (hz : z ∈ S.erase c')
    (hzc : z ∉ comp T (S.erase c') c) :
    comp T (S.erase c') z ⊆ (comp T (S.erase c) c').erase c' := by
  intro w hw
  have hwS := comp_subset _ _ _ hw
  refine Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hwS).1, ?_⟩
  by_contra hwY
  have := lout T hS hc hc' (Finset.mem_of_mem_erase hwS) hwY
  apply hzc
  rw [← comp_eq_of_mem T _ this, comp_eq_of_mem T _ hw]
  exact self_mem_comp _ _ hz

/-- The side of `c` in `T[S] - c'` misses the component `Y` of `T[S] - c` containing the neighbour
`c'`, so its mass is at most `m(S) - m(Y)`. -/
lemma side_mass (hT : T.IsAcyclic) {S : Finset (Fin n)} {c c' : Fin n} (hadj : T.Adj c c') :
    F.massOf (comp T (S.erase c') c) + F.massOf (comp T (S.erase c) c') ≤ F.massOf S := by
  have hd := bridge_disj T hT S hadj
  unfold Frame.massOf
  rw [← Finset.sum_union hd]
  apply massOf_mono
  intro v hv
  rcases Finset.mem_union.mp hv with h | h
  · exact Finset.mem_of_mem_erase (comp_subset _ _ _ h)
  · exact Finset.mem_of_mem_erase (comp_subset _ _ _ h)

/-! ### The statement -/

theorem encCentroidsM : EncCentroidsM := by
  intro n F T hT hpos S hS
  have hac : T.IsAcyclic := hT.isAcyclic
  refine ⟨?_, ?_⟩
  · -- existence: a vertex minimising the largest component mass
    let f : Fin n → ℕ := fun c => (S.erase c).sup fun y => F.massOf (comp T (S.erase c) y)
    obtain ⟨c, hcS, hmin⟩ := S.exists_min_image f hS.1
    refine ⟨c, hcS, ?_⟩
    intro y hy
    by_contra hlt
    push Not at hlt
    obtain ⟨p⟩ := hS.2 c hcS y (Finset.mem_of_mem_erase hy)
    rcases exit_lemma T S c p (Finset.ne_of_mem_erase hy) with ⟨c', hadj, hc', hR⟩ | ⟨h, _⟩
    · have hc'Y : c' ∈ comp T (S.erase c) y := (mem_comp _ _ _ _).mpr ⟨hy, hR.symm⟩
      have hYeq : comp T (S.erase c) c' = comp T (S.erase c) y := comp_eq_of_mem _ _ hc'Y
      have hfc : F.massOf (comp T (S.erase c) y) ≤ f c :=
        Finset.le_sup (f := fun y => F.massOf (comp T (S.erase c) y)) hy
      have hlt' : f c' < F.massOf (comp T (S.erase c) y) := by
        apply (Finset.sup_lt_iff (by show 0 < _; omega)).mpr
        intro z hz
        by_cases hzc : z ∈ comp T (S.erase c') c
        · rw [comp_eq_of_mem _ _ hzc]
          have := side_mass F T hac (S := S) hadj
          rw [hYeq] at this
          omega
        · have hsub := other_comp_sub T hS hcS hc' hz hzc
          rw [hYeq] at hsub
          have h1 := massOf_mono F hsub
          have h2 := massOf_erase F hc'Y
          have h3 := hpos c'
          omega
      have := hmin c' (Finset.mem_of_mem_erase hc')
      omega
    · exact absurd rfl h
  · intro c hc
    refine ⟨fun c' => ⟨?_, ?_⟩, ?_⟩
    · intro hc'
      by_cases hcc : c' = c
      · exact Or.inl hcc
      right
      have hc'S : c' ∈ S.erase c := Finset.mem_erase.mpr ⟨hcc, hc'.1⟩
      have hcS' : c ∈ S.erase c' := Finset.mem_erase.mpr ⟨fun h => hcc h.symm, hc.1⟩
      have hYS : comp T (S.erase c) c' ⊆ S := (comp_subset _ _ _).trans (Finset.erase_subset _ _)
      have hSY : S \ comp T (S.erase c) c' ⊆ comp T (S.erase c') c := by
        intro w hw
        rw [Finset.mem_sdiff] at hw
        exact lout T hS hc.1 hc'S hw.1 hw.2
      have hZ := hc'.2 c hcS'
      have hY := hc.2 c' hc'S
      have hm1 := massOf_sdiff F hYS
      have hm2 := massOf_mono F hSY
      have hY2 : 2 * F.massOf (comp T (S.erase c) c') = F.massOf S := by omega
      refine ⟨c', hc'S, hY2, self_mem_comp _ _ hc'S, ?_⟩
      obtain ⟨p⟩ := hS.2 c hc.1 c' hc'.1
      rcases exit_lemma T S c p hcc with ⟨c'', hadj, hc'', hR⟩ | ⟨h, _⟩
      · by_cases h'' : c'' = c'
        · rw [← h'']; exact hadj
        exfalso
        have hc''Y : c'' ∈ comp T (S.erase c) c' := (mem_comp _ _ _ _).mpr ⟨hc'S, hR.symm⟩
        have hc''Z : c'' ∈ comp T (S.erase c') c := by
          refine (mem_comp _ _ _ _).mpr ⟨hcS', SimpleGraph.Adj.reachable ?_⟩
          rw [restr_adj]
          exact ⟨hadj, hcS', Finset.mem_erase.mpr ⟨h'', Finset.mem_of_mem_erase hc''⟩⟩
        have hins : insert c'' (S \ comp T (S.erase c) c') ⊆ comp T (S.erase c') c := Finset.insert_subset hc''Z hSY
        have hnot : c'' ∉ S \ comp T (S.erase c) c' := fun h => (Finset.mem_sdiff.mp h).2 hc''Y
        have hm3 := massOf_mono F hins
        rw [massOf_insert F hnot] at hm3
        have := hpos c''
        omega
      · exact absurd rfl h
    · rintro (rfl | ⟨y, hy, hY2, hc'Y, hadj⟩)
      · exact hc
      · have hYeq : comp T (S.erase c) c' = comp T (S.erase c) y := comp_eq_of_mem _ _ hc'Y
        have hc'S : c' ∈ S.erase c := comp_subset _ _ _ hc'Y
        refine ⟨Finset.mem_of_mem_erase hc'S, ?_⟩
        intro z hz
        by_cases hzc : z ∈ comp T (S.erase c') c
        · rw [comp_eq_of_mem _ _ hzc]
          have := side_mass F T hac (S := S) hadj
          rw [hYeq] at this
          omega
        · have hsub := other_comp_sub T hS hc.1 hc'S hz hzc
          rw [hYeq] at hsub
          have h1 := massOf_mono F hsub
          have h2 := massOf_erase F hc'Y
          omega
    · intro y hy y' hy' h1 h2
      by_contra hne
      have hd := comp_disj T (S.erase c) hne
      have hsub : comp T (S.erase c) y ∪ comp T (S.erase c) y' ⊆ S.erase c :=
        Finset.union_subset (comp_subset _ _ _) (comp_subset _ _ _)
      have hm := massOf_mono F hsub
      unfold Frame.massOf at hm
      rw [Finset.sum_union hd] at hm
      have he := massOf_erase F hc.1
      have := hpos c
      unfold Frame.massOf at he h1 h2
      omega

end PaperII.Batch6.CentroidsProof

#print axioms PaperII.Batch6.CentroidsProof.encCentroidsM
