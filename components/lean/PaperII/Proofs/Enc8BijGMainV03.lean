import PaperII.Proofs.Enc8BijGMainV02

/-! `enc:bijection` (Part G), vertex part: **candidates transported along an order embedding**
`e : Fin m ↪o Fin n` (`cmap`): hosts, cut and compressed edges are mapped, masses, flags and
statuses are read at the preimage. The exterior check (E) and `F_ext` are invariant. -/

set_option linter.unusedSimpArgs false

namespace PaperII.Batch8.G.BijG.Tr

open Finset PaperII.Batch6 PaperII.Batch6.Expo

open Classical

noncomputable section

variable {m n : ℕ} (e : Fin m ↪o Fin n)

/-- The preimage of a vertex, if any. -/
def pre (z : Fin n) : Option (Fin m) := if h : ∃ a, e a = z then some h.choose else none

variable {e}

lemma pre_e (a : Fin m) : pre e (e a) = some a := by
  have h : ∃ a', e a' = e a := ⟨a, rfl⟩
  unfold pre; rw [dif_pos h]; exact congrArg some (e.injective h.choose_spec)

lemma pre_none {z : Fin n} (h : ∀ a, e a ≠ z) : pre e z = none := by
  unfold pre; rw [dif_neg]; rintro ⟨a, ha⟩; exact h a ha

variable (e)

/-- A cut record mapped. -/
def cutMap (c : CutRec m) : CutRec n := ⟨c.prio, e c.u, e c.v, e c.hu, e c.hv⟩

/-- A compressed record mapped. -/
def compMap (c : CompRec m) : CompRec n := ⟨e c.host, e c.u, e c.v, c.label⟩

lemma cutMap_inj : Function.Injective (cutMap e) := by
  intro c c' h
  simp only [cutMap, CutRec.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  cases c; cases c'
  simp only [CutRec.mk.injEq]
  exact ⟨h1, e.injective h2, e.injective h3, e.injective h4, e.injective h5⟩

lemma compMap_inj : Function.Injective (compMap e) := by
  intro c c' h
  simp only [compMap, CompRec.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  cases c; cases c'
  simp only [CompRec.mk.injEq]
  exact ⟨e.injective h1, e.injective h2, e.injective h3, h4⟩

/-- **The candidate transported along `e`.** -/
def cmap (X : Cand m) : Cand n where
  hosts := sm e X.hosts
  hmass z := ((pre e z).map X.hmass).getD 0
  exposed z := ((pre e z).map X.exposed).getD false
  cuts := X.cuts.map ⟨cutMap e, cutMap_inj e⟩
  comps := X.comps.map ⟨compMap e, compMap_inj e⟩
  status z j := ((pre e z).map fun a => X.status a j).getD .none

variable {e} (X : Cand m)

@[simp] lemma cmap_hosts : (cmap e X).hosts = sm e X.hosts := rfl
@[simp] lemma cmap_hmass (a : Fin m) : (cmap e X).hmass (e a) = X.hmass a := by
  simp [cmap, pre_e]
@[simp] lemma cmap_exposed (a : Fin m) : (cmap e X).exposed (e a) = X.exposed a := by
  simp [cmap, pre_e]
@[simp] lemma cmap_status (a : Fin m) (j : ℕ) : (cmap e X).status (e a) j = X.status a j := by
  simp [cmap, pre_e]

lemma mem_cuts_cmap {c : CutRec n} : c ∈ (cmap e X).cuts ↔ ∃ c' ∈ X.cuts, cutMap e c' = c := by
  simp [cmap]

lemma mem_comps_cmap {c : CompRec n} : c ∈ (cmap e X).comps ↔ ∃ c' ∈ X.comps, compMap e c' = c := by
  simp [cmap]

lemma card_cuts_cmap : (cmap e X).cuts.card = X.cuts.card := Finset.card_map _
lemma card_comps_cmap : (cmap e X).comps.card = X.comps.card := Finset.card_map _
lemma card_hosts_cmap : (cmap e X).hosts.card = X.hosts.card := Finset.card_map _

lemma terms_cmap : (cmap e X).terms = sm e X.terms := by
  ext z
  simp only [Cand.terms, mem_union, mem_image, mem_cuts_cmap, mem_sm']
  constructor
  · rintro (⟨c, ⟨c', hc', rfl⟩, rfl⟩ | ⟨c, ⟨c', hc', rfl⟩, rfl⟩)
    · exact ⟨c'.u, Or.inl ⟨c', hc', rfl⟩, rfl⟩
    · exact ⟨c'.v, Or.inr ⟨c', hc', rfl⟩, rfl⟩
  · rintro ⟨a, (⟨c', hc', rfl⟩ | ⟨c', hc', rfl⟩), rfl⟩
    · exact Or.inl ⟨_, ⟨c', hc', rfl⟩, rfl⟩
    · exact Or.inr ⟨_, ⟨c', hc', rfl⟩, rfl⟩

lemma quot_cmap : (cmap e X).quot = gm e X.quot := by
  ext u v
  simp only [Cand.quot, SimpleGraph.fromRel_adj, mem_cuts_cmap]
  constructor
  · rintro ⟨huv, (⟨c, ⟨c', hc', rfl⟩, rfl, rfl⟩ | ⟨c, ⟨c', hc', rfl⟩, rfl, rfl⟩)⟩
    · refine gm_adj.2 ?_
      simp only [SimpleGraph.fromRel_adj]
      exact ⟨fun h => huv (congrArg e h), Or.inl ⟨c', hc', rfl, rfl⟩⟩
    · refine gm_adj.2 ?_
      simp only [SimpleGraph.fromRel_adj]
      exact ⟨fun h => huv (by simp [cutMap, h]), Or.inr ⟨c', hc', rfl, rfl⟩⟩
  · intro h
    obtain ⟨a, c, hac, rfl, rfl⟩ := gm_adj_range h
    simp only [SimpleGraph.fromRel_adj] at hac
    refine ⟨fun h' => hac.1 (e.injective h'), ?_⟩
    rcases hac.2 with ⟨c', hc', h1, h2⟩ | ⟨c', hc', h1, h2⟩
    · exact Or.inl ⟨cutMap e c', ⟨c', hc', rfl⟩, by simp [cutMap, h1], by simp [cutMap, h2]⟩
    · exact Or.inr ⟨cutMap e c', ⟨c', hc', rfl⟩, by simp [cutMap, h1], by simp [cutMap, h2]⟩

lemma massOf_cmap (H : Finset (Fin m)) : (cmap e X).massOf (sm e H) = X.massOf H := by
  unfold Cand.massOf
  rw [Finset.sum_map]
  exact Finset.sum_congr rfl fun a _ => cmap_hmass X a

lemma E1_cmap : (cmap e X).E1 ↔ X.E1 := by
  unfold Cand.E1
  rw [cmap_hosts, quot_cmap, card_cuts_cmap, card_sm, restr_gm]
  constructor
  · rintro ⟨⟨z, hz⟩, h2, h3, h4⟩
    obtain ⟨a, ha, -⟩ := mem_sm'.1 hz
    refine ⟨⟨a, ha⟩, fun c hc => ?_, fun h hh h' hh' => ?_, h4⟩
    · have := h2 (cutMap e c) ((mem_cuts_cmap X).2 ⟨c, hc, rfl⟩)
      exact ⟨mem_sm.1 this.1, mem_sm.1 this.2⟩
    · exact reach_gm.1 (h3 _ (mem_sm.2 hh) _ (mem_sm.2 hh'))
  · rintro ⟨⟨a, ha⟩, h2, h3, h4⟩
    refine ⟨⟨e a, mem_sm.2 ha⟩, fun c hc => ?_, fun z hz z' hz' => ?_, h4⟩
    · obtain ⟨c', hc', rfl⟩ := (mem_cuts_cmap X).1 hc
      exact ⟨mem_sm.2 (h2 c' hc').1, mem_sm.2 (h2 c' hc').2⟩
    · obtain ⟨h, hh, rfl⟩ := mem_sm'.1 hz
      obtain ⟨h', hh', rfl⟩ := mem_sm'.1 hz'
      exact reach_gm.2 (h3 _ hh _ hh')

lemma comp_quot_cmap (H : Finset (Fin m)) (y : Fin m) :
    comp (cmap e X).quot (sm e H) (e y) = sm e (comp X.quot H y) := by
  rw [quot_cmap, comp_sm]

lemma centroidProp_cmap (H : Finset (Fin m)) (c : Fin m) :
    (cmap e X).CentroidProp (sm e H) (e c) ↔ X.CentroidProp H c := by
  unfold Cand.CentroidProp
  rw [mem_sm, cmap_exposed, erase_sm, massOf_cmap]
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  constructor
  · intro H' y hy
    obtain ⟨h1, h2⟩ := H' (e y) (mem_sm.2 hy)
    rw [comp_quot_cmap, massOf_cmap] at h1 h2
    refine ⟨h1, fun hq c' hc' => ?_⟩
    have := h2 hq (cutMap e c') ((mem_cuts_cmap X).2 ⟨c', hc', rfl⟩)
    simp only [cutMap, EmbeddingLike.apply_eq_iff_eq, mem_sm, OrderEmbedding.lt_iff_lt] at this
    exact this
  · intro H' z hz
    obtain ⟨y, hy, rfl⟩ := mem_sm'.1 hz
    obtain ⟨h1, h2⟩ := H' y hy
    rw [comp_quot_cmap, massOf_cmap]
    refine ⟨h1, fun hq c' hc' => ?_⟩
    obtain ⟨c'', hc'', rfl⟩ := (mem_cuts_cmap X).1 hc'
    have := h2 hq c'' hc''
    simp only [cutMap, EmbeddingLike.apply_eq_iff_eq, mem_sm, OrderEmbedding.lt_iff_lt]
    exact this

lemma centroidProp_cmap_range {H : Finset (Fin m)} {z : Fin n}
    (h : (cmap e X).CentroidProp (sm e H) z) : ∃ c ∈ H, e c = z := mem_sm'.1 h.1

lemma passes_cmap_of (Be : ℕ) {H : Finset (Fin m)} (h : X.Passes Be H) :
    (cmap e X).Passes Be (sm e H) := by
  induction h with
  | small h1 h2 =>
    rw [sm_singleton]
    exact Cand.Passes.small (by rwa [cmap_hmass]) (by rwa [cmap_exposed])
  | big h1 h2 h3 _ ih =>
    refine Cand.Passes.big (by rwa [massOf_cmap]) ((centroidProp_cmap X _ _).2 h2) ?_ ?_
    · intro z hz
      obtain ⟨c', -, rfl⟩ := centroidProp_cmap_range X hz
      exact e.le_iff_le.2 (h3 c' ((centroidProp_cmap X _ _).1 hz))
    · intro z hz
      rw [erase_sm] at hz
      obtain ⟨y, hy, rfl⟩ := mem_sm'.1 hz
      rw [erase_sm, comp_quot_cmap]
      exact ih y hy

lemma passes_cmap_inv (Be : ℕ) {K : Finset (Fin n)} (h : (cmap e X).Passes Be K) :
    ∀ H, K = sm e H → X.Passes Be H := by
  induction h with
  | @small z h1 h2 =>
    intro H hH
    have hz : z ∈ sm e H := by rw [← hH]; exact mem_singleton_self z
    obtain ⟨a, ha, rfl⟩ := mem_sm'.1 hz
    rw [← sm_singleton, sm_inj] at hH
    subst hH
    exact Cand.Passes.small (by rwa [cmap_hmass] at h1) (by rwa [cmap_exposed] at h2)
  | @big K' c h1 h2 h3 _ ih =>
    intro H hH
    subst hH
    obtain ⟨c', -, rfl⟩ := centroidProp_cmap_range X h2
    refine Cand.Passes.big (by rwa [massOf_cmap] at h1) ((centroidProp_cmap X _ _).1 h2) ?_ ?_
    · intro c'' hc''
      exact e.le_iff_le.1 (h3 _ ((centroidProp_cmap X _ _).2 hc''))
    · intro y hy
      have := ih (e y) (by rw [erase_sm]; exact mem_sm.2 hy) (comp X.quot (H.erase c') y)
        (by rw [erase_sm, comp_quot_cmap])
      exact this

lemma E2_cmap (Be : ℕ) : (cmap e X).E2 Be ↔ X.E2 Be := by
  unfold Cand.E2
  rw [cmap_hosts]
  exact ⟨fun h => passes_cmap_inv X Be h _ rfl, passes_cmap_of X Be⟩

lemma extEdge_cmap {u v : Fin m} {l : Prio} : (cmap e X).ExtEdge (e u) (e v) l ↔ X.ExtEdge u v l := by
  unfold Cand.ExtEdge
  simp only [mem_comps_cmap, mem_cuts_cmap]
  constructor
  · rintro (⟨c, ⟨c', hc', rfl⟩, h1, h2, h3⟩ | ⟨c, ⟨c', hc', rfl⟩, h1, h2, h3⟩)
    · exact Or.inl ⟨c', hc', e.injective h1, e.injective h2, h3⟩
    · exact Or.inr ⟨c', hc', e.injective h1, e.injective h2, h3⟩
  · rintro (⟨c', hc', h1, h2, h3⟩ | ⟨c', hc', h1, h2, h3⟩)
    · exact Or.inl ⟨_, ⟨c', hc', rfl⟩, by simp [compMap, h1], by simp [compMap, h2], h3⟩
    · exact Or.inr ⟨_, ⟨c', hc', rfl⟩, by simp [cutMap, h1], by simp [cutMap, h2], h3⟩

lemma extEdge_cmap_range {u v : Fin n} {l : Prio} (h : (cmap e X).ExtEdge u v l) :
    ∃ a c, e a = u ∧ e c = v := by
  unfold Cand.ExtEdge at h
  simp only [mem_comps_cmap, mem_cuts_cmap] at h
  rcases h with ⟨c, ⟨c', -, rfl⟩, h1, h2, -⟩ | ⟨c, ⟨c', -, rfl⟩, h1, h2, -⟩
  · exact ⟨c'.u, c'.v, h1, h2⟩
  · exact ⟨c'.u, c'.v, h1, h2⟩

lemma labAbove_cmap (θ : Cutoff) : labAbove (cmap e X).ExtEdge θ = gm e (labAbove X.ExtEdge θ) := by
  ext u v
  simp only [labAbove, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨huv, h⟩
    have hr : ∃ a c, e a = u ∧ e c = v := by
      rcases h with ⟨l, hl, -⟩ | ⟨l, hl, -⟩
      · exact extEdge_cmap_range X hl
      · obtain ⟨a, c, h1, h2⟩ := extEdge_cmap_range X hl; exact ⟨c, a, h2, h1⟩
    obtain ⟨a, c, rfl, rfl⟩ := hr
    refine gm_adj.2 ?_
    simp only [SimpleGraph.fromRel_adj]
    refine ⟨fun h' => huv (congrArg e h'), ?_⟩
    rcases h with ⟨l, hl, ha⟩ | ⟨l, hl, ha⟩
    · exact Or.inl ⟨l, (extEdge_cmap X).1 hl, ha⟩
    · exact Or.inr ⟨l, (extEdge_cmap X).1 hl, ha⟩
  · intro h
    obtain ⟨a, c, hac, rfl, rfl⟩ := gm_adj_range h
    simp only [SimpleGraph.fromRel_adj] at hac
    refine ⟨fun h' => hac.1 (e.injective h'), ?_⟩
    rcases hac.2 with ⟨l, hl, ha⟩ | ⟨l, hl, ha⟩
    · exact Or.inl ⟨l, (extEdge_cmap X).2 hl, ha⟩
    · exact Or.inr ⟨l, (extEdge_cmap X).2 hl, ha⟩

lemma gcomp_gm (G : SimpleGraph (Fin m)) (a : Fin m) : gcomp (gm e G) (e a) = sm e (gcomp G a) := by
  ext z
  simp only [gcomp, mem_filter, mem_univ, true_and, mem_sm']
  constructor
  · intro h
    obtain ⟨c, rfl⟩ := reach_gm_range h
    exact ⟨c, reach_gm.1 h, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    exact reach_gm.2 hc

lemma inter_sm (A B : Finset (Fin m)) : sm e A ∩ sm e B = sm e (A ∩ B) := by
  rw [sm, sm, sm, Finset.map_inter]

lemma combine_sm (A : Finset (Fin m)) (st : Fin n → Status) :
    combine (sm e A) st = combine A (fun a => st (e a)) := by
  unfold combine
  congr 1 <;> simp only [decide_eq_decide] <;> simp [mem_sm']

lemma E3_cmap (D : ℕ) : (cmap e X).E3 D ↔ X.E3 D := by
  unfold Cand.E3 Cand.extGt
  simp only [labAbove_cmap, terms_cmap]
  constructor
  · intro h j hj v
    have := h j hj (e v)
    rw [gcomp_gm, inter_sm, combine_sm] at this
    simpa only [cmap_status] using this
  · intro h j hj z
    by_cases hz : ∃ a, e a = z
    · obtain ⟨a, rfl⟩ := hz
      rw [gcomp_gm, inter_sm, combine_sm]
      simpa only [cmap_status] using h j hj a
    · -- an isolated vertex outside the image: no terminal
      have hg : gcomp (gm e (labAbove X.ExtEdge (.inf j))) z = {z} := by
        ext w
        simp only [gcomp, mem_filter, mem_univ, true_and, mem_singleton]
        constructor
        · intro hw
          by_contra hne
          obtain ⟨p⟩ := hw
          cases p with
          | nil => exact hne rfl
          | cons ha _ =>
            obtain ⟨a, c, -, ha', -⟩ := gm_adj_range ha
            exact hz ⟨a, ha'⟩
        · rintro rfl; exact SimpleGraph.Reachable.refl _
      rw [hg]
      have : {z} ∩ sm e X.terms = ∅ := by
        rw [Finset.singleton_inter_of_notMem]
        intro hm; obtain ⟨a, -, ha⟩ := mem_sm'.1 hm; exact hz ⟨a, ha⟩
      rw [this]
      simp [combine, Status.ofFlags]

lemma E_cmap (Be D : ℕ) : (cmap e X).E Be D ↔ X.E Be D := by
  unfold Cand.E
  rw [E1_cmap, E2_cmap, E3_cmap]

lemma Fext_cmap (D : ℕ) : (cmap e X).Fext D = X.Fext D := by
  unfold Cand.Fext Cand.extGt
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [labAbove_cmap, terms_cmap]
  have hinj : Function.Injective (fun Y : Finset (Fin m) => sm e Y) := fun Y Y' h => sm_inj.1 h
  have hset : ((sm e X.terms).image (gcomp (gm e (labAbove X.ExtEdge (.inf j))))).filter
      (fun Y => ∀ t ∈ Y ∩ sm e X.terms, (cmap e X).status t j = .none) =
      ((X.terms.image (gcomp (labAbove X.ExtEdge (.inf j)))).filter
        (fun Y => ∀ t ∈ Y ∩ X.terms, X.status t j = .none)).image (fun Y => sm e Y) := by
    ext Y
    simp only [mem_filter, mem_image, mem_sm']
    constructor
    · rintro ⟨⟨z, ⟨a, ha, rfl⟩, rfl⟩, hP⟩
      refine ⟨_, ⟨⟨a, ha, rfl⟩, fun t ht => ?_⟩, (gcomp_gm _ a).symm⟩
      have := hP (e t) (by rw [gcomp_gm, inter_sm]; exact mem_sm.2 ht)
      rwa [cmap_status] at this
    · rintro ⟨Y', ⟨⟨a, ha, rfl⟩, hP⟩, rfl⟩
      refine ⟨⟨e a, ⟨a, ha, rfl⟩, gcomp_gm _ a⟩, fun t ht => ?_⟩
      rw [inter_sm] at ht
      obtain ⟨t', ht', rfl⟩ := mem_sm'.1 ht
      rw [cmap_status]; exact hP t' ht'
  rw [hset, Finset.card_image_of_injective _ hinj]

end

end PaperII.Batch8.G.BijG.Tr

#print axioms PaperII.Batch8.G.BijG.Tr.E_cmap
#print axioms PaperII.Batch8.G.BijG.Tr.Fext_cmap
