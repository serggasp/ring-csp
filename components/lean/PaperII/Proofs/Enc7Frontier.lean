import PaperII.Spec.Batch7

/-! A frontier of a subtree of a graph of maximum degree `3` has at most `4^{ℓ_0}` elements. -/

namespace PaperII.Batch7.Proofs

open PaperII.Batch6 PaperII.Batch6.Expo PaperII.Batch6.Asm

open Classical

lemma mem_of_reach_set {V : Type*} (G : SimpleGraph V) (S : Set V)
    (h : ∀ a b, G.Adj a b → (a ∈ S ↔ b ∈ S)) {u v : V}
    (hr : G.Reachable u v) : (u ∈ S ↔ v ∈ S) := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => rfl
  | cons hadj _ ih => exact (h _ _ hadj).trans ih

variable {n : ℕ} (F : Frame n) (T : SimpleGraph (Fin n))

lemma restr_adj {S : Finset (Fin n)} {u v : Fin n} :
    (restr T S).Adj u v ↔ T.Adj u v ∧ u ∈ S ∧ v ∈ S := by
  unfold restr
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, h | ⟨h1, h2, h3⟩⟩
    · exact h
    · exact ⟨h1.symm, h3, h2⟩
  · rintro h; exact ⟨h.1.ne, Or.inl h⟩

lemma mem_comp {S : Finset (Fin n)} {y z : Fin n} :
    z ∈ comp T S y ↔ y ∈ S ∧ z ∈ S ∧ (restr T S).Reachable y z := by
  unfold comp
  split_ifs with h
  · simp [h]
  · simp [h]

lemma comp_eq_of_mem {S : Finset (Fin n)} {y w : Fin n} (h : w ∈ comp T S y) :
    comp T S w = comp T S y := by
  rw [mem_comp] at h
  ext z
  rw [mem_comp, mem_comp]
  constructor
  · rintro ⟨_, hz, hr⟩; exact ⟨h.1, hz, h.2.2.trans hr⟩
  · rintro ⟨_, hz, hr⟩; exact ⟨h.2.1, hz, h.2.2.symm.trans hr⟩

lemma reach_in_comp {S : Finset (Fin n)} {y u : Fin n} (hy : y ∈ S)
    (h : (restr T S).Reachable y u) : (restr T (comp T S y)).Reachable y u := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h ⊢
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail hyw hwu ih =>
    refine ih.tail ?_
    rw [restr_adj] at hwu ⊢
    have hw : (restr T S).Reachable y _ := (SimpleGraph.reachable_iff_reflTransGen _ _).2 hyw
    refine ⟨hwu.1, ?_, ?_⟩
    · rw [mem_comp]; exact ⟨hy, hwu.2.1, hw⟩
    · rw [mem_comp]
      exact ⟨hy, hwu.2.2, hw.trans (SimpleGraph.Adj.reachable (by rw [restr_adj]; exact hwu))⟩

lemma subtree_comp {S : Finset (Fin n)} {y : Fin n} (hy : y ∈ S) : IsSubtree T (comp T S y) := by
  refine ⟨⟨y, by rw [mem_comp]; exact ⟨hy, hy, SimpleGraph.Reachable.refl _⟩⟩, fun u hu v hv => ?_⟩
  rw [mem_comp] at hu hv
  exact (reach_in_comp T hy hu.2.2).symm.trans (reach_in_comp T hy hv.2.2)

lemma subtree_single (c : Fin n) : IsSubtree T {c} :=
  ⟨⟨c, Finset.mem_singleton_self _⟩, fun u hu v hv => by
    rw [Finset.mem_singleton] at hu hv; subst hu; subst hv; rfl⟩

lemma decNode_subtree {S Y : Finset (Fin n)} {d : ℕ} (hS : IsSubtree T S)
    (h : DecNode F T S Y d) : IsSubtree T Y := by
  induction h with
  | root => exact hS
  | leaf _ _ _ _ => exact subtree_single T _
  | sub _ _ _ hy _ => exact subtree_comp T hy

lemma lc_unique {S : Finset (Fin n)} {c c' : Fin n} (h : IsLC F T S c) (h' : IsLC F T S c') :
    c = c' := le_antisymm (h.2 c' h'.1) (h'.2 c h.1)

/-- Every component of `T[Y] - c` contains a neighbour of `c`. -/
lemma comp_has_nbr {Y : Finset (Fin n)} (hY : IsSubtree T Y) {c y : Fin n} (hc : c ∈ Y)
    (hy : y ∈ Y.erase c) : ∃ w ∈ comp T (Y.erase c) y, T.Adj c w := by
  by_contra hno
  simp only [not_exists, not_and] at hno
  set K := comp T (Y.erase c) y
  have hyK : y ∈ K := by rw [mem_comp]; exact ⟨hy, hy, SimpleGraph.Reachable.refl _⟩
  have closed : ∀ a b, (restr T Y).Adj a b → (a ∈ (K : Set (Fin n)) ↔ b ∈ (K : Set (Fin n))) := by
    have one : ∀ a b, (restr T Y).Adj a b → a ∈ K → b ∈ K := by
      intro a b hab ha
      rw [restr_adj] at hab
      have haK := ha
      rw [mem_comp] at ha
      by_cases hbc : b = c
      · subst hbc; exact absurd hab.1.symm (hno a haK)
      · have hb : b ∈ Y.erase c := Finset.mem_erase.2 ⟨hbc, hab.2.2⟩
        rw [mem_comp]
        exact ⟨hy, hb, ha.2.2.trans (SimpleGraph.Adj.reachable (by
          rw [restr_adj]; exact ⟨hab.1, ha.2.1, hb⟩))⟩
    intro a b hab
    exact ⟨one a b hab, one b a hab.symm⟩
  have hreach := hY.2 y (Finset.mem_of_mem_erase hy) c hc
  have hcK : c ∈ K := by
    have := (mem_of_reach_set (restr T Y) (K : Set (Fin n)) closed hreach).1 hyK
    exact this
  rw [mem_comp] at hcK
  exact (Finset.notMem_erase c Y) hcK.2.1

/-- The children of a node of a decomposition tree (itself for a leaf). -/
noncomputable def ch (Y : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  if h : 2 ≤ Y.card ∧ ∃ c, IsLC F T Y c then
    insert {h.2.choose} ((Y.erase h.2.choose).image (comp T (Y.erase h.2.choose)))
  else {Y}

lemma ch_card {Y : Finset (Fin n)} (hY : IsSubtree T Y)
    (hdeg : ∀ v, (Finset.univ.filter (T.Adj v)).card ≤ 3) : (ch F T Y).card ≤ 4 := by
  unfold ch
  split_ifs with h
  · set c := h.2.choose
    have hc : c ∈ Y := h.2.choose_spec.1.1
    refine (Finset.card_insert_le _ _).trans ?_
    suffices hs : ((Y.erase c).image (comp T (Y.erase c))).card ≤ 3 by omega
    let f : Finset (Fin n) → Fin n := fun K => if hK : ∃ w ∈ K, T.Adj c w then hK.choose else c
    refine le_trans (Finset.card_le_card_of_injOn f (t := Finset.univ.filter (T.Adj c))
      ?_ ?_) (hdeg c)
    · intro K hK
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hK
      obtain ⟨y, hy, rfl⟩ := hK
      have hex := comp_has_nbr T hY hc hy
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq, f, dif_pos hex]
      exact hex.choose_spec.2
    · intro K hK K' hK' hff
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hK hK'
      obtain ⟨y, hy, rfl⟩ := hK
      obtain ⟨y', hy', rfl⟩ := hK'
      have hex := comp_has_nbr T hY hc hy
      have hex' := comp_has_nbr T hY hc hy'
      simp only [f, dif_pos hex, dif_pos hex'] at hff
      have h1 := hex.choose_spec.1
      have h2 := hex'.choose_spec.1
      rw [hff] at h1
      rw [← comp_eq_of_mem T h1, comp_eq_of_mem T h2]
  · simp

variable (S : Finset (Fin n))

/-- The nodes at depth `d` and the leaves above. -/
noncomputable def Mset (d : ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.filter fun Y => DecNode F T S Y d ∨ ∃ d' < d, DecNode F T S Y d' ∧ Y.card = 1

lemma decNode_zero {Y : Finset (Fin n)} (h : DecNode F T S Y 0) : Y = S := by
  cases h; rfl

lemma ch_self {Y : Finset (Fin n)} (h : Y.card = 1) : Y ∈ ch F T Y := by
  unfold ch; rw [dif_neg (by omega)]; exact Finset.mem_singleton_self _

lemma Mset_succ (d : ℕ) : Mset F T S (d + 1) ⊆ (Mset F T S d).biUnion (ch F T) := by
  intro Y hY
  simp only [Mset, Finset.mem_filter, Finset.mem_univ, true_and] at hY
  simp only [Finset.mem_biUnion, Mset, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases hY with h | ⟨d', hd', h, h1⟩
  · cases h with
    | leaf hS' h2 hlc =>
      rename_i S' c
      refine ⟨S', Or.inl hS', ?_⟩
      unfold ch
      have hh : 2 ≤ S'.card ∧ ∃ c, IsLC F T S' c := ⟨h2, c, hlc⟩
      rw [dif_pos hh, lc_unique F T hh.2.choose_spec hlc]
      exact Finset.mem_insert_self _ _
    | sub hS' h2 hlc hy =>
      rename_i S' c y
      refine ⟨S', Or.inl hS', ?_⟩
      unfold ch
      have hh : 2 ≤ S'.card ∧ ∃ c, IsLC F T S' c := ⟨h2, c, hlc⟩
      rw [dif_pos hh, lc_unique F T hh.2.choose_spec hlc]
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hy)
  · refine ⟨Y, ?_, ch_self F T h1⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hd' with hlt | rfl
    · exact Or.inr ⟨d', hlt, h, h1⟩
    · exact Or.inl h

lemma Mset_card (hS : IsSubtree T S) (hdeg : ∀ v, (Finset.univ.filter (T.Adj v)).card ≤ 3)
    (d : ℕ) : (Mset F T S d).card ≤ 4 ^ d := by
  induction d with
  | zero =>
    refine (Finset.card_le_card (t := {S}) ?_).trans (by simp)
    intro Y hY
    simp only [Mset, Finset.mem_filter, Finset.mem_univ, true_and, not_lt_zero',
      false_and, exists_false, or_false] at hY
    rw [decNode_zero F T S hY]; exact Finset.mem_singleton_self _
  | succ d ih =>
    refine (Finset.card_le_card (Mset_succ F T S d)).trans ?_
    refine Finset.card_biUnion_le.trans ?_
    have : ∀ Y ∈ Mset F T S d, (ch F T Y).card ≤ 4 := by
      intro Y hY
      simp only [Mset, Finset.mem_filter, Finset.mem_univ, true_and] at hY
      rcases hY with h | ⟨_, _, h, _⟩
      · exact ch_card F T (decNode_subtree F T hS h) hdeg
      · exact ch_card F T (decNode_subtree F T hS h) hdeg
    refine (Finset.sum_le_sum this).trans ?_
    rw [Finset.sum_const, smul_eq_mul, pow_succ]
    nlinarith

/-- **A frontier has at most `4^{ℓ_0}` elements** (proof of `enc:assembly-fixed`), for a subtree
of a graph of maximum degree `3`. -/
theorem fr_ncard (ℓ0 : ℕ) (hS : IsSubtree T S)
    (hdeg : ∀ v, (Finset.univ.filter (T.Adj v)).card ≤ 3) : (Fr F T ℓ0 S).ncard ≤ 4 ^ ℓ0 := by
  have : Fr F T ℓ0 S = ↑(Mset F T S ℓ0) := by
    ext Y; simp [Fr, Mset]
  rw [this, Set.ncard_coe_finset]
  exact Mset_card F T S hS hdeg ℓ0

end PaperII.Batch7.Proofs

#print axioms PaperII.Batch7.Proofs.fr_ncard
