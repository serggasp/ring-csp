/-
Basic facts on the exposure of a tree (Paper II, Appendix A, `enc:def-exposure`), used for
`enc:exposure` and `enc:assembly-fixed`: least centroids, recursion sets are subtrees, recursion
sets are laminar, the pieces partition the vertices, and edge counts of subtrees.
Does not depend on `TandonHyp`.
-/
import PaperII.Proofs.Enc6Centroids

namespace PaperII.Batch6.ExpoBase

open PaperII.Batch6 Expo CentroidsProof

open Classical

variable {n : ℕ} (F : Frame n) (T : SimpleGraph (Fin n))

/-- The hypotheses used for the structure of the exposure: a tree with positive masses. -/
structure H0 : Prop where
  tree : T.IsTree
  pos : ∀ v, 0 < F.mass v

lemma restr_univ (G : SimpleGraph (Fin n)) : restr G Finset.univ = G := by
  ext u v; rw [restr_adj]; simp

lemma univ_subtree (hT : T.Connected) : IsSubtree T (Finset.univ : Finset (Fin n)) := by
  refine ⟨⟨hT.nonempty.some, Finset.mem_univ _⟩, fun u _ v _ => ?_⟩
  rw [restr_univ]; exact hT.preconnected u v

lemma lc_exists (h : H0 F T) {S : Finset (Fin n)} (hS : IsSubtree T S) : ∃ c, IsLC F T S c := by
  obtain ⟨c0, hc0⟩ := (encCentroidsM n F T h.tree h.pos S hS).1
  let C := Finset.univ.filter (IsCentroid F T S)
  have hne : C.Nonempty := ⟨c0, by simp [C, hc0]⟩
  refine ⟨C.min' hne, ?_, ?_⟩
  · have := C.min'_mem hne; simpa [C] using this
  · intro c' hc'; exact C.min'_le c' (by simp [C, hc'])

lemma lc_unique {S : Finset (Fin n)} {c c' : Fin n} (h1 : IsLC F T S c) (h2 : IsLC F T S c') :
    c = c' :=
  le_antisymm (h1.2 c' h2.1) (h2.2 c h1.1)

lemma lc_mem {S : Finset (Fin n)} {c : Fin n} (h : IsLC F T S c) : c ∈ S := h.1.1

lemma lc_singleton (v : Fin n) : IsLC F T {v} v := by
  refine ⟨⟨Finset.mem_singleton_self v, fun y hy => ?_⟩, fun c' hc' => ?_⟩
  · simp at hy
  · rw [Finset.mem_singleton.mp hc'.1]

lemma singleton_subtree (v : Fin n) : IsSubtree T {v} := by
  refine ⟨⟨v, Finset.mem_singleton_self v⟩, fun a ha b hb => ?_⟩
  rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]

lemma comp_subtree {S : Finset (Fin n)} {y : Fin n} (hy : y ∈ S) : IsSubtree T (comp T S y) := by
  refine ⟨⟨y, self_mem_comp T S hy⟩, fun u hu v hv => ?_⟩
  have hu' := (mem_comp T S y u).mp hu
  have hv' := (mem_comp T S y v).mp hv
  exact (reach_in_comp T S hy hu'.2).symm.trans (reach_in_comp T S hy hv'.2)

lemma child_sub {S : Finset (Fin n)} {c y : Fin n} : comp T (S.erase c) y ⊆ S :=
  (comp_subset _ _ _).trans (Finset.erase_subset _ _)

lemma not_mem_child {S : Finset (Fin n)} {c y : Fin n} : c ∉ comp T (S.erase c) y := fun h => by
  have := comp_subset _ _ _ h; simp at this

lemma child_nonempty {S : Finset (Fin n)} {c y : Fin n} (hy : y ∈ S.erase c) :
    (comp T (S.erase c) y).Nonempty := ⟨y, self_mem_comp _ _ hy⟩

lemma child_ssub {S : Finset (Fin n)} {c y : Fin n} (hc : c ∈ S) : comp T (S.erase c) y ⊂ S :=
  Finset.ssubset_iff_subset_ne.mpr ⟨child_sub T, fun he => not_mem_child T (he ▸ hc)⟩

/-- A subtree inside `S'` lies in the component of each of its vertices. -/
lemma subtree_sub_comp {A S' : Finset (Fin n)} (hA : IsSubtree T A) (hAS : A ⊆ S') {a : Fin n}
    (ha : a ∈ A) : A ⊆ comp T S' a := by
  intro x hx
  exact (mem_comp T S' a x).mpr ⟨hAS ha, (hA.2 a ha x hx).mono (restr_mono T hAS)⟩

lemma sub_or_disj {A S' : Finset (Fin n)} (hA : IsSubtree T A) (hAS : A ⊆ S') (y : Fin n) :
    A ⊆ comp T S' y ∨ Disjoint A (comp T S' y) := by
  obtain ⟨a, ha⟩ := hA.1
  have hAa := subtree_sub_comp T hA hAS ha
  by_cases hay : a ∈ comp T S' y
  · left; rw [← comp_eq_of_mem T S' hay]; exact hAa
  · right
    rw [Finset.disjoint_left]
    intro x hx hxy
    apply hay
    have e1 := comp_eq_of_mem T S' hxy
    have e2 := comp_eq_of_mem T S' (hAa hx)
    rw [← e1, e2]
    exact self_mem_comp T S' (hAS ha)

/-- Components of a least centroid have at most half the mass. -/
lemma lc_half {S : Finset (Fin n)} {c y : Fin n} (hc : IsLC F T S c) (hy : y ∈ S.erase c) :
    2 * F.massOf (comp T (S.erase c) y) ≤ F.massOf S := hc.1.2 y hy

/-! ### Recursion sets -/

variable {F T}

lemma recSet_subtree (h : H0 F T) {Be : ℕ} {S : Finset (Fin n)} (hS : RecSet F T Be S) :
    IsSubtree T S := by
  induction hS with
  | root => exact univ_subtree T h.tree.1
  | sub _ _ _ hy _ => exact comp_subtree T hy

lemma recSet_nonempty (h : H0 F T) {Be : ℕ} {S : Finset (Fin n)} (hS : RecSet F T Be S) :
    S.Nonempty := (recSet_subtree h hS).1

variable (F T)

/-- Strict nesting of recursion sets: the larger set is not small and its least centroid is not
in the smaller one. -/
def Strict (Be : ℕ) (A B : Finset (Fin n)) : Prop :=
  A ⊂ B → Be < F.massOf B ∧ ∀ c, IsLC F T B c → c ∉ A

/-- Laminarity. -/
def Lam (Be : ℕ) (A B : Finset (Fin n)) : Prop :=
  (A ⊆ B ∨ B ⊆ A ∨ Disjoint A B) ∧ Strict F T Be A B ∧ Strict F T Be B A

variable {F T}

lemma strict_vac {Be : ℕ} {A B : Finset (Fin n)} (h : A ⊆ B) : Strict F T Be B A :=
  fun hlt => absurd h (Finset.ssubset_def.mp hlt).2

lemma strict_disj {Be : ℕ} {A B : Finset (Fin n)} (hA : A.Nonempty) (hd : Disjoint A B) :
    Strict F T Be A B := by
  intro hlt
  obtain ⟨a, ha⟩ := hA
  exact absurd (hlt.1 ha) (Finset.disjoint_left.mp hd ha)

lemma lam_disj {Be : ℕ} {A B : Finset (Fin n)} (hA : A.Nonempty) (hB : B.Nonempty)
    (hd : Disjoint A B) : Lam F T Be A B :=
  ⟨Or.inr (Or.inr hd), strict_disj hA hd, strict_disj hB hd.symm⟩

lemma lam_sub {Be : ℕ} {A B : Finset (Fin n)} (h : A ⊆ B) (hs : Strict F T Be A B) :
    Lam F T Be A B := ⟨Or.inl h, hs, strict_vac h⟩

lemma lam_symm {Be : ℕ} {A B : Finset (Fin n)} (h : Lam F T Be A B) : Lam F T Be B A := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, h3, h2⟩
  rcases h1 with h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr h.symm)

lemma strict_child_of {Be : ℕ} {SB X : Finset (Fin n)} {cB yB : Fin n} (hcB : IsLC F T SB cB)
    (hmB : Be < F.massOf SB) (hX : SB ⊆ X) (hS : Strict F T Be SB X) :
    Strict F T Be (comp T (SB.erase cB) yB) X := by
  intro _
  rcases hX.eq_or_ssubset with he | hlt
  · subst he; exact ⟨hmB, fun c hc => (lc_unique F T hc hcB) ▸ not_mem_child T⟩
  · obtain ⟨h1, h2⟩ := hS hlt; exact ⟨h1, fun c hc hm => h2 c hc (child_sub T hm)⟩

/-- Two components of the same set: equal or disjoint, hence laminar. -/
lemma lam_same {Be : ℕ} {S : Finset (Fin n)} {c y y' : Fin n} (hy : y ∈ S.erase c)
    (hy' : y' ∈ S.erase c) : Lam F T Be (comp T (S.erase c) y) (comp T (S.erase c) y') := by
  by_cases he : comp T (S.erase c) y = comp T (S.erase c) y'
  · rw [he]; exact lam_sub subset_rfl (fun hlt => absurd hlt (lt_irrefl _))
  · exact lam_disj (child_nonempty T hy) (child_nonempty T hy') (comp_disj T _ he)

/-- **Laminarity of recursion sets.** -/
theorem lam (h : H0 F T) {Be : ℕ} {A : Finset (Fin n)} (hA : RecSet F T Be A) :
    ∀ {B}, RecSet F T Be B → Lam F T Be A B := by
  induction hA with
  | root =>
    intro B hB
    induction hB with
    | root => exact lam_sub subset_rfl (fun hlt => absurd hlt (lt_irrefl _))
    | @sub SB cB yB hSB hmB hcB hyB ih =>
      exact lam_symm (lam_sub (Finset.subset_univ _)
        (strict_child_of hcB hmB (Finset.subset_univ _) ih.2.2))
  | @sub SA cA yA hSA hmA hcA hyA ihA =>
    intro B hB
    induction hB with
    | root =>
      exact lam_sub (Finset.subset_univ _)
        (strict_child_of hcA hmA (Finset.subset_univ _) (ihA RecSet.root).2.1)
    | @sub SB cB yB hSB hmB hcB hyB ihB =>
      have LSS := ihA hSB
      have hAne := child_nonempty T hyA
      have hBne := child_nonempty T hyB
      rcases LSS.1 with hss | hss | hd
      · rcases hss.eq_or_ssubset with he | hlt
        · subst he
          have := lc_unique F T hcA hcB; subst this
          exact lam_same hyA hyB
        · obtain ⟨_, hc⟩ := LSS.2.1 hlt
          have hcB' := hc cB hcB
          have hSAsub : SA ⊆ SB.erase cB := fun x hx =>
            Finset.mem_erase.mpr ⟨fun hxe => hcB' (hxe ▸ hx), hlt.1 hx⟩
          rcases sub_or_disj T (recSet_subtree h hSA) hSAsub yB with h1 | h1
          · have hAB : comp T (SA.erase cA) yA ⊆ comp T (SB.erase cB) yB := (child_sub T).trans h1
            exact lam_sub hAB (strict_child_of hcA hmA h1
              (ihA (RecSet.sub hSB hmB hcB hyB)).2.1)
          · exact lam_disj hAne hBne (Finset.disjoint_of_subset_left (child_sub T) h1)
      · rcases hss.eq_or_ssubset with he | hlt
        · subst he
          have := lc_unique F T hcA hcB; subst this
          exact lam_same hyA hyB
        · obtain ⟨_, hc⟩ := LSS.2.2 hlt
          have hcA' := hc cA hcA
          have hSBsub : SB ⊆ SA.erase cA := fun x hx =>
            Finset.mem_erase.mpr ⟨fun hxe => hcA' (hxe ▸ hx), hlt.1 hx⟩
          rcases sub_or_disj T (recSet_subtree h hSB) hSBsub yA with h1 | h1
          · have hBA : comp T (SB.erase cB) yB ⊆ comp T (SA.erase cA) yA := (child_sub T).trans h1
            exact lam_symm (lam_sub hBA (strict_child_of hcB hmB h1 ihB.2.2))
          · exact lam_disj hAne hBne (Finset.disjoint_of_subset_right (child_sub T) h1.symm)
      · exact lam_disj hAne hBne
          (Finset.disjoint_of_subset_left (child_sub T) (Finset.disjoint_of_subset_right (child_sub T) hd))

/-! ### Pieces -/

lemma piece_subtree (h : H0 F T) {Be : ℕ} {P : Finset (Fin n)} (hP : IsPiece F T Be P) :
    IsSubtree T P := by
  rcases hP with hP | ⟨S, c, _, _, _, rfl⟩
  · exact recSet_subtree h hP.1
  · exact singleton_subtree T c

lemma piece_nonempty (h : H0 F T) {Be : ℕ} {P : Finset (Fin n)} (hP : IsPiece F T Be P) :
    P.Nonempty := (piece_subtree h hP).1

lemma exists_piece (h : H0 F T) (Be : ℕ) (v : Fin n) : ∃ P, IsPiece F T Be P ∧ v ∈ P := by
  let C := (Finset.univ : Finset (Finset (Fin n))).filter fun S => RecSet F T Be S ∧ v ∈ S
  have hne : C.Nonempty := ⟨Finset.univ, by simp [C, RecSet.root]⟩
  obtain ⟨S, hS, hmin⟩ := C.exists_min_image Finset.card hne
  simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hS hmin
  by_cases hm : F.massOf S ≤ Be
  · exact ⟨S, Or.inl ⟨hS.1, hm⟩, hS.2⟩
  push Not at hm
  obtain ⟨c, hc⟩ := lc_exists F T h (recSet_subtree h hS.1)
  by_cases hvc : v = c
  · exact ⟨{c}, Or.inr ⟨S, c, hS.1, hm, hc, rfl⟩, by simp [hvc]⟩
  · have hv : v ∈ S.erase c := Finset.mem_erase.mpr ⟨hvc, hS.2⟩
    have hR := RecSet.sub hS.1 hm hc hv
    have := hmin _ ⟨hR, self_mem_comp T _ hv⟩
    have := Finset.card_lt_card (child_ssub T (y := v) (lc_mem F T hc))
    omega

lemma exposed_not_small (h : H0 F T) {Be : ℕ} {P : Finset (Fin n)} (hE : ExposedPiece F T Be P) :
    ¬ SmallPiece F T Be P := by
  rintro ⟨hR, hm⟩
  obtain ⟨S, c, hS, hmS, hc, rfl⟩ := hE
  obtain ⟨h1, h2, h3⟩ := lam h hR hS
  have hcS := lc_mem F T hc
  rcases h1 with h1 | h1 | h1
  · rcases h1.eq_or_ssubset with he | hlt
    · rw [he] at hm; omega
    · exact (h2 hlt).2 c hc (Finset.mem_singleton_self c)
  · rcases h1.eq_or_ssubset with he | hlt
    · rw [he] at hmS; omega
    · have := (h3 hlt).1; omega
  · exact Finset.disjoint_left.mp h1 (Finset.mem_singleton_self c) hcS

lemma piece_unique (h : H0 F T) {Be : ℕ} {P Q : Finset (Fin n)} {v : Fin n}
    (hP : IsPiece F T Be P) (hQ : IsPiece F T Be Q) (hvP : v ∈ P) (hvQ : v ∈ Q) : P = Q := by
  -- small and exposed
  have key : ∀ {P Q : Finset (Fin n)}, SmallPiece F T Be P → ExposedPiece F T Be Q → v ∈ P →
      v ∈ Q → False := by
    intro P Q hP hQ hvP hvQ
    obtain ⟨S, c, hS, hmS, hc, rfl⟩ := hQ
    rw [Finset.mem_singleton.mp hvQ] at hvP
    obtain ⟨h1, h2, h3⟩ := lam h hP.1 hS
    rcases h1 with h1 | h1 | h1
    · rcases h1.eq_or_ssubset with he | hlt
      · have := hP.2; rw [he] at this; omega
      · exact (h2 hlt).2 c hc hvP
    · rcases h1.eq_or_ssubset with he | hlt
      · have := hP.2; rw [← he] at this; omega
      · have := (h3 hlt).1; have := hP.2; omega
    · exact Finset.disjoint_left.mp h1 hvP (lc_mem F T hc)
  rcases hP with hP | hP <;> rcases hQ with hQ | hQ
  · obtain ⟨h1, h2, h3⟩ := lam h hP.1 hQ.1
    rcases h1 with h1 | h1 | h1
    · rcases h1.eq_or_ssubset with he | hlt
      · exact he
      · have := (h2 hlt).1; have := hQ.2; omega
    · rcases h1.eq_or_ssubset with he | hlt
      · exact he.symm
      · have := (h3 hlt).1; have := hP.2; omega
    · exact absurd hvQ (Finset.disjoint_left.mp h1 hvP)
  · exact (key hP hQ hvP hvQ).elim
  · exact (key hQ hP hvQ hvP).elim
  · obtain ⟨_, c, _, _, _, rfl⟩ := hP
    obtain ⟨_, c', _, _, _, rfl⟩ := hQ
    rw [Finset.mem_singleton.mp hvP] at hvQ
    rw [Finset.mem_singleton.mp hvQ]

lemma pieceOf_spec (h : H0 F T) (Be : ℕ) (v : Fin n) :
    IsPiece F T Be (pieceOf F T Be v) ∧ v ∈ pieceOf F T Be v := by
  have hex := exists_piece h Be v
  unfold pieceOf
  rw [dif_pos hex]
  exact hex.choose_spec

lemma pieceOf_eq (h : H0 F T) {Be : ℕ} {P : Finset (Fin n)} {v : Fin n} (hP : IsPiece F T Be P)
    (hv : v ∈ P) : pieceOf F T Be v = P :=
  piece_unique h (pieceOf_spec h Be v).1 hP (pieceOf_spec h Be v).2 hv

lemma pieceOf_eq_iff (h : H0 F T) {Be : ℕ} {u v : Fin n} :
    pieceOf F T Be u = pieceOf F T Be v ↔ u ∈ pieceOf F T Be v :=
  ⟨fun he => he ▸ (pieceOf_spec h Be u).2,
    fun hu => pieceOf_eq h (pieceOf_spec h Be v).1 hu⟩

lemma piece_lc (h : H0 F T) {Be : ℕ} {P : Finset (Fin n)} (hP : IsPiece F T Be P) :
    ∃ c, IsLC F T P c := lc_exists F T h (piece_subtree h hP)

lemma hostOf_spec (h : H0 F T) (Be : ℕ) (v : Fin n) :
    IsLC F T (pieceOf F T Be v) (hostOf F T Be v) := by
  have hex := piece_lc h (pieceOf_spec h Be v).1
  unfold hostOf
  rw [dif_pos hex]
  exact hex.choose_spec

lemma hostOf_eq (h : H0 F T) {Be : ℕ} {P : Finset (Fin n)} {v c : Fin n} (hP : IsPiece F T Be P)
    (hv : v ∈ P) (hc : IsLC F T P c) : hostOf F T Be v = c := by
  have := hostOf_spec h Be v
  rw [pieceOf_eq h hP hv] at this
  exact lc_unique F T this hc

lemma isHost_iff (h : H0 F T) {Be : ℕ} {c : Fin n} :
    (∃ P, IsHost F T Be P c) ↔ hostOf F T Be c = c := by
  constructor
  · rintro ⟨P, hP, hc⟩
    exact hostOf_eq h hP (lc_mem F T hc) hc
  · intro he
    refine ⟨pieceOf F T Be c, (pieceOf_spec h Be c).1, ?_⟩
    have := hostOf_spec h Be c; rwa [he] at this

/-! ### Edge counts -/

/-- The edges of `G` inside `S`, as pairs `u < v`. -/
noncomputable def ePairs (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  (S ×ˢ S).filter fun p => p.1 < p.2 ∧ G.Adj p.1 p.2

/-- The edges of a graph on a linearly ordered finite type, counted as pairs `u < v`. -/
lemma card_edgeFinset_eq {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
    [Fintype (↥G.edgeSet)] :
    G.edgeFinset.card = ((Finset.univ : Finset (V × V)).filter fun p => p.1 < p.2 ∧ G.Adj p.1 p.2).card := by
  symm
  refine Finset.card_bij (fun p _ => s(p.1, p.2)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simpa using hp.2
  · intro p hp q hq he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exfalso; rw [h1, h2] at hp; exact lt_asymm hp.1 hq.1
  · intro e he
    induction e using Sym2.ind with
    | _ x y =>
      have hxy : G.Adj x y := by simpa using he
      rcases lt_or_gt_of_ne hxy.ne with hlt | hlt
      · exact ⟨(x, y), by simp [hlt, hxy], rfl⟩
      · exact ⟨(y, x), by simp [hlt, hxy.symm], Sym2.eq_swap⟩

/-- A subtree of an acyclic graph has one edge fewer than vertices. -/
lemma ePairs_card (hT : T.IsAcyclic) {S : Finset (Fin n)} (hS : IsSubtree T S) :
    (ePairs T S).card + 1 = S.card := by
  let G' := T.induce (S : Set (Fin n))
  have hreach : ∀ (u v : Fin n) (p : (restr T S).Walk u v) (hu : u ∈ S) (hv : v ∈ S),
      G'.Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
    intro u v p
    induction p with
    | nil => intro hu hv; exact SimpleGraph.Reachable.refl _
    | @cons a b c hab p ih =>
      intro ha hc
      have hab' := (restr_adj T S a b).mp hab
      refine SimpleGraph.Reachable.trans ?_ (ih hab'.2.2 hc)
      apply SimpleGraph.Adj.reachable
      simpa [G'] using hab'.1
  have htree : G'.IsTree := by
    obtain ⟨a, ha⟩ := hS.1
    have : Nonempty (↥(S : Set (Fin n))) := ⟨⟨a, ha⟩⟩
    refine ⟨SimpleGraph.Connected.mk fun ⟨u, hu⟩ ⟨v, hv⟩ => ?_, hT.induce _⟩
    obtain ⟨p⟩ := hS.2 u hu v hv
    exact hreach u v p hu hv
  have h1 := htree.card_edgeFinset
  rw [card_edgeFinset_eq G'] at h1
  have hcardS : Fintype.card (↥(S : Set (Fin n))) = S.card := by simp
  rw [hcardS] at h1
  rw [← h1]
  congr 1
  refine Finset.card_bij (fun p hp => (⟨p.1, (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1⟩,
    ⟨p.2, (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2⟩)) ?_ ?_ ?_
  · intro p hp
    simp only [ePairs, Finset.mem_filter] at hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hp.2.1, by simpa [G'] using hp.2.2⟩
  · intro p hp q hq he
    simp only [Prod.mk.injEq, Subtype.mk.injEq] at he
    exact Prod.ext he.1 he.2
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    refine ⟨(q.1.1, q.2.1), ?_, rfl⟩
    simp only [ePairs, Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨q.1.2, q.2.2⟩, hq.1, by simpa [G'] using hq.2⟩

lemma ePairs_univ_card (G : SimpleGraph (Fin n)) [Fintype (↥G.edgeSet)] :
    (ePairs G Finset.univ).card = G.edgeFinset.card := by
  rw [card_edgeFinset_eq G]; simp [ePairs]

/-- Counting edges across a partition into subtrees: the edges of a tree between distinct parts
are one fewer than the parts. -/
lemma cross_card (hT : T.IsTree) (Ps : Finset (Finset (Fin n)))
    (hdisj : ∀ P ∈ Ps, ∀ Q ∈ Ps, P ≠ Q → Disjoint P Q) (hcov : ∀ v, ∃ P ∈ Ps, v ∈ P)
    (hsub : ∀ P ∈ Ps, IsSubtree T P) :
    ((ePairs T Finset.univ).filter fun p => ∀ P ∈ Ps, ¬ (p.1 ∈ P ∧ p.2 ∈ P)).card + 1 = Ps.card := by
  have hall := ePairs_card hT.isAcyclic (univ_subtree T hT.1)
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := ePairs T Finset.univ) (fun p => ∀ P ∈ Ps, ¬ (p.1 ∈ P ∧ p.2 ∈ P))
  have hin : (ePairs T Finset.univ).filter (fun p => ¬ ∀ P ∈ Ps, ¬ (p.1 ∈ P ∧ p.2 ∈ P)) =
      Ps.biUnion (ePairs T) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_biUnion, ePairs, Finset.mem_product,
      Finset.mem_univ, true_and, not_forall, not_not]
    constructor
    · rintro ⟨hp, P, hP, h1, h2⟩; exact ⟨P, hP, ⟨h1, h2⟩, hp⟩
    · rintro ⟨P, hP, ⟨h1, h2⟩, hp⟩; exact ⟨hp, P, hP, h1, h2⟩
  have hbu : (Ps.biUnion (ePairs T)).card = ∑ P ∈ Ps, (ePairs T P).card := by
    apply Finset.card_biUnion
    intro P hP Q hQ hPQ
    show Disjoint (ePairs T P) (ePairs T Q)
    rw [Finset.disjoint_left]
    intro p hp hq
    simp only [ePairs, Finset.mem_filter, Finset.mem_product] at hp hq
    exact Finset.disjoint_left.mp (hdisj P hP Q hQ hPQ) hp.1.1 hq.1.1
  have hsum : ∑ P ∈ Ps, ((ePairs T P).card + 1) = ∑ P ∈ Ps, P.card :=
    Finset.sum_congr rfl fun P hP => ePairs_card hT.isAcyclic (hsub P hP)
  have hcovc : ∑ P ∈ Ps, P.card = (Finset.univ : Finset (Fin n)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]; exact hcov v
    · intro P hP Q hQ hPQ; exact hdisj P hP Q hQ hPQ
  rw [Finset.sum_add_distrib] at hsum
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at hsum
  rw [hin, hbu] at hsplit
  have hne : Ps.Nonempty := by
    obtain ⟨v⟩ := hT.1.nonempty
    obtain ⟨P, hP, _⟩ := hcov v
    exact ⟨P, hP⟩
  have := hne.card_pos
  omega

end PaperII.Batch6.ExpoBase
