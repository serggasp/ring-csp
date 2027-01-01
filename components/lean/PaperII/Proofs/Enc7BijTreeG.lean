import PaperII.Proofs.Enc6ExpoSteiner

/-! `enc:bijection-fixed`, `TreeAll`: the compressed tree of a piece with a terminal (its vertices
`compVerts`, an edge for every compressed edge) is a tree: it is connected (split a path of `T` at
the vertices of the compressed tree), every vertex has at most as many compressed edges as edges
of the least subtree containing the terminals (`compEdge_second_inj`), and the degrees there sum to
twice one fewer than the number of vertices of the compressed tree. -/

namespace PaperII.Batch7.Proofs.Bij.CT

open PaperII.Batch6 Expo CentroidsProof ExpoBase Exposure6 ExpoSteiner SimpleGraph

open Classical

variable {n : ℕ} {F : Frame n} {T : SimpleGraph (Fin n)} {Be : ℕ}

variable (F T Be) in
/-- The compressed tree of `P` as a graph. -/
def Gcv (P : Finset (Fin n)) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun a b => ∃ ℓ, CompEdge F T Be P a b ℓ

lemma gcv_adj {P : Finset (Fin n)} {a b : Fin n} :
    (Gcv F T Be P).Adj a b ↔ ∃ ℓ, CompEdge F T Be P a b ℓ := by
  unfold Gcv
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, ⟨ℓ, h⟩ | ⟨ℓ, h⟩⟩
    · exact ⟨ℓ, h⟩
    · exact ⟨ℓ, compEdge_symm h⟩
  · rintro ⟨ℓ, h⟩
    exact ⟨compEdge_ne h, Or.inl ⟨ℓ, h⟩⟩

lemma min?_some {α : Type*} [LinearOrder α] {l : List α} (h : l ≠ []) : ∃ a, l.min? = some a := by
  cases l with
  | nil => exact absurd rfl h
  | cons a l => exact ⟨_, List.min?_cons⟩

/-- **Connectivity**: vertices of the compressed tree joined by a path of `T[P]` are joined in the
compressed tree. -/
lemma conn {P : Finset (Fin n)} :
    ∀ (m : ℕ) (a b : Fin n) (p : (restr T P).Walk a b), p.length = m → p.IsPath →
      a ∈ compVerts F T Be P → b ∈ compVerts F T Be P →
      (restr (Gcv F T Be P) (compVerts F T Be P)).Reachable a b := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro a b p hm hp ha hb
    by_cases hz : ∃ z ∈ p.support, z ≠ a ∧ z ≠ b ∧ z ∈ compVerts F T Be P
    · obtain ⟨z, hzs, hza, hzb, hzc⟩ := hz
      have hspec := p.take_spec hzs
      have hl : (p.takeUntil z hzs).length + (p.dropUntil z hzs).length = m := by
        rw [← hm]
        conv_rhs => rw [← hspec]
        rw [Walk.length_append]
      have h1 : 0 < (p.takeUntil z hzs).length := by
        rcases Nat.eq_zero_or_pos (p.takeUntil z hzs).length with h0 | h0
        · exact absurd (Walk.eq_of_length_eq_zero h0) (Ne.symm hza)
        · exact h0
      have h2 : 0 < (p.dropUntil z hzs).length := by
        rcases Nat.eq_zero_or_pos (p.dropUntil z hzs).length with h0 | h0
        · exact absurd (Walk.eq_of_length_eq_zero h0) hzb
        · exact h0
      exact (ih _ (by omega) a z _ rfl (hp.takeUntil hzs) ha hzc).trans
        (ih _ (by omega) z b _ rfl (hp.dropUntil hzs) hzc hb)
    · push Not at hz
      by_cases hab : a = b
      · subst hab; exact Reachable.refl _
      · have hlen : 0 < p.length := by
          rcases Nat.eq_zero_or_pos p.length with h0 | h0
          · exact absurd (Walk.eq_of_length_eq_zero h0) hab
          · exact h0
        have hne : p.edges.map F.prio ≠ [] := by
          intro h
          rw [List.map_eq_nil_iff] at h
          rw [← Walk.length_edges, h] at hlen
          simp at hlen
        obtain ⟨ℓ, hℓ⟩ := min?_some hne
        refine Adj.reachable ((restr_adj _ _ _ _).2 ⟨gcv_adj.2 ⟨ℓ, ha, hb, p, hp, hlen,
          fun z hzs h1 h2 hzc => hz z hzs h1 h2 hzc, hℓ⟩, ha, hb⟩)

/-- A connected vertex set has at least one edge fewer than vertices. -/
lemma ePairs_ge {G : SimpleGraph (Fin n)} {S : Finset (Fin n)} (hS : IsSubtree G S) :
    S.card ≤ (ePairs G S).card + 1 := by
  let G' := G.induce (S : Set (Fin n))
  have hreach : ∀ (u v : Fin n) (p : (restr G S).Walk u v) (hu : u ∈ S) (hv : v ∈ S),
      G'.Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
    intro u v p
    induction p with
    | nil => intro hu hv; exact SimpleGraph.Reachable.refl _
    | @cons a b c hab p ih =>
      intro ha hc
      have hab' := (restr_adj G S a b).mp hab
      refine SimpleGraph.Reachable.trans ?_ (ih hab'.2.2 hc)
      apply SimpleGraph.Adj.reachable
      simpa [G'] using hab'.1
  have hconn : G'.Connected := by
    obtain ⟨a, ha⟩ := hS.1
    have : Nonempty (↥(S : Set (Fin n))) := ⟨⟨a, ha⟩⟩
    refine SimpleGraph.Connected.mk fun ⟨u, hu⟩ ⟨v, hv⟩ => ?_
    obtain ⟨p⟩ := hS.2 u hu v hv
    exact hreach u v p hu hv
  have h1 := hconn.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card,
    card_edgeFinset_eq G'] at h1
  have hcardS : Fintype.card (↥(S : Set (Fin n))) = S.card := by simp
  rw [hcardS] at h1
  refine h1.trans (Nat.add_le_add_right (le_of_eq ?_) 1)
  refine Finset.card_bij (fun q _ => (q.1.1, q.2.1)) ?_ ?_ ?_
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    simp only [ePairs, Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨q.1.2, q.2.2⟩, hq.1, by simpa [G'] using hq.2⟩
  · intro q hq q' hq' he
    simp only [Prod.mk.injEq] at he
    exact Prod.ext (Subtype.ext he.1) (Subtype.ext he.2)
  · intro p hp
    simp only [ePairs, Finset.mem_filter, Finset.mem_product] at hp
    refine ⟨(⟨p.1, hp.1.1⟩, ⟨p.2, hp.1.2⟩), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hp.2.1, by simpa [G'] using hp.2.2⟩

/-- The first vertex after `u` on the path of a compressed edge `u v`. -/
noncomputable def fstV (P : Finset (Fin n)) (u v : Fin n) : Fin n :=
  if h : ∃ p : (restr T P).Walk u v, p.IsPath ∧ 0 < p.length ∧
      ∀ z ∈ p.support, z ≠ u → z ≠ v → z ∉ compVerts F T Be P then h.choose.getVert 1 else u

variable (hh : H0 F T) (hdeg : ∀ v, (Finset.univ.filter (T.Adj v)).card ≤ 3)
include hh hdeg

/-- A vertex of the compressed tree has at most as many compressed edges as edges in the least
subtree containing the terminals. -/
lemma deg_le {P : Finset (Fin n)} (hP : IsPiece F T Be P) {u : Fin n}
    (hu : u ∈ compVerts F T Be P) :
    ((compVerts F T Be P).filter ((Gcv F T Be P).Adj u)).card ≤
      degIn (T := T) (steiner F T Be P) u := by
  unfold degIn
  have key : ∀ v ∈ (compVerts F T Be P).filter ((Gcv F T Be P).Adj u),
      ∃ h : ∃ p : (restr T P).Walk u v, p.IsPath ∧ 0 < p.length ∧
        ∀ z ∈ p.support, z ≠ u → z ≠ v → z ∉ compVerts F T Be P,
      fstV (F := F) (T := T) (Be := Be) P u v = h.choose.getVert 1 ∧ v ∈ compVerts F T Be P := by
    intro v hv
    obtain ⟨hvc, hadj⟩ := Finset.mem_filter.1 hv
    obtain ⟨ℓ, -, -, p, hp, hlen, hin, -⟩ := gcv_adj.1 hadj
    have h : ∃ p : (restr T P).Walk u v, p.IsPath ∧ 0 < p.length ∧
        ∀ z ∈ p.support, z ≠ u → z ≠ v → z ∉ compVerts F T Be P := ⟨p, hp, hlen, hin⟩
    exact ⟨h, by unfold fstV; rw [dif_pos h], hvc⟩
  refine Finset.card_le_card_of_injOn (fstV (F := F) (T := T) (Be := Be) P u) ?_ ?_
  · intro v hv
    obtain ⟨h, he, hvc⟩ := key v (Finset.mem_coe.1 hv)
    obtain ⟨hq, hlen, -⟩ := h.choose_spec
    rw [Finset.mem_coe, he, Finset.mem_filter]
    refine ⟨steiner_conv hh hP (compVerts_sub_steiner P hu) (compVerts_sub_steiner P hvc)
      h.choose hq _ (Walk.getVert_mem_support _ _), ?_⟩
    have := h.choose.adj_getVert_succ (i := 0) hlen
    rw [Walk.getVert_zero] at this
    exact ((restr_adj _ _ _ _).mp this).1
  · intro v hv v' hv' hvv
    obtain ⟨h, he, hvc⟩ := key v (Finset.mem_coe.1 hv)
    obtain ⟨h', he', hvc'⟩ := key v' (Finset.mem_coe.1 hv')
    obtain ⟨hq, hlen, hin⟩ := h.choose_spec
    obtain ⟨hq', hlen', hin'⟩ := h'.choose_spec
    have h1 : h.choose.getVert 1 = h'.choose.getVert 1 := by rw [← he, ← he']; exact hvv
    rcases le_total h.choose.length h'.choose.length with hle | hle
    · exact compEdge_second_inj hh hdeg hP hu hvc hvc' _ hq hlen hin _ hq' hlen' hin' h1 hle
    · exact (compEdge_second_inj hh hdeg hP hu hvc' hvc _ hq' hlen' hin' _ hq hlen hin h1.symm
        hle).symm

/-- The degrees in the least subtree, summed over the compressed tree. -/
lemma sum_deg_cv {P : Finset (Fin n)} (hP : IsPiece F T Be P)
    (hne : (terminalsOf F T Be P).Nonempty) :
    ∑ u ∈ compVerts F T Be P, degIn (T := T) (steiner F T Be P) u + 2 =
      2 * (compVerts F T Be P).card := by
  set S := steiner F T Be P
  set cv := compVerts F T Be P
  have hcvS : cv ⊆ S := compVerts_sub_steiner P
  have hE : (ePairs T S).card + 1 = S.card := ePairs_card hh.tree.isAcyclic (steiner_subtree hh hP hne)
  have hsum := sum_degIn (T := T) S
  rw [← Finset.sum_sdiff hcvS] at hsum
  have h2 : ∀ v ∈ S \ cv, degIn (T := T) S v = 2 := by
    intro v hv
    obtain ⟨hvS, hvc⟩ := Finset.mem_sdiff.1 hv
    have hvt : v ∉ terminalsOf F T Be P := fun ht => hvc (Finset.mem_union_left _ ht)
    have hge : 2 ≤ degIn (T := T) S v := degIn_two hh hvS hvt
    have hle : degIn (T := T) S v ≤ 3 :=
      (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))).trans (hdeg v)
    have hne3 : degIn (T := T) S v ≠ 3 := fun h3 =>
      hvc (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hvS, h3⟩))
    omega
  rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul] at hsum
  have hSc : (S \ cv).card + cv.card = S.card := Finset.card_sdiff_add_card_eq_card hcvS
  omega

/-- **The compressed tree of a piece with a terminal is a tree.** -/
theorem gcv_tree {P : Finset (Fin n)} (hP : IsPiece F T Be P)
    (hne : (terminalsOf F T Be P).Nonempty) :
    Asm.IsTreeOn (Gcv F T Be P) (compVerts F T Be P) := by
  set cv := compVerts F T Be P
  have hsub : IsSubtree (Gcv F T Be P) cv := by
    obtain ⟨t, ht⟩ := hne
    refine ⟨⟨t, Finset.mem_union_left _ ht⟩, fun a ha b hb => ?_⟩
    have haP := steiner_sub P (compVerts_sub_steiner P ha)
    have hbP := steiner_sub P (compVerts_sub_steiner P hb)
    obtain ⟨w⟩ := (piece_subtree hh hP).2 a haP b hbP
    exact conn _ a b w.bypass rfl (Walk.bypass_isPath w) ha hb
  refine ⟨hsub, ?_⟩
  have hlow := ePairs_ge hsub
  have hdsum := sum_degIn (T := Gcv F T Be P) cv
  have hdeg' : ∑ u ∈ cv, degIn (T := Gcv F T Be P) cv u ≤
      ∑ u ∈ cv, degIn (T := T) (steiner F T Be P) u :=
    Finset.sum_le_sum fun u hu => deg_le hh hdeg hP hu
  have hs : ∑ u ∈ cv, degIn (T := T) (steiner F T Be P) u + 2 = 2 * cv.card :=
    sum_deg_cv hh hdeg hP hne
  show (ePairs (Gcv F T Be P) cv).card + 1 = cv.card
  omega

end PaperII.Batch7.Proofs.Bij.CT

#print axioms PaperII.Batch7.Proofs.Bij.CT.gcv_tree
