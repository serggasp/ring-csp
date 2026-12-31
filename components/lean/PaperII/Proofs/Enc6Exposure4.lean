/-
Proof of `enc:exposure` (iv) (terminals) (Paper II, Appendix A): `EncExposureIV`, with tools on
graphs above cutoffs used by (v) and (vi). Does not depend on `TandonHyp`.
-/
import PaperII.Proofs.Enc6ExpoBase

namespace PaperII.Batch6.Exposure4

open PaperII.Batch6 Expo CentroidsProof ExpoBase SimpleGraph

open Classical

variable {n : ℕ} {F : Frame n} {T : SimpleGraph (Fin n)} {Be : ℕ}

/-! ### Cutoffs and graphs above them -/

lemma weight_mono {p q : Prio} (h : p ≤ q) : p.weight ≤ q.weight := by
  unfold Prio.weight
  rcases (Prod.Lex.le_iff (x := p) (y := q)).mp h with h | h
  · exact h.le
  · exact h.1.le

lemma above_mono (θ : Cutoff) {p q : Prio} (h : Above θ p) (hpq : p ≤ q) : Above θ q := by
  cases θ with
  | prio r => exact lt_of_lt_of_le h hpq
  | inf j => exact lt_of_lt_of_le h (weight_mono hpq)

lemma above_adj (G : SimpleGraph (Fin n)) (θ : Cutoff) (u v : Fin n) :
    (above F G θ).Adj u v ↔ G.Adj u v ∧ Above θ (F.prio s(u, v)) := by
  unfold above; rw [fromRel_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · exact ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩
  · intro h; exact ⟨h.1.ne, Or.inl h⟩

lemma above_le (G : SimpleGraph (Fin n)) (θ : Cutoff) : above F G θ ≤ G := fun u v h =>
  ((above_adj G θ u v).mp h).1

lemma labAbove_adj (E : Fin n → Fin n → Prio → Prop) (θ : Cutoff) (u v : Fin n) :
    (labAbove E θ).Adj u v ↔ u ≠ v ∧ ((∃ ℓ, E u v ℓ ∧ Above θ ℓ) ∨ ∃ ℓ, E v u ℓ ∧ Above θ ℓ) := by
  unfold labAbove; rw [fromRel_adj]

lemma edges_above {G : SimpleGraph (Fin n)} {θ : Cutoff} {S : Finset (Fin n)} {u v : Fin n}
    (p : (restr (above F G θ) S).Walk u v) : ∀ e ∈ p.edges, Above θ (F.prio e) := by
  intro e he
  have := p.edges_subset_edgeSet he
  induction e using Sym2.ind with
  | _ x y =>
    rw [mem_edgeSet, restr_adj, above_adj] at this
    exact this.1.2

lemma edges_above' {G : SimpleGraph (Fin n)} {θ : Cutoff} {u v : Fin n}
    (p : (above F G θ).Walk u v) : ∀ e ∈ p.edges, Above θ (F.prio e) := by
  intro e he
  have := p.edges_subset_edgeSet he
  induction e using Sym2.ind with
  | _ x y =>
    rw [mem_edgeSet, above_adj] at this
    exact this.2

lemma reach_above_of_walk {G : SimpleGraph (Fin n)} (hle : G ≤ T) {θ : Cutoff} {u v : Fin n}
    (p : G.Walk u v) (h : ∀ e ∈ p.edges, Above θ (F.prio e)) : (above F T θ).Reachable u v := by
  induction p with
  | nil => exact Reachable.refl _
  | @cons a b c hab p ih =>
    simp only [Walk.edges_cons, List.mem_cons, forall_eq_or_imp] at h
    refine Reachable.trans ?_ (ih h.2)
    exact Adj.reachable ((above_adj T θ a b).mpr ⟨hle hab, h.1⟩)

lemma restr_above_le (G : SimpleGraph (Fin n)) (θ : Cutoff) (S : Finset (Fin n)) :
    restr (above F G θ) S ≤ restr G S := restr_mono_graph
where
  restr_mono_graph : restr (above F G θ) S ≤ restr G S := by
    intro u v h
    rw [restr_adj] at h ⊢
    exact ⟨above_le G θ h.1, h.2⟩

/-! ### Terminals and compressed trees -/

lemma terminal_compVert {t : Fin n} {P : Finset (Fin n)} (ht : IsTerminal F T Be t) (hP : t ∈ P) :
    t ∈ compVerts F T Be P := by
  unfold compVerts terminalsOf
  exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hP, ht⟩)

lemma ext_reach_of_comp {θ : Cutoff} {P : Finset (Fin n)} (hP : IsPiece F T Be P) {s x : Fin n}
    (hs : s ∈ compVerts F T Be P) (hx : x ∈ compVerts F T Be P) (hsx : s ≠ x)
    (r : (restr T P).Walk s x) (hr : r.IsPath) (he : ∀ e ∈ r.edges, Above θ (F.prio e))
    (hin : ∀ z ∈ r.support, z ≠ s → z ≠ x → z ∉ compVerts F T Be P) :
    (extAbove F T Be θ).Reachable s x := by
  have hlen : 0 < r.length := by
    rcases Nat.eq_zero_or_pos r.length with h | h
    · exact absurd (Walk.eq_of_length_eq_zero h) hsx
    · exact h
  have hne : r.edges.map F.prio ≠ [] := by
    intro h
    have := congrArg List.length h
    simp only [List.length_map, Walk.length_edges, List.length_nil] at this
    omega
  obtain ⟨ℓ, hℓ⟩ := Option.ne_none_iff_exists'.mp (fun h => hne (List.min?_eq_none_iff.mp h))
  apply Adj.reachable
  rw [extAbove, labAbove_adj]
  refine ⟨hsx, Or.inl ⟨ℓ, Or.inl ⟨P, hP, hs, hx, r, hr, hlen, hin, hℓ⟩, ?_⟩⟩
  obtain ⟨e, he', rfl⟩ := List.mem_map.mp (List.min?_mem hℓ)
  exact he e he'

lemma comp_walk_reach {θ : Cutoff} {P : Finset (Fin n)} (hP : IsPiece F T Be P) :
    ∀ {x b : Fin n} (q : (restr T P).Walk x b), b ∈ compVerts F T Be P →
      ∀ {s : Fin n} (r : (restr T P).Walk s x),
      s ∈ compVerts F T Be P → (r.append q).IsPath →
      (∀ e ∈ (r.append q).edges, Above θ (F.prio e)) →
      (∀ z ∈ r.support, z ≠ s → z ≠ x → z ∉ compVerts F T Be P) →
      (extAbove F T Be θ).Reachable s b := by
  intro x b q
  induction q with
  | nil =>
    rename_i y
    intro hb s r hs hp he hin
    by_cases hsb : s = y
    · rw [hsb]
    · rw [Walk.append_nil] at hp he
      exact ext_reach_of_comp hP hs hb hsb r hp he hin
  | @cons x x1 b' h q' ih =>
    intro hb s r hs hp he hin
    by_cases hx : x ∈ compVerts F T Be P ∧ x ≠ s
    · have hp1 := hp.of_append_left
      have he1 : ∀ e ∈ r.edges, Above θ (F.prio e) := fun e hee =>
        he e (by rw [Walk.edges_append]; exact List.mem_append_left _ hee)
      have hsx := ext_reach_of_comp hP hs hx.1 (Ne.symm hx.2) r hp1 he1 hin
      refine hsx.trans (ih hb (Walk.cons h Walk.nil) hx.1 ?_ ?_ ?_)
      · simpa using hp.of_append_right
      · intro e hee
        apply he e
        rw [Walk.edges_append]
        apply List.mem_append_right
        simpa using hee
      · intro z hz h1 h2
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hz
        rcases hz with rfl | rfl
        · exact absurd rfl h1
        · exact absurd rfl h2
    · have hcat := Walk.concat_append r h q'
      refine ih hb (r.concat h) hs (by rw [hcat]; exact hp) (by rw [hcat]; exact he) ?_
      intro z hz h1 h2
      rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hz
      rcases hz with hz | rfl
      · by_cases hzx : z = x
        · subst hzx
          intro hc; exact hx ⟨hc, h1⟩
        · exact hin z hz h1 hzx
      · exact absurd rfl h2

/-- Compressed vertices of a piece joined in `T[Π]^{>θ}` are joined in `Ext(T)^{>θ}`. -/
lemma ext_reach_in_piece {θ : Cutoff} {P : Finset (Fin n)} (hP : IsPiece F T Be P) {s t : Fin n}
    (hs : s ∈ compVerts F T Be P) (ht : t ∈ compVerts F T Be P)
    (hR : (restr (above F T θ) P).Reachable s t) : (extAbove F T Be θ).Reachable s t := by
  obtain ⟨w⟩ := hR
  let p := w.bypass.mapLe (restr_above_le T θ P)
  have hp : p.IsPath := (Walk.isPath_mapLe _).mpr (Walk.bypass_isPath w)
  have he : ∀ e ∈ p.edges, Above θ (F.prio e) := by
    intro e hee
    rw [Walk.edges_mapLe_eq_edges] at hee
    exact edges_above w e (Walk.edges_bypass_subset_edges w hee)
  refine comp_walk_reach hP p ht Walk.nil hs (by simpa using hp) (by simpa using he) ?_
  intro z hz h1 _
  simp at hz; exact absurd hz h1

variable (hh : H0 F T)
include hh

lemma terminal_reach_aux {θ : Cutoff} :
    ∀ {z t' : Fin n} (w : (above F T θ).Walk z t'), IsTerminal F T Be t' →
      ∀ {s : Fin n}, IsTerminal F T Be s →
      s ∈ pieceOf F T Be z → (restr (above F T θ) (pieceOf F T Be z)).Reachable s z →
      (extAbove F T Be θ).Reachable s t' := by
  intro z t' w
  induction w with
  | nil =>
    rename_i t'
    intro ht' s hs hsP hR
    have hP := (pieceOf_spec hh Be t').1
    exact ext_reach_in_piece hP (terminal_compVert hs hsP)
      (terminal_compVert ht' (pieceOf_spec hh Be t').2) hR
  | @cons z z1 b hadj w' ih =>
    intro ht' s hs hsP hR
    have hadj' := (above_adj T θ z z1).mp hadj
    have hz := (pieceOf_spec hh Be z).2
    have hz1 := (pieceOf_spec hh Be z1).2
    by_cases hP : pieceOf F T Be z1 = pieceOf F T Be z
    · refine ih ht' hs (hP ▸ hsP) ?_
      rw [hP]
      refine hR.trans (Adj.reachable ?_)
      rw [restr_adj]
      exact ⟨hadj, hz, hP ▸ hz1⟩
    · have hcut : IsCut F T Be z z1 := ⟨hadj'.1, Ne.symm hP⟩
      have hzt : IsTerminal F T Be z := ⟨z1, hcut⟩
      have hz1t : IsTerminal F T Be z1 := ⟨z, hadj'.1.symm, hP⟩
      have r1 := ext_reach_in_piece (pieceOf_spec hh Be z).1 (terminal_compVert hs hsP)
        (terminal_compVert hzt hz) hR
      have r2 : (extAbove F T Be θ).Adj z z1 := by
        rw [extAbove, labAbove_adj]
        exact ⟨hadj'.1.ne, Or.inl ⟨_, Or.inr ⟨hcut, rfl⟩, hadj'.2⟩⟩
      exact r1.trans (r2.reachable.trans (ih ht' hz1t hz1 (Reachable.refl _)))

omit hh in
lemma ext_edge_reach {θ : Cutoff} {u v : Fin n} {ℓ : Prio} (hE : ExtEdge F T Be u v ℓ)
    (hA : Above θ ℓ) : (above F T θ).Reachable u v := by
  rcases hE with ⟨P, _, _, _, p, _, _, _, hmin⟩ | ⟨hcut, rfl⟩
  · apply reach_above_of_walk (restr_le T P) p
    intro e he
    exact above_mono θ hA ((List.min?_eq_some_iff.mp hmin).2 _ (List.mem_map_of_mem he))
  · exact Adj.reachable ((above_adj T θ u v).mpr ⟨hcut.1, hA⟩)

omit hh in
lemma ext_reach_above {θ : Cutoff} {u v : Fin n} (h : (extAbove F T Be θ).Reachable u v) :
    (above F T θ).Reachable u v := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact Reachable.refl _
  | @cons a b c hab w ih =>
    refine Reachable.trans ?_ ih
    rw [extAbove, labAbove_adj] at hab
    rcases hab.2 with ⟨ℓ, hE, hA⟩ | ⟨ℓ, hE, hA⟩
    · exact ext_edge_reach hE hA
    · exact (ext_edge_reach hE hA).symm

/-- **Terminals**, in general form. -/
theorem terminals_reach (θ : Cutoff) {t t' : Fin n} (ht : IsTerminal F T Be t)
    (ht' : IsTerminal F T Be t') :
    (above F T θ).Reachable t t' ↔ (extAbove F T Be θ).Reachable t t' := by
  constructor
  · rintro ⟨w⟩
    exact terminal_reach_aux hh w ht' ht (pieceOf_spec hh Be t).2 (Reachable.refl _)
  · exact ext_reach_above

end PaperII.Batch6.Exposure4

namespace PaperII.Batch6.Exposure4

open PaperII.Batch6 Expo ExpoBase

/-- **enc:exposure (iv)**. -/
theorem encExposureIV : EncExposureIV := by
  intro n F T D Be hHyp _ θ t ht t' ht'
  simp only [terminals, Finset.mem_filter, Finset.mem_univ, true_and] at ht ht'
  exact terminals_reach ⟨hHyp.1, hHyp.2.2.1⟩ θ ht ht'

end PaperII.Batch6.Exposure4

#print axioms PaperII.Batch6.Exposure4.encExposureIV
