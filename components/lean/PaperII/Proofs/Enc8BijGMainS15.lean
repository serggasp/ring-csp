import PaperII.Proofs.Enc8BijGMainS14

/-! `enc:bijection` (Part G), vertex part: **the names computed locally, on any `Fin n` and along an
order embedding.** At a vertex `y` of a piece `Π` of the exposure, `nuLocN` of the exterior data
with the terminals of `Π` is the name `ν_θ(y)` (`nuLocN_eq_nu`, as `nuLoc_eq_nu` of Part F); it is
transported along an order embedding for graphs agreeing above the cutoff on the image of `Π`
(`nuLocN_gm`); and the exposure (pieces, terminals) depends on the frame only through its masses,
so `ν_θ` is the same for frames with the same masses and the same graphs above the cutoffs
(`nu_congr_mass`). -/

set_option linter.unusedSimpArgs false

namespace PaperII.Batch8.G.BijG.Tr

open Finset PaperII.Batch6 PaperII.Batch6.Expo PaperII.Batch6.ExpoBase PaperII.Batch6.CentroidsProof

open Classical

noncomputable section

section Generic

variable {n : ℕ}

lemma above_adj_iff (F : Frame n) (G : SimpleGraph (Fin n)) (θ : Cutoff) (u v : Fin n) :
    (above F G θ).Adj u v ↔ G.Adj u v ∧ Above θ (F.prio s(u, v)) := by
  unfold above
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨-, h | h⟩
    · exact h
    · exact ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩
  · intro h; exact ⟨h.1.ne, Or.inl h⟩

lemma comp_eq_of_restr {G G' : SimpleGraph (Fin n)} {S : Finset (Fin n)} (h : restr G S = restr G' S) :
    comp G S = comp G' S := by
  funext y; unfold comp; rw [h]

/-! ### The exposure depends on the frame only through the masses -/

section Mass

variable {F F' : Frame n} (hm : F.mass = F'.mass) (T : SimpleGraph (Fin n)) (Be : ℕ)
include hm

lemma massOf_eq_of_mass : F.massOf = F'.massOf := by
  funext S; unfold Frame.massOf; rw [hm]

lemma isCentroid_eq_of_mass : IsCentroid F T = IsCentroid F' T := by
  funext S c; unfold IsCentroid; rw [massOf_eq_of_mass hm]

lemma isLC_eq_of_mass : IsLC F T = IsLC F' T := by
  funext S c; unfold IsLC; rw [isCentroid_eq_of_mass hm]

lemma recSet_of_mass {S : Finset (Fin n)} (h : RecSet F T Be S) : RecSet F' T Be S := by
  induction h with
  | root => exact RecSet.root
  | sub _ hm' hlc hy ih =>
    exact RecSet.sub ih (by rwa [← massOf_eq_of_mass hm]) (by rwa [← isLC_eq_of_mass hm]) hy

lemma recSet_eq_of_mass : RecSet F T Be = RecSet F' T Be :=
  funext fun _ => propext ⟨recSet_of_mass hm T Be, recSet_of_mass hm.symm T Be⟩

lemma isPiece_eq_of_mass : IsPiece F T Be = IsPiece F' T Be := by
  funext P
  unfold IsPiece SmallPiece ExposedPiece
  rw [recSet_eq_of_mass hm, massOf_eq_of_mass hm, isLC_eq_of_mass hm]

lemma pieceOf_eq_of_mass : pieceOf F T Be = pieceOf F' T Be := by
  funext v; unfold pieceOf; rw [isPiece_eq_of_mass hm]

lemma terminals_eq_of_mass : terminals F T Be = terminals F' T Be := by
  unfold terminals IsTerminal IsCut; rw [pieceOf_eq_of_mass hm]

lemma nu_congr_mass {θ θ' : Cutoff} (hA : above F T θ = above F' T θ') (y : Fin n) :
    nu F T Be θ y = nu F' T Be θ' y := by
  have hc : compTheta F T θ = compTheta F' T θ' := by unfold compTheta; rw [hA]
  unfold nu
  simp only [hc, terminals_eq_of_mass hm]

end Mass

/-- **The name computed at a vertex of a piece is the name of the exposure** (`enc:exposure` (v)),
on any `Fin n`. -/
lemma nuLocN_eq_nu {F : Frame n} {T : SimpleGraph (Fin n)} {Be : ℕ} (hh : H0 F T) {D : ℕ}
    {X : Expo.Cand n} (hcuts : X.cuts = (extData F T Be D).cuts)
    (hcomps : X.comps = (extData F T Be D).comps)
    {P : Finset (Fin n)} (hP : IsPiece F T Be P) {y : Fin n} (hy : y ∈ P) (θ : Cutoff) :
    nuLocN X F T P (terminalsOf F T Be P) θ y = nu F T Be θ y := by
  have hterms : X.terms = terminals F T Be := by
    rw [← Exposure6.extData_terms_eq hh D]
    unfold Cand.terms; rw [hcuts]
  have hlab : labAbove X.ExtEdge θ = extAbove F T Be θ := by
    rw [← Batch7.Proofs.TreePart.labAbove_ext hh D θ]
    unfold Cand.ExtEdge; rw [hcuts, hcomps]
  obtain ⟨hno, hterm⟩ := (Exposure5.names hh θ).2.2 P y hP hy
  unfold nuLocN
  simp only [hterms, hlab]
  by_cases hY : (comp (Expo.above F T θ) P y ∩ terminalsOf F T Be P).Nonempty
  · rw [dif_pos hY]
    set t := (comp (Expo.above F T θ) P y ∩ terminalsOf F T Be P).min' hY
    have ht : t ∈ comp (Expo.above F T θ) P y ∩ terminalsOf F T Be P := Finset.min'_mem _ _
    have htT : t ∈ terminals F T Be := by
      simp only [terminals, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (Finset.mem_filter.1 (Finset.mem_inter.1 ht).2).2
    have hS : (gcomp (extAbove F T Be θ) t ∩ terminals F T Be).Nonempty :=
      ⟨t, Finset.mem_inter.2 ⟨(Exposure5.mem_gcomp _ _ _).2 (SimpleGraph.Reachable.refl _), htT⟩⟩
    rw [dif_pos hS]
    have h1 := hterm t ht
    unfold Expo.nu
    have hS' : (compTheta F T θ y ∩ terminals F T Be).Nonempty := by rw [h1]; exact hS
    rw [dif_pos hS']
    exact Batch7.Proofs.TreePart.min'_congr' _ _ h1.symm
  · rw [dif_neg hY]
    have hY0 : comp (Expo.above F T θ) P y ∩ terminalsOf F T Be P = ∅ :=
      Finset.not_nonempty_iff_eq_empty.1 hY
    have hyY := self_mem_comp (Expo.above F T θ) P hy
    rw [dif_pos ⟨y, hyY⟩]
    have hc := hno hY0
    unfold Expo.nu
    have hn : ¬ (compTheta F T θ y ∩ terminals F T Be).Nonempty := by
      rintro ⟨z, hz⟩
      rw [hc, Finset.mem_inter] at hz
      apply hY
      refine ⟨z, Finset.mem_inter.2 ⟨hz.1, Finset.mem_filter.2 ⟨comp_subset _ _ _ hz.1, ?_⟩⟩⟩
      simpa [terminals] using hz.2
    rw [dif_neg hn]
    exact Batch7.Proofs.TreePart.min'_congr' _ _ hc.symm

lemma nuLocN_normC (D : ℕ) (X : Expo.Cand n) (Fr : Frame n) (G : SimpleGraph (Fin n))
    (P Tm : Finset (Fin n)) (θ : Cutoff) (y : Fin n) :
    nuLocN (Batch7.PF.normC D X) Fr G P Tm θ y = nuLocN X Fr G P Tm θ y := rfl

end Generic

/-! ### Along an order embedding -/

variable {m n : ℕ} {e : Fin m ↪o Fin n}

lemma min'_sm {A : Finset (Fin m)} (h : (sm e A).Nonempty) (h' : A.Nonempty) :
    (sm e A).min' h = e (A.min' h') := by
  apply le_antisymm
  · exact Finset.min'_le _ _ (mem_sm.2 (Finset.min'_mem _ _))
  · apply Finset.le_min'
    intro z hz
    obtain ⟨w, hw, rfl⟩ := mem_sm'.1 hz
    exact e.le_iff_le.2 (Finset.min'_le _ _ hw)

lemma sm_nonempty {A : Finset (Fin m)} : (sm e A).Nonempty ↔ A.Nonempty := Finset.map_nonempty

/-- **`nuLocN` along an order embedding**, for graphs agreeing above the cutoff on the image of the
piece. -/
theorem nuLocN_gm (X : Expo.Cand m) {Fr : Frame m} {Fr' : Frame n} {G : SimpleGraph (Fin m)}
    {G' : SimpleGraph (Fin n)} {P Tm : Finset (Fin m)} {θ : Cutoff}
    (hA : restr (above Fr' G' θ) (sm e P) = gm e (restr (above Fr G θ) P)) (a : Fin m) :
    nuLocN (cmap e X) Fr' G' (sm e P) (sm e Tm) θ (e a) = e (nuLocN X Fr G P Tm θ a) := by
  have hY : comp (above Fr' G' θ) (sm e P) (e a) = sm e (comp (above Fr G θ) P a) := by
    have h1 : restr (above Fr' G' θ) (sm e P) = restr (gm e (restr (above Fr G θ) P)) (sm e P) := by
      rw [hA, restr_gm, restr_restr]
    rw [comp_eq_of_restr h1, comp_sm, comp_restr]
  have hterms : (cmap e X).terms = sm e X.terms := terms_cmap X
  have hlab : ∀ t, gcomp (labAbove (cmap e X).ExtEdge θ) (e t) = sm e (gcomp (labAbove X.ExtEdge θ) t) := by
    intro t; rw [labAbove_cmap, gcomp_gm]
  unfold nuLocN
  dsimp only
  rw [hY, inter_sm]
  by_cases h1 : (comp (above Fr G θ) P a ∩ Tm).Nonempty
  · have h1' : (sm e (comp (above Fr G θ) P a ∩ Tm)).Nonempty := sm_nonempty.2 h1
    rw [dif_pos h1', dif_pos h1]
    rw [min'_sm h1' h1, hlab, hterms, inter_sm]
    by_cases h2 : (gcomp (labAbove X.ExtEdge θ) ((comp (above Fr G θ) P a ∩ Tm).min' h1) ∩ X.terms).Nonempty
    · have h2' := sm_nonempty (e := e) |>.2 h2
      rw [dif_pos h2', dif_pos h2, min'_sm h2' h2]
    · have h2' : ¬ (sm e (gcomp (labAbove X.ExtEdge θ) ((comp (above Fr G θ) P a ∩ Tm).min' h1) ∩
          X.terms)).Nonempty := fun h => h2 (sm_nonempty.1 h)
      rw [dif_neg h2', dif_neg h2]
  · have h1' : ¬ (sm e (comp (above Fr G θ) P a ∩ Tm)).Nonempty := fun h => h1 (sm_nonempty.1 h)
    rw [dif_neg h1', dif_neg h1]
    by_cases h3 : (comp (above Fr G θ) P a).Nonempty
    · have h3' : (sm e (comp (above Fr G θ) P a)).Nonempty := sm_nonempty.2 h3
      rw [dif_pos h3', dif_pos h3, min'_sm h3' h3]
    · have h3' : ¬ (sm e (comp (above Fr G θ) P a)).Nonempty := fun h => h3 (sm_nonempty.1 h)
      rw [dif_neg h3', dif_neg h3]

/-- The graphs above a cutoff on the image of a set, for graphs and priorities agreeing there. -/
lemma restr_above_sm (F : Frame m) (T : SimpleGraph (Fin m)) (P : Finset (Fin m)) (Fr' : Frame n)
    (G' : SimpleGraph (Fin n)) (θ : Cutoff)
    (hadj : ∀ a ∈ P, ∀ c ∈ P, G'.Adj (e a) (e c) ↔ T.Adj a c)
    (hprio : ∀ a ∈ P, ∀ c ∈ P, T.Adj a c → Fr'.prio s(e a, e c) = F.prio s(a, c)) :
    restr (above Fr' G' θ) (sm e P) = gm e (restr (above F T θ) P) := by
  ext u v
  constructor
  · intro h
    rw [restr_adj] at h
    obtain ⟨h1, hu, hv⟩ := h
    obtain ⟨a, ha, rfl⟩ := mem_sm'.1 hu
    obtain ⟨c, hc, rfl⟩ := mem_sm'.1 hv
    refine gm_adj.2 ?_
    rw [restr_adj, above_adj_iff]
    rw [above_adj_iff] at h1
    have hT := (hadj a ha c hc).1 h1.1
    exact ⟨⟨hT, by rw [← hprio a ha c hc hT]; exact h1.2⟩, ha, hc⟩
  · intro h
    obtain ⟨a, c, hac, rfl, rfl⟩ := gm_adj_range h
    rw [restr_adj, above_adj_iff] at hac
    obtain ⟨⟨hT, hw⟩, ha, hc⟩ := hac
    rw [restr_adj, above_adj_iff]
    exact ⟨⟨(hadj a ha c hc).2 hT, by rw [hprio a ha c hc hT]; exact hw⟩, mem_sm.2 ha, mem_sm.2 hc⟩

end

end PaperII.Batch8.G.BijG.Tr

#print axioms PaperII.Batch8.G.BijG.Tr.nuLocN_eq_nu
#print axioms PaperII.Batch8.G.BijG.Tr.nuLocN_gm
#print axioms PaperII.Batch8.G.BijG.Tr.nu_congr_mass
