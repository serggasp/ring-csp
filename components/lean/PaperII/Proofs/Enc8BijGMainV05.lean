import PaperII.Proofs.Enc8BijGMainV01
import PaperII.Proofs.Enc8BijGMainV04
import PaperII.Proofs.Enc8Naming

/-! `enc:bijection` (Part G), vertex part: **the frame of `(𝔣, T)` with ranks in `V^pot(𝔟)`.**
The records of Part G give an edge the priority `(weight, rank)` with the rank the number in
`V^pot(𝔟)` of its representative (the second end of a copy edge, the first end of an item or dummy
edge; `repE` of `viewG`). On `Fin |V(Γ)|` this is the frame `frD 𝔣` with the masses and pins of
`CopyData.frame 𝔣`. Within a weight class the representative is increasing in the edge index, so
the priorities of `frD 𝔣` are ordered as `(weight, index)` (`prioD_lt_iff`): the graphs `T^{>θ_e}`,
`T_{>j}` agree with those of `CopyData.frame 𝔣`, and `frD 𝔣` meets `Frame.Hyp` and `GammaHyp`. -/

set_option linter.unusedSimpArgs false

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch5.Enc PaperII.Batch6 Enc8CopyGraph

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)} {r : ORec (keyData x C) (params x)}

/-- The representative of an edge: the second end of a copy edge, else the first end. -/
def reprE (e : Fin (CG b r).M1) : Fin (CG b r).nV :=
  if (e : ℕ) < 2 * (CG b r).nI then ((CG b r).ends e).2 else ((CG b r).ends e).1

variable (hb : b ∈ extBranches (keyData x C) (params x)) (hr : r ∈ recs (P := params x) b)

/-- The priority of an edge with its rank in `V^pot(𝔟)`. -/
def prioD (𝔣 : (CG b r).Fields) (e : Fin (CG b r).M1) : Expo.Prio :=
  toLex (CopyData.weight 𝔣 e, (emb hb hr (reprE e) : ℕ))

/-- **The frame of `(𝔣, T)` with ranks in `V^pot(𝔟)`.** -/
def frD (𝔣 : (CG b r).Fields) : Expo.Frame (CG b r).nV where
  mass := (CopyData.frame 𝔣).mass
  prio z := (((CG b r).eid z).map (prioD hb hr 𝔣)).getD (toLex (0, 0))
  pins := CopyData.pins 𝔣

include hb hr in
lemma items_ne' : ∀ p ∈ (CG b r).items, p.1 ≠ p.2 := Enc8Naming.items_ne hb hr

lemma frD_prio_ends (𝔣 : (CG b r).Fields) (e : Fin (CG b r).M1) :
    (frD hb hr 𝔣).prio s(((CG b r).ends e).1, ((CG b r).ends e).2) = prioD hb hr 𝔣 e := by
  simp only [frD, CG.eid_ends (items_ne' hb hr), Option.map_some, Option.getD_some]

include hb hr in
lemma frame_prio_ends' (𝔣 : (CG b r).Fields) (e : Fin (CG b r).M1) :
    (CopyData.frame 𝔣).prio s(((CG b r).ends e).1, ((CG b r).ends e).2) =
      toLex (CopyData.weight 𝔣 e, (e : ℕ)) := by
  simp only [CopyData.frame, CG.eid_ends (items_ne' hb hr), Option.map_some, Option.getD_some]

lemma frD_weight (𝔣 : (CG b r).Fields) (z : Sym2 (Fin (CG b r).nV)) :
    ((frD hb hr 𝔣).prio z).weight = ((CopyData.frame 𝔣).prio z).weight := by
  simp only [frD, CopyData.frame]
  cases ((CG b r).eid z) with
  | none => rfl
  | some e => rfl

lemma frD_mass (𝔣 : (CG b r).Fields) : (frD hb hr 𝔣).mass = (CopyData.frame 𝔣).mass := rfl
lemma frD_pins (𝔣 : (CG b r).Fields) : (frD hb hr 𝔣).pins = (CopyData.frame 𝔣).pins := rfl

lemma D_CG : (CG b r).D = (keyData x C).D := rfl

lemma weight_copy (𝔣 : (CG b r).Fields) {e : Fin (CG b r).M1} (h : (e : ℕ) < 2 * (CG b r).nI) :
    CopyData.weight 𝔣 e = (CG b r).D + 1 := by
  unfold CopyData.weight; rw [if_pos h]

lemma weight_item (𝔣 : (CG b r).Fields) {e : Fin (CG b r).M1} (h1 : ¬ (e : ℕ) < 2 * (CG b r).nI)
    (h2 : (e : ℕ) < 3 * (CG b r).nI) : 1 ≤ CopyData.weight 𝔣 e ∧ CopyData.weight 𝔣 e ≤ (CG b r).D := by
  unfold CopyData.weight; rw [if_neg h1, dif_pos h2]
  have := (𝔣.j ⟨e - 2 * (CG b r).nI, by omega⟩).2
  omega

lemma weight_dummy (𝔣 : (CG b r).Fields) {e : Fin (CG b r).M1} (h1 : ¬ (e : ℕ) < 2 * (CG b r).nI)
    (h2 : ¬ (e : ℕ) < 3 * (CG b r).nI) : CopyData.weight 𝔣 e = 0 := by
  unfold CopyData.weight; rw [if_neg h1, dif_neg h2]

lemma weight_le (𝔣 : (CG b r).Fields) (e : Fin (CG b r).M1) : CopyData.weight 𝔣 e ≤ (CG b r).D + 1 := by
  by_cases h1 : (e : ℕ) < 2 * (CG b r).nI
  · rw [weight_copy 𝔣 h1]
  by_cases h2 : (e : ℕ) < 3 * (CG b r).nI
  · have := weight_item 𝔣 h1 h2; omega
  · rw [weight_dummy 𝔣 h1 h2]; omega

/-- Within a weight class, the representative is strictly increasing in the edge index. -/
lemma reprE_lt {𝔣 : (CG b r).Fields} {e e' : Fin (CG b r).M1}
    (hw : CopyData.weight 𝔣 e = CopyData.weight 𝔣 e') (h : e < e') : reprE e < reprE e' := by
  have hM := (CG b r).M1_eq
  have he := e.2; have he' := e'.2
  have hlt : (e : ℕ) < e' := h
  unfold reprE
  by_cases h1 : (e : ℕ) < 2 * (CG b r).nI
  · have hw1 := weight_copy 𝔣 h1
    by_cases h1' : (e' : ℕ) < 2 * (CG b r).nI
    · rw [if_pos h1, if_pos h1']
      have := (CG.copy_eq_of_hi e h1).1; have := (CG.copy_eq_of_hi e' h1').1
      show ((((CG b r).ends e).2 : Fin _) : ℕ) < (((CG b r).ends e').2 : ℕ); omega
    · exfalso
      by_cases h2' : (e' : ℕ) < 3 * (CG b r).nI
      · have := weight_item 𝔣 h1' h2'; omega
      · have := weight_dummy 𝔣 h1' h2'; omega
  · have h1' : ¬ (e' : ℕ) < 2 * (CG b r).nI := by omega
    rw [if_neg h1, if_neg h1']
    by_cases h2 : (e : ℕ) < 3 * (CG b r).nI
    · have hw1 := weight_item 𝔣 h1 h2
      by_cases h2' : (e' : ℕ) < 3 * (CG b r).nI
      · have := (CG.ends_item _ e (by omega) h2).1; have := (CG.ends_item _ e' (by omega) h2').1
        show ((((CG b r).ends e).1 : Fin _) : ℕ) < (((CG b r).ends e').1 : ℕ); omega
      · have := weight_dummy 𝔣 h1' h2'; omega
    · have h2' : ¬ (e' : ℕ) < 3 * (CG b r).nI := by omega
      have := (CG.ends_dummy _ e (by omega)).1; have := (CG.ends_dummy _ e' (by omega)).1
      show ((((CG b r).ends e).1 : Fin _) : ℕ) < (((CG b r).ends e').1 : ℕ); omega

/-- **The priorities with ranks in `V^pot(𝔟)` are ordered as `(weight, index)`.** -/
lemma prioD_lt_iff (𝔣 : (CG b r).Fields) (e e' : Fin (CG b r).M1) :
    prioD hb hr 𝔣 e < prioD hb hr 𝔣 e' ↔
      toLex (CopyData.weight 𝔣 e, (e : ℕ)) < toLex (CopyData.weight 𝔣 e', (e' : ℕ)) := by
  simp only [prioD, Prod.Lex.toLex_lt_toLex]
  refine or_congr Iff.rfl (and_congr_right fun hw => ?_)
  constructor
  · intro h
    rcases lt_trichotomy e e' with h' | h' | h'
    · exact h'
    · subst h'; exact absurd h (lt_irrefl _)
    · exact absurd ((emb_strictMono hb hr (reprE_lt hw.symm h'))) (not_lt.2 (le_of_lt h))
  · intro h
    exact emb_strictMono hb hr (reprE_lt hw h)

lemma prioD_inj (𝔣 : (CG b r).Fields) : Function.Injective (prioD hb hr 𝔣) := by
  intro e e' h
  have hw : CopyData.weight 𝔣 e = CopyData.weight 𝔣 e' := congrArg (fun p => (ofLex p).1) h
  have hr' : emb hb hr (reprE e) = emb hb hr (reprE e') := Fin.ext (congrArg (fun p => (ofLex p).2) h)
  have h2 := emb_inj hb hr hr'
  rcases lt_trichotomy e e' with h' | h' | h'
  · exact absurd h2 (reprE_lt hw h').ne
  · exact h'
  · exact absurd h2.symm (reprE_lt hw.symm h').ne

/-- The edges of `Γ` are the pairs of ends. -/
lemma gam_edge {z : Sym2 (Fin (CG b r).nV)} (hz : z ∈ (CG.Gam (CG b r)).edgeSet) :
    ∃ e, z = s(((CG b r).ends e).1, ((CG b r).ends e).2) := by
  induction z using Sym2.ind with
  | _ u v =>
    rw [SimpleGraph.mem_edgeSet, CG.gam_adj] at hz
    obtain ⟨-, e, he | he⟩ := hz
    · exact ⟨e, by rw [he]⟩
    · exact ⟨e, by rw [he, Sym2.eq_swap]⟩

lemma frD_injOn (𝔣 : (CG b r).Fields) : Set.InjOn (frD hb hr 𝔣).prio (CG.Gam (CG b r)).edgeSet := by
  intro z hz z' hz' h
  obtain ⟨e, rfl⟩ := gam_edge hz
  obtain ⟨e', rfl⟩ := gam_edge hz'
  rw [frD_prio_ends, frD_prio_ends] at h
  rw [prioD_inj hb hr 𝔣 h]

lemma frD_mass_pos (𝔣 : (CG b r).Fields) (y : Fin (CG b r).nV) : 0 < (frD hb hr 𝔣).mass y := by
  rw [frD_mass, ← pMass_emb hb hr 𝔣 y]; exact pMass_posV _

lemma n_CG_pos : 0 < (CG b r).n := nT_pos x C

/-- `Γ` with `frD 𝔣` meets the standing hypotheses of the assembly. -/
lemma gammaHyp_frD (𝔣 : (CG b r).Fields) : Asm.GammaHyp (frD hb hr 𝔣) (CG.Gam (CG b r)) :=
  ⟨CG.gam_connected _ n_CG_pos, CG.gam_deg_le _, frD_mass_pos hb hr 𝔣, frD_injOn hb hr 𝔣⟩

lemma pins_digit (𝔣 : (CG b r).Fields) (v : Fin (CG b r).nV) (p : ℕ × Bool) (hp : p ∈ CopyData.pins 𝔣 v) :
    1 ≤ p.1 ∧ p.1 ≤ (CG b r).D := by
  unfold CopyData.pins at hp
  split_ifs at hp with hv
  · simp only [mem_union, mem_image, mem_filter, mem_Icc] at hp
    rcases hp with (((⟨i, ⟨⟨h1, h2⟩, -⟩, rfl⟩ | hp) | ⟨i, ⟨⟨h1, h2⟩, -⟩, rfl⟩) | hp) | ⟨i, ⟨h1, h2⟩, rfl⟩
    · exact ⟨h1, h2⟩
    · revert hp
      rcases 𝔣.bdm ⟨v, hv⟩ with _ | j
      · simp
      · simp only [Option.elim, mem_singleton]
        rintro rfl
        exact ⟨by simp, by simp only; exact j.2⟩
    · exact ⟨h1, h2⟩
    · revert hp
      rcases 𝔣.bdp ⟨v, hv⟩ with _ | j
      · simp
      · simp only [Option.elim, mem_singleton]
        rintro rfl
        exact ⟨by simp, by simp only; exact j.2⟩
    · exact ⟨by have : 0 ≤ (CG b r).Dval := Nat.zero_le _; omega, h2⟩
  all_goals
    simp only [mem_singleton] at hp
    subst hp
    exact ⟨by simp, by simp only; exact Fin.is_lt _⟩

/-- **`frD 𝔣` meets `Frame.Hyp`** for a spanning tree. -/
lemma frD_hyp (𝔣 : (CG b r).Fields) {T : Finset (Fin (CG b r).M1)} (hT : ((CG b r).gr T).IsTree) :
    (frD hb hr 𝔣).Hyp ((CG b r).gr T) (CG b r).D := by
  refine ⟨hT, CG.gr_deg_le _ T, frD_mass_pos hb hr 𝔣,
    (frD_injOn hb hr 𝔣).mono (fun z hz => ?_), fun z hz => ?_, fun v p hp => pins_digit 𝔣 v p hp⟩
  · induction z using Sym2.ind with
    | _ a c => exact CG.gr_le_gam _ T hz
  · have hz' : z ∈ (CG.Gam (CG b r)).edgeSet := by
      induction z using Sym2.ind with
      | _ a c => exact CG.gr_le_gam _ T hz
    obtain ⟨e, rfl⟩ := gam_edge hz'
    rw [frD_prio_ends]
    simp only [prioD, Expo.Prio.weight, ofLex_toLex]
    exact weight_le 𝔣 e

/-! ### Graphs above a cutoff -/

lemma above_congr {n : ℕ} {F F' : Expo.Frame n} {G : SimpleGraph (Fin n)} {θ θ' : Expo.Cutoff}
    (h : ∀ u v, G.Adj u v → (Expo.Above θ (F.prio s(u, v)) ↔ Expo.Above θ' (F'.prio s(u, v)))) :
    Expo.above F G θ = Expo.above F' G θ' := by
  ext u v
  unfold Expo.above
  simp only [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨hne, ⟨ha, hA⟩ | ⟨ha, hA⟩⟩
    · exact ⟨hne, Or.inl ⟨ha, (h u v ha).1 hA⟩⟩
    · exact ⟨hne, Or.inr ⟨ha, (h v u ha).1 hA⟩⟩
  · rintro ⟨hne, ⟨ha, hA⟩ | ⟨ha, hA⟩⟩
    · exact ⟨hne, Or.inl ⟨ha, (h u v ha).2 hA⟩⟩
    · exact ⟨hne, Or.inr ⟨ha, (h v u ha).2 hA⟩⟩

/-- `T_{>j}` is the same for `frD 𝔣` and `CopyData.frame 𝔣`. -/
lemma tgt_frD (𝔣 : (CG b r).Fields) (G : SimpleGraph (Fin (CG b r).nV)) (j : ℕ) :
    Expo.Tgt (frD hb hr 𝔣) G j = Expo.Tgt (CopyData.frame 𝔣) G j := by
  unfold Expo.Tgt
  refine above_congr fun u v _ => ?_
  simp only [Expo.Above, frD_weight]

/-- `T^{>θ_e}` is the same for `frD 𝔣` with the cutoff `prioD e` and for `CopyData.frame 𝔣` with
`(weight e, e)`, on subgraphs of `Γ`. -/
lemma above_frD (𝔣 : (CG b r).Fields) {G : SimpleGraph (Fin (CG b r).nV)} (hG : G ≤ CG.Gam (CG b r))
    (e : Fin (CG b r).M1) :
    Expo.above (frD hb hr 𝔣) G (.prio (prioD hb hr 𝔣 e)) =
      Expo.above (CopyData.frame 𝔣) G (.prio (toLex (CopyData.weight 𝔣 e, (e : ℕ)))) := by
  refine above_congr fun u v huv => ?_
  obtain ⟨e', he'⟩ := gam_edge (z := s(u, v)) (hG huv)
  rw [he', frD_prio_ends, frame_prio_ends' hb hr]
  exact prioD_lt_iff hb hr 𝔣 e e'

end

end PaperII.Batch8.G.BijG

#print axioms PaperII.Batch8.G.BijG.frD_hyp
#print axioms PaperII.Batch8.G.BijG.gammaHyp_frD
#print axioms PaperII.Batch8.G.BijG.above_frD
