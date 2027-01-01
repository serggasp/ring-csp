import PaperII.Proofs.Enc8BijGMainO06
import PaperII.Proofs.Enc8BijGMainS18

/-! `enc:bijection` (Part G), vertex part, onto: **the candidate lives on the embedded vertices.**
A candidate `X` over `Fin n` all of whose hosts, cut and compressed edges lie in the image of an
order embedding `e : Fin m ↪o Fin n`, with masses `0`, flags `small` and statuses `none` off the
image, is transported from its pull-back (`Tr.cmap_cpull`). In the setting `OSet` of the onto part,
for `X` of bounded format passing (E): hosts and terminals name present, hence embedded, vertices
((G0)), and so do the endpoint hosts of cut edges ((E1)); the ends of a compressed edge are
vertices of the piece of its host or terminals there ((C7)); and a pointer names an embedded
vertex (the payload sent along it is received, so its target is present by (G0)). Hence
`X = cmap emb X'` for the pull-back `X'` of `X` (`X_eq_cmap`), and `X'` passes (E). -/

set_option linter.unusedSimpArgs false

namespace PaperII.Batch8.G.BijG

namespace Tr

open Finset PaperII.Batch6 PaperII.Batch6.Expo

open Classical

noncomputable section

variable {m n : ℕ} (e : Fin m ↪o Fin n)

/-- **The pull-back of a candidate** along `e`. -/
def cpull (X : Expo.Cand n) : Expo.Cand m where
  hosts := univ.filter fun a => e a ∈ X.hosts
  hmass a := X.hmass (e a)
  exposed a := X.exposed (e a)
  cuts := X.cuts.preimage (cutMap e) ((cutMap_inj e).injOn)
  comps := X.comps.preimage (compMap e) ((compMap_inj e).injOn)
  status a j := X.status (e a) j

variable {e}

lemma cmap_cpull {X : Expo.Cand n} (hH : ∀ z ∈ X.hosts, ∃ a, e a = z)
    (hC : ∀ c ∈ X.cuts, ∃ c', cutMap e c' = c) (hK : ∀ c ∈ X.comps, ∃ c', compMap e c' = c)
    (hO : ∀ z, (∀ a, e a ≠ z) → X.hmass z = 0 ∧ X.exposed z = false ∧ ∀ j, X.status z j = Expo.Status.none) :
    cmap e (cpull e X) = X := by
  have hpre : ∀ z, (∃ a, e a = z) ∨ ∀ a, e a ≠ z := fun z => by
    by_cases h : ∃ a, e a = z
    · exact Or.inl h
    · exact Or.inr fun a ha => h ⟨a, ha⟩
  apply Batch7.Proofs.TreePart.cand_ext
  · ext z
    simp only [cmap_hosts, mem_sm']
    constructor
    · rintro ⟨a, ha, rfl⟩; simpa [cpull] using ha
    · intro hz
      obtain ⟨a, rfl⟩ := hH z hz
      exact ⟨a, by simpa [cpull] using hz, rfl⟩
  · funext z
    rcases hpre z with ⟨a, rfl⟩ | hz
    · rw [cmap_hmass]; rfl
    · simp only [cmap, pre_none hz, Option.map_none, Option.getD_none]; exact (hO z hz).1.symm
  · funext z
    rcases hpre z with ⟨a, rfl⟩ | hz
    · rw [cmap_exposed]; rfl
    · simp only [cmap, pre_none hz, Option.map_none, Option.getD_none]; exact (hO z hz).2.1.symm
  · ext c
    rw [mem_cuts_cmap]
    constructor
    · rintro ⟨c', hc', rfl⟩; simpa [cpull] using hc'
    · intro hc
      obtain ⟨c', rfl⟩ := hC c hc
      exact ⟨c', by simpa [cpull] using hc, rfl⟩
  · ext c
    rw [mem_comps_cmap]
    constructor
    · rintro ⟨c', hc', rfl⟩; simpa [cpull] using hc'
    · intro hc
      obtain ⟨c', rfl⟩ := hK c hc
      exact ⟨c', by simpa [cpull] using hc, rfl⟩
  · funext z j
    rcases hpre z with ⟨a, rfl⟩ | hz
    · rw [cmap_status]; rfl
    · simp only [cmap, pre_none hz, Option.map_none, Option.getD_none]; exact ((hO z hz).2.2 j).symm

lemma cpull_hosts {X : Expo.Cand n} {a : Fin m} : a ∈ (cpull e X).hosts ↔ e a ∈ X.hosts := by
  simp [cpull]

end

end Tr

open Finset PaperII.Batch5.Enc PaperII.Batch6 Enc8PotEmbed Enc8CopyGraph

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)} {r : ORec (keyData x C) (params x)}
  {S : List (Row (keyData x C))} {X : Expo.Cand (nPV x C b)}

variable {hb : b ∈ extBranches (keyData x C) (params x)} {hr : r ∈ recs (P := params x) b}

attribute [local irreducible] cpE prE

/-! ### Candidates of the enumerated format -/

lemma candSetG_nf (hX : X ∈ candSetG x C b) :
    BoundedFmtG X ∧ (∀ h ∉ X.hosts, X.hmass h = 0 ∧ X.exposed h = false) ∧
      (∀ t j, ¬ (t ∈ X.terms ∧ 1 ≤ j ∧ j ≤ DG x C) → X.status t j = .none) := by
  unfold candSetG at hX
  rw [Finset.mem_filter, Finset.mem_image] at hX
  obtain ⟨⟨r, -, rfl⟩, hb⟩ := hX
  refine ⟨hb, fun h hh => ?_, fun t j htj => ?_⟩
  · simp only [toCandG] at hh ⊢
    simp [hh]
  · simp only [toCandG, Expo.Cand.terms] at htj ⊢
    rw [dif_neg htj]

/-! ### The compressed tree computed locally -/

lemma mem_compTreeLocN {m : ℕ} {Fr : Expo.Frame m} {G : SimpleGraph (Fin m)} {P Tm : Finset (Fin m)}
    {h : Fin m} {cr : Expo.CompRec m} (hc : cr ∈ compTreeLocN Fr G P Tm h) :
    cr.host = h ∧ (cr.u ∈ Tm ∨ cr.u ∈ P) ∧ (cr.v ∈ Tm ∨ cr.v ∈ P) := by
  unfold compTreeLocN at hc
  simp only [mem_image, mem_filter, mem_product, mem_union] at hc
  obtain ⟨uv, ⟨⟨h1, h2⟩, -⟩, rfl⟩ := hc
  refine ⟨rfl, ?_, ?_⟩
  · rcases h1 with h1 | h1
    · exact Or.inl h1
    · exact Or.inr h1.1.1
  · rcases h2 with h2 | h2
    · exact Or.inl h2
    · exact Or.inr h2.1.1

lemma termsAtN_sub {m : ℕ} (X : Expo.Cand m) (h : Fin m) : termsAtN X h ⊆ X.terms := by
  intro t ht
  unfold termsAtN at ht
  unfold Expo.Cand.terms
  simp only [mem_union, mem_image, mem_filter] at ht ⊢
  rcases ht with ⟨c, ⟨hc, -⟩, rfl⟩ | ⟨c, ⟨hc, -⟩, rfl⟩
  · exact Or.inl ⟨c, hc, rfl⟩
  · exact Or.inr ⟨c, hc, rfl⟩

/-! ### Named vertices are embedded -/

variable {t : (Lsys b S X).Term}

/-- **A host or terminal of `X` is embedded** ((G0)). -/
lemma emb_of_named (h : OSet hb hr t) {z : PV x C b} (hz : z ∈ X.hosts ∨ z ∈ X.terms) :
    ∃ y, emb hb hr y = z := by
  by_cases hk : pKind z = 1
  · obtain ⟨y, -, -, hy⟩ := emb_of_kind1 (hb := hb) (hr := hr) hk
    exact ⟨y, hy⟩
  · obtain ⟨-, -, -, -, -, g6, -⟩ := h.ok.1 (pTask z)
    have hs := g6 ⟨z, rfl, hk⟩ hz
    exact (h.pres (pTask z) ⟨z, rfl, hk⟩).1 hs

/-- **The target of a pointer is embedded.** -/
lemma emb_of_ptr (h : OSet hb hr t) {y : Fin (CG b r).nV} {p : PV x C b} {kk : Fin (KmaxG x + 1)}
    (hp : (cpE hb hr t y).ptr = some (p, kk)) : ∃ a, emb hb hr a = p := by
  by_cases hk : pKind p = 1
  · obtain ⟨a, -, -, ha⟩ := emb_of_kind1 (hb := hb) (hr := hr) hk
    exact ⟨a, ha⟩
  · set v := pTask p
    let z : AtTask b v := ⟨p, rfl, hk⟩
    by_cases hs : ((t (.inl v)).2 z).isSome
    · exact (h.pres v z).1 hs
    · exfalso
      have hn : (t (.inl v)).2 z = none := Option.not_isSome_iff_eq_none.1 hs
      obtain ⟨-, -, -, g4, -, -, -⟩ := h.ok.1 v
      have h4 : rcAext b (rcvM t (.inl v)) z.1 ∪ ((univ : Finset (Fin (KmaxG x + 1) × AtTask b v)).filter
          fun q => ∃ val, (t (.inl v)).2 q.2 = some val ∧ val.1.2.ptr = some (z.1, q.1)).image (fun q =>
            (q.2.1, (q.1 : ℕ), match (t (.inl v)).2 q.2 with
              | some val => nodeWordG b q.2.1 (val.1.2.out q.2.1) val.1.2.recs
              | none => [])) = ∅ := g4 z hn
      have h4' : inA (vpOf t) z.1 = ∅ := (rcA_task t v z).symm.trans h4
      obtain ⟨val, hv, -, h2⟩ := vAt_E h y
      have hm : (emb hb hr y, (kk : ℕ), nodeWordG b (emb hb hr y) (val.1.2.out (emb hb hr y)) val.1.2.recs) ∈
          inA (vpOf t) z.1 :=
        mem_inA.2 ⟨emb hb hr y, val, hv, kk, by rw [h2]; exact hp, rfl⟩
      rw [h4'] at hm
      exact Finset.notMem_empty _ hm

/-- **The ends of a compressed edge are embedded** ((C7) at its host). -/
lemma emb_of_comp (h : OSet hb hr t) (hX : X ∈ candSetG x C b) {cr : Expo.CompRec (nPV x C b)}
    (hc : cr ∈ X.comps) :
    (∃ a, emb hb hr a = cr.host) ∧ (∃ a, emb hb hr a = cr.u) ∧ (∃ a, emb hb hr a = cr.v) := by
  have hhost : cr.host ∈ X.hosts := ((candSetG_nf hX).1.2.2.2.1 cr hc).1
  obtain ⟨y, hy⟩ := emb_of_named h (Or.inl hhost)
  refine ⟨⟨y, hy⟩, ?_⟩
  obtain ⟨-, nb, -, c⟩ := chkE h y
  obtain ⟨vw, -, -, -, -, -, -, hcomp, -⟩ := c.c7 (by rw [hy]; exact hhost)
  have hcr : cr ∈ compTreeLocN vw.fr (Expo.restr vw.grT ((cpE hb hr t y).out (emb hb hr y)))
      ((cpE hb hr t y).out (emb hb hr y)) (termsAtN X (emb hb hr y)) (emb hb hr y) := by
    rw [hcomp, mem_filter]; exact ⟨hc, hy.symm⟩
  obtain ⟨-, hu, hv⟩ := mem_compTreeLocN hcr
  have key : ∀ w, w ∈ termsAtN X (emb hb hr y) ∨ w ∈ (cpE hb hr t y).out (emb hb hr y) →
      ∃ a, emb hb hr a = w := by
    rintro w (hw | hw)
    · exact emb_of_named h (Or.inr (termsAtN_sub X _ hw))
    · exact (good_all h y w hw).1
  exact ⟨key _ hu, key _ hv⟩

/-! ### The pull-back of the candidate -/

variable (hb hr) in
/-- The candidate pulled back to the vertices of `Γ(𝔟,𝔯)`. -/
abbrev XP (X : Expo.Cand (nPV x C b)) : Expo.Cand (CG b r).nV := Tr.cpull (embO hb hr) X

/-- **`X` is transported from its pull-back.** -/
theorem X_eq_cmap (h : OSet hb hr t) (hX : X ∈ candSetG x C b) (hE : X.E (params x).Be (DG x C)) :
    Tr.cmap (embO hb hr) (XP hb hr X) = X := by
  obtain ⟨-, hnf1, hnf2⟩ := candSetG_nf hX
  have hemb : ∀ z, z ∈ X.hosts ∨ z ∈ X.terms → ∃ a, embO hb hr a = z := fun z hz => by
    obtain ⟨a, ha⟩ := emb_of_named h hz; exact ⟨a, ha⟩
  apply Tr.cmap_cpull
  · exact fun z hz => hemb z (Or.inl hz)
  · intro c hc
    have hu : c.u ∈ X.terms := by unfold Expo.Cand.terms; exact mem_union_left _ (mem_image_of_mem _ hc)
    have hv : c.v ∈ X.terms := by unfold Expo.Cand.terms; exact mem_union_right _ (mem_image_of_mem _ hc)
    obtain ⟨a1, h1⟩ := hemb _ (Or.inr hu)
    obtain ⟨a2, h2⟩ := hemb _ (Or.inr hv)
    obtain ⟨a3, h3⟩ := hemb _ (Or.inl (hE.1.2.1 c hc).1)
    obtain ⟨a4, h4⟩ := hemb _ (Or.inl (hE.1.2.1 c hc).2)
    refine ⟨⟨c.prio, a1, a2, a3, a4⟩, ?_⟩
    simp only [Tr.cutMap, h1, h2, h3, h4]
  · intro c hc
    obtain ⟨⟨a1, h1⟩, ⟨a2, h2⟩, ⟨a3, h3⟩⟩ := emb_of_comp h hX hc
    refine ⟨⟨a1, a2, a3, c.label⟩, ?_⟩
    simp only [Tr.compMap, embO_apply, h1, h2, h3]
  · intro z hz
    have hh : z ∉ X.hosts := fun h' => by obtain ⟨a, ha⟩ := hemb z (Or.inl h'); exact hz a ha
    have ht : z ∉ X.terms := fun h' => by obtain ⟨a, ha⟩ := hemb z (Or.inr h'); exact hz a ha
    exact ⟨(hnf1 z hh).1, (hnf1 z hh).2, fun j => hnf2 z j (fun h' => ht h'.1)⟩

theorem XP_E (h : OSet hb hr t) (hX : X ∈ candSetG x C b) (hE : X.E (params x).Be (DG x C)) :
    (XP hb hr X).E (params x).Be (DG x C) := by
  rw [← Tr.E_cmap (e := embO hb hr), X_eq_cmap h hX hE]; exact hE

end

end PaperII.Batch8.G.BijG

#print axioms PaperII.Batch8.G.BijG.X_eq_cmap
#print axioms PaperII.Batch8.G.BijG.emb_of_ptr
