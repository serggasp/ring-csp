import PaperII.Proofs.Enc7TreeConds
import PaperII.Proofs.Enc6Assembly
import PaperII.Proofs.Enc6Exposure6
import PaperII.Proofs.Enc6Exposure2

/-! `enc:tree-part` (i): `T` is a spanning tree, `out_h` is the piece of every host, and the
terminals at a host are those of its piece. -/

namespace PaperII.Batch7.Proofs.TreePart

open PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6 PaperII.Batch7 PaperII.Batch7.PF
open PaperII.Batch7.Proofs PaperII.Batch6.Expo PaperII.Batch6.Asm PaperII.Batch6.CentroidsProof
open PaperII.Batch6.ExpoBase

open Classical

variable {x : RedInput} {C : ℕ}

/-! ### Candidates of the enumerated format -/

lemma candSet_spec {X : Expo.Cand (nV x)} (hX : X ∈ candSet x C) :
    BoundedFmt X ∧ (∀ h ∉ X.hosts, X.hmass h = 0 ∧ X.exposed h = false) ∧
      (∀ t j, ¬ (t ∈ X.terms ∧ 1 ≤ j ∧ j ≤ D x C) → X.status t j = .none) := by
  unfold candSet at hX
  rw [Finset.mem_filter, Finset.mem_image] at hX
  obtain ⟨⟨r, -, rfl⟩, hb⟩ := hX
  refine ⟨hb, fun h hh => ?_, fun t j htj => ?_⟩
  · simp only [toCand] at hh ⊢
    simp [hh]
  · simp only [toCand, Cand.terms] at htj ⊢
    rw [dif_neg htj]

/-! ### The frame of the fields -/

lemma frameHyp (𝔣 : Fields x C) {T : Finset (Fin (M1 x))} (ht : (gr x T).IsTree) :
    Frame.Hyp (frame 𝔣) (gr x T) (D x C) := by
  have hg := gammaHyp 𝔣
  refine ⟨ht, fun v => (Finset.card_le_card (fun w hw => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      exact gr_le_Γ T hw)).trans (deg_le x v), fun _ => by simp [frame],
    hg.2.2.2.mono (fun z hz => ?_), ?_, ?_⟩
  · induction z using Sym2.ind with
    | _ a b => exact gr_le_Γ T hz
  · intro z hz
    induction z using Sym2.ind with
    | _ a b =>
    rw [SimpleGraph.mem_edgeSet, gr_adj_iff] at hz
    obtain ⟨-, e, -, he⟩ := hz
    rw [frame_prio_ends 𝔣 he]
    simp only [prio, Prio.weight, ofLex_toLex]
    unfold weight
    split_ifs
    · exact le_rfl
    · unfold dn; exact Nat.succ_le_succ (Nat.le_of_lt (Fin.is_lt _))
    · omega
  · intro v p hp
    simp only [frame] at hp
    unfold pins at hp
    by_cases hv : (v : ℕ) < n x
    · rw [dif_pos hv] at hp
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_Icc] at hp
      rcases hp with (((⟨i, ⟨⟨h1, h2⟩, -⟩, rfl⟩ | hp) | ⟨i, ⟨⟨h1, h2⟩, -⟩, rfl⟩) | hp) |
        ⟨i, ⟨h1, h2⟩, rfl⟩
      · exact ⟨h1, h2⟩
      · revert hp
        rcases 𝔣.bdm ⟨v, hv⟩ with _ | j
        · simp
        · simp only [Option.elim, Finset.mem_singleton]
          rintro rfl
          exact ⟨by simp [dn], by simp only [dn]; exact j.2⟩
      · exact ⟨h1, h2⟩
      · revert hp
        rcases 𝔣.bdp ⟨v, hv⟩ with _ | j
        · simp
        · simp only [Option.elim, Finset.mem_singleton]
          rintro rfl
          exact ⟨by simp [dn], by simp only [dn]; exact j.2⟩
      · exact ⟨by omega, h2⟩
    · rw [dif_neg hv] at hp
      simp only [Finset.mem_singleton] at hp
      rw [hp]
      exact ⟨by simp [dn], by simp only [dn]; exact (𝔣.j _).2⟩

lemma ℓ0_pos : 1 ≤ ℓ0 x := le_max_left _ _

/-! ### The tree, the agreement and the pieces -/

variable {X : Expo.Cand (nV x)} {pr : Fin (nV x) → Prim x C} {cp : Fin (nV x) → Comp x C}

/-- **Soundness core**: under (C5)-(C7), `T` is a tree, `𝔛` agrees with `𝔛(T)` in hosts, masses,
flags and cut edges, the computed assembly data are canonical, and `out_h` is the piece of every
host. -/
theorem sound_core (hX : X ∈ candSet x C) (hE : X.E (Be x) (D x C))
    (hP : ∀ v, PrimShape v (pr v)) (hC : ∀ v, CompShape v (cp v)) (hV : Pass X pr cp) :
    (gr x (primData pr).2.1).IsTree ∧
    X.AgreeCore (extData (frame (primData pr).1) (gr x (primData pr).2.1) (Be x) 0) ∧
    asmOf cp = canon (frame (primData pr).1) (gr x (primData pr).2.1) (ℓ0 x) (Be x) ∧
    ∀ h ∈ X.hosts, (cp h).out h = pieceOf (frame (primData pr).1) (gr x (primData pr).2.1) (Be x) h := by
  have hcond := conds_of_pass hP hC hV
  have hA := Assembly.encAssemblyFixedM (nV x) (frame (primData pr).1) (Γ x)
    (gr x (primData pr).2.1) (Be x) (ℓ0 x) X (gammaHyp _) Be_pos' ℓ0_pos (gr_le_Γ _) hE.1 hE.2.1
    (candSet_spec hX).1.2.2.1
  obtain ⟨ht, hag⟩ := hA.1.1 ⟨_, hcond⟩
  obtain ⟨huniq, hdesc, -⟩ := hA.2 ht hag
  have hcan := (huniq (asmOf cp)).1 hcond
  refine ⟨ht, hag, hcan, fun h hh => ?_⟩
  rw [← asmOf_out (cp := cp), hcan]
  apply (hdesc h).2.1
  have : h ∈ (extData (frame (primData pr).1) (gr x (primData pr).2.1) (Be x) 0).hosts := by
    rw [← hag.1]; exact hh
  simpa [extData] using this

/-- The terminals at a host of `𝔛` are those of its piece (when `𝔛` agrees with `𝔛(T)`). -/
lemma termsAt_eq {F : Frame (nV x)} {T : SimpleGraph (Fin (nV x))} (hh : H0 F T) {D' : ℕ}
    (hag : X.AgreeCore (extData F T (Be x) D')) {h : Fin (nV x)} (hhost : h ∈ X.hosts) :
    termsAt X h = terminalsOf F T (Be x) (pieceOf F T (Be x) h) := by
  have hhost' : hostOf F T (Be x) h = h := by
    have : h ∈ (extData F T (Be x) D').hosts := by rw [← hag.1]; exact hhost
    exact (Exposure2.hosts_mem hh D').1 this
  have hmemP : ∀ t, t ∈ pieceOf F T (Be x) h ↔ hostOf F T (Be x) t = h := by
    intro t
    constructor
    · exact Exposure2.hostOf_of_mem hh hhost'
    · intro ht
      rw [← ht, Exposure2.pieceOf_hostOf hh t]
      exact (pieceOf_spec hh _ t).2
  ext t
  simp only [termsAt, hag.2.2, extData, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and, terminalsOf, hmemP]
  constructor
  · rintro (⟨cr, ⟨⟨p, ⟨hp1, hp2⟩, rfl⟩, hcr⟩, rfl⟩ | ⟨cr, ⟨⟨p, ⟨hp1, hp2⟩, rfl⟩, hcr⟩, rfl⟩)
    · exact ⟨hcr, p.2, hp2⟩
    · exact ⟨hcr, p.1, Exposure6.isCut_symm hp2⟩
  · rintro ⟨hht, u, hu⟩
    rcases lt_or_gt_of_ne hu.1.ne with hlt | hlt
    · exact Or.inl ⟨_, ⟨⟨(t, u), ⟨hlt, hu⟩, rfl⟩, hht⟩, rfl⟩
    · exact Or.inr ⟨_, ⟨⟨(u, t), ⟨hlt, Exposure6.isCut_symm hu⟩, rfl⟩, hht⟩, rfl⟩

end PaperII.Batch7.Proofs.TreePart
