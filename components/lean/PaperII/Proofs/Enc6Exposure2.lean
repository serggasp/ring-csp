/-
Proof of `enc:exposure` (ii) (Paper II, Appendix A): `EncExposureII`, with the count of cut edges
used by (i). Does not depend on `TandonHyp`.
-/
import PaperII.Proofs.Enc6Exposure3
import PaperII.Proofs.Enc6Exposure6

namespace PaperII.Batch6.Exposure2

open PaperII.Batch6 Expo CentroidsProof ExpoBase ExpoClaim Exposure3 Exposure6 SimpleGraph

open Classical

variable {n : ℕ} {F : Frame n} {T : SimpleGraph (Fin n)} {Be : ℕ}

variable (hh : H0 F T)
include hh

lemma hosts_mem (D : ℕ) {h : Fin n} :
    h ∈ (extData F T Be D).hosts ↔ hostOf F T Be h = h := by
  simp only [extData, Finset.mem_filter, Finset.mem_univ, true_and]; exact isHost_iff hh

lemma pieceOf_hostOf (v : Fin n) : pieceOf F T Be (hostOf F T Be v) = pieceOf F T Be v :=
  pieceOf_eq hh (pieceOf_spec hh Be v).1 (lc_mem F T (hostOf_spec hh Be v))

lemma hostOf_hostOf (v : Fin n) : hostOf F T Be (hostOf F T Be v) = hostOf F T Be v :=
  hostOf_eq hh (pieceOf_spec hh Be v).1 (lc_mem F T (hostOf_spec hh Be v)) (hostOf_spec hh Be v)

lemma hostOf_of_mem {h v : Fin n} (hh' : hostOf F T Be h = h) (hv : v ∈ pieceOf F T Be h) :
    hostOf F T Be v = h :=
  (hostOf_eq hh (pieceOf_spec hh Be h).1 hv (hostOf_spec hh Be h)).trans hh'

lemma pieceOf_eq_iff_host {u v : Fin n} :
    pieceOf F T Be u = pieceOf F T Be v ↔ hostOf F T Be u = hostOf F T Be v := by
  constructor
  · intro he
    exact hostOf_eq hh (pieceOf_spec hh Be v).1 (he ▸ (pieceOf_spec hh Be u).2)
      (hostOf_spec hh Be v)
  · intro he
    rw [← pieceOf_hostOf hh u, he, pieceOf_hostOf hh v]

lemma partHost_ext (D : ℕ) (v : Fin n) :
    partHost (extData F T Be D).hosts (pieceOf F T Be) v = hostOf F T Be v := by
  have hex : ∃ h ∈ (extData F T Be D).hosts, v ∈ pieceOf F T Be h :=
    ⟨hostOf F T Be v, (hosts_mem hh D).mpr (hostOf_hostOf hh v),
      (pieceOf_hostOf hh v).symm ▸ (pieceOf_spec hh Be v).2⟩
  unfold partHost; rw [dif_pos hex]
  obtain ⟨h1, h2⟩ := hex.choose_spec
  exact (hostOf_of_mem hh ((hosts_mem hh D).mp h1) h2).symm

/-- The exterior data with the pieces form the setting of the claim. -/
lemma setting_ext (D : ℕ) : Setting F T (extData F T Be D) (pieceOf F T Be) where
  h0 := hh
  part v := ⟨hostOf F T Be v, ⟨(hosts_mem hh D).mpr (hostOf_hostOf hh v),
      (pieceOf_hostOf hh v).symm ▸ (pieceOf_spec hh Be v).2⟩,
    fun y hy => (hostOf_of_mem hh ((hosts_mem hh D).mp hy.1) hy.2).symm⟩
  sub h _ := piece_subtree hh (pieceOf_spec hh Be h).1
  mass _ _ := rfl
  lc h hh' := by have := hostOf_spec hh Be h; rwa [(hosts_mem hh D).mp hh'] at this
  cuts := by
    have hpH := partHost_ext hh (Be := Be) D
    unfold cutsOfParts
    simp only [hpH]
    unfold extData
    dsimp only
    congr 1
    apply Finset.filter_congr
    intro e _
    unfold IsCut
    rw [Ne, pieceOf_eq_iff_host hh]

/-- The cut edges are one fewer than the pieces. -/
lemma cutPairs_card : (cutPairs F T Be).card + 1 = (pieces F T Be).card := by
  have := cross_card hh.tree (pieces F T Be)
    (fun P hP Q hQ hne => by
      rw [Finset.disjoint_left]
      intro v hvP hvQ
      exact hne (piece_unique hh (by simpa [pieces] using hP) (by simpa [pieces] using hQ) hvP hvQ))
    (fun v => ⟨pieceOf F T Be v, by simp [pieces, (pieceOf_spec hh Be v).1],
      (pieceOf_spec hh Be v).2⟩)
    (fun P hP => piece_subtree hh (by simpa [pieces] using hP))
  rw [← this]
  congr 2
  ext ⟨u, v⟩
  simp only [cutPairs, ePairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
    and_true, pieces]
  unfold IsCut
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨h1, h2⟩, fun P hP ⟨hu, hv⟩ => h3 ?_⟩
    rw [pieceOf_eq hh hP hu, pieceOf_eq hh hP hv]
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h1, h2, fun he => h3 _ (pieceOf_spec hh Be u).1 ⟨(pieceOf_spec hh Be u).2, ?_⟩⟩
    rw [he]; exact (pieceOf_spec hh Be v).2

lemma hosts_card (D : ℕ) : (extData F T Be D).hosts.card = (pieces F T Be).card := by
  refine Finset.card_bij (fun h _ => pieceOf F T Be h) ?_ ?_ ?_
  · intro h _; simp [pieces, (pieceOf_spec hh Be h).1]
  · intro h hh1 h' hh2 he
    rw [← (hosts_mem hh D).mp hh1, ← (hosts_mem hh D).mp hh2]
    exact (pieceOf_eq_iff_host hh).mp he
  · intro P hP
    have hP' : IsPiece F T Be P := by simpa [pieces] using hP
    obtain ⟨c, hc⟩ := piece_lc hh hP'
    refine ⟨c, (hosts_mem hh D).mpr (hostOf_eq hh hP' (lc_mem F T hc) hc), ?_⟩
    exact pieceOf_eq hh hP' (lc_mem F T hc)

lemma cuts_card (D : ℕ) : (extData F T Be D).cuts.card = (cutPairs F T Be).card := by
  unfold extData cutPairs
  apply Finset.card_image_of_injective
  intro e e' he
  simp only [CutRec.mk.injEq] at he
  exact Prod.ext he.2.1 he.2.2.1

/-- A piece meeting a recursion set lies in it. -/
lemma piece_sub_recSet {P S : Finset (Fin n)} (hP : IsPiece F T Be P) (hS : RecSet F T Be S)
    {v : Fin n} (hvP : v ∈ P) (hvS : v ∈ S) : P ⊆ S := by
  rcases hP with hP | ⟨S', c, _, _, _, rfl⟩
  · obtain ⟨h1, h2, h3⟩ := ExpoBase.lam hh hP.1 hS
    rcases h1 with h1 | h1 | h1
    · exact h1
    · rcases h1.eq_or_ssubset with he | hlt
      · exact he.symm.subset
      · have := (h3 hlt).1; have := hP.2; omega
    · exact absurd hvS (Finset.disjoint_left.mp h1 hvP)
  · have := Finset.mem_singleton.mp hvP; subst this; exact Finset.singleton_subset_iff.mpr hvS

/-- **(ii)**, part (E2): every recursion set gives a passing set of hosts. -/
lemma passes_recSet (D : ℕ) : ∀ (k : ℕ) {S : Finset (Fin n)}, S.card ≤ k → RecSet F T Be S →
    (extData F T Be D).Passes Be ((extData F T Be D).hosts.filter (· ∈ S)) ∧
    S = ((extData F T Be D).hosts.filter (· ∈ S)).biUnion (pieceOf F T Be) := by
  have hs := setting_ext hh (Be := Be) D
  set X := extData F T Be D
  have hunion : ∀ {S}, RecSet F T Be S → S = (X.hosts.filter (· ∈ S)).biUnion (pieceOf F T Be) := by
    intro S hS
    ext z
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · intro hz
      have hsub := piece_sub_recSet hh (pieceOf_spec hh Be z).1 hS (pieceOf_spec hh Be z).2 hz
      exact ⟨hostOf F T Be z, ⟨(hosts_mem hh D).mpr (hostOf_hostOf hh z),
        hsub (lc_mem F T (hostOf_spec hh Be z))⟩,
        (pieceOf_hostOf hh z).symm ▸ (pieceOf_spec hh Be z).2⟩
    · rintro ⟨h, ⟨_, hhS⟩, hz⟩
      exact piece_sub_recSet hh (pieceOf_spec hh Be h).1 hS (pieceOf_spec hh Be h).2 hhS hz
  intro k
  induction k with
  | zero =>
    intro S hk hS
    exfalso; have := (recSet_nonempty hh hS).card_pos; omega
  | succ k ih =>
    intro S hk hS
    refine ⟨?_, hunion hS⟩
    have hHsub : X.hosts.filter (· ∈ S) ⊆ X.hosts := Finset.filter_subset _ _
    obtain ⟨c, hc⟩ := lc_exists F T hh (recSet_subtree hh hS)
    by_cases hm : F.massOf S ≤ Be
    · -- a small piece
      have hP : IsPiece F T Be S := Or.inl ⟨hS, hm⟩
      have hcS := lc_mem F T hc
      have hpc : pieceOf F T Be c = S := pieceOf_eq hh hP hcS
      have hhc : hostOf F T Be c = c := hostOf_eq hh hP hcS hc
      have hH : X.hosts.filter (· ∈ S) = {c} := by
        ext h
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨h1, h2⟩
          rw [← (hosts_mem hh D).mp h1]
          exact hostOf_eq hh hP h2 hc
        · rintro rfl; exact ⟨(hosts_mem hh D).mpr hhc, hcS⟩
      rw [hH]
      refine Cand.Passes.small ?_ ?_
      · show F.massOf (pieceOf F T Be c) ≤ Be
        rw [hpc]; exact hm
      · show decide (ExposedPiece F T Be (pieceOf F T Be c)) = false
        rw [hpc]
        simp only [decide_eq_false_iff_not]
        exact fun hE => exposed_not_small hh hE ⟨hS, hm⟩
    · push Not at hm
      have hE : ExposedPiece F T Be {c} := ⟨S, c, hS, hm, hc, rfl⟩
      have hpc : pieceOf F T Be c = {c} := pieceOf_eq hh (Or.inr hE) (Finset.mem_singleton_self c)
      have hhc : hostOf F T Be c = c :=
        hostOf_eq hh (Or.inr hE) (Finset.mem_singleton_self c) (lc_singleton F T c)
      have hcH : c ∈ X.hosts.filter (· ∈ S) :=
        Finset.mem_filter.mpr ⟨(hosts_mem hh D).mpr hhc, lc_mem F T hc⟩
      have hexp : X.exposed c = true := by
        show decide (ExposedPiece F T Be (pieceOf F T Be c)) = true
        rw [hpc]; simpa using hE
      have hSU := hunion hS
      have hsubt : IsSubtree T ((X.hosts.filter (· ∈ S)).biUnion (pieceOf F T Be)) :=
        hSU ▸ recSet_subtree hh hS
      have hcl := claim hs hHsub hcH hpc hexp hsubt
      refine Cand.Passes.big (c := c) ?_ ?_ ?_ ?_
      · rw [mass_union hs hHsub, ← hSU]; exact hm
      · rw [hcl, ← hSU]; exact hc
      · intro c' hc'
        have hc'H := hc'.1
        have hexp' := hc'.2.1
        have hE' : ExposedPiece F T Be (pieceOf F T Be c') := by simpa [X, extData] using hexp'
        have hpc' : pieceOf F T Be c' = {c'} := by
          obtain ⟨_, c'', _, _, _, he⟩ := hE'
          have := (pieceOf_spec hh Be c').2
          rw [he, Finset.mem_singleton] at this
          rw [he, this]
        have := (claim hs hHsub hc'H hpc' hexp' hsubt).mp hc'
        rw [← hSU] at this
        exact (lc_unique F T hc this).le
      · intro y hy
        have hHe : (X.hosts.filter (· ∈ S)).erase c ⊆ X.hosts := (Finset.erase_subset _ _).trans hHsub
        have hyS : y ∈ S.erase c := by
          obtain ⟨hyc, hyH⟩ := Finset.mem_erase.mp hy
          exact Finset.mem_erase.mpr ⟨hyc, (Finset.mem_filter.mp hyH).2⟩
        have hR := RecSet.sub hS hm hc hyS
        have hcomp : (comp X.quot ((X.hosts.filter (· ∈ S)).erase c) y).biUnion (pieceOf F T Be) =
            comp T (S.erase c) y := by
          rw [comp_quot_union hs hHe hy (host_mem hs (hHe hy)), union_erase hs hHsub
            (hHsub hcH) hpc, ← hSU]
        have hcard : (comp T (S.erase c) y).card ≤ k := by
          have := Finset.card_lt_card (child_ssub T (y := y) (lc_mem F T hc)); omega
        have hrec := (ih hcard hR).1
        convert hrec using 1
        ext h
        simp only [Finset.mem_filter]
        constructor
        · intro hh1
          have hhost := (comp_subset _ _ _) hh1
          refine ⟨hHe hhost, ?_⟩
          rw [← hcomp]
          exact Finset.mem_biUnion.mpr ⟨h, hh1, host_mem hs (hHe hhost)⟩
        · rintro ⟨hh1, hh2⟩
          rw [← hcomp] at hh2
          obtain ⟨h', hh', hmem⟩ := Finset.mem_biUnion.mp hh2
          have : h' = h := by
            have e1 := pH_eq hs (hHe ((comp_subset _ _ _) hh')) hmem
            have e2 := pH_host hs hh1
            rw [e2] at e1; exact e1.symm
          rw [← this]; exact hh'

/-- **(ii)**, in general form. -/
theorem part_ii (D : ℕ) :
    (extData F T Be D).E1 ∧ (extData F T Be D).E2 Be ∧
    ((∀ j ∈ Finset.Icc 1 D, ∀ v, status F (gcomp (Tgt F T j) v) j ≠ .conflict) →
      (extData F T Be D).E3 D) := by
  have hs := setting_ext hh (Be := Be) D
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, fun h => ((pins hh D).2.1.mp h).2⟩
  · obtain ⟨v⟩ := hh.tree.1.nonempty
    exact ⟨hostOf F T Be v, (hosts_mem hh D).mpr (hostOf_hostOf hh v)⟩
  · intro e he
    obtain ⟨u, v, -, -, -, rfl⟩ := (mem_cuts hs).mp he
    exact ⟨(pH_spec hs u).1, (pH_spec hs v).1⟩
  · intro h hh1 h' hh2
    have hR : (restr T ((extData F T Be D).hosts.biUnion (pieceOf F T Be))).Reachable h h' := by
      rw [cover hs, restr_univ]; exact hh.tree.1.preconnected h h'
    have := reach_bwd hs subset_rfl hR (by rw [cover hs]; exact Finset.mem_univ _)
    rwa [pH_host hs hh1, pH_host hs hh2] at this
  · rw [cuts_card hh, hosts_card hh, cutPairs_card hh]
  · have := (passes_recSet hh D _ le_rfl (RecSet.root (F := F) (T := T) (Be := Be))).1
    unfold Cand.E2; simpa using this

end PaperII.Batch6.Exposure2

namespace PaperII.Batch6.Exposure2

open PaperII.Batch6 Expo

/-- **enc:exposure (ii)**. -/
theorem encExposureII : EncExposureII := by
  intro n F T D Be hHyp _
  exact part_ii ⟨hHyp.1, hHyp.2.2.1⟩ D

end PaperII.Batch6.Exposure2

#print axioms PaperII.Batch6.Exposure2.encExposureII
