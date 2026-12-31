/-
`enc:assembly-fixed` (Paper II, Appendix A): for a tree and a candidate agreeing with the exterior
data in hosts, masses, flags and cut edges, the data `canon` satisfy (A1)-(A4).
Does not depend on `TandonHyp`.
-/
import PaperII.Proofs.Enc6AssemblyCanon

namespace PaperII.Batch6.AsmConds

open PaperII.Batch6 Expo Asm CentroidsProof ExpoBase AsmTree AsmKept AsmCanon

open Classical

variable {n : ℕ} {F : Frame n} {T : SimpleGraph (Fin n)} {ℓ0 Be : ℕ}

lemma mem_extHosts {D : ℕ} {v : Fin n} :
    v ∈ (extData F T Be D).hosts ↔ ∃ P, IsHost F T Be P v := by
  simp [extData]

lemma mem_extCuts {D : ℕ} {e : CutRec n} :
    e ∈ (extData F T Be D).cuts ↔ ∃ x y, x < y ∧ IsCut F T Be x y ∧
      e = ⟨F.prio s(x, y), x, y, hostOf F T Be x, hostOf F T Be y⟩ := by
  simp only [extData, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨x, y⟩, ⟨h1, h2⟩, rfl⟩; exact ⟨x, y, h1, h2, rfl⟩
  · rintro ⟨x, y, h1, h2, rfl⟩; exact ⟨(x, y), ⟨h1, h2⟩, rfl⟩

section
variable (hh : H0 F T)
include hh

lemma hostOf_eq_iff {v x : Fin n} (hv : ∃ P, IsHost F T Be P v) :
    hostOf F T Be x = v ↔ x ∈ pieceOf F T Be v := by
  obtain ⟨P, hP, hl⟩ := hv
  have hPQ : pieceOf F T Be v = P := pieceOf_eq hh hP (lc_mem F T hl)
  constructor
  · intro hx
    have := hostOf_spec hh Be x
    rw [hx] at this
    have e := pieceOf_eq hh (pieceOf_spec hh Be x).1 (lc_mem F T this)
    rw [e]; exact (pieceOf_spec hh Be x).2
  · intro hx
    rw [hPQ] at hx
    exact hostOf_eq hh hP hx hl

lemma act_card {v : Fin n} (h : (canon F T ℓ0 Be).act v = true) :
    2 ≤ (pieceOf F T Be v).card := by
  obtain ⟨Y, hY⟩ := canon_act_iff.mp h
  obtain ⟨⟨d, hd, h2, _⟩, _⟩ := (hosted_some hh).mp hY
  exact h2.trans (Finset.card_le_card (dec_sub hd))

lemma fr_eq_of_mem {Y Z Z' : Finset (Fin n)} (hY : IsSubtree T Y) (hZ : Z ∈ Fr F T ℓ0 Y)
    (hZ' : Z' ∈ Fr F T ℓ0 Y) {x : Fin n} (hx : x ∈ Z) (hx' : x ∈ Z') : Z = Z' := by
  obtain ⟨d, hd⟩ := fr_node hZ
  obtain ⟨W, -, -, hu⟩ := fr_partition hh hY ℓ0 (dec_sub hd hx)
  rw [hu Z hZ hx, hu Z' hZ' hx']

/-- **`canon` satisfies (A1)-(A4).** -/
theorem canon_conds (h0 : 1 ≤ ℓ0) {X : Cand n} (hag : X.AgreeCore (extData F T Be 0)) :
    Conds F T ℓ0 Be X (canon F T ℓ0 Be) := by
  set A := canon F T ℓ0 Be with hA
  have hH : ∀ v, v ∈ X.hosts ↔ ∃ P, IsHost F T Be P v := fun v => by
    rw [hag.1]; exact mem_extHosts
  have hout : ∀ v, A.out v = A.S v := canon_out
  -- pointers
  have hptr : ∀ v p k, A.ptr v = some (p, k) → (¬ ∃ P, IsHost F T Be P v) ∧
      p = lcOr F T (parentOf F T ℓ0 Be v) v ∧ k = Nat.log 2 (F.massOf (parentOf F T ℓ0 Be v)) := by
    intro v p k h
    by_cases hv : ∃ P, IsHost F T Be P v
    · rw [ptr_host hv] at h; cases h
    · rw [ptr_nonhost hv] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨hv, h.1.symm, h.2.symm⟩
  have hactR : ∀ v w, w ∈ A.R v → A.act v = true := by
    intro v w hw
    unfold AsmData.R at hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    obtain ⟨k, hk⟩ := hw
    obtain ⟨hwn, rfl, -⟩ := hptr w v k hk
    exact canon_act_iff.mpr ⟨_, hosted_parent hh hwn⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- WF
    intro v
    refine ⟨self_mem_S hh v, fun h => ?_, fun p k h => ?_⟩
    · obtain ⟨Y, hY⟩ := canon_act_iff.mp h
      rw [canon_S_of_some hY]; exact hosted_card hh hY
    · obtain ⟨hv, rfl, rfl⟩ := hptr v p k h
      obtain ⟨hm2, hmB, -⟩ := parent_mass hh hv (ℓ0 := ℓ0)
      refine ⟨ptr_target_ne hh hv, Nat.log_pos (by norm_num) hm2, ?_⟩
      exact (Nat.pow_log_le_self 2 (by omega)).trans hmB
  · -- (A1)
    intro v
    refine ⟨fun hv => ⟨ptr_host ((hH v).mp hv), fun hc => ?_⟩, fun hv => ?_⟩
    · by_contra hact
      have hact' : A.act v = true := by simpa using hact
      have h2 := act_card hh hact'
      rcases hc with hc | hc
      · have : X.exposed v = (extData F T Be 0).exposed v := (hag.2.1 v hv).2
        rw [hc] at this
        have hE : ExposedPiece F T Be (pieceOf F T Be v) := by
          simpa [extData] using this.symm
        obtain ⟨_, c, _, _, _, he⟩ := hE
        rw [he] at h2; simp at h2
      · have : X.hmass v = (extData F T Be 0).hmass v := (hag.2.1 v hv).1
        rw [hc] at this
        have hm : F.massOf (pieceOf F T Be v) = 1 := by simpa [extData] using this.symm
        have := massOf_ge_card hh (pieceOf F T Be v)
        omega
    · have hv' : ¬ ∃ P, IsHost F T Be P v := fun h => hv ((hH v).mpr h)
      rw [ptr_nonhost hv']; simp
  · -- (A2)
    intro v hv
    refine ⟨?_, ?_⟩
    · have : hosted F T ℓ0 Be v = none := by
        cases h : hosted F T ℓ0 Be v with
        | none => rfl
        | some Y => exact absurd (canon_act_iff.mpr ⟨Y, h⟩) (by rw [hv]; decide)
      exact canon_S_of_none this
    · ext w
      simp only [Finset.notMem_empty, iff_false]
      intro hw
      have := hactR v w hw
      rw [hv] at this; exact absurd this (by decide)
  · -- (A3)
    intro v hv
    obtain ⟨Y, hY⟩ := canon_act_iff.mp hv
    obtain ⟨⟨d, hd, h2, _⟩, hl⟩ := (hosted_some hh).mp hY
    have hYs : IsSubtree T Y := dec_subtree (Q_sub hh v) hd
    have hSv : A.S v = Y := canon_S_of_some hY
    have hfrw : ∀ w ∈ A.R v, A.S w ∈ Fr F T ℓ0 Y := fun w hw =>
      (fr_iff hh h0 hY).mpr (Or.inr ⟨w, hw, rfl⟩)
    have hvfr : {v} ∈ Fr F T ℓ0 Y := (fr_iff hh h0 hY).mpr (Or.inl rfl)
    have hsubY : ∀ Z ∈ Fr F T ℓ0 Y, Z ⊆ Y := fun Z hZ => by
      obtain ⟨e, he⟩ := fr_node hZ; exact dec_sub he
    have hvnot : ∀ w ∈ A.R v, v ∉ A.S w := by
      intro w hw hvw
      have := fr_eq_of_mem hh hYs (hfrw w hw) hvfr hvw (Finset.mem_singleton_self v)
      have hwv : w = v := by
        have := self_mem_S hh w (ℓ0 := ℓ0) (Be := Be)
        rw [‹A.S w = {v}›] at this; exact Finset.mem_singleton.mp this
      obtain ⟨hwn, _⟩ := (R_iff hh hY).mp hw
      unfold AsmData.R at hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      obtain ⟨k, hk⟩ := hw
      obtain ⟨-, hp, -⟩ := hptr w v k hk
      exact ptr_target_ne hh hwn (hp.symm.trans hwv.symm)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro w hw w' hw' hne
      rw [hout, hout, Finset.disjoint_left]
      intro x hx hx'
      exact hne (S_inj hh (fr_eq_of_mem hh hYs (hfrw w hw) (hfrw w' hw') hx hx'))
    · intro w hw; rw [hout]; exact hvnot w hw
    · rw [hSv]
      ext x
      simp only [Finset.mem_insert, Finset.mem_biUnion, hout]
      constructor
      · intro hx
        obtain ⟨Z, hZ, hxZ, -⟩ := fr_partition hh hYs ℓ0 hx
        rcases (fr_iff hh h0 hY).mp hZ with rfl | ⟨w, hw, rfl⟩
        · exact Or.inl (Finset.mem_singleton.mp hxZ)
        · exact Or.inr ⟨w, hw, hxZ⟩
      · rintro (rfl | ⟨w, hw, hx⟩)
        · exact lc_mem F T hl
        · exact hsubY _ (hfrw w hw) hx
    · rw [hSv]; exact ⟨hYs, ePairs_card hh.tree.isAcyclic hYs⟩
    · rw [hSv]; exact hl
    · rw [hSv]
      ext Z
      simp only [Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff, Set.mem_image,
        Finset.mem_coe, hout]
      rw [fr_iff hh h0 hY]
    · intro w k hk
      obtain ⟨hwn, hp, rfl⟩ := hptr w v k hk
      have hwR : w ∈ A.R v := by
        unfold AsmData.R; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨_, hk⟩
      obtain ⟨-, hpw⟩ := (R_iff hh hY).mp hwR
      rw [hSv, ← hpw]
      have hm := (parent_mass hh hwn (ℓ0 := ℓ0)).1
      exact ⟨Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by norm_num) _⟩
  · -- (A4)
    intro v hv
    have hvh := (hH v).mp hv
    have hoQ : A.out v = pieceOf F T Be v := by rw [hout]; exact S_host hh hvh
    rw [hoQ]
    refine ⟨?_, fun hex => ?_, (Q_sub hh v).2, fun a b => ?_⟩
    · have : X.hmass v = (extData F T Be 0).hmass v := (hag.2.1 v hv).1
      rw [this]; rfl
    · have : X.exposed v = (extData F T Be 0).exposed v := (hag.2.1 v hv).2
      rw [hex] at this
      have hE : ExposedPiece F T Be (pieceOf F T Be v) := by
        simpa [extData] using this.symm
      obtain ⟨_, c, _, _, _, he⟩ := hE
      have := (pieceOf_spec hh Be v).2
      rw [he] at this ⊢; rw [Finset.mem_singleton.mp this]
    · rw [hag.2.2]
      simp only [mem_extCuts]
      constructor
      · rintro ⟨hab, ha, hb⟩
        have hcut : ∀ {x y}, T.Adj x y → x ∈ pieceOf F T Be v → y ∉ pieceOf F T Be v →
            IsCut F T Be x y := fun {x y} hxy hx hy => ⟨hxy, fun he => hy (by
              rw [← (pieceOf_eq hh (pieceOf_spec hh Be v).1 hx), he]; exact (pieceOf_spec hh Be y).2)⟩
        rcases lt_or_gt_of_ne hab.ne with hlt | hlt
        · refine ⟨_, ⟨a, b, hlt, hcut hab ha hb, rfl⟩, rfl, Or.inl ⟨rfl, rfl, ?_⟩⟩
          exact (hostOf_eq_iff hh hvh).mpr ha
        · refine ⟨_, ⟨b, a, hlt, ⟨hab.symm, fun he => (hcut hab ha hb).2 he.symm⟩, rfl⟩,
            congrArg F.prio Sym2.eq_swap, Or.inr ⟨rfl, rfl, ?_⟩⟩
          exact (hostOf_eq_iff hh hvh).mpr ha
      · rintro ⟨e, ⟨x, y, hxy, hc, rfl⟩, hpr, h⟩
        rcases h with ⟨rfl, rfl, hu⟩ | ⟨rfl, rfl, hu⟩
        · have ha := (hostOf_eq_iff hh hvh).mp hu
          refine ⟨hc.1, ha, fun hb => hc.2 ?_⟩
          rw [pieceOf_eq hh (pieceOf_spec hh Be v).1 ha, pieceOf_eq hh (pieceOf_spec hh Be v).1 hb]
        · have ha := (hostOf_eq_iff hh hvh).mp hu
          refine ⟨hc.1.symm, ha, fun hb => hc.2 ?_⟩
          rw [pieceOf_eq hh (pieceOf_spec hh Be v).1 ha, pieceOf_eq hh (pieceOf_spec hh Be v).1 hb]
  · -- (A4), records
    intro v hv e he
    have hvh := (hH v).mp hv
    have hoQ : A.out v = pieceOf F T Be v := by rw [hout]; exact S_host hh hvh
    rw [hoQ]
    rw [hag.2.2, mem_extCuts] at he
    obtain ⟨x, y, hxy, hc, rfl⟩ := he
    refine ⟨fun hu => ?_, fun hu => ?_⟩
    · have ha := (hostOf_eq_iff hh hvh).mp hu
      refine ⟨hc.1, ha, fun hb => hc.2 ?_, rfl⟩
      rw [pieceOf_eq hh (pieceOf_spec hh Be v).1 ha, pieceOf_eq hh (pieceOf_spec hh Be v).1 hb]
    · have hb := (hostOf_eq_iff hh hvh).mp hu
      refine ⟨hc.1, hb, fun ha => hc.2 ?_, rfl⟩
      rw [pieceOf_eq hh (pieceOf_spec hh Be v).1 ha, pieceOf_eq hh (pieceOf_spec hh Be v).1 hb]

end

end PaperII.Batch6.AsmConds
