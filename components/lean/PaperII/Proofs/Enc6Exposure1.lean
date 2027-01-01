/-
Proof of `enc:exposure` (i) (sizes) (Paper II, Appendix A): `EncExposureI`, with the absolute
constant `K = 448`. Does not depend on `TandonHyp`.
-/
import PaperII.Proofs.Enc6Exposure2
import PaperII.Proofs.Enc6ExpoSteiner

namespace PaperII.Batch6.Exposure1

open PaperII.Batch6 Expo CentroidsProof ExpoBase Exposure2 Exposure6 ExpoSteiner SimpleGraph

open Classical

variable {n : ℕ} {F : Frame n} {T : SimpleGraph (Fin n)} {Be : ℕ}

lemma geom_bound (N M : ℕ) (c : ℕ → ℕ) (h : ∀ k < N, 2 ^ k * c k ≤ M) :
    ∑ k ∈ Finset.range N, c k ≤ 2 * M := by
  have hR : (∑ k ∈ Finset.range N, (c k : ℝ)) ≤ 2 * M := by
    have h1 : ∀ k ∈ Finset.range N, (c k : ℝ) ≤ M * (1 / 2) ^ k := by
      intro k hk
      have := h k (Finset.mem_range.mp hk)
      have hpos : (0 : ℝ) < 2 ^ k := by positivity
      rw [div_pow, one_pow, mul_one_div, le_div_iff₀ hpos]
      exact_mod_cast (by rw [mul_comm]; exact this : c k * 2 ^ k ≤ M)
    calc (∑ k ∈ Finset.range N, (c k : ℝ)) ≤ ∑ k ∈ Finset.range N, (M : ℝ) * (1 / 2) ^ k :=
          Finset.sum_le_sum h1
      _ = M * ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ k := by rw [Finset.mul_sum]
      _ ≤ M * 2 := by
          apply mul_le_mul_of_nonneg_left (sum_geometric_two_le N) (by positivity)
      _ = 2 * M := by ring
  exact_mod_cast hR

section

variable (hh : H0 F T)
include hh

lemma strict_half {A B : Finset (Fin n)} (hA : RecSet F T Be A) (hB : RecSet F T Be B)
    (hlt : A ⊂ B) : 2 * F.massOf A ≤ F.massOf B := by
  obtain ⟨-, h2, -⟩ := ExpoBase.lam hh hA hB
  obtain ⟨-, hc⟩ := h2 hlt
  obtain ⟨c, hcB⟩ := lc_exists F T hh (recSet_subtree hh hB)
  have hcA := hc c hcB
  have hsub : A ⊆ B.erase c := fun x hx =>
    Finset.mem_erase.mpr ⟨fun h => hcA (h ▸ hx), hlt.1 hx⟩
  obtain ⟨a, ha⟩ := recSet_nonempty hh hA
  have h1 := subtree_sub_comp T (recSet_subtree hh hA) hsub ha
  have h2 := lc_half F T hcB (hsub ha)
  exact le_trans (Nat.mul_le_mul_left 2 (massOf_mono F h1)) h2

lemma level_disj {k : ℕ} {A B : Finset (Fin n)} (hA : RecSet F T Be A) (hB : RecSet F T Be B)
    (hAk : 2 ^ k * Be < F.massOf A ∧ F.massOf A ≤ 2 ^ (k + 1) * Be)
    (hBk : 2 ^ k * Be < F.massOf B ∧ F.massOf B ≤ 2 ^ (k + 1) * Be) (hne : A ≠ B) :
    Disjoint A B := by
  have e : 2 ^ (k + 1) * Be = 2 * (2 ^ k * Be) := by ring
  rw [e] at hAk hBk
  rcases (ExpoBase.lam hh hA hB).1 with h | h | h
  · have := strict_half hh hA hB (Finset.ssubset_iff_subset_ne.mpr ⟨h, hne⟩); omega
  · have := strict_half hh hB hA (Finset.ssubset_iff_subset_ne.mpr ⟨h, Ne.symm hne⟩); omega
  · exact h

/-- Recursion sets of mass above `B_e`: at most `2M/B_e`. -/
lemma recSets_card (hBe : 1 ≤ Be) (Ss : Finset (Finset (Fin n)))
    (hS : ∀ S ∈ Ss, RecSet F T Be S ∧ Be < F.massOf S) :
    Be * Ss.card ≤ 2 * F.massOf Finset.univ := by
  set M := F.massOf Finset.univ
  let lev : Finset (Fin n) → ℕ := fun S => Nat.log 2 ((F.massOf S - 1) / Be)
  have hlev : ∀ S ∈ Ss, lev S < M + 1 ∧ 2 ^ lev S * Be < F.massOf S ∧
      F.massOf S ≤ 2 ^ (lev S + 1) * Be := by
    intro S hS'
    have hm := (hS S hS').2
    have hmM : F.massOf S ≤ M := massOf_mono F (Finset.subset_univ _)
    set q := (F.massOf S - 1) / Be
    have hq : 1 ≤ q := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have h1 : 2 ^ lev S ≤ q := Nat.pow_log_le_self 2 (by omega)
    have h2 : q < 2 ^ (lev S + 1) := Nat.lt_pow_succ_log_self (by norm_num) q
    have h3 : q * Be ≤ F.massOf S - 1 := Nat.div_mul_le_self _ _
    have h4 : F.massOf S - 1 < q * Be + Be := Nat.lt_div_mul_add (by omega)
    have h5 : lev S < 2 ^ lev S := Nat.lt_two_pow_self
    have h6 : q ≤ F.massOf S - 1 := Nat.div_le_self _ _
    refine ⟨by omega, ?_, ?_⟩
    · have := Nat.mul_le_mul_right Be h1; omega
    · have : (q + 1) * Be ≤ 2 ^ (lev S + 1) * Be := Nat.mul_le_mul_right Be h2
      rw [add_mul, one_mul] at this; omega
  rw [Finset.card_eq_sum_card_fiberwise (f := lev) (t := Finset.range (M + 1))
    (fun S hS' => Finset.mem_range.mpr (hlev S hS').1), Finset.mul_sum]
  apply geom_bound
  intro k _
  set Sk := Ss.filter fun S => lev S = k
  have hdisj : ∀ A ∈ Sk, ∀ B ∈ Sk, A ≠ B → Disjoint A B := by
    intro A hA B hB hne
    obtain ⟨hA1, hA2⟩ := Finset.mem_filter.mp hA
    obtain ⟨hB1, hB2⟩ := Finset.mem_filter.mp hB
    have a := hlev A hA1; have b := hlev B hB1
    rw [hA2] at a; rw [hB2] at b
    exact level_disj hh (hS A hA1).1 (hS B hB1).1 a.2 b.2 hne
  have hsum : ∑ S ∈ Sk, F.massOf S ≤ M := by
    unfold Frame.massOf
    rw [← Finset.sum_biUnion (fun A hA B hB hne => hdisj A hA B hB hne)]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hlow : Sk.card • (2 ^ k * Be) ≤ ∑ S ∈ Sk, F.massOf S := by
    apply Finset.card_nsmul_le_sum
    intro S hS'
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hS'
    have := (hlev S h1).2.1; rw [h2] at this; exact this.le
  rw [smul_eq_mul] at hlow
  calc 2 ^ k * (Be * Sk.card) = Sk.card * (2 ^ k * Be) := by ring
    _ ≤ M := hlow.trans hsum

lemma exposed_card (hBe : 1 ≤ Be) :
    Be * ((pieces F T Be).filter (ExposedPiece F T Be)).card ≤ 2 * F.massOf Finset.univ := by
  set E := (pieces F T Be).filter (ExposedPiece F T Be)
  have hex : ∀ P ∈ E, ∃ S, RecSet F T Be S ∧ Be < F.massOf S ∧ ∃ c, IsLC F T S c ∧ P = {c} :=
    fun P hP => by
      obtain ⟨S, c, hS, hm, hc, he⟩ := (Finset.mem_filter.mp hP).2
      exact ⟨S, hS, hm, c, hc, he⟩
  let g : Finset (Fin n) → Finset (Fin n) := fun P =>
    if hP : P ∈ E then Classical.choose (hex P hP) else ∅
  have hg : ∀ P (hP : P ∈ E), RecSet F T Be (g P) ∧ Be < F.massOf (g P) ∧
      ∃ c, IsLC F T (g P) c ∧ P = {c} := fun P hP => by
    simp only [g, dif_pos hP]; exact Classical.choose_spec (hex P hP)
  have hinj : Set.InjOn g E := by
    intro P hP P' hP' he
    obtain ⟨_, _, c, hc, hPc⟩ := hg P hP
    obtain ⟨_, _, c', hc', hPc'⟩ := hg P' hP'
    rw [he] at hc; rw [hPc, hPc', lc_unique F T hc hc']
  rw [← Finset.card_image_of_injOn hinj]
  exact recSets_card hh hBe _ fun S hS => by
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hS
    exact ⟨(hg P hP).1, (hg P hP).2.1⟩

lemma small_card (hdeg : ∀ v, (Finset.univ.filter (T.Adj v)).card ≤ 3) :
    ((pieces F T Be).filter (SmallPiece F T Be)).card ≤
      3 * ((pieces F T Be).filter (ExposedPiece F T Be)).card + 1 := by
  set Sm := (pieces F T Be).filter (SmallPiece F T Be)
  set E := (pieces F T Be).filter (ExposedPiece F T Be)
  have : Nonempty (Fin n) := hh.tree.1.nonempty
  have hex : ∀ P ∈ Sm.erase Finset.univ, ∃ w ∈ P, ∃ c, {c} ∈ E ∧ T.Adj c w := by
    intro P hP
    obtain ⟨hne, hP⟩ := Finset.mem_erase.mp hP
    obtain ⟨hR, _⟩ := (Finset.mem_filter.mp hP).2
    cases hR with
    | root => exact absurd rfl hne
    | @sub S c y hS hmS hc hy =>
      obtain ⟨p⟩ := (recSet_subtree hh hS).2 c (lc_mem F T hc) y (Finset.mem_of_mem_erase hy)
      rcases exit_lemma T S c p (Finset.ne_of_mem_erase hy) with ⟨c', hadj, _, hR⟩ | ⟨h, _⟩
      · refine ⟨c', (mem_comp _ _ _ _).mpr ⟨hy, hR.symm⟩, c, ?_, hadj⟩
        have hE : ExposedPiece F T Be {c} := ⟨S, c, hS, hmS, hc, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hE⟩, hE⟩
      · exact absurd rfl h
  let g : Finset (Fin n) → Fin n := fun P =>
    if hP : P ∈ Sm.erase Finset.univ then Classical.choose (hex P hP) else Classical.arbitrary _
  have hg : ∀ P (hP : P ∈ Sm.erase Finset.univ), g P ∈ P ∧ ∃ c, {c} ∈ E ∧ T.Adj c (g P) :=
    fun P hP => by simp only [g, dif_pos hP]; exact Classical.choose_spec (hex P hP)
  let N := E.biUnion fun Q => Finset.univ.filter fun w => ∃ c ∈ Q, T.Adj c w
  have h1 : (Sm.erase Finset.univ).card ≤ N.card := by
    apply Finset.card_le_card_of_injOn g
    · intro P hP
      obtain ⟨_, c, hcE, hadj⟩ := hg P hP
      exact Finset.mem_biUnion.mpr ⟨{c}, hcE, Finset.mem_filter.mpr ⟨Finset.mem_univ _, c,
        Finset.mem_singleton_self c, hadj⟩⟩
    · intro P hP P' hP' he
      have hp1 : IsPiece F T Be P :=
        Or.inl (Finset.mem_filter.mp (Finset.mem_of_mem_erase hP)).2
      have hp2 : IsPiece F T Be P' :=
        Or.inl (Finset.mem_filter.mp (Finset.mem_of_mem_erase hP')).2
      exact piece_unique hh hp1 hp2 (hg P hP).1 (he ▸ (hg P' hP').1)
  have h2 : N.card ≤ 3 * E.card := by
    refine (Finset.card_biUnion_le).trans ?_
    rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro Q hQ
    obtain ⟨_, c, _, _, _, rfl⟩ := (Finset.mem_filter.mp hQ).2
    refine le_trans (Finset.card_le_card ?_) (hdeg c)
    intro w hw
    obtain ⟨c', hc', hadj⟩ := (Finset.mem_filter.mp hw).2
    rw [Finset.mem_singleton.mp hc'] at hadj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩
  by_cases hu : Finset.univ ∈ Sm
  · have := Finset.card_erase_add_one hu; omega
  · rw [Finset.erase_eq_of_notMem hu] at h1; omega

lemma terminals_card : (terminals F T Be).card ≤ 2 * (cutPairs F T Be).card := by
  have hsub : terminals F T Be ⊆ (cutPairs F T Be).image Prod.fst ∪ (cutPairs F T Be).image Prod.snd := by
    intro t ht
    obtain ⟨u, hu⟩ := (Finset.mem_filter.mp ht).2
    rcases lt_or_gt_of_ne hu.1.ne with hlt | hlt
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(t, u),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hu⟩, rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(u, t),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, isCut_symm hu⟩, rfl⟩)
  have := Finset.card_le_card hsub
  have h1 := Finset.card_union_le ((cutPairs F T Be).image Prod.fst) ((cutPairs F T Be).image Prod.snd)
  have h2 := Finset.card_image_le (s := cutPairs F T Be) (f := Prod.fst)
  have h3 := Finset.card_image_le (s := cutPairs F T Be) (f := Prod.snd)
  omega

/-- The second vertex of the path of a compressed edge. -/
noncomputable def secondOf (u v : Fin n) : Fin n :=
  if h : ∃ ℓ, CompEdge F T Be (pieceOf F T Be u) u v ℓ then (h.choose_spec.2.2.choose).getVert 1
  else u

omit hh in
lemma secondOf_spec {u v : Fin n} (h : ∃ ℓ, CompEdge F T Be (pieceOf F T Be u) u v ℓ) :
    ∃ p : (restr T (pieceOf F T Be u)).Walk u v, p.IsPath ∧ 0 < p.length ∧
      (∀ z ∈ p.support, z ≠ u → z ≠ v → z ∉ compVerts F T Be (pieceOf F T Be u)) ∧
      secondOf (F := F) (T := T) (Be := Be) u v = p.getVert 1 := by
  obtain ⟨hp, hl, hin, _⟩ := h.choose_spec.2.2.choose_spec
  exact ⟨_, hp, hl, hin, by simp only [secondOf, dif_pos h]⟩

lemma comps_card (hdeg : ∀ v, (Finset.univ.filter (T.Adj v)).card ≤ 3) (D : ℕ) :
    (extData F T Be D).comps.card ≤ 3 * ∑ Q ∈ pieces F T Be, (compVerts F T Be Q).card := by
  set Pairs := Finset.univ.filter fun e : Fin n × Fin n =>
    e.1 < e.2 ∧ ∃ ℓ, CompEdge F T Be (pieceOf F T Be e.1) e.1 e.2 ℓ
  set U := (pieces F T Be).biUnion (compVerts F T Be)
  set Dts := U.biUnion fun u => (Finset.univ.filter (T.Adj u)).image fun w => (u, w)
  have h1 : (extData F T Be D).comps.card ≤ Pairs.card := Finset.card_image_le
  have h2 : Pairs.card ≤ Dts.card := by
    apply Finset.card_le_card_of_injOn
      (fun e => (e.1, secondOf (F := F) (T := T) (Be := Be) e.1 e.2))
    · intro e he
      obtain ⟨_, hex⟩ := (Finset.mem_filter.mp he).2
      obtain ⟨p, _, hl, _, hs⟩ := secondOf_spec hex
      obtain ⟨ℓ, hE⟩ := hex
      refine Finset.mem_biUnion.mpr ⟨e.1, Finset.mem_biUnion.mpr ⟨pieceOf F T Be e.1, ?_, hE.1⟩, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (pieceOf_spec hh Be e.1).1⟩
      · refine Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        rw [hs]
        have := p.adj_getVert_succ (i := 0) hl
        rw [Walk.getVert_zero] at this
        exact ((restr_adj _ _ _ _).mp this).1
    · intro e he e' he' heq
      simp only [Prod.mk.injEq] at heq
      obtain ⟨hu, hw⟩ := heq
      obtain ⟨_, hex⟩ := (Finset.mem_filter.mp he).2
      obtain ⟨_, hex'⟩ := (Finset.mem_filter.mp he').2
      obtain ⟨p, hp, hl, hin, hs⟩ := secondOf_spec hex
      obtain ⟨p', hp', hl', hin', hs'⟩ := secondOf_spec hex'
      obtain ⟨ℓ, hE⟩ := hex
      obtain ⟨ℓ', hE'⟩ := hex'
      obtain ⟨a, b⟩ := e
      obtain ⟨a', b'⟩ := e'
      simp only at hu hw hs hs' hE hE' p p' hp hp' hl hl' hin hin' ⊢
      subst hu
      rw [hs, hs'] at hw
      have hP := (pieceOf_spec hh Be a).1
      rcases le_total p.length p'.length with hle | hle
      · rw [compEdge_second_inj hh hdeg hP hE.1 hE.2.1 hE'.2.1 p hp hl hin p' hp' hl' hin' hw hle]
      · rw [compEdge_second_inj hh hdeg hP hE'.1 hE'.2.1 hE.2.1 p' hp' hl' hin' p hp hl hin hw.symm
          hle]
  have h3 : Dts.card ≤ 3 * U.card := by
    refine (Finset.card_biUnion_le).trans ?_
    rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun u _ => Finset.card_image_le.trans (hdeg u)
  have h4 : U.card ≤ ∑ Q ∈ pieces F T Be, (compVerts F T Be Q).card := Finset.card_biUnion_le
  omega

lemma terminalsOf_sum :
    ∑ Q ∈ pieces F T Be, (terminalsOf F T Be Q).card = (terminals F T Be).card := by
  rw [← Finset.card_biUnion]
  · congr 1
    ext t
    simp only [Finset.mem_biUnion, terminals, terminalsOf, Finset.mem_filter, Finset.mem_univ,
      true_and, pieces]
    constructor
    · rintro ⟨_, _, _, ht⟩; exact ht
    · intro ht; exact ⟨_, (pieceOf_spec hh Be t).1, (pieceOf_spec hh Be t).2, ht⟩
  · intro Q hQ Q' hQ' hne
    show Disjoint _ _
    rw [Finset.disjoint_left]
    intro t ht ht'
    exact hne (piece_unique hh (by simpa [pieces] using hQ) (by simpa [pieces] using hQ')
      (Finset.mem_filter.mp ht).1 (Finset.mem_filter.mp ht').1)

lemma pieces_card_split :
    (pieces F T Be).card = ((pieces F T Be).filter (ExposedPiece F T Be)).card +
      ((pieces F T Be).filter (SmallPiece F T Be)).card := by
  rw [← Finset.card_filter_add_card_filter_not (s := pieces F T Be) (ExposedPiece F T Be)]
  congr 2
  apply Finset.filter_congr
  intro P hP
  have hP' : IsPiece F T Be P := by simpa [pieces] using hP
  constructor
  · intro h; rcases hP' with h' | h'
    · exact h'
    · exact absurd h' h
  · intro h hE; exact exposed_not_small hh hE h

end

/-- **enc:exposure (i)**, with `K = 448`. -/
theorem encExposureI : EncExposureI := by
  refine ⟨448, ?_⟩
  intro n F T D Be ℓ' hHyp hBe hℓ M P
  have hh : H0 F T := ⟨hHyp.1, hHyp.2.2.1⟩
  have hdeg := hHyp.2.1
  have hsplit := pieces_card_split hh (Be := Be)
  have hE0 := exposed_card hh hBe
  have hS0 := small_card hh (Be := Be) hdeg
  have hcut := cutPairs_card hh (Be := Be)
  have hterm := terminals_card hh (Be := Be)
  obtain ⟨e, he⟩ : ∃ e, ((pieces F T Be).filter (ExposedPiece F T Be)).card = e := ⟨_, rfl⟩
  obtain ⟨sm, hsm⟩ : ∃ s, ((pieces F T Be).filter (SmallPiece F T Be)).card = s := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, (pieces F T Be).card = p := ⟨_, rfl⟩
  have hE : Be * e ≤ 2 * M := he ▸ hE0
  have hS : sm ≤ 3 * e + 1 := by rw [← he, ← hsm]; exact hS0
  have hpes : p = e + sm := by rw [← hp, ← he, ← hsm]; exact hsplit
  have hBs : Be * sm ≤ 6 * M + Be := by nlinarith [Nat.mul_le_mul_left Be hS]
  have hBp : Be * p ≤ 8 * M + Be := by rw [hpes]; nlinarith
  refine ⟨he ▸ hE0, hsm ▸ hBs, fun Q _ hQ => hQ.2, hcut, hterm, fun Q hQ hne =>
    compVerts_card hh hdeg (by simpa [P, pieces] using hQ) hne, ?_⟩
  rw [hp] at hcut
  have hhosts : (extData F T Be D).hosts.card = p := (hosts_card hh D).trans hp
  have hcuts : (extData F T Be D).cuts.card ≤ p := by rw [cuts_card hh D]; omega
  have hterms : (extData F T Be D).terms.card ≤ 2 * p := by
    rw [extData_terms_eq hh D]; omega
  have hcv : ∑ Q ∈ pieces F T Be, (compVerts F T Be Q).card ≤
      2 * ∑ Q ∈ pieces F T Be, (terminalsOf F T Be Q).card := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro Q hQ
    by_cases hne : (terminalsOf F T Be Q).Nonempty
    · exact (compVerts_card hh hdeg (by simpa [pieces] using hQ) hne).le
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [compVerts_empty hne]; simp
  have hcomps : (extData F T Be D).comps.card ≤ 12 * p := by
    have := comps_card hh (Be := Be) hdeg D
    rw [terminalsOf_sum hh] at hcv
    omega
  have e1 : (extData F T Be D).hosts.card * (2 * ℓ' + 1) ≤ 3 * (p * ℓ') := by
    rw [hhosts]; nlinarith
  have e2 : (extData F T Be D).cuts.card * (5 * ℓ') ≤ 5 * (p * ℓ') := by nlinarith
  have e3 : (extData F T Be D).comps.card * (4 * ℓ') ≤ 48 * (p * ℓ') := by nlinarith
  have e4 : (extData F T Be D).terms.card * (2 * D) ≤ 4 * (p * D) := by nlinarith
  have hlen : (extData F T Be D).encLen ℓ' D ≤ 56 * (p * (ℓ' + D)) := by
    unfold Cand.encLen
    have : 56 * (p * (ℓ' + D)) = 56 * (p * ℓ') + 56 * (p * D) := by ring
    omega
  clear_value M P
  have h8 : Be * p ≤ 8 * (M + Be) := by omega
  calc Be * (extData F T Be D).encLen ℓ' D ≤ Be * (56 * (p * (ℓ' + D))) :=
        Nat.mul_le_mul_left _ hlen
    _ = 56 * ((Be * p) * (ℓ' + D)) := by ring
    _ ≤ 56 * ((8 * (M + Be)) * (ℓ' + D)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h8)
    _ = 448 * (M + Be) * (ℓ' + D) := by ring

end PaperII.Batch6.Exposure1

#print axioms PaperII.Batch6.Exposure1.encExposureI
