import PaperII.Proofs.Enc8ParamsG4
import PaperII.Proofs.Enc8PayloadG4

/-! `enc:bijection` (Part G): **the data at a position.** `c_tr = ctrG` meets the transcript bound
for every reduction input (no lower bound on `C` is needed: the constant of `enc:transcript` is
taken for the digit bound `D ≤ D·ℓ`); so `trSet` is the set of all transcripts along which `P_𝔭`
outputs `1` (the set is finite), and `trCodeSet` the set of transcripts with one valid code of the
test's width per prefix test. -/

set_option linter.unusedSimpArgs false

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6

open Classical

noncomputable section

variable {x : RedInput} {C B : ℕ}

/-- **`c_tr` meets the transcript bound** (every `C`). -/
lemma trBound_ctrG' (hH : x.Hyp B C) : TrBound (keyData x C) (params x) (ctrG x C) := by
  obtain ⟨ctr, hctr⟩ := transcriptM.2 ((keyData x C).D : ℝ)
  have hK := Enc8RecId.keyData_good hH
  have hℓ : 1 ≤ ell x.Ngen := Enc8Final.ell_pos' x.Ngen
  have hD : ((keyData x C).D : ℝ) ≤ ((keyData x C).D : ℝ) * ell x.Ngen := by
    have : (1 : ℝ) ≤ ell x.Ngen := by exact_mod_cast hℓ
    nlinarith [(Nat.cast_nonneg (keyData x C).D : (0 : ℝ) ≤ _)]
  have hT : ctr ∈ {c | TrBound (keyData x C) (params x) c} := hctr (keyData x C) (ell x.Ngen) x.Ngen hK hℓ hD
  exact Nat.sInf_mem ⟨ctr, hT⟩

/-- The transcripts of bounded size form a finite set. -/
lemma trSet_finite : {t : List TItem | ∃ obs bits, replay (params x) (keyData x C) (checkProg (params x)) t =
      some (obs, bits) ∧ bits ≤ ctrG x C * (params x).lam}.Finite := by
  let A := {it // it ∈ Enc8PayloadG.itemsM (Enc8PayloadG.MM x C)}
  have hfin : ((fun l : List A => l.map Subtype.val) '' {l : List A | l.length ≤ Enc8PayloadG.Lt x}).Finite :=
    (List.finite_length_le A _).image _
  refine hfin.subset ?_
  rintro t ⟨obs, bits, hr, -⟩
  obtain ⟨h1, -, h3, -⟩ := Enc8PayloadG.replay_checkProg_numbers hr
  refine ⟨t.attach.map fun it => ⟨it.1, Enc8PayloadG.mem_itemsM (h3 it.1 it.2)⟩, ?_, ?_⟩
  · simp only [Set.mem_setOf_eq, List.length_map, List.length_attach]; exact h1
  · show (List.map _ (List.map _ t.attach)) = t
    rw [List.map_map]
    exact List.attach_map_subtype_val t

lemma mem_trSet_iff {t : List TItem} : t ∈ trSet x C ↔ ∃ obs bits,
    replay (params x) (keyData x C) (checkProg (params x)) t = some (obs, bits) ∧
      bits ≤ ctrG x C * (params x).lam := by
  unfold trSet
  rw [dif_pos trSet_finite, Set.Finite.mem_toFinset]
  rfl

/-- A transcript of `P_𝔭` lies in `trSet`. -/
lemma mem_trSet_of (hH : x.Hyp B C) {t : List TItem} {obs : List Oblig} {bits : ℕ}
    (h : replay (params x) (keyData x C) (checkProg (params x)) t = some (obs, bits)) : t ∈ trSet x C :=
  mem_trSet_iff.2 ⟨obs, bits, h, (trBound_ctrG' hH t obs bits h).1⟩

/-- The codes of width `w` are the valid codes of width `w`. -/
lemma mem_codeSet_iff {w : ℕ} {κ : Codes.Code} : κ ∈ Batch7.PF.codeSet w ↔ κ.Valid w := by
  obtain ⟨ρ, pl, sm⟩ := κ
  unfold Batch7.PF.codeSet Codes.codesOf Codes.words Codes.Code.Valid
  simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, Finset.mem_insert,
    Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and, Codes.Code.mk.injEq]
  constructor
  · rintro ⟨ρ', hρ', b', ⟨-, hb'⟩, s, ⟨f, rfl⟩, rfl, rfl, rfl⟩
    refine ⟨hρ'.1, hρ'.2, fun h => ?_, ?_⟩
    · subst h; simpa using hb'
    · simp only [List.length_ofFn]; rfl
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨ρ, ⟨h1, h2⟩, pl, ⟨by cases pl <;> simp, ?_⟩, sm, ⟨fun i => sm.get ⟨i, ?_⟩, ?_⟩, rfl, rfl, rfl⟩
    · cases pl
      · exact Or.inr (h3 rfl)
      · exact Or.inl rfl
    · have := i.2; rw [h4]; exact this
    · apply List.ext_get
      · simp [h4]; rfl
      · intro n h1 h2; simp

lemma mem_codeLists_iff : ∀ {Ls : List ℕ} {cs : List Codes.Code},
    cs ∈ codeLists Ls ↔ cs.length = Ls.length ∧
      ∀ (j : ℕ) (h1 : j < cs.length) (h2 : j < Ls.length), cs[j] ∈ Batch7.PF.codeSet Ls[j]
  | [], cs => by
    simp only [codeLists, Finset.mem_singleton, List.length_nil, List.length_eq_zero_iff]
    constructor
    · rintro rfl; exact ⟨rfl, fun j h1 => absurd h1 (by simp)⟩
    · exact fun h => h.1
  | L :: Ls, cs => by
    simp only [codeLists, Finset.mem_image, Finset.mem_product]
    constructor
    · rintro ⟨⟨κ, cs'⟩, ⟨hκ, hcs'⟩, rfl⟩
      obtain ⟨hl, hj⟩ := mem_codeLists_iff.1 hcs'
      refine ⟨by simp [hl], fun j h1 h2 => ?_⟩
      rcases j with _ | j
      · exact hκ
      · exact hj j (by simpa using h1) (by simpa using h2)
    · rintro ⟨hl, hj⟩
      rcases cs with _ | ⟨κ, cs'⟩
      · simp at hl
      · refine ⟨(κ, cs'), ⟨hj 0 (by simp) (by simp), mem_codeLists_iff.2 ⟨by simpa using hl, fun j h1 h2 =>
          hj (j + 1) (by simpa using h1) (by simpa using h2)⟩⟩, rfl⟩

lemma prefLs_eq {t : List TItem} {obs : List Oblig} {bits : ℕ}
    (h : replay (params x) (keyData x C) (checkProg (params x)) t = some (obs, bits)) :
    prefLs x C t = (prefTests obs).map fun e => e.2.2 := by
  unfold prefLs; rw [h]

/-- **The data of a requested position lie in `trCodeSet`** if the transcript is one of `P_𝔭` and
the codes are valid of the tests' widths. -/
lemma mem_trCodeSet_iff (hH : x.Hyp B C) {t : List TItem} {cs : List Codes.Code} :
    (t, cs) ∈ trCodeSet x C ↔ ∃ obs bits,
      replay (params x) (keyData x C) (checkProg (params x)) t = some (obs, bits) ∧
      cs.length = (prefTests obs).length ∧
      ∀ j : Fin (prefTests obs).length, ∀ κ, cs[j.1]? = some κ → κ.Valid ((prefTests obs).get j).2.2 := by
  unfold trCodeSet
  simp only [Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨t', ht', cs', hcs', rfl, rfl⟩
    obtain ⟨obs, bits, hr, -⟩ := mem_trSet_iff.1 ht'
    rw [prefLs_eq hr, mem_codeLists_iff] at hcs'
    refine ⟨obs, bits, hr, by simpa using hcs'.1, fun j κ hκ => ?_⟩
    have hj : (j : ℕ) < cs'.length := by rw [hcs'.1]; simp
    rw [List.getElem?_eq_getElem hj] at hκ
    cases hκ
    have := hcs'.2 j hj (by simp)
    rw [mem_codeSet_iff] at this
    simpa using this
  · rintro ⟨obs, bits, hr, hl, hv⟩
    refine ⟨t, mem_trSet_of hH hr, cs, ?_, rfl, rfl⟩
    rw [prefLs_eq hr, mem_codeLists_iff]
    refine ⟨by simpa using hl, fun j h1 h2 => ?_⟩
    have := hv ⟨j, by rw [← hl]; exact h1⟩ cs[j] (List.getElem?_eq_getElem h1)
    rw [mem_codeSet_iff]
    simpa using this

end

end PaperII.Batch8.G.BijG
