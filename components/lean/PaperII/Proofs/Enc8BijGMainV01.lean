import PaperII.Proofs.Enc8PotEmbed

/-! `enc:bijection` (Part G), vertex part: **the embedding of `Γ(𝔟,𝔯)` into `V^pot(𝔟)` as a map.**
For `𝔯 ∈ 𝓡_𝔟` the vertex `y` of the copy graph `copyData 𝔟 𝔯` goes to the potential vertex
`emb y` of key `potKeyOf 𝔟 𝔯 y` (`PotEmbedM`). The map is strictly monotone (so injective and
order reflecting), keeps masses and tasks, maps the edges of `Γ(𝔟,𝔯)` to edges of `Γ^pot(𝔟)`, and
its kinds are read from the index: anchors `y < n`, permanent ports `n ≤ y < n + 2r'`, hosted
ports beyond. -/

set_option linter.unusedSimpArgs false

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch5.Enc PaperII.Batch6 Enc8PotEmbed

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)} {r : ORec (keyData x C) (params x)}

/-- The copy graph of `𝔯`. -/
abbrev CG (b : ExtBranch (keyData x C)) (r : ORec (keyData x C) (params x)) : CopyData :=
  copyData x C b r

lemma potKeyOf_mem (hb : b ∈ extBranches (keyData x C) (params x)) (hr : r ∈ recs (P := params x) b)
    (y : Fin (CG b r).nV) : potKeyOf b r y ∈ potList x C b := by
  obtain ⟨c, hc, hck⟩ := keyOf_mem hb (keyData_noloop x C) hr y
  exact mem_potList.2 ⟨c, hc, hck⟩

lemma pnum_potKeyOf_lt (hb : b ∈ extBranches (keyData x C) (params x)) (hr : r ∈ recs (P := params x) b)
    (y : Fin (CG b r).nV) : pnum b (potKeyOf b r y) < nPV x C b := by
  rw [nPV_eq]; exact List.idxOf_lt_length_iff.2 (potKeyOf_mem hb hr y)

/-- **The embedding** `y ↦` the potential vertex of `y`. -/
def emb (hb : b ∈ extBranches (keyData x C) (params x)) (hr : r ∈ recs (P := params x) b)
    (y : Fin (CG b r).nV) : PV x C b :=
  ⟨pnum b (potKeyOf b r y), pnum_potKeyOf_lt hb hr y⟩

variable (hb : b ∈ extBranches (keyData x C) (params x)) (hr : r ∈ recs (P := params x) b)

lemma emb_val (y : Fin (CG b r).nV) : (emb hb hr y : ℕ) = pnum b (potKeyOf b r y) := rfl

lemma pidx_emb (y : Fin (CG b r).nV) : pidx b (potKeyOf b r y) = some (emb hb hr y) := by
  obtain ⟨z, hz, -, hzv⟩ := pidx_of_mem (potKeyOf_mem hb hr y)
  rw [hz]; congr 1; exact Fin.ext hzv

lemma pkey_emb (y : Fin (CG b r).nV) : pkey (emb hb hr y) = potKeyOf b r y :=
  (pkey_of_pidx (pidx_emb hb hr y)).1

lemma pcode_emb (y : Fin (CG b r).nV) : pcode (emb hb hr y) = cd b r y := by
  unfold pcode cd; rw [pkey_emb]

lemma emb_strictMono : StrictMono (emb hb hr) := by
  intro y y' h
  show pnum b (potKeyOf b r y) < pnum b (potKeyOf b r y')
  exact mono_part hb hr (retSorted x C b r) y y' h

lemma emb_inj : Function.Injective (emb hb hr) := (emb_strictMono hb hr).injective

lemma emb_lt_iff {y y' : Fin (CG b r).nV} : emb hb hr y < emb hb hr y' ↔ y < y' :=
  (emb_strictMono hb hr).lt_iff_lt

lemma emb_le_iff {y y' : Fin (CG b r).nV} : emb hb hr y ≤ emb hb hr y' ↔ y ≤ y' :=
  (emb_strictMono hb hr).le_iff_le

lemma emb_eq_iff {y y' : Fin (CG b r).nV} : emb hb hr y = emb hb hr y' ↔ y = y' :=
  (emb_inj hb hr).eq_iff

/-- The mass of `y` in the frame of any fields. -/
lemma frame_mass (𝔣 : (CG b r).Fields) (y : Fin (CG b r).nV) :
    (CopyData.frame 𝔣).mass y = if (y : ℕ) < (CG b r).n then 1 else (CG b r).mass ((y - (CG b r).n) / 2) :=
  rfl

lemma pMass_emb (𝔣 : (CG b r).Fields) (y : Fin (CG b r).nV) :
    pMass (emb hb hr y) = (CopyData.frame 𝔣).mass y := by
  obtain ⟨z, hz, hm, -⟩ := vertex_part hb hr y
  rw [pidx_emb hb hr y] at hz
  cases hz
  rw [hm]; rfl

lemma pTask_emb (y : Fin (CG b r).nV) : pTask (emb hb hr y) = (CG b r).task y := by
  obtain ⟨z, hz, -, ht⟩ := vertex_part hb hr y
  rw [pidx_emb hb hr y] at hz
  cases hz
  exact ht

lemma pMass_posV (z : PV x C b) : 0 < pMass z := by
  unfold pMass potMass; split_ifs <;> positivity

/-- **Edges of `Γ(𝔟,𝔯)` are edges of `Γ^pot(𝔟)`.** -/
lemma emb_adj_ends (e : Fin (CG b r).M1) :
    (potGr b).Adj (emb hb hr ((CG b r).ends e).1) (emb hb hr ((CG b r).ends e).2) :=
  by
  have h1 := pcode_emb hb hr ((CG b r).ends e).1
  have h2 := pcode_emb hb hr ((CG b r).ends e).2
  unfold potGr
  rw [SimpleGraph.fromRel_adj]
  rcases edge_adj hb hr e with h | h
  · refine ⟨fun c => h.2.2.1 ?_, Or.inl (Or.inl ?_)⟩
    · rw [← h1, ← h2, c]
    · rw [h1, h2]; exact h
  · refine ⟨fun c => h.2.2.1 ?_, Or.inl (Or.inr ?_)⟩
    · rw [← h1, ← h2, c]
    · rw [h1, h2]; exact h

lemma emb_adj {T : Finset (Fin (CG b r).M1)} {a c : Fin (CG b r).nV} (h : ((CG b r).gr T).Adj a c) :
    (potGr b).Adj (emb hb hr a) (emb hb hr c) := by
  unfold CopyData.gr at h
  rw [SimpleGraph.fromRel_adj] at h
  rcases h.2 with ⟨e, -, he⟩ | ⟨e, -, he⟩
  · have := emb_adj_ends hb hr e; rw [he] at this; exact this
  · have := emb_adj_ends hb hr e; rw [he] at this; exact this.symm

/-! ### Kinds of embedded vertices -/

lemma n_CG : (CG b r).n = (keyData x C).n := rfl

lemma pKind_emb_anchor {y : Fin (CG b r).nV} (h : (y : ℕ) < (keyData x C).n) :
    pKind (emb hb hr y) = 0 ∧ pA (emb hb hr y) = y := by
  unfold pKind pA; rw [pkey_emb, keyOf_anchor y h]; simp

lemma pKind_emb_perm {y : Fin (CG b r).nV} (h1 : (keyData x C).n ≤ y)
    (h2 : ((y : ℕ) - (keyData x C).n) / 2 < (keyData x C).r') :
    pKind (emb hb hr y) = 1 ∧ pA (emb hb hr y) = (y : ℕ) - (keyData x C).n := by
  unfold pKind pA; rw [pkey_emb, keyOf_perm y h1 h2]; simp

lemma pKind_emb_host {y : Fin (CG b r).nV} (h1 : (keyData x C).n ≤ y)
    (h2 : (keyData x C).r' ≤ ((y : ℕ) - (keyData x C).n) / 2) :
    ∃ e : RArc (keyData x C).n,
      (retList x C b r)[((y : ℕ) - (keyData x C).n) / 2 - (keyData x C).r']? = some e ∧
      pkey (emb hb hr y) = ([2, e.lvl, ruleIdx e.rule, (e.issuer : ℕ), e.k, ((y : ℕ) - (keyData x C).n) % 2,
        if ((y : ℕ) - (keyData x C).n) % 2 = 0 then (e.tail : ℕ) else e.head] : List ℕ) := by
  rw [pkey_emb]; exact keyOf_host y h1 h2

lemma pKind_emb_two {y : Fin (CG b r).nV} (h1 : (keyData x C).n ≤ y)
    (h2 : (keyData x C).r' ≤ ((y : ℕ) - (keyData x C).n) / 2) : pKind (emb hb hr y) = 2 := by
  obtain ⟨e, -, hk⟩ := pKind_emb_host hb hr h1 h2
  unfold pKind; rw [hk]; rfl

/-- The kind of an embedded vertex. -/
lemma pKind_emb (y : Fin (CG b r).nV) :
    pKind (emb hb hr y) = if (y : ℕ) < (keyData x C).n then 0
      else if ((y : ℕ) - (keyData x C).n) / 2 < (keyData x C).r' then 1 else 2 := by
  split_ifs with h1 h2
  · exact (pKind_emb_anchor hb hr h1).1
  · exact (pKind_emb_perm hb hr (not_lt.1 h1) h2).1
  · exact pKind_emb_two hb hr (not_lt.1 h1) (not_lt.1 h2)

/-- The head side of an embedded vertex: a second port. -/
lemma headSide_emb (y : Fin (CG b r).nV) :
    headSide (emb hb hr y) = decide ((keyData x C).n ≤ y ∧ ((y : ℕ) - (keyData x C).n) % 2 = 1) := by
  by_cases h1 : (y : ℕ) < (keyData x C).n
  · have := pKind_emb_anchor hb hr h1
    unfold headSide; rw [this.1]; simp; omega
  simp only [not_lt] at h1
  by_cases h2 : ((y : ℕ) - (keyData x C).n) / 2 < (keyData x C).r'
  · have := pKind_emb_perm hb hr h1 h2
    unfold headSide; rw [this.1, this.2]; simp [h1]
  simp only [not_lt] at h2
  obtain ⟨e, -, hk⟩ := pKind_emb_host hb hr h1 h2
  have hk2 : pKind (emb hb hr y) = 2 := by unfold pKind; rw [hk]; rfl
  unfold headSide; rw [hk2, hk]; simp [h1]

end

end PaperII.Batch8.G.BijG

#print axioms PaperII.Batch8.G.BijG.emb_adj
#print axioms PaperII.Batch8.G.BijG.headSide_emb
