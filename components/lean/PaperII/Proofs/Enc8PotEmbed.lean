/-
Paper II, Appendix A, Part G, `enc:def-copy` and the containment claim of `enc:assembly`: the
embedding of `Γ(𝔟,𝔯)` into the potential vertices `V^pot(𝔟)` (`PaperII.Batch8.G.PotEmbedM`).

Status. Proved: every vertex has a potential vertex with the same mass and task (`vertex_part`),
distinct vertices have distinct codes (`cd_inj`), and every edge (copy, item, dummy) maps to an
edge of `Γ^pot(𝔟)` (`edge_adj`). The monotonicity conjunct is proved under `RetSorted` (the
retained arcs listed in the lexicographic order of identifiers), giving `potEmbedM_of_sorted`;
`RetSorted` holds since `retList` is a merge sort by the total preorder `ridLe` (`retSorted`), which
gives `potEmbedM`.
-/
import PaperII.Spec.Batch8f
import PaperII.Proofs.Enc7TieRank
import PaperII.Proofs.Enc8Locality

namespace PaperII.Batch8

namespace G

namespace Enc8PotEmbed

open Finset PaperII.Batch5.Enc

section Arcs

variable {K : KeyData} {P : GParams}

lemma genStep_ne {r : ORec K P} {j : ℕ} {q q' : Fin K.n × Fin K.n} (h : genStep r j q = some q') :
    q'.1 ≠ q'.2 := by
  unfold genStep at h
  split_ifs at h with h1 h2 h3
  · revert h
    cases (r ⟨j, h1⟩ q.2).own with
    | none => simp
    | some w =>
      simp only
      split_ifs with h4
      · intro h; cases h; exact fun e => h4 e.symm
      · simp
  · revert h
    cases (r ⟨j, h1⟩ q.1).thr <;> cases (r ⟨j, h1⟩ q.2).own <;> simp only [reduceCtorEq,
      false_implies]
    split_ifs with h4
    · intro h; cases h; exact h4
    · simp

lemma G0_sub {b : ExtBranch K} (hb : b ∈ extBranches K P) : G0 P b ⊆ K.arcs := by
  obtain ⟨st, h1, h2⟩ := Enc8Locality.G0_of_ext hb
  rw [h2]
  unfold stripRun at h1
  split_ifs at h1
  exact (Enc8Strip.runF_spec _ _ _ h1).1

/-- A certified claimed pair has distinct ends. -/
lemma cert_ne {b : ExtBranch K} (hb : b ∈ extBranches K P) (hK : ∀ e ∈ K.arcs, e.1 ≠ e.2)
    {r : ORec K P} {i : ℕ} {ce : Cert K.n i} {q : Fin K.n × Fin K.n} (hc : CertOK b r i ce q) :
    q.1 ≠ q.2 := by
  rcases i with _ | j
  · have := hc.2.1
    simp only [namedOrigin, certAt, lt_irrefl, dite_false] at this
    exact hK _ (G0_sub hb this)
  · have := hc.2.2 j (Nat.lt_succ_self j)
    have e : certAt ce q (j + 1) = q := by simp [certAt]
    rw [e] at this
    exact genStep_ne this

lemma ordT_inj (b : ExtBranch K) (i : ℕ) : Function.Injective (ordT P b i) := by
  intro v w h
  unfold ordT at h
  have h1 := congrArg (· % K.n) h
  simp only [Nat.mul_add_mod_of_lt v.2, Nat.mul_add_mod_of_lt w.2] at h1
  exact Fin.ext h1

lemma entryPos_lt (b : ExtBranch K) (i : ℕ) (L : Finset (Fin K.n)) {v w : Fin K.n} (hv : v ∈ L)
    (h : ordT P b i v < ordT P b i w) : entryPos (P := P) b i L v < entryPos (P := P) b i L w := by
  unfold entryPos
  have : (L.filter fun u => ordT P b i u < ordT P b i v) ⊂
      (L.filter fun u => ordT P b i u < ordT P b i w) := by
    refine ⟨fun u hu => ?_, fun hs => ?_⟩
    · simp only [mem_filter] at hu ⊢; exact ⟨hu.1, hu.2.trans h⟩
    · have := hs (mem_filter.2 ⟨hv, h⟩)
      simp at this
  have := card_lt_card this
  omega

lemma entryPos_inj (b : ExtBranch K) (i : ℕ) (L : Finset (Fin K.n)) {v w : Fin K.n} (hv : v ∈ L)
    (hw : w ∈ L) (h : entryPos (P := P) b i L v = entryPos (P := P) b i L w) : v = w := by
  by_contra hne
  rcases lt_or_gt_of_ne (fun e => hne (ordT_inj b i e)) with h' | h'
  · exact absurd h (entryPos_lt b i L hv h').ne
  · exact absurd h.symm (entryPos_lt b i L hw h').ne

lemma entryPos_le (b : ExtBranch K) (i : ℕ) (L : Finset (Fin K.n)) {v : Fin K.n} (hv : v ∈ L) :
    entryPos (P := P) b i L v ≤ L.card := by
  unfold entryPos
  have : (L.filter fun u => ordT P b i u < ordT P b i v) ⊂ L := by
    refine ⟨filter_subset _ _, fun hs => ?_⟩
    have := hs hv
    simp at this
  have := card_lt_card this
  omega

lemma mem_retainedAt {b : ExtBranch K} {r : ORec K P} {i : Fin P.h} {e : RArc K.n}
    (he : e ∈ retainedAt b r i) :
    (∃ v w, (r i v).own = some w ∧ e = ⟨i, .own, v, 1, w, v⟩) ∨
    (∃ u v, v ∈ (r i u).lst ∧ e = ⟨i, .list, u, entryPos (P := P) b i (r i u).lst v, u, v⟩) ∨
    (∃ u v w, v ∈ (r i u).lst ∧ (r i v).own = some w ∧
      e = ⟨i, .guard, u, entryPos (P := P) b i (r i u).lst v, w, u⟩) ∨
    (∃ u x, (r i u).thr = some x ∧ e = ⟨i, .thr, u, 1, u, x⟩) := by
  unfold retainedAt at he
  simp only [mem_union, mem_biUnion, mem_univ, true_and, mem_image] at he
  rcases he with ((⟨v, hv⟩ | ⟨u, v, hv, rfl⟩) | ⟨u, v, hv, hw⟩) | ⟨u, hu⟩
  · left
    revert hv; cases h : (r i v).own with
    | none => simp
    | some w => intro hv; exact ⟨v, w, h, by simpa using hv⟩
  · exact Or.inr (Or.inl ⟨u, v, hv, rfl⟩)
  · right; right; left
    revert hw; cases h : (r i v).own with
    | none => simp
    | some w => intro hw; exact ⟨u, v, w, hv, h, by simpa using hw⟩
  · right; right; right
    revert hu; cases h : (r i u).thr with
    | none => simp
    | some x => intro hu; exact ⟨u, x, h, by simpa using hu⟩

lemma mem_retained {b : ExtBranch K} {r : ORec K P} {e : RArc K.n} (he : e ∈ retained b r) :
    ∃ i, e ∈ retainedAt b r i := by
  unfold retained at he
  simpa using he

/-- The properties of a retained arc used for its two ports. -/
structure ArcOK (b : ExtBranch K) (e : RArc K.n) : Prop where
  lvl : e.lvl < P.h
  k1 : 1 ≤ e.k
  k2 : e.k ≤ if ruleIdx e.rule = 0 ∨ ruleIdx e.rule = 3 then 1 else P.t e.lvl
  sideT : hostSide (ruleIdx e.rule) e.issuer e.tail = 0
  sideH : hostSide (ruleIdx e.rule) e.issuer e.head = 1
  iss : e.tail = e.issuer ∨ e.head = e.issuer
  ne : e.tail ≠ e.head
  dT : (undir (G0 P b)).edist e.issuer e.tail ≤ 2 * 4 ^ e.lvl
  dH : (undir (G0 P b)).edist e.issuer e.head ≤ 2 * 4 ^ e.lvl

lemma mem_ball {b : ExtBranch K} {R : ℕ} {u v : Fin K.n} :
    v ∈ ball P b R u ↔ (undir (G0 P b)).edist u v ≤ R := by
  unfold ball; simp

lemma le_two_mul (a : ℕ) {d : ℕ∞} (h : d ≤ (a : ℕ∞)) : d ≤ ((2 * a : ℕ) : ℕ∞) :=
  h.trans (by exact_mod_cast (by omega : a ≤ 2 * a))

lemma arcOK {b : ExtBranch K} (hb : b ∈ extBranches K P) (hK : ∀ e ∈ K.arcs, e.1 ≠ e.2)
    {r : ORec K P} (hI : InDom b r) (hD : Direct b r) {e : RArc K.n} (he : e ∈ retained b r) :
    ArcOK (P := P) b e := by
  classical
  obtain ⟨i, hi⟩ := mem_retained he
  have d0 : ∀ u : Fin K.n, (undir (G0 P b)).edist u u ≤ 2 * 4 ^ (i : ℕ) := by simp
  rcases mem_retainedAt hi with ⟨v, w, hw, rfl⟩ | ⟨u, v, hv, rfl⟩ | ⟨u, v, w, hv, hw, rfl⟩ |
    ⟨u, x, hx, rfl⟩
  · -- own
    have hc : (ClaimKind.own, v, (w, v)) ∈ claims r i := by
      unfold claims; simp only [mem_union, mem_biUnion, mem_univ, true_and]
      left; left; exact ⟨v, by simp [hw]⟩
    obtain ⟨ce, -, hce⟩ := (hD i v).2.2.2.2.2.2.2.2.2.1 _ hc rfl
    have hne : w ≠ v := cert_ne hb hK hce
    have hdist := mem_ball.1 ((hI i v).1 w hw)
    refine ⟨i.2, le_rfl, by simp [ruleIdx], ?_, ?_, Or.inr rfl, hne, ?_, d0 v⟩
    · simp [hostSide, ruleIdx, Fin.val_ne_iff.2 hne]
    · simp [hostSide, ruleIdx]
    · exact le_two_mul _ hdist
  · -- list
    have hc : (ClaimKind.list, u, (u, v)) ∈ claims r i := by
      unfold claims; simp only [mem_union, mem_biUnion, mem_univ, true_and, mem_image]
      left; right; exact ⟨u, v, hv, rfl⟩
    obtain ⟨ce, -, hce⟩ := (hD i u).2.2.2.2.2.2.2.2.2.1 _ hc rfl
    have hne : u ≠ v := cert_ne hb hK hce
    have hdist := mem_ball.1 ((hI i u).2.1 hv)
    refine ⟨i.2, by simp [entryPos], ?_, ?_, ?_, Or.inl rfl, hne, d0 u, le_two_mul _ hdist⟩
    · simp only [ruleIdx]
      exact (entryPos_le b i _ hv).trans (hI i u).2.2.1
    · simp [hostSide, ruleIdx]
    · simp [hostSide, ruleIdx, Fin.val_ne_iff.2 (Ne.symm hne)]
  · -- guard
    have hne : w ≠ u := by
      rintro rfl
      have h1 := (hD i v).2.1 w hw
      have h2 := (hD i w).2.2.1 h1
      rw [h2] at hv; simp at hv
    have h1 := mem_ball.1 ((hI i u).2.1 hv)
    have h2 := mem_ball.1 ((hI i v).1 w hw)
    refine ⟨i.2, by simp [entryPos], ?_, ?_, ?_, Or.inr rfl, hne, ?_, d0 u⟩
    · simp only [ruleIdx]
      exact (entryPos_le b i _ hv).trans (hI i u).2.2.1
    · simp [hostSide, ruleIdx, Fin.val_ne_iff.2 hne]
    · simp [hostSide, ruleIdx]
    · calc (undir (G0 P b)).edist u w ≤ (undir (G0 P b)).edist u v + (undir (G0 P b)).edist v w :=
            SimpleGraph.edist_triangle
        _ ≤ (4 ^ (i : ℕ) : ℕ) + (4 ^ (i : ℕ) : ℕ) := add_le_add h1 h2
        _ = ((2 * 4 ^ (i : ℕ) : ℕ) : ℕ∞) := by push_cast; ring
  · -- thr
    have hne : u ≠ x := by
      rintro rfl
      have hsel : (r i u).sel = false := by
        by_contra hs
        simp only [Bool.not_eq_false] at hs
        rw [(hD i u).2.2.2.2.1 hs] at hx; cases hx
      have hwit : (r i u).wit.isSome := by rw [← (hD i u).2.2.2.1, hx]; rfl
      have hcp := (hD i u).2.2.2.2.2.2.1 hwit
      rw [(hD i u).2.2.2.2.2.2.2.2.1, hx] at hcp
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hwit
      rw [hy] at hcp
      simp only [Option.bind_some] at hcp
      have := (hD i y).2.1 u hcp
      rw [hsel] at this; cases this
    have hdist := mem_ball.1 ((hI i u).2.2.2.1 x hx)
    refine ⟨i.2, le_rfl, by simp [ruleIdx], ?_, ?_, Or.inl rfl, hne, d0 u, hdist⟩
    · simp [hostSide, ruleIdx]
    · simp [hostSide, ruleIdx, Fin.val_ne_iff.2 (Ne.symm hne)]

lemma ruleIdx_inj : Function.Injective ruleIdx := by
  intro a b h; cases a <;> cases b <;> simp_all [ruleIdx]

/-- A retained arc is determined by its identifier. -/
lemma arc_ident {b : ExtBranch K} {r : ORec K P} {e e' : RArc K.n} (he : e ∈ retained b r)
    (he' : e' ∈ retained b r) (h1 : e.lvl = e'.lvl) (h2 : e.rule = e'.rule) (h3 : e.issuer = e'.issuer)
    (h4 : e.k = e'.k) : e = e' := by
  classical
  obtain ⟨i, hi⟩ := mem_retained he
  obtain ⟨i', hi'⟩ := mem_retained he'
  rcases mem_retainedAt hi with ⟨v, w, hw, rfl⟩ | ⟨u, v, hv, rfl⟩ | ⟨u, v, w, hv, hw, rfl⟩ |
    ⟨u, x, hx, rfl⟩ <;>
  rcases mem_retainedAt hi' with ⟨v', w', hw', rfl⟩ | ⟨u', v', hv', rfl⟩ |
    ⟨u', v', w', hv', hw', rfl⟩ | ⟨u', x', hx', rfl⟩ <;>
  simp only [reduceCtorEq] at h2 <;> simp only at h1 h3 h4 <;>
  have hii : i = i' := Fin.ext h1 <;> subst hii <;> subst h3
  · rw [hw] at hw'; cases hw'; rfl
  · rw [entryPos_inj b i _ hv hv' h4]
  · have := entryPos_inj b i _ hv hv' h4; subst this
    rw [hw] at hw'; cases hw'; rfl
  · rw [hx] at hx'; cases hx'; rfl

end Arcs

section Keys

open Classical

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)} {r : ORec (keyData x C) (params x)}

lemma nI_eq : (copyData x C b r).nI = (keyData x C).r' + (retList x C b r).length := by
  simp [copyData, CopyData.nI, KeyData.r']

lemma n_eq : (copyData x C b r).n = (keyData x C).n := rfl

lemma mem_retList {e : RArc (keyData x C).n} (h : e ∈ retList x C b r) :
    e ∈ retained (P := params x) b r := by
  unfold retList at h
  simpa using h

lemma host_idx_lt (y : Fin (copyData x C b r).nV) (h1 : (keyData x C).n ≤ y)
    (h2 : (keyData x C).r' ≤ ((y : ℕ) - (keyData x C).n) / 2) :
    ((y : ℕ) - (keyData x C).n) / 2 - (keyData x C).r' < (retList x C b r).length := by
  have := y.2
  have h3 : (copyData x C b r).nV = (keyData x C).n + 2 * ((keyData x C).r' +
      (retList x C b r).length) := by rw [CopyData.nV_eq, nI_eq, n_eq]
  omega

lemma keyOf_anchor (y : Fin (copyData x C b r).nV) (h : (y : ℕ) < (keyData x C).n) :
    potKeyOf b r y = ([0, (y : ℕ), 0, 0, 0, 0, 0] : List ℕ) := by
  simp [potKeyOf, h]

lemma keyOf_perm (y : Fin (copyData x C b r).nV) (h1 : (keyData x C).n ≤ y)
    (h2 : ((y : ℕ) - (keyData x C).n) / 2 < (keyData x C).r') :
    potKeyOf b r y = [1, (y : ℕ) - (keyData x C).n, 0, 0, 0, 0, 0] := by
  have e : 2 * (((y : ℕ) - (keyData x C).n) / 2) + ((y : ℕ) - (keyData x C).n) % 2 =
      (y : ℕ) - (keyData x C).n := Nat.div_add_mod _ _
  simp only [potKeyOf, not_lt.2 h1, ↓reduceIte, h2, e]

lemma keyOf_host (y : Fin (copyData x C b r).nV) (h1 : (keyData x C).n ≤ y)
    (h2 : (keyData x C).r' ≤ ((y : ℕ) - (keyData x C).n) / 2) :
    ∃ e : RArc (keyData x C).n,
      (retList x C b r)[((y : ℕ) - (keyData x C).n) / 2 - (keyData x C).r']? = some e ∧
      potKeyOf b r y = ([2, e.lvl, ruleIdx e.rule, (e.issuer : ℕ), e.k, ((y : ℕ) - (keyData x C).n) % 2,
        if ((y : ℕ) - (keyData x C).n) % 2 = 0 then (e.tail : ℕ) else e.head] : List ℕ) := by
  have hl := host_idx_lt y h1 h2
  refine ⟨_, List.getElem?_eq_getElem hl, ?_⟩
  simp only [potKeyOf, not_lt.2 h1, ↓reduceIte, not_lt.2 h2, List.getElem?_eq_getElem hl]

/-- Every vertex of `Γ(𝔟,𝔯)` has the key of a potential vertex. -/
lemma keyOf_mem (hb : b ∈ extBranches (keyData x C) (params x)) (hK : ∀ e ∈ (keyData x C).arcs, e.1 ≠ e.2)
    (hr : r ∈ recs (P := params x) b) (y : Fin (copyData x C b r).nV) :
    ∃ c ∈ Vpot x C b, potKey c = potKeyOf b r y := by
  have hr' := hr
  simp only [recs, mem_filter, mem_univ, true_and] at hr'
  obtain ⟨hI, hD, -⟩ := hr'
  by_cases h1 : (y : ℕ) < (keyData x C).n
  · refine ⟨(0, y, 0, 0, 0, 0), ?_, ?_⟩
    · unfold Vpot; simp [h1]
    · rw [keyOf_anchor y h1]; simp [potKey]
  simp only [not_lt] at h1
  by_cases h2 : ((y : ℕ) - (keyData x C).n) / 2 < (keyData x C).r'
  · refine ⟨(1, (y : ℕ) - (keyData x C).n, 0, 0, 0, 0), ?_, ?_⟩
    · unfold Vpot; simp only [mem_union, mem_image, mem_range]
      left; right; refine ⟨_, ?_, rfl⟩
      omega
    · rw [keyOf_perm y h1 h2]; simp [potKey]
  simp only [not_lt] at h2
  obtain ⟨e, he, hk⟩ := keyOf_host y h1 h2
  have hem : e ∈ retained (P := params x) b r := mem_retList (List.mem_of_getElem? he)
  have ok := arcOK hb hK hI hD hem
  set s := ((y : ℕ) - (keyData x C).n) % 2 with hs
  have hs2 : s < 2 := Nat.mod_lt _ (by norm_num)
  refine ⟨(2, e.lvl, ruleIdx e.rule, e.issuer, e.k, if s = 0 then (e.tail : ℕ) else e.head), ?_, ?_⟩
  · unfold Vpot
    simp only [mem_union, mem_biUnion, mem_range, mem_univ, true_and, mem_image, mem_product,
      mem_Icc, mem_filter]
    right
    refine ⟨e.lvl, ok.lvl, ruleIdx e.rule, by cases e.rule <;> simp [ruleIdx], e.issuer,
      (e.k, if s = 0 then e.tail else e.head), ⟨⟨ok.k1, ok.k2⟩, ?_⟩, ?_⟩
    · split_ifs
      · exact ok.dT
      · exact ok.dH
    · split_ifs <;> rfl
  · rw [hk]
    simp only [potKey, ↓reduceIte]
    congr 2
    · split_ifs with h0
      · rw [ok.sideT, h0]
      · rw [ok.sideH, show s = 1 by omega]

lemma nPV_eq : nPV x C b = (potList x C b).length := by unfold nPV; rfl

lemma mem_potList {k : List ℕ} : k ∈ potList x C b ↔ ∃ c ∈ Vpot x C b, potKey c = k := by
  unfold potList; rw [mem_sort]; simp

lemma pidx_of_mem {k : List ℕ} (hk : k ∈ potList x C b) :
    ∃ z, pidx b k = some z ∧ pkey z = k ∧ (z : ℕ) = pnum b k := by
  have hl : pnum b k < nPV x C b := by
    rw [nPV_eq]; exact List.idxOf_lt_length_iff.2 hk
  refine ⟨⟨_, hl⟩, by simp [pidx, hl], ?_, rfl⟩
  have hl' : pnum b k < (potList x C b).length := by rwa [← nPV_eq]
  have hl'' : List.idxOf k (potList x C b) < (potList x C b).length := hl'
  simp only [pkey, pnum, List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem hl'', Option.getD_some]
  exact List.getElem_idxOf hl''

lemma pkey_of_pidx {k : List ℕ} {z : PV x C b} (h : pidx b k = some z) : pkey z = k ∧ k ∈ potList x C b := by
  unfold pidx at h
  split_ifs at h with hl
  cases h
  have hl' : pnum b k < (potList x C b).length := by rwa [← nPV_eq]
  have hm : k ∈ potList x C b := List.idxOf_lt_length_iff.1 hl'
  refine ⟨?_, hm⟩
  have hl'' : List.idxOf k (potList x C b) < (potList x C b).length := hl'
  simp only [pkey, pnum, List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem hl'', Option.getD_some]
  exact List.getElem_idxOf hl''

lemma pnum_lt {k k' : List ℕ} (hk : k ∈ potList x C b) (hk' : k' ∈ potList x C b) (h : k < k') :
    pnum b k < pnum b k' := by
  have hs : List.Pairwise (· ≤ ·) (potList x C b) := pairwise_sort _ _
  have hl := List.idxOf_lt_length_iff.2 hk
  have hl' := List.idxOf_lt_length_iff.2 hk'
  unfold pnum
  by_contra hc
  simp only [not_lt] at hc
  rcases hc.lt_or_eq with hc | hc
  · have := List.pairwise_iff_getElem.1 hs _ _ hl' hl hc
    rw [List.getElem_idxOf, List.getElem_idxOf] at this
    exact absurd h (not_lt.2 this)
  · have := (List.idxOf_inj hk).1 hc.symm
    subst this
    exact lt_irrefl _ h

end Keys

section Vertices

open Classical PaperII.Batch6

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)} {r : ORec (keyData x C) (params x)}

lemma keyData_noloop (x : RedInput) (C : ℕ) : ∀ e ∈ (keyData x C).arcs, e.1 ≠ e.2 := by
  intro e he
  have he' : e ∈ ((NF.cmp1 x).map fun c => (c.x, c.x')).toFinset := he
  simp only [List.mem_toFinset, List.mem_map] at he'
  obtain ⟨c, hc, rfl⟩ := he'
  have ht := Batch7.Proofs.tieRank_spec x
  intro h
  simp only at h
  cases hs : c.strict
  · have := ht.2.2.1 c hc hs; rw [h] at this; exact lt_irrefl _ this
  · have := ht.2.2.2 c hc hs; rw [h] at this; exact lt_irrefl _ this

lemma task_perm (y : Fin (copyData x C b r).nV) (h1 : (keyData x C).n ≤ y)
    (h2 : ((y : ℕ) - (keyData x C).n) / 2 < (keyData x C).r') :
    ((copyData x C b r).task y : ℕ) = potTask x C (1, (y : ℕ) - (keyData x C).n, 0, 0, 0, 0) := by
  have h2' : ((y : ℕ) - (keyData x C).n) / 2 < (keyData x C).tests.length := h2
  unfold CopyData.task
  rw [dite_eq_right_of_eq_false (eq_false (show ¬ (y : ℕ) < (copyData x C b r).n from not_lt.2 h1))]
  simp only [n_eq, potTask, one_ne_zero, ↓reduceIte]
  rw [List.getElem?_eq_getElem h2', Option.map_some, Option.getD_some]
  simp only [List.get_eq_getElem, copyData, List.getElem_append_left h2']
  split_ifs <;> rfl

lemma task_host (y : Fin (copyData x C b r).nV) (h1 : (keyData x C).n ≤ y)
    (h2 : (keyData x C).r' ≤ ((y : ℕ) - (keyData x C).n) / 2) {e : RArc (keyData x C).n}
    (he : (retList x C b r)[((y : ℕ) - (keyData x C).n) / 2 - (keyData x C).r']? = some e) :
    ((copyData x C b r).task y : ℕ) =
      if ((y : ℕ) - (keyData x C).n) % 2 = 0 then (e.tail : ℕ) else e.head := by
  have hl := host_idx_lt y h1 h2
  have h2' : (keyData x C).tests.length ≤ ((y : ℕ) - (keyData x C).n) / 2 := h2
  rw [List.getElem?_eq_getElem hl, Option.some.injEq] at he
  unfold CopyData.task
  rw [dite_eq_right_of_eq_false (eq_false (show ¬ (y : ℕ) < (copyData x C b r).n from not_lt.2 h1))]
  simp only [List.get_eq_getElem, copyData]
  rw [List.getElem_append_right h2']
  simp only [List.getElem_map, KeyData.r'] at he ⊢
  rw [he]
  split_ifs <;> rfl

lemma mass_perm {i : ℕ} (h2 : i < (keyData x C).r') : (copyData x C b r).mass i = 1 := by
  simp [copyData, h2]

lemma mass_host {i : ℕ} (h2 : (keyData x C).r' ≤ i) {e : RArc (keyData x C).n}
    (he : (retList x C b r)[i - (keyData x C).r']? = some e) : (copyData x C b r).mass i = 4 ^ e.lvl := by
  simp [copyData, not_lt.2 h2, he]

set_option maxHeartbeats 1000000 in
/-- The first conjunct of `PotEmbedM`. -/
lemma vertex_part (hb : b ∈ extBranches (keyData x C) (params x)) (hr : r ∈ recs (P := params x) b)
    (y : Fin (copyData x C b r).nV) :
    ∃ z, pidx b (potKeyOf b r y) = some z ∧
      pMass z = (CopyData.frame (G := copyData x C b r) ⟨fun _ => ⟨0, DG_pos' x C⟩, fun _ => false,
        fun _ => none, fun _ => none⟩).mass y ∧ pTask z = (copyData x C b r).task y := by
  obtain ⟨c, hc, hck⟩ := keyOf_mem hb (keyData_noloop x C) hr y
  have hmem : potKeyOf b r y ∈ potList x C b := mem_potList.2 ⟨c, hc, hck⟩
  obtain ⟨z, hz, hzk, -⟩ := pidx_of_mem hmem
  refine ⟨z, hz, ?_, ?_⟩
  · simp only [pMass, pcode, hzk, CopyData.frame, n_eq]
    by_cases h1 : (y : ℕ) < (keyData x C).n
    · rw [keyOf_anchor y h1]; simp [potMass, keyCode, h1]
    simp only [not_lt] at h1
    by_cases h2 : ((y : ℕ) - (keyData x C).n) / 2 < (keyData x C).r'
    · rw [keyOf_perm y h1 h2, mass_perm h2]; simp [potMass, keyCode, not_lt.2 h1]
    simp only [not_lt] at h2
    obtain ⟨e, he, hk⟩ := keyOf_host y h1 h2
    rw [hk, mass_host h2 he]; simp [potMass, keyCode, not_lt.2 h1]
  · apply Fin.ext
    have hpc : pcode z = keyCode (potKeyOf b r y) := congrArg keyCode hzk
    suffices hs : potTask x C (pcode z) = ((copyData x C b r).task y : ℕ) by
      have h' : ((copyData x C b r).task y : ℕ) < (keyData x C).n :=
        lt_of_lt_of_eq ((copyData x C b r).task y).2 n_eq
      rw [← hs] at h'
      have : pTask z = ⟨potTask x C (pcode z), h'⟩ := by unfold pTask; simp only [h', dite_true]
      rw [this]; exact hs
    rw [hpc]
    by_cases h1 : (y : ℕ) < (keyData x C).n
    · rw [keyOf_anchor y h1]
      unfold CopyData.task
      rw [dif_pos (show (y : ℕ) < (copyData x C b r).n from h1)]
      simp [potTask, keyCode]
    simp only [not_lt] at h1
    by_cases h2 : ((y : ℕ) - (keyData x C).n) / 2 < (keyData x C).r'
    · rw [keyOf_perm y h1 h2, task_perm y h1 h2]
      rfl
    simp only [not_lt] at h2
    obtain ⟨e, he, hk⟩ := keyOf_host y h1 h2
    rw [hk, task_host y h1 h2 he]
    simp [keyCode, potTask]

end Vertices

section Codes

open Classical PaperII.Batch6

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)} {r : ORec (keyData x C) (params x)}

/-- The code of the potential vertex of a vertex of `Γ(𝔟,𝔯)`. -/
noncomputable def cd (b : ExtBranch (keyData x C)) (r : ORec (keyData x C) (params x)) (y : Fin (copyData x C b r).nV) :
    ℕ × ℕ × ℕ × ℕ × ℕ × ℕ := keyCode (potKeyOf b r y)

lemma cd_anchor (y : Fin (copyData x C b r).nV) (h : (y : ℕ) < (keyData x C).n) :
    cd b r y = (0, (y : ℕ), 0, 0, 0, 0) := by
  unfold cd; rw [keyOf_anchor y h]; rfl

lemma cd_perm (y : Fin (copyData x C b r).nV) (h1 : (keyData x C).n ≤ y)
    (h2 : ((y : ℕ) - (keyData x C).n) / 2 < (keyData x C).r') :
    cd b r y = (1, (y : ℕ) - (keyData x C).n, 0, 0, 0, 0) := by
  unfold cd; rw [keyOf_perm y h1 h2]; rfl

lemma cd_host (y : Fin (copyData x C b r).nV) (h1 : (keyData x C).n ≤ y)
    (h2 : (keyData x C).r' ≤ ((y : ℕ) - (keyData x C).n) / 2) {e : RArc (keyData x C).n}
    (he : (retList x C b r)[((y : ℕ) - (keyData x C).n) / 2 - (keyData x C).r']? = some e) :
    cd b r y = (2, e.lvl, ruleIdx e.rule, (e.issuer : ℕ), e.k,
      if ((y : ℕ) - (keyData x C).n) % 2 = 0 then (e.tail : ℕ) else e.head) := by
  obtain ⟨e', he', hk⟩ := keyOf_host (b := b) (r := r) y h1 h2
  rw [he] at he'; cases he'
  unfold cd; rw [hk]; rfl

lemma keyCode_potKey {c : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ} (hc : c ∈ Vpot x C b) : keyCode (potKey c) = c := by
  unfold Vpot at hc
  simp only [mem_union, mem_image, mem_range, mem_biUnion, mem_univ, true_and] at hc
  rcases hc with (⟨v, -, rfl⟩ | ⟨p, -, rfl⟩) | ⟨i, -, ρ, -, y, kz, -, rfl⟩ <;> rfl

lemma cd_mem (hb : b ∈ extBranches (keyData x C) (params x)) (hr : r ∈ recs (P := params x) b)
    (y : Fin (copyData x C b r).nV) : cd b r y ∈ Vpot x C b := by
  obtain ⟨c, hc, hck⟩ := keyOf_mem hb (keyData_noloop x C) hr y
  unfold cd; rw [← hck, keyCode_potKey hc]; exact hc

lemma potTask_cd (y : Fin (copyData x C b r).nV) :
    potTask x C (cd b r y) = ((copyData x C b r).task y : ℕ) := by
  by_cases h1 : (y : ℕ) < (keyData x C).n
  · rw [cd_anchor y h1]
    unfold CopyData.task
    rw [dif_pos (show (y : ℕ) < (copyData x C b r).n from h1)]
    simp [potTask]
  simp only [not_lt] at h1
  by_cases h2 : ((y : ℕ) - (keyData x C).n) / 2 < (keyData x C).r'
  · rw [cd_perm y h1 h2, task_perm y h1 h2]
  simp only [not_lt] at h2
  obtain ⟨e, he, -⟩ := keyOf_host (b := b) (r := r) y h1 h2
  rw [cd_host y h1 h2 he, task_host y h1 h2 he]
  simp [potTask]

lemma retList_nodup : (retList x C b r).Nodup := by
  unfold retList
  exact (List.mergeSort_perm (retained (P := params x) b r).toList ridLe).nodup_iff.2
    (nodup_toList _)

/-- Distinct vertices of `Γ(𝔟,𝔯)` have distinct codes. -/
lemma cd_inj (hb : b ∈ extBranches (keyData x C) (params x)) (hr : r ∈ recs (P := params x) b)
    {y y' : Fin (copyData x C b r).nV} (h : cd b r y = cd b r y') : y = y' := by
  have hr' := hr
  simp only [recs, mem_filter, mem_univ, true_and] at hr'
  obtain ⟨hI, hD, -⟩ := hr'
  have hK := keyData_noloop x C
  have hy := y.2; have hy' := y'.2
  have h3 : (copyData x C b r).nV = (keyData x C).n + 2 * ((keyData x C).r' +
      (retList x C b r).length) := by rw [CopyData.nV_eq, nI_eq, n_eq]
  apply Fin.ext
  have hfst := congrArg Prod.fst h
  by_cases a1 : (y : ℕ) < (keyData x C).n
  · rw [cd_anchor y a1] at h hfst
    by_cases a1' : (y' : ℕ) < (keyData x C).n
    · rw [cd_anchor y' a1'] at h; simpa using h
    simp only [not_lt] at a1'
    by_cases a2' : ((y' : ℕ) - (keyData x C).n) / 2 < (keyData x C).r'
    · rw [cd_perm y' a1' a2'] at hfst; simp at hfst
    simp only [not_lt] at a2'
    obtain ⟨e', he', -⟩ := keyOf_host (b := b) (r := r) y' a1' a2'
    rw [cd_host y' a1' a2' he'] at hfst; simp at hfst
  simp only [not_lt] at a1
  by_cases a2 : ((y : ℕ) - (keyData x C).n) / 2 < (keyData x C).r'
  · rw [cd_perm y a1 a2] at h hfst
    by_cases a1' : (y' : ℕ) < (keyData x C).n
    · rw [cd_anchor y' a1'] at hfst; simp at hfst
    simp only [not_lt] at a1'
    by_cases a2' : ((y' : ℕ) - (keyData x C).n) / 2 < (keyData x C).r'
    · rw [cd_perm y' a1' a2'] at h; simp only [Prod.mk.injEq] at h; omega
    simp only [not_lt] at a2'
    obtain ⟨e', he', -⟩ := keyOf_host (b := b) (r := r) y' a1' a2'
    rw [cd_host y' a1' a2' he'] at hfst; simp at hfst
  simp only [not_lt] at a2
  obtain ⟨e, he, -⟩ := keyOf_host (b := b) (r := r) y a1 a2
  rw [cd_host y a1 a2 he] at h hfst
  by_cases a1' : (y' : ℕ) < (keyData x C).n
  · rw [cd_anchor y' a1'] at hfst; simp at hfst
  simp only [not_lt] at a1'
  by_cases a2' : ((y' : ℕ) - (keyData x C).n) / 2 < (keyData x C).r'
  · rw [cd_perm y' a1' a2'] at hfst; simp at hfst
  simp only [not_lt] at a2'
  obtain ⟨e', he', -⟩ := keyOf_host (b := b) (r := r) y' a1' a2'
  rw [cd_host y' a1' a2' he'] at h
  simp only [Prod.mk.injEq, true_and] at h
  obtain ⟨hl, hρ, hi, hk, hend⟩ := h
  have hem := mem_retList (List.mem_of_getElem? he)
  have hem' := mem_retList (List.mem_of_getElem? he')
  have hee : e = e' := arc_ident hem hem' hl (ruleIdx_inj hρ) (Fin.ext hi) hk
  subst hee
  have hl0 := host_idx_lt (b := b) (r := r) y a1 a2
  rw [← he'] at he
  have hj := (retList_nodup.getElem?_inj hl0).1 he
  have ok := arcOK hb hK hI hD hem
  have hs : ((y : ℕ) - (keyData x C).n) % 2 = ((y' : ℕ) - (keyData x C).n) % 2 := by
    have := Nat.mod_lt ((y : ℕ) - (keyData x C).n) (show 0 < 2 by norm_num)
    have := Nat.mod_lt ((y' : ℕ) - (keyData x C).n) (show 0 < 2 by norm_num)
    split_ifs at hend with c1 c2 c2
    · omega
    · exact absurd (Fin.ext hend) ok.ne
    · exact absurd (Fin.ext hend.symm) ok.ne
    · omega
  omega

end Codes

section ListAux

lemma consec : ∀ (L : List ℕ), L.Pairwise (· < ·) → ∀ p ∈ L,
    (L[0]? = some p ∧ ∀ q ∈ L, ¬ q < p) ∨
    ∃ k p', L[k]? = some p' ∧ L[k + 1]? = some p ∧ p' ∈ L ∧ p' < p ∧ ∀ q ∈ L, q < p → q ≤ p'
  | [], _, p, hp => by simp at hp
  | a :: t, hs, p, hp => by
    rw [List.pairwise_cons] at hs
    rcases List.mem_cons.1 hp with rfl | hp
    · left
      refine ⟨rfl, fun q hq => ?_⟩
      rcases List.mem_cons.1 hq with rfl | hq
      · exact lt_irrefl _
      · exact not_lt.2 (hs.1 q hq).le
    · right
      have hap := hs.1 p hp
      rcases consec t hs.2 p hp with ⟨h0, h1⟩ | ⟨k, p', h0, h1, h2, h3, h4⟩
      · refine ⟨0, a, rfl, by simpa using h0, List.mem_cons_self, hap, fun q hq hqp => ?_⟩
        rcases List.mem_cons.1 hq with rfl | hq
        · exact le_rfl
        · exact absurd hqp (h1 q hq)
      · refine ⟨k + 1, p', by simpa using h0, by simpa using h1, List.mem_cons_of_mem _ h2, h3,
          fun q hq hqp => ?_⟩
        rcases List.mem_cons.1 hq with rfl | hq
        · exact (hs.1 p' h2).le
        · exact h4 q hq hqp

lemma last_max : ∀ (L : List ℕ), L.Pairwise (· < ·) → ∀ m, L.getLast? = some m →
    m ∈ L ∧ ∀ q ∈ L, q ≤ m
  | [], _, m, h => by simp at h
  | [a], _, m, h => by simp at h; subst h; simp
  | a :: b :: t, hs, m, h => by
    rw [List.getLast?_cons_cons] at h
    rw [List.pairwise_cons] at hs
    obtain ⟨h1, h2⟩ := last_max (b :: t) hs.2 m h
    refine ⟨List.mem_cons_of_mem _ h1, fun q hq => ?_⟩
    rcases List.mem_cons.1 hq with rfl | hq
    · exact (hs.1 m h1).le
    · exact h2 q hq

end ListAux

section CopyAux

variable (G : CopyData)

lemma pred_some (y : Fin G.nV) (h : ∃ y' : Fin G.nV, G.n ≤ y' ∧ y' < y ∧ G.task y' = G.task y) :
    G.n ≤ G.pred y ∧ G.pred y < y ∧ G.task (G.pred y) = G.task y ∧
      ∀ y' : Fin G.nV, G.n ≤ y' → y' < y → G.task y' = G.task y → y' ≤ G.pred y := by
  classical
  obtain ⟨y0, h0⟩ := h
  have hne : (univ.filter fun y' : Fin G.nV => G.n ≤ y' ∧ y' < y ∧ G.task y' = G.task y).Nonempty :=
    ⟨y0, by simp [h0]⟩
  have e : G.pred y = (univ.filter fun y' : Fin G.nV => G.n ≤ y' ∧ y' < y ∧ G.task y' = G.task y).max' hne := by
    unfold CopyData.pred; simp only; rw [dif_pos hne]
  have hm := max'_mem _ hne
  rw [← e] at hm
  simp only [mem_filter, mem_univ, true_and] at hm
  refine ⟨hm.1, hm.2.1, hm.2.2, fun y' h1 h2 h3 => ?_⟩
  rw [e]; exact le_max' _ _ (by simp [h1, h2, h3])

lemma pred_none (y : Fin G.nV) (h : ¬ ∃ y' : Fin G.nV, G.n ≤ y' ∧ y' < y ∧ G.task y' = G.task y) :
    G.pred y = G.anchor (G.task y) := by
  classical
  have hne : ¬ (univ.filter fun y' : Fin G.nV => G.n ≤ y' ∧ y' < y ∧ G.task y' = G.task y).Nonempty := by
    rintro ⟨y0, h0⟩; exact h ⟨y0, by simpa using h0⟩
  unfold CopyData.pred; simp only; rw [dif_neg hne]

end CopyAux

section Edges

open Classical PaperII.Batch6

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)} {r : ORec (keyData x C) (params x)}

/-- The permanent ports of a task in increasing order (the tail of `fixedPath`). -/
noncomputable def permL (x : RedInput) (C : ℕ) (v : ℕ) : List ℕ :=
  (List.range (2 * (keyData x C).r')).filter fun p => potTask x C (1, p, 0, 0, 0, 0) = v

lemma fixedPath_eq (v : ℕ) : fixedPath x C v = (0, v, 0, 0, 0, 0) :: (permL x C v).map
    fun p => (1, p, 0, 0, 0, 0) := rfl

lemma permL_sorted (v : ℕ) : (permL x C v).Pairwise (· < ·) := List.pairwise_lt_range.filter _

lemma mem_permL {v q : ℕ} : q ∈ permL x C v ↔ q < 2 * (keyData x C).r' ∧ potTask x C (1, q, 0, 0, 0, 0) = v := by
  simp [permL]

/-- A port index below `2 r'` names a permanent port. -/
lemma task_permQ (q : ℕ) (hq : q < 2 * (keyData x C).r') (hy : (keyData x C).n + q < (copyData x C b r).nV) :
    ((copyData x C b r).task ⟨(keyData x C).n + q, hy⟩ : ℕ) = potTask x C (1, q, 0, 0, 0, 0) := by
  have := task_perm (b := b) (r := r) ⟨(keyData x C).n + q, hy⟩
    (show (keyData x C).n ≤ (keyData x C).n + q by omega)
    (show ((keyData x C).n + q - (keyData x C).n) / 2 < (keyData x C).r' by omega)
  rw [this, Nat.add_sub_cancel_left]

lemma cd_fst_host (y : Fin (copyData x C b r).nV) (h : (keyData x C).n + 2 * (keyData x C).r' ≤ y) :
    (cd b r y).1 = 2 := by
  obtain ⟨e, he, -⟩ := keyOf_host (b := b) (r := r) y (by omega) (by omega)
  rw [cd_host y (by omega) (by omega) he]

set_option maxHeartbeats 4000000 in
/-- The ends of a copy edge are joined in `Γ^pot(𝔟)`. -/
lemma copy_adj (hb : b ∈ extBranches (keyData x C) (params x)) (hr : r ∈ recs (P := params x) b)
    (y : Fin (copyData x C b r).nV) (hy : (keyData x C).n ≤ y) :
    potAdj x C b (cd b r ((copyData x C b r).pred y)) (cd b r y) := by
  have hne : (copyData x C b r).pred y ≠ y := by
    by_cases hh : ∃ y' : Fin (copyData x C b r).nV, (copyData x C b r).n ≤ y' ∧ y' < y ∧ (copyData x C b r).task y' = (copyData x C b r).task y
    · exact (pred_some (copyData x C b r) y hh).2.1.ne
    · rw [pred_none (copyData x C b r) y hh]; intro h; have := congrArg Fin.val h
      simp only [CopyData.anchor] at this
      have := lt_of_lt_of_eq ((copyData x C b r).task y).2 n_eq; omega
  refine ⟨cd_mem hb hr _, cd_mem hb hr _, fun h => hne (cd_inj hb hr h), ?_⟩
  set v : ℕ := ((copyData x C b r).task y : ℕ) with hv
  have hvn : v < (keyData x C).n := lt_of_lt_of_eq ((copyData x C b r).task y).2 n_eq
  have hyV := y.2
  -- membership of a port index in `permL` from its task
  have memL : ∀ y' : Fin (copyData x C b r).nV, (keyData x C).n ≤ y' → (y' : ℕ) < (keyData x C).n + 2 * (keyData x C).r' →
      (copyData x C b r).task y' = (copyData x C b r).task y → (y' : ℕ) - (keyData x C).n ∈ permL x C v := by
    intro y' h1 h2 h3
    refine mem_permL.2 ⟨by omega, ?_⟩
    rw [← task_perm y' h1 (by omega), h3]
  by_cases hp : (y : ℕ) < (keyData x C).n + 2 * (keyData x C).r'
  · -- a permanent port
    left
    set p := (y : ℕ) - (keyData x C).n with hpdef
    have hpL : p ∈ permL x C v := memL y hy hp rfl
    rcases consec _ (permL_sorted v) p hpL with ⟨h0, h1⟩ | ⟨k, p', h0, h1, h2, h3, h4⟩
    · have hh : ¬ ∃ y' : Fin (copyData x C b r).nV, (copyData x C b r).n ≤ y' ∧ y' < y ∧ (copyData x C b r).task y' = (copyData x C b r).task y := by
        rintro ⟨y', a1, a2, a3⟩
        exact h1 _ (memL y' a1 (by omega) a3) (by simp only [n_eq] at a1; omega)
      rw [pred_none (copyData x C b r) y hh]
      refine ⟨v, 0, ?_, ?_⟩
      · rw [fixedPath_eq]
        simp only [List.getElem?_cons_zero, Option.some.injEq]
        rw [cd_anchor _ (by simpa [CopyData.anchor] using hvn)]
        simp [CopyData.anchor, hv]
      · rw [fixedPath_eq]
        simp only [zero_add, List.getElem?_cons_succ, List.getElem?_map, h0, Option.map_some,
          Option.some.injEq]
        rw [cd_perm y hy (by omega)]
    · have hn' : (keyData x C).n + p' < (copyData x C b r).nV := by
        have := (mem_permL.1 h2).1; omega
      have hh : ∃ y' : Fin (copyData x C b r).nV, (copyData x C b r).n ≤ y' ∧ y' < y ∧ (copyData x C b r).task y' = (copyData x C b r).task y := by
        refine ⟨⟨_, hn'⟩, Nat.le_add_right _ _, Fin.lt_def.2 (show (keyData x C).n + p' < (y : ℕ) by omega), Fin.ext ?_⟩
        rw [task_permQ p' (mem_permL.1 h2).1 hn', (mem_permL.1 h2).2]
      obtain ⟨a1, a2, a3, a4⟩ := pred_some (copyData x C b r) y hh
      simp only [n_eq] at a1
      have hle1 := h4 _ (memL _ a1 (by omega) a3) (by omega)
      have hle2 := a4 ⟨_, hn'⟩ (Nat.le_add_right _ _) (Fin.lt_def.2 (show (keyData x C).n + p' < (y : ℕ) by omega))
        (Fin.ext (by rw [task_permQ p' (mem_permL.1 h2).1 hn', (mem_permL.1 h2).2]))
      simp only [Fin.le_def] at hle2
      have hpred : (((copyData x C b r).pred y : Fin (copyData x C b r).nV) : ℕ) = (keyData x C).n + p' := by omega
      refine ⟨v, k + 1, ?_, ?_⟩
      · rw [fixedPath_eq]
        simp only [List.getElem?_cons_succ, List.getElem?_map, h0, Option.map_some,
          Option.some.injEq]
        rw [cd_perm _ a1 (by omega)]
        simp [hpred]
      · rw [fixedPath_eq]
        simp only [List.getElem?_cons_succ, List.getElem?_map, h1, Option.map_some,
          Option.some.injEq]
        rw [cd_perm y hy (by omega)]
  · -- a hosted port
    simp only [not_lt] at hp
    have hyk : (cd b r y).1 = 2 := cd_fst_host y hp
    right
    by_cases hh2 : ∃ y' : Fin (copyData x C b r).nV, (keyData x C).n + 2 * (keyData x C).r' ≤ y' ∧ y' < y ∧
        (copyData x C b r).task y' = (copyData x C b r).task y
    · obtain ⟨y0, b1, b2, b3⟩ := hh2
      have hh : ∃ y' : Fin (copyData x C b r).nV, (copyData x C b r).n ≤ y' ∧ y' < y ∧ (copyData x C b r).task y' = (copyData x C b r).task y :=
        ⟨y0, by simp only [n_eq]; omega, b2, b3⟩
      obtain ⟨a1, a2, a3, a4⟩ := pred_some (copyData x C b r) y hh
      have := a4 y0 (by simp only [n_eq]; omega) b2 b3
      simp only [Fin.le_def] at this
      right; left
      refine ⟨cd_fst_host _ (by omega), hyk, ?_⟩
      rw [potTask_cd, potTask_cd, a3]
    · left
      refine ⟨v, ?_, hyk, by rw [potTask_cd]⟩
      rw [fixedPath_eq, List.getLast?_cons]
      rcases hL : (permL x C v).getLast? with _ | m
      · -- no permanent port of the task
        have hh : ¬ ∃ y' : Fin (copyData x C b r).nV, (copyData x C b r).n ≤ y' ∧ y' < y ∧ (copyData x C b r).task y' = (copyData x C b r).task y := by
          rintro ⟨y', a1, a2, a3⟩
          simp only [n_eq] at a1
          by_cases c : (y' : ℕ) < (keyData x C).n + 2 * (keyData x C).r'
          · have := memL y' a1 c a3
            rw [List.getLast?_eq_none_iff] at hL
            rw [hL] at this; simp at this
          · exact hh2 ⟨y', by omega, a2, a3⟩
        rw [pred_none (copyData x C b r) y hh]
        simp only [List.getLast?_map, hL, Option.map_none, Option.getD_none, Option.some.injEq]
        rw [cd_anchor _ (by simpa [CopyData.anchor] using hvn)]
        simp [CopyData.anchor, hv]
      · obtain ⟨hm, hmax⟩ := last_max _ (permL_sorted v) m hL
        have hn' : (keyData x C).n + m < (copyData x C b r).nV := by
          have := (mem_permL.1 hm).1; omega
        have hh : ∃ y' : Fin (copyData x C b r).nV, (copyData x C b r).n ≤ y' ∧ y' < y ∧ (copyData x C b r).task y' = (copyData x C b r).task y := by
          refine ⟨⟨_, hn'⟩, Nat.le_add_right _ _, Fin.lt_def.2 (show (keyData x C).n + m < (y : ℕ) by have := (mem_permL.1 hm).1; omega),
            Fin.ext ?_⟩
          rw [task_permQ m (mem_permL.1 hm).1 hn', (mem_permL.1 hm).2]
        obtain ⟨a1, a2, a3, a4⟩ := pred_some (copyData x C b r) y hh
        simp only [n_eq] at a1
        have c : (((copyData x C b r).pred y : Fin (copyData x C b r).nV) : ℕ) < (keyData x C).n + 2 * (keyData x C).r' := by
          by_contra c; exact hh2 ⟨(copyData x C b r).pred y, by omega, a2, a3⟩
        have hle1 := hmax _ (memL _ a1 c a3)
        have hle2 := a4 ⟨_, hn'⟩ (Nat.le_add_right _ _) (Fin.lt_def.2 (show (keyData x C).n + m < (y : ℕ) by have := (mem_permL.1 hm).1; omega))
          (Fin.ext (by rw [task_permQ m (mem_permL.1 hm).1 hn', (mem_permL.1 hm).2]))
        simp only [Fin.le_def] at hle2
        have hpred : (((copyData x C b r).pred y : Fin (copyData x C b r).nV) : ℕ) = (keyData x C).n + m := by omega
        simp only [List.getLast?_map, hL, Option.map_some, Option.getD_some, Option.some.injEq]
        rw [cd_perm _ a1 (by omega)]
        simp [hpred]

lemma item_adj (hb : b ∈ extBranches (keyData x C) (params x)) (hr : r ∈ recs (P := params x) b)
    (i : Fin (copyData x C b r).nI) :
    potAdj x C b (cd b r ((copyData x C b r).port i false)) (cd b r ((copyData x C b r).port i true)) ∨
    potAdj x C b (cd b r ((copyData x C b r).port i true)) (cd b r ((copyData x C b r).port i false)) := by
  have hr' := hr
  simp only [recs, mem_filter, mem_univ, true_and] at hr'
  obtain ⟨hI, hD, -⟩ := hr'
  have hne : (copyData x C b r).port i false ≠ (copyData x C b r).port i true := by
    intro h; have := congrArg Fin.val h; simp [CopyData.port] at this
  have hne' : cd b r ((copyData x C b r).port i false) ≠ cd b r ((copyData x C b r).port i true) :=
    fun h => hne (cd_inj hb hr h)
  have m0 := cd_mem hb hr ((copyData x C b r).port i false)
  have m1 := cd_mem hb hr ((copyData x C b r).port i true)
  have v0 : (((copyData x C b r).port i false : Fin _) : ℕ) = (keyData x C).n + 2 * i := by
    simp [CopyData.port, n_eq]
  have v1 : (((copyData x C b r).port i true : Fin _) : ℕ) = (keyData x C).n + 2 * i + 1 := by
    simp [CopyData.port, n_eq]
  have a1 : (keyData x C).n ≤ ((copyData x C b r).port i false : ℕ) := by omega
  have a1' : (keyData x C).n ≤ ((copyData x C b r).port i true : ℕ) := by omega
  have d0 : (((copyData x C b r).port i false : ℕ) - (keyData x C).n) = 2 * i := by omega
  have d1 : (((copyData x C b r).port i true : ℕ) - (keyData x C).n) = 2 * i + 1 := by omega
  by_cases hi : (i : ℕ) < (keyData x C).r'
  · left
    refine ⟨m0, m1, hne', Or.inr (Or.inr (Or.inr (Or.inl ?_)))⟩
    rw [cd_perm _ a1 (by omega), cd_perm _ a1' (by omega), d0, d1]
    simp only [true_and]; omega
  simp only [not_lt] at hi
  have q0 : (keyData x C).r' ≤ (((copyData x C b r).port i false : ℕ) - (keyData x C).n) / 2 := by
    omega
  have q1 : (keyData x C).r' ≤ (((copyData x C b r).port i true : ℕ) - (keyData x C).n) / 2 := by
    omega
  obtain ⟨e, he, -⟩ := keyOf_host (b := b) (r := r) _ a1 q0
  have he' : (retList x C b r)[(((copyData x C b r).port i true : ℕ) - (keyData x C).n) / 2 -
      (keyData x C).r']? = some e := by
    rw [d1, show (2 * (i : ℕ) + 1) / 2 = 2 * i / 2 by omega, ← d0]; exact he
  have ok := arcOK hb (keyData_noloop x C) hI hD (mem_retList (List.mem_of_getElem? he))
  rw [cd_host _ a1 q0 he, cd_host _ a1' q1 he', d0, d1]
  simp only [show 2 * (i : ℕ) % 2 = 0 by omega, show (2 * (i : ℕ) + 1) % 2 = 1 by omega, ↓reduceIte,
    one_ne_zero]
  rw [cd_host _ a1 q0 he, d0] at m0 hne'
  rw [cd_host _ a1' q1 he', d1] at m1 hne'
  simp only [show 2 * (i : ℕ) % 2 = 0 by omega, show (2 * (i : ℕ) + 1) % 2 = 1 by omega, ↓reduceIte,
    one_ne_zero] at m0 m1 hne'
  rcases ok.iss with h | h
  · right
    refine ⟨m1, m0, Ne.symm hne', Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, ?_, ?_⟩))))⟩
    · simp only; rw [← h]; exact fun c => ok.ne (Fin.ext c).symm
    · simp only [h]
  · left
    refine ⟨m0, m1, hne', Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, ?_, ?_⟩))))⟩
    · simp only; rw [← h]; exact fun c => ok.ne (Fin.ext c)
    · simp only [h]

lemma dummy_adj (hb : b ∈ extBranches (keyData x C) (params x)) (hr : r ∈ recs (P := params x) b)
    (y y' : Fin (copyData x C b r).nV) (h1 : (y' : ℕ) < (keyData x C).n) (h2 : (y' : ℕ) = y + 1) :
    potAdj x C b (cd b r y) (cd b r y') := by
  have hne : y ≠ y' := by intro h; rw [h] at h2; omega
  refine ⟨cd_mem hb hr _, cd_mem hb hr _, fun h => hne (cd_inj hb hr h), ?_⟩
  right; right; right; right; right
  rw [cd_anchor y (by omega), cd_anchor y' h1]
  simp [h2]

/-- Every edge of `Γ(𝔟,𝔯)` joins two potential vertices adjacent in `Γ^pot(𝔟)`. -/
lemma edge_adj (hb : b ∈ extBranches (keyData x C) (params x)) (hr : r ∈ recs (P := params x) b)
    (e : Fin (copyData x C b r).M1) :
    potAdj x C b (cd b r ((copyData x C b r).ends e).1) (cd b r ((copyData x C b r).ends e).2) ∨
    potAdj x C b (cd b r ((copyData x C b r).ends e).2) (cd b r ((copyData x C b r).ends e).1) := by
  have hM : (e : ℕ) < 3 * (copyData x C b r).nI + ((copyData x C b r).n - 1) :=
    lt_of_lt_of_eq e.2 (CopyData.M1_eq _)
  by_cases h1 : (e : ℕ) < 2 * (copyData x C b r).nI
  · left
    have : (copyData x C b r).ends e = ((copyData x C b r).pred ⟨(copyData x C b r).n + e, by
        have := (copyData x C b r).nV_eq; omega⟩, ⟨(copyData x C b r).n + e, by
        have := (copyData x C b r).nV_eq; omega⟩) := by
      unfold CopyData.ends; rw [dif_pos h1]
    rw [this]
    dsimp only
    have hn : (copyData x C b r).n = (keyData x C).n := n_eq
    exact copy_adj hb hr _ (show (keyData x C).n ≤ (copyData x C b r).n + e by omega)
  by_cases h2 : (e : ℕ) < 3 * (copyData x C b r).nI
  · have : (copyData x C b r).ends e = ((copyData x C b r).port ⟨e - 2 * (copyData x C b r).nI, by omega⟩
        false, (copyData x C b r).port ⟨e - 2 * (copyData x C b r).nI, by omega⟩ true) := by
      unfold CopyData.ends; rw [dif_neg h1, dif_pos h2]
    rw [this]
    dsimp only
    exact item_adj hb hr _
  · left
    have hV := (copyData x C b r).nV_eq
    have : (copyData x C b r).ends e = (⟨e - 3 * (copyData x C b r).nI, by omega⟩,
        ⟨e - 3 * (copyData x C b r).nI + 1, by omega⟩) := by
      unfold CopyData.ends; rw [dif_neg h1, dif_neg h2]
    rw [this]
    dsimp only
    have hn : (copyData x C b r).n = (keyData x C).n := n_eq
    exact dummy_adj hb hr _ _ (show (e : ℕ) - 3 * (copyData x C b r).nI + 1 < (keyData x C).n by omega)
      rfl

end Edges

section Order

open Classical PaperII.Batch6

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)} {r : ORec (keyData x C) (params x)}

/-- The identifier of a retained arc as a list (compared lexicographically). -/
def identL {n : ℕ} (e : RArc n) : List ℕ := [e.lvl, ruleIdx e.rule, e.issuer, e.k]

/-- The retained arcs are listed in the lexicographic order of their identifiers. This is what the
order of identifiers of `enc:def-copy` means; it holds by `retSorted`. -/
def RetSorted (x : RedInput) (C : ℕ) (b : ExtBranch (keyData x C)) (r : ORec (keyData x C) (params x)) :
    Prop :=
  (retList x C b r).Pairwise fun e e' => identL e ≤ identL e'

lemma append_lt : ∀ (a a' c c' : List ℕ), a.length = a'.length → a < a' → a ++ c < a' ++ c'
  | [], [], _, _, _, h => absurd h (List.not_lt_nil _)
  | [], _ :: _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, h, _ => by simp at h
  | u :: t, u' :: t', c, c', hl, h => by
    rw [List.cons_lt_cons_iff] at h
    simp only [List.cons_append]
    rw [List.cons_lt_cons_iff]
    rcases h with h | ⟨rfl, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨rfl, append_lt t t' c c' (by simpa using hl) h⟩

lemma key_lt (_hb : b ∈ extBranches (keyData x C) (params x)) (hr : r ∈ recs (P := params x) b)
    (hs : RetSorted x C b r) {y y' : Fin (copyData x C b r).nV} (h : y < y') :
    potKeyOf b r y < potKeyOf b r y' := by
  have hr' := hr
  simp only [recs, mem_filter, mem_univ, true_and] at hr'
  obtain ⟨hI, hD, -⟩ := hr'
  have h' : (y : ℕ) < y' := h
  by_cases a1' : (y' : ℕ) < (keyData x C).n
  · rw [keyOf_anchor y (by omega), keyOf_anchor y' a1']
    simp [List.cons_lt_cons_iff, h']
  simp only [not_lt] at a1'
  by_cases a2' : ((y' : ℕ) - (keyData x C).n) / 2 < (keyData x C).r'
  · rw [keyOf_perm y' a1' a2']
    by_cases a1 : (y : ℕ) < (keyData x C).n
    · rw [keyOf_anchor y a1]; simp [List.cons_lt_cons_iff]
    simp only [not_lt] at a1
    rw [keyOf_perm y a1 (by omega)]
    simp only [List.cons_lt_cons_iff, lt_irrefl, true_and, false_or]
    left; omega
  simp only [not_lt] at a2'
  obtain ⟨e', he', hk'⟩ := keyOf_host (b := b) (r := r) y' a1' a2'
  rw [hk']
  by_cases a1 : (y : ℕ) < (keyData x C).n
  · rw [keyOf_anchor y a1]; simp [List.cons_lt_cons_iff]
  simp only [not_lt] at a1
  by_cases a2 : ((y : ℕ) - (keyData x C).n) / 2 < (keyData x C).r'
  · rw [keyOf_perm y a1 a2]; simp [List.cons_lt_cons_iff]
  simp only [not_lt] at a2
  obtain ⟨e, he, hk⟩ := keyOf_host (b := b) (r := r) y a1 a2
  rw [hk]
  have hj : ((y : ℕ) - (keyData x C).n) / 2 - (keyData x C).r' ≤
      ((y' : ℕ) - (keyData x C).n) / 2 - (keyData x C).r' := by omega
  rcases hj.lt_or_eq with hj | hj
  · -- different arcs
    have hl' := host_idx_lt (b := b) (r := r) y' a1' a2'
    have hl := host_idx_lt (b := b) (r := r) y a1 a2
    rw [List.getElem?_eq_getElem hl, Option.some.injEq] at he
    rw [List.getElem?_eq_getElem hl', Option.some.injEq] at he'
    have hle := List.pairwise_iff_getElem.1 hs _ _ hl hl' hj
    rw [he, he'] at hle
    have hne : e ≠ e' := by
      intro c
      have := (retList_nodup (x := x) (C := C) (b := b) (r := r)).getElem_inj (hi := hl) (hj := hl')
      rw [he, he', c] at this
      exact absurd (this.1 rfl) hj.ne
    have hne' : identL e ≠ identL e' := by
      intro c
      simp only [identL, List.cons.injEq, and_true] at c
      exact hne (arc_ident (mem_retList (he ▸ List.getElem_mem hl)) (mem_retList (he' ▸ List.getElem_mem hl'))
        c.1 (ruleIdx_inj c.2.1) (Fin.ext c.2.2.1) c.2.2.2)
    have hlt : identL e < identL e' := lt_of_le_of_ne hle hne'
    have := append_lt (identL e) (identL e')
      [((y : ℕ) - (keyData x C).n) % 2, if ((y : ℕ) - (keyData x C).n) % 2 = 0 then (e.tail : ℕ) else e.head]
      [((y' : ℕ) - (keyData x C).n) % 2, if ((y' : ℕ) - (keyData x C).n) % 2 = 0 then (e'.tail : ℕ) else e'.head]
      rfl hlt
    simp only [identL, List.cons_append, List.nil_append] at this
    rw [List.cons_lt_cons_iff]
    exact Or.inr ⟨rfl, this⟩
  · -- the two ports of one arc
    rw [hj] at he
    rw [he] at he'; cases he'
    have hs0 : ((y : ℕ) - (keyData x C).n) % 2 = 0 := by omega
    have hs1 : ((y' : ℕ) - (keyData x C).n) % 2 = 1 := by omega
    rw [hs0, hs1]
    simp [List.cons_lt_cons_iff]

/-- The second conjunct of `PotEmbedM`, given that `retList` is sorted by identifiers. -/
lemma mono_part (hb : b ∈ extBranches (keyData x C) (params x)) (hr : r ∈ recs (P := params x) b)
    (hs : RetSorted x C b r) (y y' : Fin (copyData x C b r).nV) (h : y < y') :
    pnum b (potKeyOf b r y) < pnum b (potKeyOf b r y') := by
  obtain ⟨c, hc, hck⟩ := keyOf_mem hb (keyData_noloop x C) hr y
  obtain ⟨c', hc', hck'⟩ := keyOf_mem hb (keyData_noloop x C) hr y'
  exact pnum_lt (mem_potList.2 ⟨c, hc, hck⟩) (mem_potList.2 ⟨c', hc', hck'⟩) (key_lt hb hr hs h)

end Order

section Main

open Classical PaperII.Batch6

lemma pcode_of_pidx {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)}
    {r : ORec (keyData x C) (params x)} {y : Fin (copyData x C b r).nV} {z : PV x C b}
    (h : pidx b (potKeyOf b r y) = some z) : pcode z = cd b r y := by
  unfold pcode cd; rw [(pkey_of_pidx h).1]

/-- **`PotEmbedM`, given that the retained arcs are listed in the lexicographic order of their
identifiers** (`RetSorted`). Only the monotonicity conjunct uses the hypothesis. -/
theorem potEmbedM_of_sorted
    (hs : ∀ (x : RedInput) (C : ℕ) (b : ExtBranch (keyData x C)) (r : ORec (keyData x C) (params x)),
      b ∈ extBranches (keyData x C) (params x) → r ∈ recs (P := params x) b → RetSorted x C b r) :
    PotEmbedM := by
  intro x B C _ _ b hb r hr
  refine ⟨vertex_part hb hr, mono_part hb hr (hs x C b r hb hr), ?_⟩
  intro e z z' hz hz'
  have h1 := pcode_of_pidx hz
  have h2 := pcode_of_pidx hz'
  unfold potGr
  rw [SimpleGraph.fromRel_adj]
  rcases edge_adj hb hr e with h | h
  · refine ⟨fun c => h.2.2.1 ?_, Or.inl (Or.inl ?_)⟩
    · rw [← h1, ← h2, c]
    · rw [h1, h2]; exact h
  · refine ⟨fun c => h.2.2.1 ?_, Or.inl (Or.inr ?_)⟩
    · rw [← h1, ← h2, c]
    · rw [h1, h2]; exact h


lemma ridLe_identL {n : ℕ} {e e' : RArc n} (h : ridLe e e' = true) : identL e ≤ identL e' := by
  simp only [ridLe, decide_eq_true_eq, Prod.Lex.toLex_le_toLex] at h
  rw [le_iff_lt_or_eq]
  simp only [identL, List.cons_lt_cons_iff, List.cons.injEq, List.not_lt_nil, and_false, or_false,
    and_true]
  rcases h with h | ⟨h1, h | ⟨h2, h | ⟨h3, h⟩⟩⟩
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr ⟨h1, Or.inl h⟩)
  · exact Or.inl (Or.inr ⟨h1, Or.inr ⟨h2, Or.inl h⟩⟩)
  · rcases h.lt_or_eq with h | h
    · exact Or.inl (Or.inr ⟨h1, Or.inr ⟨h2, Or.inr ⟨h3, h⟩⟩⟩)
    · exact Or.inr ⟨h1, h2, h3, h⟩

theorem retSorted (x : PaperII.Batch5.Enc.RedInput) (C : ℕ) b r : RetSorted x C b r := by
  unfold RetSorted retList
  refine List.Pairwise.imp ridLe_identL (List.pairwise_mergeSort ?_ ?_ _)
  · intro a b c h1 h2
    simp only [ridLe, decide_eq_true_eq] at h1 h2 ⊢; exact h1.trans h2
  · intro a b
    simp only [ridLe, Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _

/-- **`PotEmbedM`** (`enc:def-copy`, containment claim of `enc:assembly`). -/
theorem potEmbedM : PotEmbedM :=
  potEmbedM_of_sorted fun x C b r _ _ => retSorted x C b r

end Main

end Enc8PotEmbed

end G

end PaperII.Batch8

#print axioms PaperII.Batch8.G.Enc8PotEmbed.potEmbedM
