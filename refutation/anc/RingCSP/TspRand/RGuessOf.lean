module

public import RingCSP.TspRand.RDefs
public import RingCSP.TspRand.RCode

@[expose] public section

namespace RingCSP.TspRand

open Finset RingCSPSpecCont RingCSP.Cont RingCSP.ContSp

/-- Helper: the membership in `allLists` (as in `RingCSP.Cont.tS_mem_allLists`). -/
theorem RGuessOf_mem_all : ∀ (k B : ℕ) (L : List ℕ),
    L ∈ allLists k B ↔ L.length = k ∧ ∀ x ∈ L, x ≤ B
  | 0, B, L => by cases L <;> simp [allLists]
  | k + 1, B, L => by
    cases L with
    | nil => simp [allLists]
    | cons a L =>
      simp only [allLists, List.mem_flatMap, List.mem_range, List.mem_map, List.cons.injEq,
        List.length_cons, List.mem_cons, forall_eq_or_imp]
      constructor
      · rintro ⟨b, hb, M, hM, rfl, rfl⟩
        have := (RGuessOf_mem_all k B M).1 hM
        exact ⟨by omega, by omega, this.2⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨a, by omega, L, (RGuessOf_mem_all k B L).2 ⟨by omega, h3⟩, rfl, rfl⟩

/-- Helper: an arc index is determined by its (tail, head) pair (no repeated pairs). -/
theorem RGuessOf_arc_inj (P : Digraph) (hwf : P.WellFormed) (i j : ℕ) (hi : i < P.arcs.length)
    (hj : j < P.arcs.length) (h : arcAt P i = arcAt P j) : i = j := by
  have hnd : (P.arcs.map fun a => (a.1, a.2.1)).Nodup := hwf.2
  have e : ∀ k (hk : k < P.arcs.length), arcAt P k =
      (P.arcs.map fun a => (a.1, a.2.1))[k]'(by rw [List.length_map]; exact hk) := by
    intro k hk
    unfold arcAt
    simp only [List.getD_eq_getElem _ _ hk, List.getElem_map]
  rw [e i hi, e j hj] at h
  exact (List.Nodup.getElem_inj_iff hnd).1 h

/-- Helper: every `(v, s v)` with `v : Fin n` is an arc with an index. -/
theorem RGuessOf_idx (P : Digraph) (s : Fin P.n → Fin P.n) (κ : Fin P.n → Bool)
    (hc : ColCover P s κ) : ∀ v : Fin P.n,
    ∃ i, i < P.arcs.length ∧ arcAt P i = ((v : ℕ), (s v : ℕ)) := by
  intro v
  obtain ⟨w, hw⟩ := hc.1 v
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.1 hw
  refine ⟨i, hi, ?_⟩
  unfold arcAt
  simp only [List.getD_eq_getElem _ _ hi, he]

/-- Helper: membership in `rDom`. -/
theorem RGuessOf_mem_rDom (P : Digraph) (p q i : ℕ) (c : Bool) :
    (i, c) ∈ rDom P p q ↔
      i < P.arcs.length ∧ (arcAt P i).1 % tZ P.n = p ∧ (arcAt P i).2 % tZ P.n = q := by
  unfold rDom
  simp only [List.mem_flatMap, List.mem_filter, List.mem_range, decide_eq_true_eq,
    List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
  constructor
  · rintro ⟨j, ⟨hj, hjq⟩, hmem⟩
    rcases hmem with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact ⟨hj, hjq⟩
    · exact ⟨hj, hjq⟩
  · rintro ⟨hi, h1, h2⟩
    exact ⟨i, ⟨hi, h1, h2⟩, by cases c <;> simp⟩

/-- Helper: membership in the block of a coloured cover. -/
theorem RGuessOf_mem_cover (P : Digraph) (s : Fin P.n → Fin P.n) (κ : Fin P.n → Bool)
    (b : ℕ × ℕ) (x : ℕ × Bool) :
    x ∈ coverBlock P s κ b ↔
      x ∈ rDom P b.1 b.2 ∧ ∃ v : Fin P.n, arcAt P x.1 = ((v : ℕ), (s v : ℕ)) ∧ x.2 = κ v := by
  unfold coverBlock
  rw [Finset.mem_filter, List.mem_toFinset]

/-- Helper: the group count as a count of `Fin n`. -/
theorem RGuessOf_grp (n z h : ℕ) :
    (univ.filter fun w : Fin n => (w : ℕ) % z = h).card = grpCard n z h := by
  unfold grpCard
  rw [← Finset.card_map Fin.valEmbedding]
  congr 1
  ext x
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range,
    Fin.valEmbedding_apply]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w.2, hw⟩
  · rintro ⟨hx, hx2⟩
    exact ⟨⟨x, hx⟩, hx2, rfl⟩

/-- Helper: the number of `v` with `s v` in group `h` is the group size (`s` bijective). -/
theorem RGuessOf_col (n z h : ℕ) (s : Fin n → Fin n) (hs : Function.Bijective s) :
    (univ.filter fun v : Fin n => (s v : ℕ) % z = h).card =
      (univ.filter fun w : Fin n => (w : ℕ) % z = h).card := by
  refine Finset.card_nbij s ?_ ?_ ?_
  · intro v hv
    simpa using hv
  · intro a _ b _ hab
    exact hs.1 hab
  · intro b hb
    obtain ⟨a, rfl⟩ := hs.2 b
    exact ⟨a, by simpa using hb, rfl⟩

/-- Helper: the guess `rOf` at an index `p z + q`. -/
theorem RGuessOf_rgAt_rOf (P : Digraph) (s : Fin P.n → Fin P.n) (p q : ℕ)
    (hp : p < tZ P.n) (hq : q < tZ P.n) :
    rgAt (tZ P.n) (rOf P s) p q =
      (univ.filter fun v : Fin P.n => (v : ℕ) % tZ P.n = p ∧ (s v : ℕ) % tZ P.n = q).card := by
  obtain ⟨h1, h2⟩ := rBList_getD (tZ P.n) p q hp hq
  have hk : p * tZ P.n + q < (rBList (tZ P.n)).length := h2
  unfold rgAt rOf
  rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hk),
    List.getElem_map, ← List.getD_eq_getElem _ _ hk, h1]

/-- Helper: the number of blocks entries of a coloured cover, for a block `(p, q)`. -/
theorem RGuessOf_card_cover (P : Digraph) (hwf : P.WellFormed) (s : Fin P.n → Fin P.n)
    (κ : Fin P.n → Bool) (hc : ColCover P s κ) (p q : ℕ) :
    (coverBlock P s κ (p, q)).card =
      (univ.filter fun v : Fin P.n => (v : ℕ) % tZ P.n = p ∧ (s v : ℕ) % tZ P.n = q).card := by
  have hall : ∀ v : Fin P.n, ∃ i, i < P.arcs.length ∧ arcAt P i = ((v : ℕ), (s v : ℕ)) :=
    RGuessOf_idx P s κ hc
  choose idx hidx using hall
  symm
  refine Finset.card_bij (fun (v : Fin P.n) _ => (idx v, κ v)) ?_ ?_ ?_
  · intro v hv
    obtain ⟨hpv, hqv⟩ := (Finset.mem_filter.1 hv).2
    rw [RGuessOf_mem_cover]
    refine ⟨(RGuessOf_mem_rDom P p q _ _).2 ⟨(hidx v).1, ?_, ?_⟩, v, (hidx v).2, rfl⟩
    · rw [(hidx v).2]; exact hpv
    · rw [(hidx v).2]; exact hqv
  · intro v1 _ v2 _ h
    have h1 := (hidx v1).2
    have h2 := (hidx v2).2
    have h3 : idx v1 = idx v2 := (Prod.mk.inj h).1
    rw [h3, h2] at h1
    exact Fin.ext (Prod.mk.inj h1).1.symm
  · rintro ⟨i, c⟩ hx
    rw [RGuessOf_mem_cover] at hx
    obtain ⟨hxr, v, hv, hck⟩ := hx
    obtain ⟨hlt, h1, h2⟩ := (RGuessOf_mem_rDom P p q i c).1 hxr
    have e1 : (arcAt P i).1 = (v : ℕ) := by rw [hv]
    have e2 : (arcAt P i).2 = (s v : ℕ) := by rw [hv]
    have hmem : v ∈ univ.filter fun v : Fin P.n => (v : ℕ) % tZ P.n = p ∧
        (s v : ℕ) % tZ P.n = q := by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by rw [← e1]; exact h1, by rw [← e2]; exact h2⟩
    refine ⟨v, hmem, ?_⟩
    have hI : idx v = i :=
      RGuessOf_arc_inj P hwf (idx v) i (hidx v).1 hlt (by rw [(hidx v).2]; exact hv.symm)
    show (idx v, κ v) = (i, c)
    rw [Prod.mk.injEq]
    exact ⟨hI, hck.symm⟩

theorem colCover_arcs (P : Digraph) (hwf : P.WellFormed) (s : Fin P.n → Fin P.n)
    (κ : Fin P.n → Bool) (hc : ColCover P s κ) : P.n ≤ P.arcs.length := by
  have hnd : (P.arcs.map fun a => (a.1, a.2.1)).Nodup := hwf.2
  have hsub : (univ.image fun v : Fin P.n => ((v : ℕ), (s v : ℕ))) ⊆
      (P.arcs.map fun a => (a.1, a.2.1)).toFinset := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨v, _, rfl⟩ := hx
    rw [List.mem_toFinset, List.mem_map]
    obtain ⟨w, hw⟩ := hc.1 v
    exact ⟨(v, s v, w), hw, rfl⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (fun a b h => Fin.ext (congrArg Prod.fst h)),
    List.toFinset_card_of_nodup hnd, List.length_map] at hcard
  simpa using hcard

theorem rOf_mem (P : Digraph) (s : Fin P.n → Fin P.n) :
    rOf P s ∈ allLists (tZ P.n * tZ P.n) P.n := by
  rw [RGuessOf_mem_all]
  refine ⟨?_, ?_⟩
  · unfold rOf
    simp [rBList_length]
  · intro x hx
    unfold rOf at hx
    obtain ⟨b, _, rfl⟩ := List.mem_map.1 hx
    exact le_trans (Finset.card_filter_le _ _) (by simp)

theorem rOf_good (P : Digraph) (hwf : P.WellFormed) (s : Fin P.n → Fin P.n) (κ : Fin P.n → Bool)
    (hc : ColCover P s κ) : rGood P (rOf P s) := by
  refine ⟨colCover_arcs P hwf s κ hc, ?_⟩
  unfold RGuessOK
  refine ⟨?_, fun p hp => ⟨?_, ?_⟩⟩
  · unfold rOf
    simp [rBList_length]
  · have hz : 0 < tZ P.n := by omega
    have hrow : ∑ q ∈ range (tZ P.n), rgAt (tZ P.n) (rOf P s) p q =
        ∑ q ∈ range (tZ P.n), (univ.filter fun v : Fin P.n =>
          (v : ℕ) % tZ P.n = p ∧ (s v : ℕ) % tZ P.n = q).card :=
      Finset.sum_congr rfl fun q hq => RGuessOf_rgAt_rOf P s p q hp (Finset.mem_range.1 hq)
    rw [hrow, ← RGuessOf_grp P.n (tZ P.n) p,
      Finset.card_eq_sum_card_fiberwise (f := fun v : Fin P.n => (s v : ℕ) % tZ P.n)
        (s := univ.filter fun v : Fin P.n => (v : ℕ) % tZ P.n = p) (t := range (tZ P.n))
        (fun v _ => Finset.mem_coe.2 (Finset.mem_range.2 (Nat.mod_lt _ hz)))]
    refine Finset.sum_congr rfl fun q _ => ?_
    congr 1
    ext v
    simp [Finset.mem_filter]
  · have hz : 0 < tZ P.n := by omega
    have hcol : ∑ q ∈ range (tZ P.n), rgAt (tZ P.n) (rOf P s) q p =
        ∑ q ∈ range (tZ P.n), (univ.filter fun v : Fin P.n =>
          (v : ℕ) % tZ P.n = q ∧ (s v : ℕ) % tZ P.n = p).card :=
      Finset.sum_congr rfl fun q hq => RGuessOf_rgAt_rOf P s q p (Finset.mem_range.1 hq) hp
    rw [hcol, ← RGuessOf_grp P.n (tZ P.n) p,
      ← RGuessOf_col P.n (tZ P.n) p s hc.2.1,
      Finset.card_eq_sum_card_fiberwise (f := fun v : Fin P.n => (v : ℕ) % tZ P.n)
        (s := univ.filter fun v : Fin P.n => (s v : ℕ) % tZ P.n = p) (t := range (tZ P.n))
        (fun v _ => Finset.mem_coe.2 (Finset.mem_range.2 (Nat.mod_lt _ hz)))]
    refine Finset.sum_congr rfl fun q _ => ?_
    congr 1
    ext v
    simp [Finset.mem_filter, and_comm]

theorem rOf_of_match (P : Digraph) (hwf : P.WellFormed) (r : List ℕ)
    (hr : RGuessOK P.n (tZ P.n) r) (φ : ℕ → ℕ) (s : Fin P.n → Fin P.n) (κ : Fin P.n → Bool)
    (hc : ColCover P s κ) (hm : RMatch P r φ s κ) : r = rOf P s := by
  have hkey : ∀ p q, p < tZ P.n → q < tZ P.n →
      rgAt (tZ P.n) r p q = rgAt (tZ P.n) (rOf P s) p q := by
    intro p q hp hq
    have hb : (p, q) ∈ rBList (tZ P.n) := (rBList_mem _ _).2 ⟨hp, hq⟩
    obtain ⟨L, hL, hLc⟩ := hm (p, q) hb
    obtain ⟨hlen, hnd, _⟩ := rBSet_some P r φ (p, q) L hL
    rw [RGuessOf_rgAt_rOf P s p q hp hq, ← RGuessOf_card_cover P hwf s κ hc p q, ← hLc,
      List.toFinset_card_of_nodup hnd, hlen]
  have hlen : r.length = (rOf P s).length := by
    rw [hr.1]
    unfold rOf
    simp [rBList_length]
  apply List.ext_getElem hlen
  intro k h1 h2
  have hk : k < tZ P.n * tZ P.n := by
    have := h1
    rw [hr.1] at this
    exact this
  have hz : 0 < tZ P.n := Nat.pos_of_ne_zero (fun h0 => by simp [h0] at hk)
  have hp : k / tZ P.n < tZ P.n := (Nat.div_lt_iff_lt_mul hz).2 hk
  have hq : k % tZ P.n < tZ P.n := Nat.mod_lt _ hz
  have e1 : r[k] = rgAt (tZ P.n) r (k / tZ P.n) (k % tZ P.n) := by
    unfold rgAt
    rw [Nat.div_add_mod' k _, List.getD_eq_getElem _ _ h1]
  have e2 : (rOf P s)[k] = rgAt (tZ P.n) (rOf P s) (k / tZ P.n) (k % tZ P.n) := by
    unfold rgAt
    rw [Nat.div_add_mod' k _, List.getD_eq_getElem _ _ h2]
  rw [e1, e2]
  exact hkey _ _ hp hq

end RingCSP.TspRand
