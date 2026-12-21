module

public import RingCSP.HSM.Bridge

@[expose] public section

namespace RingCSP.HSM

open RingCSPSpecHamSparse RingCSPSpecUniform Groundwork

private lemma B04_sumC (f : ℕ → ℤ) (N : List ℕ) :
    ((N.map fun j => (f j).toNat).sum : ℤ) - ((N.map fun j => (-f j).toNat).sum : ℤ)
      = (N.map f).sum := by
  induction N with
  | nil => simp
  | cons j N ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add]
    linarith [Int.toNat_sub_toNat_neg (f j)]

theorem cost_eq (G : ZDigraph) (r : ℕ) {N : List ℕ} (hN : N.Nodup) :
    G.cost N.toFinset = (posC (hsI G r) N : ℤ) - negC (hsI G r) N := by
  unfold ZDigraph.cost posC negC
  rw [List.sum_toFinset G.cst hN]
  exact (B04_sumC G.cst N).symm

private lemma B04_sort (L : List ℕ) (hL : L.Nodup) :
    L.toFinset.sort (· ≤ ·) = L.insertionSort (· ≤ ·) := by
  refine List.Perm.eq_of_pairwise' (r := fun a b : ℕ => a ≤ b) ?_ ?_ ?_
  · exact Finset.pairwise_sort _ _
  · exact List.pairwise_insertionSort _ _
  · exact ((Finset.sort_perm_toList _ _).trans (List.toFinset_toList hL)).trans
      (List.perm_insertionSort _ _).symm

private lemma B04_hlen (G : ZDigraph) (r : ℕ) (N : List ℕ) :
    (headListL (hsI G r) N).length = N.length := by
  unfold headListL
  rw [List.length_map, List.length_insertionSort, List.length_map]

private lemma B04_card (G : ZDigraph) (r : ℕ) (N : List ℕ) (hX : (N.map G.tl).Nodup) :
    (G.tails N.toFinset).card = N.length := by
  have hX2 : (N.map (tlI (hsI G r))).Nodup := hX
  rw [tails_toFinset G r N, List.toFinset_card_of_nodup hX2, List.length_map]

theorem headListL_eq (G : ZDigraph) (r : ℕ) {N : List ℕ}
    (hinj : Set.InjOn G.tl (N.toFinset : Set ℕ)) (hX : (N.map G.tl).Nodup) :
    headListL (hsI G r) N = G.headList N.toFinset := by
  have hs : (G.tails N.toFinset).sort (· ≤ ·)
      = (N.map (tlI (hsI G r))).insertionSort (· ≤ ·) := by
    rw [tails_toFinset G r N]
    exact B04_sort _ hX
  unfold headListL ZDigraph.headList
  rw [hs]
  congr 1
  funext x
  exact headOfL_eq G r hinj x

private lemma B04_lex : ∀ a b : List ℕ, a.length = b.length →
    (lexLtB a b = true ↔ List.Lex (· < ·) a b) := by
  intro a
  induction a with
  | nil =>
    intro b h
    cases b with
    | nil =>
      constructor
      · intro h'; simp [lexLtB] at h'
      · intro h'; cases h'
    | cons y b => simp at h
  | cons x a ih =>
    intro b h
    cases b with
    | nil => simp at h
    | cons y b =>
      have hl : a.length = b.length := by simpa using h
      by_cases hxy : x = y
      · subst hxy
        have e : lexLtB (x :: a) (x :: b) = lexLtB a b := by
          simp [lexLtB]
        rw [e, ih b hl]
        constructor
        · intro h'
          exact List.Lex.cons h'
        · intro h'
          cases h' with
          | cons h'' => exact h''
          | rel h'' => exact absurd h'' (lt_irrefl _)
      · have e : lexLtB (x :: a) (y :: b) = decide (x < y) := by
          simp [lexLtB, hxy]
        rw [e]
        constructor
        · intro h'
          exact List.Lex.rel (by simpa using h')
        · intro h'
          cases h' with
          | cons h'' => exact absurd rfl hxy
          | rel h'' => simpa using h''

theorem lexLtB_iff {a b : List ℕ} (h : a.length = b.length) :
    lexLtB a b = true ↔ List.Lex (· < ·) a b :=
  B04_lex a b h

theorem precB_iff (G : ZDigraph) (r : ℕ) {N' N : List ℕ} (hN' : N'.Nodup) (hN : N.Nodup)
    (hi' : Set.InjOn G.tl (N'.toFinset : Set ℕ)) (hi : Set.InjOn G.tl (N.toFinset : Set ℕ))
    (hX' : (N'.map G.tl).Nodup) (hX : (N.map G.tl).Nodup)
    (ht : G.tails N'.toFinset = G.tails N.toFinset) :
    precB (hsI G r) N' N = true ↔ G.Prec N'.toFinset N.toFinset := by
  have hlen : N'.length = N.length := by
    rw [← B04_card G r N' hX', ← B04_card G r N hX, ht]
  have hlenH : (headListL (hsI G r) N').length = (headListL (hsI G r) N).length := by
    rw [B04_hlen, B04_hlen, hlen]
  have hc' := cost_eq G r hN'
  have hc := cost_eq G r hN
  unfold precB ZDigraph.Prec
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  rw [lexLtB_iff hlenH, headListL_eq G r hi' hX', headListL_eq G r hi hX, hc', hc]
  constructor
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl (by omega)
    · exact Or.inr ⟨by omega, h2⟩
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl (by omega)
    · exact Or.inr ⟨by omega, h2⟩

end RingCSP.HSM
