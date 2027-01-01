module

public import RingCSP.HSM.Defs
public import RingCSP.HS.Basic
public import RingCSP.Cont.SCEta

@[expose] public section

namespace RingCSP.HSM

open RingCSPSpecHamSparse RingCSPSpecUniform Groundwork

theorem hRc_hsI (G : ZDigraph) {r : ℕ} (h : r ≤ G.m) : hRc (hsI G r) = r := by
  show min r G.m = r
  exact min_eq_left h

theorem tails_toFinset (G : ZDigraph) (r : ℕ) (N : List ℕ) :
    G.tails N.toFinset = (N.map (tlI (hsI G r))).toFinset := by
  show G.tails N.toFinset = (N.map G.tl).toFinset
  ext x
  simp [ZDigraph.tails]

theorem heads_toFinset (G : ZDigraph) (r : ℕ) (N : List ℕ) :
    G.heads N.toFinset = (N.map (hdI (hsI G r))).toFinset := by
  show G.heads N.toFinset = (N.map G.hd).toFinset
  ext x
  simp [ZDigraph.heads]

theorem headOfL_eq (G : ZDigraph) (r : ℕ) {N : List ℕ}
    (hinj : Set.InjOn G.tl (N.toFinset : Set ℕ)) (x : ℕ) :
    headOfL (hsI G r) N x = G.headOf N.toFinset x := by
  show ((N.find? fun j => G.tl j == x).map G.hd).getD 0 = G.headOf N.toFinset x
  unfold ZDigraph.headOf
  by_cases h : ∃ j ∈ N.toFinset, G.tl j = x
  · rw [dite_eq_left_of_eq_true (eq_true h)]
    obtain ⟨hj0, hx0⟩ := h.choose_spec
    cases hf : N.find? (fun j => G.tl j == x) with
    | none =>
      rw [List.find?_eq_none] at hf
      exact absurd (beq_iff_eq.mpr hx0) (hf _ (List.mem_toFinset.mp hj0))
    | some j1 =>
      have hm : j1 ∈ N := List.mem_of_find?_eq_some hf
      have hp := List.find?_some hf
      have hx1 : G.tl j1 = x := by simpa using hp
      have hj1 : j1 = h.choose :=
        hinj (List.mem_toFinset.mpr hm) hj0 (hx1.trans hx0.symm)
      simp [hj1]
  · rw [dite_eq_right_of_eq_false (eq_false h)]
    have hnone : N.find? (fun j => G.tl j == x) = none := by
      rw [List.find?_eq_none]
      intro j hj hp
      exact h ⟨j, List.mem_toFinset.mpr hj, beq_iff_eq.mp hp⟩
    rw [hnone]
    simp

theorem nodupB_iff (l : List ℕ) : nodupB l = true ↔ l.Nodup := by
  simp [nodupB, List.dedup_eq_self]

theorem connB_iff (G : ZDigraph) (r : ℕ) {N : List ℕ} (hN : N.Nodup) :
    connB (hsI G r) N = true ↔
      Set.InjOn G.tl (N.toFinset : Set ℕ) ∧ Set.InjOn G.hd (N.toFinset : Set ℕ) := by
  have key : ∀ f : ℕ → ℕ, (N.map f).Nodup ↔ Set.InjOn f (N.toFinset : Set ℕ) := by
    intro f
    rw [List.nodup_map_iff_inj_on hN]
    simp only [Set.InjOn, Finset.mem_coe, List.mem_toFinset]
  unfold connB
  rw [Bool.and_eq_true, nodupB_iff, nodupB_iff]
  show (N.map G.tl).Nodup ∧ (N.map G.hd).Nodup ↔ _
  rw [key, key]

theorem candN_spec (G : ZDigraph) (r : ℕ) {c : ℕ} (hc : c < mC (hsI G r)) :
    (candN (hsI G r) c).length = hRc (hsI G r) ∧ (candN (hsI G r) c).Nodup ∧
      ∀ j ∈ candN (hsI G r) c, j < G.m := by
  have hc' : c < Nat.choose G.m (min r G.m) := hc
  obtain ⟨h1, h2, h3⟩ := RingCSP.Cont.SC.unrankSub_spec G.m (min r G.m) c hc'
  exact ⟨h1, List.Pairwise.imp (fun h => ne_of_gt h) h2, h3⟩

theorem candN_bij (G : ZDigraph) (r : ℕ) :
    Set.BijOn (fun c => (candN (hsI G r) c).toFinset) (Set.Iio (mC (hsI G r)))
      ((Finset.range G.m).powersetCard (hRc (hsI G r)) : Set (Finset ℕ)) :=
  RingCSP.Cont.SC.unrankSub_bijOn G.m (min r G.m)

theorem isConn_iff (G : ZDigraph) {r : ℕ} {N : List ℕ} (hN : N.Nodup) (hlen : N.length = r)
    (hlt : ∀ j ∈ N, j < G.m) :
    G.IsConn r N.toFinset ↔ connB (hsI G r) N = true := by
  rw [connB_iff G r hN]
  unfold ZDigraph.IsConn
  have hcard : N.toFinset.card = r := by
    rw [List.toFinset_card_of_nodup hN, hlen]
  constructor
  · rintro ⟨_, _, h1, h2⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨hcard, ?_, h1, h2⟩
    intro j hj
    exact hlt j (List.mem_toFinset.mp hj)

theorem candOK_iff (G : ZDigraph) {r : ℕ} (Z : List ℕ) {N : List ℕ} (hN : N.Nodup)
    (hlen : N.length = r) (hlt : ∀ j ∈ N, j < G.m) :
    candOK (hsI G r) Z N = true ↔ G.IsConn r N.toFinset ∧ Z.toFinset ⊆ N.toFinset := by
  rw [isConn_iff G hN hlen hlt]
  unfold candOK
  rw [Bool.and_eq_true]
  have hall : (Z.all fun z => N.contains z) = true ↔ Z.toFinset ⊆ N.toFinset := by
    simp [Finset.subset_iff, List.all_eq_true]
  rw [hall]

theorem sameB_iff (G : ZDigraph) (r : ℕ) (N' N : List ℕ) :
    sameB (hsI G r) N' N = true ↔
      G.tails N'.toFinset = G.tails N.toFinset ∧ G.heads N'.toFinset = G.heads N.toFinset := by
  have key : ∀ l1 l2 : List ℕ, subB l1 l2 = true ↔ l1.toFinset ⊆ l2.toFinset := by
    intro l1 l2
    simp [subB, Finset.subset_iff, List.all_eq_true]
  rw [tails_toFinset G r N', tails_toFinset G r N, heads_toFinset G r N', heads_toFinset G r N]
  unfold sameB
  simp only [Bool.and_eq_true, key]
  rw [Finset.Subset.antisymm_iff, Finset.Subset.antisymm_iff]
  tauto

end RingCSP.HSM
