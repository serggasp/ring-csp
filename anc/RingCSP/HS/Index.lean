module

public import RingCSP.HS.Basic

@[expose] public section

namespace RingCSPSpecHamSparse.ZDigraph

open Classical

variable {G : ZDigraph}

theorem m_le (hG : G.WellFormed) : G.m + G.n ≤ G.n * G.n := by
  obtain ⟨h1, h2⟩ := hG
  show G.arcs.length + G.n ≤ G.n * G.n
  have hcard := List.toFinset_card_of_nodup h2
  rw [List.length_map] at hcard
  have hsub : (G.arcs.map fun a => (a.1, a.2.1)).toFinset ⊆
      (Finset.range G.n ×ˢ Finset.range G.n).filter (fun p : ℕ × ℕ => ¬ p.1 = p.2) := by
    intro p hp
    rw [List.mem_toFinset, List.mem_map] at hp
    obtain ⟨a, ha, rfl⟩ := hp
    obtain ⟨hn1, hn2, hne⟩ := h1 a ha
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨hn1, hn2⟩, hne⟩
  have hA := Finset.card_le_card hsub
  rw [hcard] at hA
  have hdiag : (Finset.range G.n).image (fun i => (i, i)) ⊆
      (Finset.range G.n ×ˢ Finset.range G.n).filter (fun p : ℕ × ℕ => p.1 = p.2) := by
    intro p hp
    rw [Finset.mem_image] at hp
    obtain ⟨i, hi, rfl⟩ := hp
    simp [hi]
  have hB := Finset.card_le_card hdiag
  rw [Finset.card_image_of_injective _ (fun a b hab => by simpa using hab),
    Finset.card_range] at hB
  have hsum : ((Finset.range G.n ×ˢ Finset.range G.n).filter (fun p : ℕ × ℕ => p.1 = p.2)).card +
      ((Finset.range G.n ×ˢ Finset.range G.n).filter (fun p : ℕ × ℕ => ¬ p.1 = p.2)).card =
        G.n * G.n := by
    have := Finset.card_filter_add_card_filter_not (s := Finset.range G.n ×ˢ Finset.range G.n)
      (fun p : ℕ × ℕ => p.1 = p.2)
    rw [Finset.card_product, Finset.card_range] at this
    exact this
  omega

theorem A08_zip_sum (B : ℕ) : ∀ (L : List ℕ) (k : ℕ),
    ((L.zipIdx k).map fun p => p.1 * B ^ p.2).sum = B ^ k * Nat.ofDigits B L
  | [], k => by simp
  | a :: L, k => by
    rw [List.zipIdx_cons, List.map_cons, List.sum_cons, A08_zip_sum B L (k + 1),
      Nat.ofDigits_cons]
    ring

theorem A08_encZ_eq (G : ZDigraph) (r : ℕ) (Z : Finset ℕ) :
    G.encZ r Z = Nat.ofDigits (G.n * G.n)
      (Z.sort (· ≤ ·) ++ List.replicate (r - Z.card) (G.n * G.n - 1)) := by
  rw [ZDigraph.encZ, A08_zip_sum]
  simp

theorem A08_dig (G : ZDigraph) (hG : G.WellFormed) (h2 : 2 ≤ G.n) {r : ℕ} {Z : Finset ℕ}
    (hZ : G.IsZ r Z) :
    ∀ x ∈ Z.sort (· ≤ ·) ++ List.replicate (r - Z.card) (G.n * G.n - 1), x < G.n * G.n := by
  have hB := Nat.mul_le_mul h2 h2
  have hm := m_le hG
  intro x hx
  rw [List.mem_append] at hx
  rcases hx with hx | hx
  · have hx' := (Finset.mem_sort (· ≤ ·)).1 hx
    have := hZ.2 x hx'
    omega
  · rw [List.mem_replicate] at hx
    omega

theorem A08_filter (B : ℕ) (Z : Finset ℕ) (k : ℕ) (hlt : ∀ j ∈ Z, j < B - 1) :
    ((Z.sort (· ≤ ·) ++ List.replicate k (B - 1)).filter fun x => decide (x < B - 1)) =
      Z.sort (· ≤ ·) := by
  rw [List.filter_append]
  have h1 : (Z.sort (· ≤ ·)).filter (fun x => decide (x < B - 1)) = Z.sort (· ≤ ·) :=
    List.filter_eq_self.2 fun a ha => decide_eq_true (hlt a ((Finset.mem_sort (· ≤ ·)).1 ha))
  have h2 : (List.replicate k (B - 1)).filter (fun x => decide (x < B - 1)) = [] :=
    List.filter_eq_nil_iff.2 fun a ha => by
      rw [List.eq_of_mem_replicate ha]
      simp
  rw [h1, h2, List.append_nil]

theorem encZ_lt (hG : G.WellFormed) (h2 : 2 ≤ G.n) {r : ℕ} {Z : Finset ℕ} (hZ : G.IsZ r Z) :
    G.encZ r Z < (G.n * G.n) ^ r := by
  have hB := Nat.mul_le_mul h2 h2
  have hlen : (Z.sort (· ≤ ·) ++ List.replicate (r - Z.card) (G.n * G.n - 1)).length = r := by
    simp only [List.length_append, Finset.length_sort, List.length_replicate]
    have := hZ.1
    omega
  rw [A08_encZ_eq]
  have := Nat.ofDigits_lt_base_pow_length (b := G.n * G.n)
    (l := Z.sort (· ≤ ·) ++ List.replicate (r - Z.card) (G.n * G.n - 1))
    (by omega) (A08_dig G hG h2 hZ)
  rw [hlen] at this
  exact this

theorem encZ_inj (hG : G.WellFormed) (h2 : 2 ≤ G.n) {r : ℕ} {Z Z' : Finset ℕ}
    (hZ : G.IsZ r Z) (hZ' : G.IsZ r Z') (h : G.encZ r Z = G.encZ r Z') : Z = Z' := by
  have hB := Nat.mul_le_mul h2 h2
  have hm := m_le hG
  have hlen : ∀ W : Finset ℕ, G.IsZ r W →
      (W.sort (· ≤ ·) ++ List.replicate (r - W.card) (G.n * G.n - 1)).length = r := by
    intro W hW
    simp only [List.length_append, Finset.length_sort, List.length_replicate]
    have := hW.1
    omega
  have hEq := Nat.ofDigits_inj_of_len_eq (b := G.n * G.n) (by omega)
    ((hlen Z hZ).trans (hlen Z' hZ').symm) (A08_dig G hG h2 hZ) (A08_dig G hG h2 hZ')
    (by rw [← A08_encZ_eq, ← A08_encZ_eq]; exact h)
  have key : ∀ W : Finset ℕ, G.IsZ r W →
      ((W.sort (· ≤ ·) ++ List.replicate (r - W.card) (G.n * G.n - 1)).filter
        fun x => decide (x < G.n * G.n - 1)) = W.sort (· ≤ ·) := by
    intro W hW
    apply A08_filter
    intro j hj
    have := hW.2 j hj
    omega
  have h1 := key Z hZ
  have h1' := key Z' hZ'
  rw [hEq] at h1
  have hs : Z.sort (· ≤ ·) = Z'.sort (· ≤ ·) := h1.symm.trans h1'
  have ht := congrArg List.toFinset hs
  rw [Finset.sort_toFinset, Finset.sort_toFinset] at ht
  exact ht

end RingCSPSpecHamSparse.ZDigraph
