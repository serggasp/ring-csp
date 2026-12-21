module

public import RingCSP.Sparse3.HLDefs

@[expose] public section

namespace RingCSP.Sparse3

open Groundwork

theorem HMSize_len (c : ℕ) (l : List ℕ) (hl : l.Pairwise (· < ·)) (hc : ∀ v ∈ l, v < c) :
    l.length ≤ c := by
  have hnd : l.Nodup := hl.imp (fun h => ne_of_lt h)
  have h1 : l.toFinset ⊆ Finset.range c := by
    intro v hv
    rw [List.mem_toFinset] at hv
    exact Finset.mem_range.2 (hc v hv)
  have h2 := Finset.card_le_card h1
  rw [List.toFinset_card_of_nodup hnd, Finset.card_range] at h2
  exact h2

theorem HMSize_nat (x c : ℕ) (hx : x < c) : size x + 1 ≤ c + 2 := by
  rw [Groundwork.size_nat]
  have h1 : x.size ≤ c := Nat.size_le.2 (lt_trans hx Nat.lt_two_pow_self)
  omega

theorem HMSize_geom (c : ℕ) : ∀ n : ℕ, ∑ j ∈ Finset.range (n + 1), c ^ j ≤ (c + 1) ^ n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ (c + 1) n]
    have h1 : c ^ (n + 1) ≤ (c + 1) ^ n * c := by
      rw [pow_succ]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) n)
    nlinarith

theorem HMSize_count (c a : ℕ) (h : List (List ℕ)) (hn : h.Nodup)
    (he : ∀ e ∈ h, e.Pairwise (· < ·) ∧ e.length ≤ a ∧ ∀ v ∈ e, v < c) :
    h.length ≤ (c + 1) ^ a := by
  set T : Finset (Finset ℕ) :=
    (Finset.range (a + 1)).biUnion (fun j => Finset.powersetCard j (Finset.range c)) with hTdef
  have hsub : ∀ e ∈ h, e.toFinset ∈ T := by
    intro e he'
    obtain ⟨hp, hl, hv⟩ := he e he'
    rw [hTdef, Finset.mem_biUnion]
    refine ⟨e.length, Finset.mem_range.2 (by omega), ?_⟩
    rw [Finset.mem_powersetCard]
    refine ⟨?_, ?_⟩
    · intro v hv'
      rw [List.mem_toFinset] at hv'
      exact Finset.mem_range.2 (hv v hv')
    · exact List.toFinset_card_of_nodup (hp.imp (fun h => ne_of_lt h))
  have hmaps : Set.MapsTo (fun e : List ℕ => e.toFinset) (h.toFinset : Set (List ℕ))
      (T : Set (Finset ℕ)) := by
    intro e he'
    exact Finset.mem_coe.2 (hsub e (List.mem_toFinset.1 (Finset.mem_coe.1 he')))
  have hinj : Set.InjOn (fun e : List ℕ => e.toFinset) (h.toFinset : Set (List ℕ)) := by
    intro e1 h1 e2 h2 heq
    have m1 : e1 ∈ h := List.mem_toFinset.1 (Finset.mem_coe.1 h1)
    have m2 : e2 ∈ h := List.mem_toFinset.1 (Finset.mem_coe.1 h2)
    have p1 := (he e1 m1).1
    have p2 := (he e2 m2).1
    have heq' : e1.toFinset = e2.toFinset := heq
    have hperm : e1.Perm e2 := by
      rw [List.perm_ext_iff_of_nodup (p1.imp (fun h => ne_of_lt h))
        (p2.imp (fun h => ne_of_lt h))]
      intro x
      rw [← List.mem_toFinset, ← List.mem_toFinset, heq']
    exact List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 => (lt_asymm h1 h2).elim) p1 p2 hperm
  have hc := Finset.card_le_card_of_injOn (fun e : List ℕ => e.toFinset) hmaps hinj
  rw [List.toFinset_card_of_nodup hn] at hc
  have hT : T.card ≤ ∑ j ∈ Finset.range (a + 1), c.choose j := by
    refine Finset.card_biUnion_le.trans ?_
    apply Finset.sum_le_sum
    intro j _
    rw [Finset.card_powersetCard, Finset.card_range]
  have hch : ∑ j ∈ Finset.range (a + 1), c.choose j ≤ ∑ j ∈ Finset.range (a + 1), c ^ j :=
    Finset.sum_le_sum (fun j _ => Nat.choose_le_pow c j)
  have := HMSize_geom c a
  omega

theorem HMSize_set (c : ℕ) (l : List ℕ) (hl : l.Pairwise (· < ·)) (hc : ∀ v ∈ l, v < c) :
    size l ≤ (c + 2) ^ 2 := by
  rw [Groundwork.size_list]
  have hs : (l.map fun x => size x + 1).sum ≤ l.length * (c + 2) := by
    have := List.sum_le_length_nsmul (l.map fun x => size x + 1) (c + 2) (fun y hy => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      exact HMSize_nat x c (hc x hx))
    simpa [smul_eq_mul, List.length_map] using this
  have hlen := HMSize_len c l hl hc
  have h3 : l.length * (c + 2) ≤ c * (c + 2) := Nat.mul_le_mul_right _ hlen
  nlinarith

theorem HMSize_hyp (c a : ℕ) (h : List (List ℕ)) (hn : h.Nodup)
    (he : ∀ e ∈ h, e.Pairwise (· < ·) ∧ e.length ≤ a ∧ ∀ v ∈ e, v < c) :
    size h ≤ 2 * (c + 2) ^ (a + 3) := by
  rw [Groundwork.size_list]
  have hterm : ∀ e ∈ h, size e + 1 ≤ (c + 2) ^ 2 + 1 := fun e he' => by
    have := HMSize_set c e (he e he').1 (fun v hv => (he e he').2.2 v hv)
    exact Nat.add_le_add_right this 1
  have hs : (h.map fun e => size e + 1).sum ≤ h.length * ((c + 2) ^ 2 + 1) := by
    have := List.sum_le_length_nsmul (h.map fun e => size e + 1) ((c + 2) ^ 2 + 1) (fun y hy => by
      obtain ⟨e, he', rfl⟩ := List.mem_map.1 hy
      exact hterm e he')
    simpa [smul_eq_mul, List.length_map] using this
  have hcnt := HMSize_count c a h hn he
  have h4 : h.length * ((c + 2) ^ 2 + 1) ≤ (c + 1) ^ a * ((c + 2) ^ 2 + 1) :=
    Nat.mul_le_mul_right _ hcnt
  have h5 : (c + 1) ^ a ≤ (c + 2) ^ a := Nat.pow_le_pow_left (by omega) a
  have h6 : (c + 2) ^ a * ((c + 2) ^ 2 + 1) ≤ (c + 2) ^ a * (2 * (c + 2) ^ 2) :=
    Nat.mul_le_mul_left _ (by nlinarith [Nat.one_le_pow 2 (c + 2) (by omega)])
  have h7 : (c + 1) ^ a * ((c + 2) ^ 2 + 1) ≤ (c + 2) ^ a * (2 * (c + 2) ^ 2) :=
    le_trans (Nat.mul_le_mul_right _ h5) h6
  have hXB : 0 < (c + 2) ^ a * (c + 2) ^ 2 := by positivity
  have hB : 2 ≤ c + 2 := by omega
  have key : 2 * ((c + 2) ^ a * (c + 2) ^ 2) + 1 ≤ 2 * (c + 2) ^ (a + 3) := by
    rw [pow_add]
    have h8 := Nat.mul_le_mul_left ((c + 2) ^ a * (c + 2) ^ 2) hB
    nlinarith
  nlinarith

end RingCSP.Sparse3
