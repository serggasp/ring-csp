module

public import RingCSP.OS.Abs

@[expose] public section

namespace RingCSP.OS

open RingCSPSpecOaiSparsify

theorem Leaf_geo_eq (k M : ℕ) : geo k M = ∑ i ∈ Finset.range k, M ^ i := by
  induction k with
  | zero => simp [geo]
  | succ k ih => rw [geo, ih, Finset.sum_range_succ]

/-- Width `c ≥ 1` clauses through `l`: at most `M ^ (c - 1)` of them. -/
theorem Leaf_width {M : ℕ} {F : Fm} (hL : ∀ c H, ¬ Viol M F c H)
    (l : Lit) (c : ℕ) (hc : 1 ≤ c) :
    (F.filter fun C => C.card = c ∧ l ∈ C).card ≤ M ^ (c - 1) := by
  rcases Nat.lt_or_ge c 2 with h2 | h2
  · have hc1 : c = 1 := by omega
    subst hc1
    rw [show (1 : ℕ) - 1 = 0 from rfl, pow_zero]
    apply Finset.card_le_one.mpr
    intro C hC D hD
    simp only [Finset.mem_filter] at hC hD
    obtain ⟨-, hC1, hlC⟩ := hC
    obtain ⟨-, hD1, hlD⟩ := hD
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hC1
    obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp hD1
    have h1 := Finset.mem_singleton.mp hlC
    have h2' := Finset.mem_singleton.mp hlD
    subst h1
    subst h2'
    rfl
  · have hdeg : deg F c ({l} : FCl) = (F.filter fun C => C.card = c ∧ l ∈ C).card := by
      unfold deg
      apply congrArg Finset.card
      apply Finset.filter_congr
      intro C _
      rw [Finset.singleton_subset_iff]
    by_cases h0 : (F.filter fun C => C.card = c ∧ l ∈ C).card = 0
    · rw [h0]; exact Nat.zero_le _
    · have hnot : ¬ (({l} : FCl).Nonempty ∧ ({l} : FCl).card < c ∧ 0 < deg F c {l} ∧
          M ^ (c - ({l} : FCl).card) ≤ deg F c {l}) := hL c {l}
      have hne : ({l} : FCl).Nonempty := Finset.singleton_nonempty l
      have hcard : ({l} : FCl).card = 1 := Finset.card_singleton l
      have hpos : 0 < deg F c {l} := by
        rw [hdeg]; exact Nat.pos_of_ne_zero h0
      have hlt : deg F c {l} < M ^ (c - ({l} : FCl).card) := by
        by_contra hge
        push_neg at hge
        exact hnot ⟨hne, by rw [hcard]; omega, hpos, hge⟩
      rw [hdeg, hcard] at hlt
      exact hlt.le

/-- Clauses through one literal `l`: at most `geo k M` of them. -/
theorem Leaf_lit {M n k : ℕ} {F : Fm} (hM : 1 ≤ M) (hG : Good n k F)
    (hL : ∀ c H, ¬ Viol M F c H) (l : Lit) :
    (F.filter fun C => l ∈ C).card ≤ geo k M := by
  have hH : ∀ C ∈ F.filter (fun C => l ∈ C), (fun C : FCl => C.card - 1) C ∈ Finset.range k := by
    intro C hC
    rw [Finset.mem_filter] at hC
    obtain ⟨hCF, hlC⟩ := hC
    have hpos : 0 < C.card := Finset.card_pos.mpr ⟨l, hlC⟩
    have hle := hG.2.2.2 C hCF
    rw [Finset.mem_range]
    show C.card - 1 < k
    omega
  rw [Leaf_geo_eq, Finset.card_eq_sum_card_fiberwise hH]
  apply Finset.sum_le_sum
  intro i hi
  have hi' : i < k := Finset.mem_range.mp hi
  show ((F.filter fun C => l ∈ C).filter fun C => C.card - 1 = i).card ≤ M ^ i
  calc ((F.filter fun C => l ∈ C).filter fun C => C.card - 1 = i).card
      ≤ (F.filter fun C => C.card = i + 1 ∧ l ∈ C).card := by
        apply Finset.card_le_card
        intro C hC
        simp only [Finset.mem_filter] at hC ⊢
        obtain ⟨⟨hCF, hlC⟩, hi2⟩ := hC
        have hpos : 0 < C.card := Finset.card_pos.mpr ⟨l, hlC⟩
        exact ⟨hCF, by omega, hlC⟩
    _ ≤ M ^ (i + 1 - 1) := Leaf_width hL l (i + 1) (by omega)
    _ = M ^ i := by rw [Nat.add_sub_cancel]

theorem occ_leaf {M n k : ℕ} {F : Fm} (hM : 1 ≤ M) (hG : Good n k F)
    (hL : ∀ c H, ¬ Viol M F c H) (v : ℕ) :
    (F.filter fun C => ∃ l ∈ C, l.1 = v).card ≤ 2 * geo k M := by
  have hsub : (F.filter fun C => ∃ l ∈ C, l.1 = v) ⊆
      (F.filter fun C => ((v, true) : Lit) ∈ C) ∪ (F.filter fun C => ((v, false) : Lit) ∈ C) := by
    intro C hC
    simp only [Finset.mem_filter] at hC
    obtain ⟨hCF, ⟨a, b⟩, hlC, hlv⟩ := hC
    have hav : a = v := hlv
    subst hav
    simp only [Finset.mem_union, Finset.mem_filter]
    cases b
    · exact Or.inr ⟨hCF, hlC⟩
    · exact Or.inl ⟨hCF, hlC⟩
  calc (F.filter fun C => ∃ l ∈ C, l.1 = v).card
      ≤ ((F.filter fun C => ((v, true) : Lit) ∈ C) ∪ (F.filter fun C => ((v, false) : Lit) ∈ C)).card :=
        Finset.card_le_card hsub
    _ ≤ (F.filter fun C => ((v, true) : Lit) ∈ C).card
          + (F.filter fun C => ((v, false) : Lit) ∈ C).card := Finset.card_union_le _ _
    _ ≤ geo k M + geo k M :=
        Nat.add_le_add (Leaf_lit hM hG hL _) (Leaf_lit hM hG hL _)
    _ = 2 * geo k M := by ring

end RingCSP.OS
