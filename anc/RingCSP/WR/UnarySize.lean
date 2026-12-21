module

public import RingCSP.WR.WRDefs

@[expose] public section

namespace RingCSP.WR

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecWRate Finset
open Groundwork Groundwork.Prog PaddedDescent.F VariableBound VariableBound.Net
open ClauseBound.ParityChecks (LD Vof)
open PaddedDescent.F.Mark (qv WfL occ)

variable (I : WRInst)

/-- The number of the new variables `y_{c,a}`: one per query with nonempty scope. -/
theorem WRM2_ys_len : (Unary.ys I).length =
    ∑ c, if (I.scope c).Nonempty then 2 ^ (I.scope c).card else 0 := by
  unfold Unary.ys
  rw [Finset.length_toList, Finset.card_filter, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : (I.scope c).Nonempty
  · simp [hc, Finset.sum_const, Finset.card_univ]
  · simp [hc]

theorem WRM2_totalWidth : I.totalWidth = ∑ c, (I.scope c).card := rfl

theorem n_le_nU : I.n ≤ Unary.nU I := by
  unfold Unary.nU
  omega

theorem nU_le (k : ℕ) (hW : I.WidthLE k) : Unary.nU I ≤ I.n + 2 ^ k * I.totalWidth := by
  unfold Unary.nU
  rw [WRM2_ys_len, WRM2_totalWidth, Finset.mul_sum]
  have : ∀ c ∈ (Finset.univ : Finset (Fin I.m)), (if (I.scope c).Nonempty then 2 ^ (I.scope c).card else 0)
      ≤ 2 ^ k * (I.scope c).card := by
    intro c _
    have hk := hW c
    split_ifs with hc
    · have hpos : 0 < (I.scope c).card := Finset.card_pos.mpr hc
      calc 2 ^ (I.scope c).card ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
        _ ≤ 2 ^ k * (I.scope c).card := Nat.le_mul_of_pos_right _ hpos
    · exact Nat.zero_le _
  have hs := Finset.sum_le_sum this
  omega

theorem size_le_nU (k : ℕ) (hk : 1 ≤ k) (hW : I.WidthLE k) : I.size ≤ k * Unary.nU I := by
  unfold WRInst.size Unary.nU
  rw [WRM2_ys_len, WRM2_totalWidth]
  have h1 : I.n ≤ k * I.n := Nat.le_mul_of_pos_left _ hk
  have h2 : ∑ c, (I.scope c).card ≤ ∑ c, (if (I.scope c).Nonempty then 2 ^ (I.scope c).card else 0) := by
    apply Finset.sum_le_sum
    intro c _
    split_ifs with hc
    · exact (Nat.lt_two_pow_self).le
    · simp [Finset.not_nonempty_iff_eq_empty.mp hc]
  have h3 : (∑ c, if (I.scope c).Nonempty then 2 ^ (I.scope c).card else 0)
      ≤ k * ∑ c, if (I.scope c).Nonempty then 2 ^ (I.scope c).card else 0 :=
    Nat.le_mul_of_pos_left _ hk
  rw [Nat.mul_add]
  omega

theorem WRM2_lits_len (q : I.Query) : (Unary.lits I q).length = (I.scope q.1).card := by
  unfold Unary.lits
  simp

theorem WRM2_lits_lt (q : I.Query) (l : ℕ × Bool) (hl : l ∈ Unary.lits I q) : l.1 < I.n := by
  unfold Unary.lits at hl
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hl
  exact x.1.isLt

theorem WRM2_yCl (Y : ℕ) (q : I.Query) (hne : (I.scope q.1).Nonempty) (C : List (ℕ × Bool))
    (hC : C ∈ Unary.yCl I Y q) : C ≠ [] ∧ C.length ≤ (I.scope q.1).card + 1 ∧
      ∀ l ∈ C, l.1 = Y ∨ l.1 < I.n := by
  have hpos : 0 < (I.scope q.1).card := Finset.card_pos.mpr hne
  unfold Unary.yCl at hC
  rw [List.mem_append] at hC
  rcases hC with hC | hC
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hC
    refine ⟨by simp, ?_, ?_⟩
    · simp only [List.length_cons, List.length_nil]
      omega
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with h | h
      · exact Or.inl (by simp [h])
      · exact Or.inr (by rw [h]; exact WRM2_lits_lt I q _ hl)
  · rw [List.mem_singleton] at hC
    subst hC
    refine ⟨by simp, ?_, ?_⟩
    · simp only [List.length_cons, WRM2_lits_len, List.length_map]
      omega
    · intro x hx
      rw [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact Or.inl rfl
      · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx
        exact Or.inr (WRM2_lits_lt I q l hl)

theorem wf_ψU (k : ℕ) (hk : 1 ≤ k) (hF : ∀ cl ∈ I.F, cl ≠ []) (hK : I.IsKCNF k)
    (hW : I.WidthLE k) : WfL (k + 1) (Unary.nU I) [Unary.ψU I] := by
  intro L hL C hC
  rw [List.mem_singleton] at hL
  subst hL
  unfold Unary.ψU at hC
  rw [List.mem_append] at hC
  rcases hC with hC | hC
  · obtain ⟨cl, hcl, rfl⟩ := List.mem_map.mp hC
    refine ⟨?_, ?_, ?_⟩
    · intro h
      apply hF cl hcl
      simpa using h
    · have := hK cl hcl
      simp only [List.length_map]
      omega
    · intro l hl
      obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hl
      have := n_le_nU I
      simp only
      have := l'.1.isLt
      omega
  · rw [List.mem_flatMap] at hC
    obtain ⟨⟨q, j⟩, hp, hC⟩ := hC
    have hmem := List.mem_zipIdx (x := q) (i := j) (xs := Unary.ys I) (k := 0) hp
    obtain ⟨_, hj, hx⟩ := hmem
    have hq : q ∈ Unary.ys I := by
      rw [hx]
      exact List.getElem_mem (by omega)
    have hne : (I.scope q.1).Nonempty := by
      unfold Unary.ys at hq
      rw [Finset.mem_toList, Finset.mem_filter] at hq
      exact hq.2
    obtain ⟨hC0, hClen, hCv⟩ := WRM2_yCl I (I.n + j) q hne C hC
    have hcard := hW q.1
    have hpos : 0 < (I.scope q.1).card := Finset.card_pos.mpr hne
    refine ⟨hC0, ?_, ?_⟩
    · omega
    · intro l hl
      rcases hCv l hl with h | h
      · unfold Unary.nU
        omega
      · have := n_le_nU I
        omega

end RingCSP.WR
