module

public import RingCSP.Cont.PRep
public import RingCSP.Cont.PFreq
public import RingCSP.Cont.PPrime

@[expose] public section

namespace RingCSP.Cont.Pack

open Finset

private theorem lt_fresh {m : ℕ} {A : ℕ → Finset ℕ} {i a : ℕ} (hi : i < m) (ha : a ∈ A i) :
    a < fresh m A := by
  unfold fresh
  have : a ≤ ((range m).biUnion A).sup id :=
    Finset.le_sup (f := id) (mem_biUnion.2 ⟨i, mem_range.2 hi, ha⟩)
  omega

private theorem padA_card {d m : ℕ} {A : ℕ → Finset ℕ} {i : ℕ} (hi : i < m) (hA : (A i).card ≤ d) :
    (padA d m A i).card = d := by
  unfold padA
  rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective]
  · simp; omega
  · intro x y h; simpa using h
  · rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.1 hx'
    have := lt_fresh hi hx
    omega

private theorem padA_lt {d m : ℕ} {A : ℕ → Finset ℕ} {i a : ℕ} (hi : i < m)
    (ha : a ∈ padA d m A i) : a < padBound d m A := by
  unfold padA at ha
  unfold padBound
  rcases Finset.mem_union.1 ha with h | h
  · have := lt_fresh hi h; omega
  · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 h
    have ht' := Finset.mem_range.1 ht
    have : d * (i + 1) ≤ d * m := Nat.mul_le_mul_left d hi
    rw [Nat.mul_succ] at this
    omega

private theorem padA_disj {d m : ℕ} {A : ℕ → Finset ℕ} {i i' : ℕ} (hi : i < m) (hi' : i' < m)
    (hne : i ≠ i') (hd : Disjoint (A i) (A i')) : Disjoint (padA d m A i) (padA d m A i') := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  unfold padA at hx hx'
  rcases Finset.mem_union.1 hx with h | h <;> rcases Finset.mem_union.1 hx' with h' | h'
  · exact Finset.disjoint_left.1 hd h h'
  · obtain ⟨t, _, rfl⟩ := Finset.mem_image.1 h'
    have := lt_fresh hi h; omega
  · obtain ⟨t, _, rfl⟩ := Finset.mem_image.1 h
    have := lt_fresh hi' h'; omega
  · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 h
    obtain ⟨t', ht', e⟩ := Finset.mem_image.1 h'
    have ht1 := Finset.mem_range.1 ht
    have ht2 := Finset.mem_range.1 ht'
    have e' : d * i + t = d * i' + t' := by omega
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have : d * (i + 1) ≤ d * i' := Nat.mul_le_mul_left d hlt
      rw [Nat.mul_succ] at this
      omega
    · have : d * (i' + 1) ≤ d * i := Nat.mul_le_mul_left d hlt
      rw [Nat.mul_succ] at this
      omega

private theorem isPack_pad_iff {d m : ℕ} {A : ℕ → Finset ℕ}
    {j : ℕ} {Q : Finset ℕ} : IsPack m (padA d m A) j Q ↔ IsPack m A j Q := by
  unfold IsPack
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, ?_⟩
    intro x hx y hy hxy
    exact Disjoint.mono Finset.subset_union_left Finset.subset_union_left (h3 hx hy hxy)
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, ?_⟩
    intro x hx y hy hxy
    exact padA_disj (mem_range.1 (h1 hx)) (mem_range.1 (h1 hy)) hxy (h3 hx hy hxy)

private theorem isPref_pad {d m : ℕ} {A : ℕ → Finset ℕ}
    {w : ℕ → ℕ} {j : ℕ} {S : Finset ℕ} :
    IsPreferred m (padA d m A) w j S ↔ IsPreferred m A w j S := by
  unfold IsPreferred
  simp only [isPack_pad_iff]

theorem choose_le_three (n s c : ℕ) (hs : 1 ≤ s) (hn : n ≤ s * c) :
    n.choose s ≤ (3 * c) ^ s := by
  have h1 : (n.choose s : ℝ) ≤ (n : ℝ) ^ s / (s.factorial : ℝ) := Nat.choose_le_pow_div s n
  have h2 : (s : ℝ) ^ s / (s.factorial : ℝ) ≤ Real.exp s :=
    Real.pow_div_factorial_le_exp (s : ℝ) (Nat.cast_nonneg _) s
  have hf : (0 : ℝ) < s.factorial := by exact_mod_cast Nat.factorial_pos s
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have h3 : Real.exp s ≤ 3 ^ s := by
    have : Real.exp (s : ℝ) = Real.exp 1 ^ s := by rw [← Real.exp_nat_mul]; simp
    rw [this]
    have := Real.exp_one_lt_d9
    gcongr
    linarith
  have h4 : (n : ℝ) ≤ s * c := by exact_mod_cast hn
  have h5 : (n : ℝ) ^ s ≤ (s : ℝ) ^ s * (c : ℝ) ^ s := by
    rw [← mul_pow]; gcongr
  have h6 : (s : ℝ) ^ s ≤ 3 ^ s * s.factorial := by
    rw [div_le_iff₀ hf] at h2
    calc (s : ℝ) ^ s ≤ Real.exp s * s.factorial := h2
      _ ≤ 3 ^ s * s.factorial := by gcongr
  have h7 : (n.choose s : ℝ) * s.factorial ≤ (n : ℝ) ^ s := by
    rw [le_div_iff₀ hf] at h1; exact h1
  have h8 : (n.choose s : ℝ) * (s : ℝ) ^ s ≤ (3 * c : ℝ) ^ s * (s : ℝ) ^ s := by
    calc (n.choose s : ℝ) * (s : ℝ) ^ s ≤ (n.choose s : ℝ) * (3 ^ s * s.factorial) := by gcongr
      _ = 3 ^ s * ((n.choose s : ℝ) * s.factorial) := by ring
      _ ≤ 3 ^ s * (n : ℝ) ^ s := by gcongr
      _ ≤ 3 ^ s * ((s : ℝ) ^ s * (c : ℝ) ^ s) := by gcongr
      _ = (3 * c : ℝ) ^ s * (s : ℝ) ^ s := by rw [mul_pow]; ring
  have h9 : (n.choose s : ℝ) ≤ (3 * c : ℝ) ^ s :=
    le_of_mul_le_mul_right h8 (by positivity)
  exact_mod_cast h9

private theorem ceil_ge (j r : ℕ) (hr : 1 ≤ r) : j ≤ r * ((j + r - 1) / r) := by
  have := Nat.lt_mul_div_succ (j + r - 1) (show 0 < r by omega)
  rw [Nat.mul_succ] at this
  omega

private theorem ceil_le (j b r : ℕ) (hb : 2 ≤ b) (hr : r = j / b) (hr1 : 1 ≤ r) :
    (j + r - 1) / r ≤ 2 * b := by
  have h := Nat.lt_mul_div_succ j (show 0 < b by omega)
  rw [← hr, Nat.mul_succ] at h
  have : (j + r - 1) / r < 2 * b + 1 := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    have h2 : b ≤ b * r := Nat.le_mul_of_pos_right b hr1
    have h3 : (2 * b + 1) * r = 2 * (b * r) + r := by ring
    omega
  omega

private theorem levels_facts (d b j m : ℕ) (A : ℕ → Finset ℕ) (w : ℕ → ℕ) (hd : 1 ≤ d)
    (hbj : 2 ≤ b) (hA : ∀ i < m, (A i).card ≤ d) (hbj' : b ≤ j) :
    (∀ Q ∈ levels (pkPrime d m A) d j m (padA d m A) w (j / b), Q.card = j / b) ∧
    (levels (pkPrime d m A) d j m (padA d m A) w (j / b)).length ≤
      (d * j).choose (d * (j / b)) := by
  have hcard : ∀ i < m, (padA d m A i).card = d := fun i hi => padA_card hi (hA i hi)
  have hP : (pkPrime d m A).Prime := primeAbove_prime _
  refine ⟨fun Q hQ => (levels_isPack _ _ _ _ _ _ _ Q hQ).2.1, ?_⟩
  exact levels_length _ _ _ _ _ _ hP hcard _ (Nat.div_le_self _ _)

theorem sparsify_covers (d b j m : ℕ) (A : ℕ → Finset ℕ) (w : ℕ → ℕ) (hd : 1 ≤ d) (hb : 2 ≤ b)
    (hbj : b ≤ j) (hA : ∀ i < m, (A i).card ≤ d) (S : Finset ℕ) (hS : IsPreferred m A w j S) :
    ∃ F ∈ sparsify d b j m A w, S ⊆ F := by
  have hcard : ∀ i < m, (padA d m A i).card = d := fun i hi => padA_card hi (hA i hi)
  have hP : (pkPrime d m A).Prime := primeAbove_prime _
  have hAP : ∀ i < m, ∀ a ∈ padA d m A i, a < pkPrime d m A := fun i hi a ha =>
    lt_trans (padA_lt hi ha) (lt_primeAbove _)
  have hS' : IsPreferred m (padA d m A) w j S := isPref_pad.2 hS
  obtain ⟨hL, hlen⟩ := levels_facts d b j m A w hd hb hA hbj
  have hr : 1 ≤ j / b := Nat.div_pos hbj (by omega)
  have hLD : (levels (pkPrime d m A) d j m (padA d m A) w (j / b)).length ≤
      dPar d j b ^ (j / b) := by
    refine hlen.trans ?_
    have := choose_le_three (d * j) (d * (j / b)) ((j + j / b - 1) / (j / b))
      (Nat.mul_pos hd hr) (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (ceil_ge j _ hr))
    unfold dPar
    rw [← pow_mul]
    exact this
  unfold sparsify
  refine freqOut_covers m _ (j / b) _ hr hL hLD S hS.1.1 ?_ ?_
  · rw [hS.1.2.1]; exact Nat.div_le_self _ _
  · intro Q hQ hQc
    exact levels_contains _ _ _ _ _ _ hP hd hcard hAP S hS' _ (Nat.div_le_self _ _) Q hQ hQc

theorem sparsify_card (d b j m : ℕ) (A : ℕ → Finset ℕ) (w : ℕ → ℕ) (hd : 1 ≤ d) (hb : 2 ≤ b)
    (hbj : b ≤ j) (hA : ∀ i < m, (A i).card ≤ d) :
    ∀ F ∈ sparsify d b j m A w, F.card ≤ 6 ^ d * j * b ^ (d - 1) := by
  intro F hF
  obtain ⟨hL, -⟩ := levels_facts d b j m A w hd hb hA hbj
  have hr : 1 ≤ j / b := Nat.div_pos hbj (by omega)
  have h1 := freqOut_card m (dPar d j b) (j / b) _ hL F hF
  refine h1.trans ?_
  have hc := ceil_le j b (j / b) hb rfl hr
  have hD : dPar d j b ≤ 6 ^ d * b ^ d := by
    unfold dPar
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by omega) d
  have hrb : j / b * b ≤ j := Nat.div_mul_le_self j b
  have hbd : b ^ d = b * b ^ (d - 1) := by
    rw [← pow_succ']; congr 1; omega
  calc j / b * dPar d j b ≤ j / b * (6 ^ d * (b * b ^ (d - 1))) := by
        rw [← hbd]; exact Nat.mul_le_mul_left _ hD
    _ = 6 ^ d * ((j / b * b)) * b ^ (d - 1) := by ring
    _ ≤ 6 ^ d * j * b ^ (d - 1) := by gcongr

theorem sparsify_sub (d b j m : ℕ) (A : ℕ → Finset ℕ) (w : ℕ → ℕ) :
    ∀ F ∈ sparsify d b j m A w, F ⊆ range m := fun F hF => freqOut_sub _ _ _ F hF

theorem sparsify_length (d b j m : ℕ) (A : ℕ → Finset ℕ) (w : ℕ → ℕ) (hd : 1 ≤ d) (hb : 2 ≤ b)
    (hbj : b ≤ j) (hA : ∀ i < m, (A i).card ≤ d) :
    (sparsify d b j m A w).length ≤ 2 ^ (j / b) * (d * j).choose (d * (j / b)) := by
  obtain ⟨hL, hlen⟩ := levels_facts d b j m A w hd hb hA hbj
  exact (freqOut_length m _ (j / b) _ hL).trans (Nat.mul_le_mul_left _ hlen)

theorem localPacking_spec (d j m : ℕ) (A : ℕ → Finset ℕ) (w : ℕ → ℕ) (hd : 1 ≤ d)
    (hA : ∀ i < m, (A i).card ≤ d) :
    (∀ S ∈ localPacking d j m A w, IsPreferred m A w j S) ∧
      ((∃ S, IsPack m A j S) → localPacking d j m A w ≠ []) := by
  have hcard : ∀ i < m, (padA d m A i).card = d := fun i hi => padA_card hi (hA i hi)
  have hP : (pkPrime d m A).Prime := primeAbove_prime _
  have hAP : ∀ i < m, ∀ a ∈ padA d m A i, a < pkPrime d m A := fun i hi a ha =>
    lt_trans (padA_lt hi ha) (lt_primeAbove _)
  have hlen := levels_length (pkPrime d m A) d j m (padA d m A) w hP hcard j le_rfl
  rw [Nat.choose_self] at hlen
  have key : ∀ S0, IsPreferred m A w j S0 → ∀ S ∈ localPacking d j m A w, S = S0 := by
    intro S0 hS0 S hS
    have h0 : S0 ∈ localPacking d j m A w :=
      levels_contains _ _ _ _ _ _ hP hd hcard hAP S0 (isPref_pad.2 hS0) j le_rfl S0 le_rfl
        hS0.1.2.1
    unfold localPacking at hS h0
    generalize levels (pkPrime d m A) d j m (padA d m A) w j = L at hS h0 hlen
    match L, hlen, hS, h0 with
    | [_], _, hS, h0 => simp at hS h0; rw [hS, h0]
    | [], _, hS, _ => simp at hS
  constructor
  · intro S hS
    have hpack : IsPack m A j S := isPack_pad_iff.1 (levels_isPack _ _ _ _ _ _ _ S hS)
    obtain ⟨S0, hS0⟩ := exists_preferred m A w j ⟨S, hpack⟩
    rw [key S0 hS0 S hS]; exact hS0
  · rintro hex hnil
    obtain ⟨S0, hS0⟩ := exists_preferred m A w j hex
    have h0 : S0 ∈ localPacking d j m A w :=
      levels_contains _ _ _ _ _ _ hP hd hcard hAP S0 (isPref_pad.2 hS0) j le_rfl S0 le_rfl
        hS0.1.2.1
    rw [hnil] at h0; simp at h0

end RingCSP.Cont.Pack
