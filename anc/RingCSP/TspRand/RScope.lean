module

public import RingCSP.TspRand.RDefs
public import RingCSP.TspRand.RLayout

@[expose] public section

namespace RingCSP.TspRand

open Finset RingCSPSpecCont RingCSP.Cont RingCSP.ContSp

private lemma RScope_find (p : ℕ → Bool) (m a : ℕ) (h : (List.range m).find? p = some a) :
    p a = true ∧ a < m ∧ ∀ w < m, p w = true → a ≤ w := by
  induction m generalizing a with
  | zero => simp at h
  | succ k ih =>
    rw [List.range_succ, List.find?_append] at h
    cases hk : (List.range k).find? p with
    | none =>
      rw [hk] at h
      simp only [Option.none_or, List.find?_singleton] at h
      split_ifs at h with hp
      cases h
      refine ⟨hp, by omega, fun w hw hpw => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hw with hw | hw
      · exact absurd hpw (List.find?_eq_none.1 hk w (List.mem_range.2 hw))
      · omega
    | some b =>
      rw [hk] at h
      simp only [Option.some_or] at h
      cases h
      obtain ⟨h1, h2, h3⟩ := ih _ hk
      refine ⟨h1, by omega, fun w hw hpw => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hw with hw | hw
      · exact h3 w hw hpw
      · omega

private lemma RScope_tZ (n : ℕ) (hn : 1 ≤ n) :
    n ≤ tZ n ^ 3 ∧ ∀ w ≤ n, n ≤ w ^ 3 → tZ n ≤ w := by
  unfold tZ
  rcases h : (List.range (n + 1)).find? (fun z => decide (n ≤ z ^ 3)) with _ | a
  · exfalso
    have := List.find?_eq_none.1 h n (List.mem_range.2 (by omega))
    simp at this
    have : n ≤ n ^ 3 := Nat.le_self_pow (by norm_num) n
    omega
  · obtain ⟨h1, _, h3⟩ := RScope_find _ _ _ h
    simp only [Option.getD_some]
    exact ⟨by simpa using h1, fun w hw hpw => h3 w (by omega) (by simpa using hpw)⟩

theorem tZ_spec (n : ℕ) (hn : 1 ≤ n) : 1 ≤ tZ n ∧ n ≤ tZ n ^ 3 ∧ (tZ n - 1) ^ 3 < n := by
  obtain ⟨h1, h2⟩ := RScope_tZ n hn
  have hpos : 1 ≤ tZ n := by
    rcases Nat.eq_zero_or_pos (tZ n) with h0 | h0
    · rw [h0] at h1
      norm_num at h1
      omega
    · exact h0
  refine ⟨hpos, h1, ?_⟩
  by_contra hc
  push Not at hc
  have := h2 (tZ n - 1) (by have := h2 n le_rfl (Nat.le_self_pow (by norm_num) n); omega) hc
  omega

private lemma RScope_grp (n z h : ℕ) : grpCard n z h ≤ n / z + 1 := by
  unfold grpCard
  calc ((range n).filter fun v => v % z = h).card ≤ (range (n / z + 1)).card := by
        apply Finset.card_le_card_of_injOn (fun v => v / z)
        · intro v hv
          simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hv
          simp only [coe_range, Set.mem_Iio]
          have := Nat.div_le_div_right (c := z) hv.1.le
          omega
        · intro v hv w hw e
          simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hv hw
          simp only at e
          rw [← Nat.div_add_mod v z, ← Nat.div_add_mod w z, e, hv.2, hw.2]
    _ = n / z + 1 := card_range _

theorem grpCard_le (n z h : ℕ) (hz : 1 ≤ z) : grpCard n z h ≤ n / z + 1 :=
  RScope_grp n z h

private lemma RScope_dom_len (P : Digraph) (p q : ℕ) :
    (rDom P p q).length ≤ 2 * P.arcs.length := by
  unfold rDom
  rw [List.length_flatMap]
  have key : ∀ L : List ℕ, (L.map fun _ => 2).sum = 2 * L.length := by
    intro L
    induction L with
    | nil => simp
    | cons a t ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; ring
  have hf : ∀ i : ℕ, ((fun i => [(i, false), (i, true)]) i).length = 2 := fun i => rfl
  simp only [hf]
  rw [key]
  have := List.length_filter_le (fun i => decide ((arcAt P i).1 % tZ P.n = p ∧ (arcAt P i).2 % tZ P.n = q)) (List.range P.arcs.length)
  rw [List.length_range] at this
  omega

private lemma RScope_bits_le (P : Digraph) (r : List ℕ) (b : ℕ × ℕ) :
    rBits P r b ≤ rgAt (tZ P.n) r b.1 b.2 * Nat.clog 2 (2 * P.arcs.length) := by
  unfold rBits blkBits
  have hE := RScope_dom_len P b.1 b.2
  have hC : Nat.choose (rDom P b.1 b.2).length (rgAt (tZ P.n) r b.1 b.2)
      ≤ (2 * P.arcs.length) ^ (rgAt (tZ P.n) r b.1 b.2) :=
    (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left hE _)
  have hL : Nat.clog 2 ((2 * P.arcs.length) ^ (rgAt (tZ P.n) r b.1 b.2))
      ≤ rgAt (tZ P.n) r b.1 b.2 * Nat.clog 2 (2 * P.arcs.length) := by
    calc Nat.clog 2 ((2 * P.arcs.length) ^ (rgAt (tZ P.n) r b.1 b.2))
        ≤ Nat.clog 2 (2 ^ (Nat.clog 2 (2 * P.arcs.length) * rgAt (tZ P.n) r b.1 b.2)) := by
          apply Nat.clog_mono_right
          calc (2 * P.arcs.length) ^ (rgAt (tZ P.n) r b.1 b.2)
              ≤ (2 ^ Nat.clog 2 (2 * P.arcs.length)) ^ (rgAt (tZ P.n) r b.1 b.2) :=
                Nat.pow_le_pow_left (Nat.le_pow_clog (by norm_num) _) _
            _ = 2 ^ (Nat.clog 2 (2 * P.arcs.length) * rgAt (tZ P.n) r b.1 b.2) := by
                rw [← pow_mul]
      _ = Nat.clog 2 (2 * P.arcs.length) * rgAt (tZ P.n) r b.1 b.2 :=
          Nat.clog_pow 2 _ (by norm_num)
      _ = rgAt (tZ P.n) r b.1 b.2 * Nat.clog 2 (2 * P.arcs.length) := mul_comm _ _
  exact (Nat.clog_mono_right 2 hC).trans hL

private lemma RScope_list_range (z : ℕ) (G : ℕ → ℕ) :
    ((List.range z).map G).sum = ∑ q ∈ Finset.range z, G q := by
  induction z with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

private lemma RScope_rB_sum (z : ℕ) (F : ℕ × ℕ → ℕ) :
    ((rBList z).map F).sum = ∑ p ∈ Finset.range z, ∑ q ∈ Finset.range z, F (p, q) := by
  have key : ∀ L : List ℕ, ((L.flatMap fun p => (List.range z).map fun q => (p, q)).map F).sum
      = (L.map fun p => ∑ q ∈ Finset.range z, F (p, q)).sum := by
    intro L
    induction L with
    | nil => simp
    | cons a t ih =>
      simp only [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons]
      congr 1
      rw [List.map_map, ← RScope_list_range]
      rfl
  unfold rBList
  rw [key, RScope_list_range]

private lemma RScope_map_sum_le {α : Type} (l : List α) (f g : α → ℕ)
    (h : ∀ a ∈ l, f a ≤ g a) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := h a (by simp)
    have h2 := ih (fun a ha => h a (by simp [ha]))
    omega

private lemma RScope_map_sum_mul {α : Type} (l : List α) (f : α → ℕ) (c : ℕ) :
    (l.map fun b => f b * c).sum = (l.map f).sum * c := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private lemma RScope_filter_sum (l : List (ℕ × ℕ)) (Q : ℕ × ℕ → Bool) (F : ℕ × ℕ → ℕ) :
    ((l.filter Q).map F).sum = (l.map fun b => if Q b then F b else 0).sum := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    by_cases hq : Q a
    · simp [hq, ih]
    · simp [hq, ih]

private lemma RScope_sum_le (P : Digraph) (r : List ℕ) (hr : RGuessOK P.n (tZ P.n) r)
    (h : ℕ) (hh : h < tZ P.n) :
    ((rScBlocks P h).map fun b => rgAt (tZ P.n) r b.1 b.2).sum ≤ 2 * grpCard P.n (tZ P.n) h := by
  unfold rScBlocks
  rw [RScope_filter_sum]
  have h1 := (hr.2 h hh).1
  have h2 := (hr.2 h hh).2
  calc ((rBList (tZ P.n)).map fun b =>
          if decide (b.1 = h ∨ b.2 = h) then rgAt (tZ P.n) r b.1 b.2 else 0).sum
      ≤ ((rBList (tZ P.n)).map fun b =>
          (if b.1 = h then rgAt (tZ P.n) r b.1 b.2 else 0)
            + (if b.2 = h then rgAt (tZ P.n) r b.1 b.2 else 0)).sum := by
        apply RScope_map_sum_le
        intro b _
        by_cases e1 : b.1 = h <;> by_cases e2 : b.2 = h <;> simp [e1, e2]
    _ = ∑ p ∈ Finset.range (tZ P.n), ∑ q ∈ Finset.range (tZ P.n),
          ((if p = h then rgAt (tZ P.n) r p q else 0)
            + (if q = h then rgAt (tZ P.n) r p q else 0)) := RScope_rB_sum _ _
    _ = (∑ p ∈ Finset.range (tZ P.n), ∑ q ∈ Finset.range (tZ P.n),
            if p = h then rgAt (tZ P.n) r p q else 0)
          + ∑ p ∈ Finset.range (tZ P.n), ∑ q ∈ Finset.range (tZ P.n),
            if q = h then rgAt (tZ P.n) r p q else 0 := by
        simp only [Finset.sum_add_distrib]
    _ = ∑ q ∈ Finset.range (tZ P.n), rgAt (tZ P.n) r h q
          + ∑ p ∈ Finset.range (tZ P.n), rgAt (tZ P.n) r p h := by
        have hm : h ∈ Finset.range (tZ P.n) := Finset.mem_range.2 hh
        congr 1
        · rw [Finset.sum_comm]
          simp [hm]
        · simp [hm]
    _ = 2 * grpCard P.n (tZ P.n) h := by
        rw [h1, h2]; ring

/-- **S04.** -/
theorem rScope_length_le (P : Digraph) (r : List ℕ) (hr : RGuessOK P.n (tZ P.n) r) (h : ℕ)
    (hh : h < tZ P.n) :
    (rScope P r h).length ≤ 2 * grpCard P.n (tZ P.n) h * Nat.clog 2 (2 * P.arcs.length) := by
  have hlen : (rScope P r h).length = ((rScBlocks P h).map (rBits P r)).sum := by
    unfold rScope
    simp [List.length_flatMap]
  rw [hlen]
  calc ((rScBlocks P h).map (rBits P r)).sum
      ≤ ((rScBlocks P h).map fun b =>
          rgAt (tZ P.n) r b.1 b.2 * Nat.clog 2 (2 * P.arcs.length)).sum :=
        RScope_map_sum_le _ _ _ (fun b _ => RScope_bits_le P r b)
    _ = ((rScBlocks P h).map fun b => rgAt (tZ P.n) r b.1 b.2).sum
          * Nat.clog 2 (2 * P.arcs.length) := by
        rw [RScope_map_sum_mul]
    _ ≤ 2 * grpCard P.n (tZ P.n) h * Nat.clog 2 (2 * P.arcs.length) :=
        Nat.mul_le_mul_right _ (RScope_sum_le P r hr h hh)

end RingCSP.TspRand
