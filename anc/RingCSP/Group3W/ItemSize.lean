module

public import RingCSP.Group3W.WTreeDefs

@[expose] public section

namespace RingCSP.Group3W

open Groundwork RingCSP.Front RingCSP.Alg

private theorem ItemSize_size_list {α : Type} [HasSize α] (l : List α) :
    size l = (l.map fun x => size x + 1).sum + 1 := rfl

private theorem ItemSize_mem_size {α : Type} [HasSize α] (l : List α) (x : α) (h : x ∈ l) :
    size x + 2 ≤ size l := by
  rw [ItemSize_size_list]
  induction l with
  | nil => simp at h
  | cons y l ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := ih h; omega

private theorem ItemSize_len_le {α : Type} [HasSize α] (l : List α) : l.length ≤ size l := by
  rw [ItemSize_size_list]
  induction l with
  | nil => simp
  | cons x l ih => simp at ih ⊢; omega

private theorem ItemSize_size_list_le {α : Type} [HasSize α] (l : List α) (B L : ℕ)
    (hB : ∀ x ∈ l, size x ≤ B) (hL : l.length ≤ L) : size l ≤ L * (B + 1) + 1 := by
  rw [ItemSize_size_list]
  have := List.sum_le_length_nsmul (l.map fun x => size x + 1) (B + 1) (by
    intro y hy; obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy; have := hB x hx; omega)
  simp only [List.length_map, smul_eq_mul] at this
  have : l.length * (B + 1) ≤ L * (B + 1) := Nat.mul_le_mul_right _ hL
  omega

private theorem ItemSize_encNat_len (n : ℕ) (hn : n ≤ 1) : (RingCSPSpecUniform.encNat n).length ≤ 3 := by
  interval_cases n <;> simp [RingCSPSpecUniform.encNat]

private theorem ItemSize_RingCSPSpecUniform.encNats_len (l : List ℕ) (hl : ∀ n ∈ l, n ≤ 1) :
    (RingCSPSpecUniform.encNats l).length ≤ 3 * l.length := by
  induction l with
  | nil => simp [RingCSPSpecUniform.encNats]
  | cons n l ih =>
    have h1 := ItemSize_encNat_len n (hl n (by simp))
    have h2 := ih (fun m hm => hl m (by simp [hm]))
    simp only [RingCSPSpecUniform.encNats, List.flatMap_cons, List.length_append, List.length_cons]
      at h2 ⊢
    omega

private theorem ItemSize_tabNats_le (t : List ℤ) (ht : ∀ z ∈ t, z.natAbs ≤ 1) :
    ∀ n ∈ tabNats t, n ≤ 1 := by
  intro n hn
  simp only [tabNats, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hn
  obtain ⟨z, hz, h⟩ := hn
  have := ht z hz
  rcases h with rfl | rfl
  · split_ifs <;> omega
  · exact this

private theorem ItemSize_tabNats_len (t : List ℤ) : (tabNats t).length = 2 * t.length := by
  induction t with
  | nil => simp [tabNats]
  | cons z t ih =>
    simp only [tabNats, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil] at ih ⊢
    omega

private theorem ItemSize_item (k : ℕ) (cl : List (ℕ × Bool)) :
    size (clauseItem k cl) ≤ 30 * 2 ^ k * (size cl + 1) ^ 2 := by
  set s := (cl.map Prod.fst).dedup with hs
  set t := clauseTab k cl s with ht
  have htl : t.length ≤ 2 ^ k := by
    simp only [ht, clauseTab, List.length_map, List.length_range]
    exact Nat.pow_le_pow_right (by norm_num) (min_le_right _ _)
  have ht1 : ∀ z ∈ t, z.natAbs ≤ 1 := by
    intro z hz
    simp only [ht, clauseTab, List.mem_map] at hz
    obtain ⟨y, _, rfl⟩ := hz
    split_ifs <;> simp
  have hA : (RingCSPSpecUniform.encNats (tabNats t)).length ≤ 6 * 2 ^ k := by
    have := ItemSize_RingCSPSpecUniform.encNats_len _ (ItemSize_tabNats_le t ht1)
    rw [ItemSize_tabNats_len] at this
    omega
  have hcl : cl.length ≤ size cl := ItemSize_len_le cl
  have hsl : s.length ≤ cl.length := by
    have := (List.dedup_sublist (cl.map Prod.fst)).length_le
    simpa using this
  have hmem : ∀ x ∈ s, size x + 1 ≤ size cl := by
    intro x hx
    have hx' : x ∈ cl.map Prod.fst := List.mem_dedup.1 hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx'
    have h1 := ItemSize_mem_size cl p hp
    have h2 : size p = size p.1 + size p.2 := rfl
    omega
  have hh : size (s.headD 0) ≤ size cl + 1 := by
    cases hsh : s with
    | nil => simp
    | cons x r => have := hmem x (by rw [hsh]; simp); simpa using (by omega : size x ≤ size cl + 1)
  have hlit : ∀ q ∈ clauseItem k cl, size q ≤ size cl + 2 := by
    intro q hq
    have hq' : q ∈ (RingCSPSpecUniform.encNats (tabNats t)).map (fun b => (s.headD 0, b)) ++
        s.map fun x => (x, true) := hq
    have hqs : size q = size q.1 + size q.2 := rfl
    rcases List.mem_append.1 hq' with h | h
    · obtain ⟨b, _, rfl⟩ := List.mem_map.1 h
      simp only [hqs] at *
      show size (s.headD 0) + size b ≤ _
      have : size b = 1 := rfl
      omega
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
      have := hmem x hx
      show size x + size true ≤ _
      have : size true = 1 := rfl
      omega
  have hlen : (clauseItem k cl).length ≤ 6 * 2 ^ k + size cl := by
    show ((RingCSPSpecUniform.encNats (tabNats t)).map (fun b => (s.headD 0, b)) ++
        s.map fun x => (x, true)).length ≤ _
    simp only [List.length_append, List.length_map]
    omega
  have := ItemSize_size_list_le _ _ _ hlit hlen
  have hK : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  set K := 2 ^ k
  set a := size cl
  have : (6 * K + a) * (a + 2 + 1) + 1 ≤ 30 * K * (a + 1) ^ 2 := by
    have h1 : a ≤ K * a := Nat.le_mul_of_pos_left a hK
    have h2 : a * a ≤ K * (a * a) := Nat.le_mul_of_pos_left _ hK
    nlinarith
  omega

private theorem ItemSize_sum (C : ℕ) (f : List (ℕ × Bool) → List (ℕ × Bool))
    (hf : ∀ cl, size (f cl) ≤ C * (size cl + 1) ^ 2) (G : RCNF) :
    (G.map fun cl => size (f cl) + 1).sum ≤ (C + 1) * (G.map fun cl => size cl + 1).sum ^ 2 := by
  induction G with
  | nil => simp
  | cons cl G ih =>
    simp only [List.map_cons, List.sum_cons]
    have := hf cl
    set a := size cl + 1
    set T := (G.map fun cl => size cl + 1).sum
    set U := (G.map fun cl => size (f cl) + 1).sum
    have ha : 1 ≤ a := by omega
    have : C * a ^ 2 + 1 + (C + 1) * T ^ 2 ≤ (C + 1) * (a + T) ^ 2 := by nlinarith [Nat.zero_le T]
    nlinarith

theorem wLeafH_size (k : ℕ) : ∃ c : ℕ, ∀ G Ct : RCNF,
    size (wLeafH k G Ct) ≤ c * (size G + size Ct + 2) ^ 2 := by
  refine ⟨30 * 2 ^ k + 1, fun G Ct => ?_⟩
  have h := ItemSize_sum (30 * 2 ^ k) (clauseItem k) (ItemSize_item k) G
  have e1 : size (wLeafH k G Ct) = size (G.map (clauseItem k)) + size Ct - 1 := by
    simp only [wLeafH, ItemSize_size_list, List.map_append, List.sum_append]
    omega
  have e2 : size (G.map (clauseItem k)) = (G.map fun cl => size (clauseItem k cl) + 1).sum + 1 := by
    rw [ItemSize_size_list, List.map_map]; rfl
  have e3 : size G = (G.map fun cl => size cl + 1).sum + 1 := ItemSize_size_list G
  set T := (G.map fun cl => size cl + 1).sum
  set C := 30 * 2 ^ k
  have : 1 ≤ size Ct := by rw [ItemSize_size_list]; omega
  have hh : size (wLeafH k G Ct) ≤ (C + 1) * T ^ 2 + 1 + size Ct := by omega
  have : (C + 1) * T ^ 2 + 1 + size Ct ≤ (C + 1) * (size G + size Ct + 2) ^ 2 := by
    rw [e3]
    have h1 : T ^ 2 + 1 + size Ct ≤ (T + 1 + size Ct + 2) ^ 2 := by nlinarith
    have h2 := Nat.mul_le_mul_left (C + 1) h1
    have h3 : (C + 1) * T ^ 2 + 1 + size Ct ≤ (C + 1) * (T ^ 2 + 1 + size Ct) := by nlinarith
    omega
  omega

end RingCSP.Group3W
