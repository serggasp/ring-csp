module

public import RingCSP.Costs.CostDefs

@[expose] public section

namespace RingCSP.Costs

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecGroup3 RingCSPSpecCosts

private def LinSize_P (I : LInst) : List ℕ :=
  List.replicate I.n 1 ++ [0] ++ List.replicate I.W 1 ++ [0, I.F.length] ++
    (I.F.map fun cl => cl.length :: cl.map fun l => 2 * l.1 + if l.2 then 1 else 0).flatten

private def LinSize_R (s : ℕ) (I : LInst) : List ℕ :=
  [I.n] ++ ((List.range I.n).map fun i =>
    [1, i, 1] ++ List.replicate s 0 ++ [0, 1] ++ [1] ++ colL s I.a i ++ [0, 1]).flatten

private theorem LinSize_nats (s : ℕ) (I : LInst) :
    (toPInst s I).nats = LinSize_P I ++ LinSize_R s I := by
  simp [PInst.nats, toPInst, linCons, LinSize_P, LinSize_R, List.map_map, Function.comp_def]

private theorem LinSize_nats' (I : LInst) :
    I.nats = LinSize_P I ++ I.a.flatten := by
  simp [LInst.nats, LinSize_P]

private theorem LinSize_nats'' (I : LInst) : ∃ Y : List ℕ,
    I.nats = List.replicate I.n 1 ++ [0] ++ List.replicate I.W 1 ++ Y := by
  refine ⟨[0, I.F.length] ++
    (I.F.map fun cl => cl.length :: cl.map fun l => 2 * l.1 + if l.2 then 1 else 0).flatten ++
    I.a.flatten, ?_⟩
  simp [LInst.nats]

private theorem LinSize_len (k : ℕ) : (encNat k).length = 2 * k.size + 1 := by
  simp [encNat, Nat.size_eq_bits_len]
  omega

private theorem LinSize_len_le (k : ℕ) : (encNat k).length ≤ 2 * k + 1 := by
  rw [LinSize_len]
  have : k.size ≤ k := Nat.size_le.2 (Nat.lt_two_pow_self)
  omega

private theorem LinSize_encNats_len (l : List ℕ) :
    (encNats l).length = (l.map fun k => (encNat k).length).sum := by
  simp [encNats, List.length_flatMap]

private theorem LinSize_rep (m : ℕ) : (encNats (List.replicate m 1)).length = 3 * m := by
  rw [LinSize_encNats_len]
  simp [LinSize_len]
  omega

theorem preA_size (s : ℕ) : ∃ a b : ℕ, ∀ I : LInst, I.WellFormed s →
    (encNats (toPInst s I).nats).length ≤ a * ((encNats I.nats).length + 1) ^ b := by
  refine ⟨6 * s + 25, 2, fun I hI => ?_⟩
  set ℓ := (encNats I.nats).length with hℓ
  obtain ⟨Y, hY⟩ := LinSize_nats'' I
  have hℓ3 : 3 * I.n + 3 * I.W ≤ ℓ := by
    have : ℓ = (encNats (List.replicate I.n 1 ++ [0] ++ List.replicate I.W 1 ++ Y)).length := by
      rw [hℓ, hY]
    rw [this]
    simp only [encNats, List.flatMap_append, List.length_append]
    have h1 := LinSize_rep I.n
    have h2 := LinSize_rep I.W
    simp only [encNats] at h1 h2
    omega
  have hP : (encNats (LinSize_P I)).length ≤ ℓ := by
    rw [hℓ, LinSize_nats']
    simp only [encNats, List.flatMap_append, List.length_append]
    omega
  have hR : (encNats (LinSize_R s I)).length ≤ 3 * (2 * s + 8) * (ℓ + 1) * (ℓ + 1) := by
    rw [LinSize_encNats_len]
    have hlen : (LinSize_R s I).length ≤ (2 * s + 8) * (ℓ + 1) := by
      simp [LinSize_R, List.length_flatten, List.map_map, Function.comp_def, colL]
      have hn : I.n < ℓ + 1 := by omega
      nlinarith [Nat.zero_le s]
    have hmem : ∀ k ∈ LinSize_R s I, k ≤ I.n + I.W + 1 := by
      intro k hk
      simp only [LinSize_R, List.mem_append, List.mem_flatten, List.mem_map, List.mem_range,
        List.mem_singleton, List.mem_cons, List.mem_replicate, colL] at hk
      have hget : ∀ j a : ℕ, (I.a.getD j []).getD a 0 ≤ I.W := by
        intro j a
        simp only [List.getD_eq_getElem?_getD]
        rcases h1 : I.a[j]? with _ | row
        · simp
        · rcases h2 : row[a]? with _ | x
          · simp only [Option.getD_some]; rw [h2]; simp
          · simp only [Option.getD_some]; rw [h2]; simp only [Option.getD_some]
            exact (hI.2.2 row (List.mem_of_getElem? h1)).2 x (List.mem_of_getElem? h2)
      rcases hk with (rfl | h) | ⟨l, ⟨a, ha, rfl⟩, hk⟩
      · omega
      · simp at h
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, List.mem_replicate,
          List.mem_map, List.mem_range] at hk
        rcases hk with (hk | ⟨j, _, hj⟩) | hk
        · simp only [or_false] at hk
          rcases hk with (((hk | hk) | hk) | hk)
          · omega
          · omega
          · omega
          · omega
        · rw [← hj]; have := hget j a; omega
        · simp only [or_false] at hk
          omega
    calc ((LinSize_R s I).map fun k => (encNat k).length).sum
        ≤ (LinSize_R s I).length • (ℓ + 3) := by
          refine le_trans (List.sum_le_length_nsmul _ (ℓ + 3) ?_) (by rw [List.length_map])
          intro x hx
          obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
          have := LinSize_len_le k
          have := hmem k hk
          omega
      _ ≤ _ := by
          rw [smul_eq_mul]
          have h3 : (LinSize_R s I).length * (ℓ + 3) ≤ ((2 * s + 8) * (ℓ + 1)) * (3 * (ℓ + 1)) :=
            Nat.mul_le_mul hlen (by omega)
          calc _ ≤ _ := h3
            _ = _ := by ring
  rw [LinSize_nats]
  simp only [encNats, List.flatMap_append, List.length_append] at hP hR ⊢
  nlinarith [Nat.zero_le ℓ]

end RingCSP.Costs
