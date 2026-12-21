module

public import RingCSP.Zamir.ZFamCount
public import RingCSP.Zamir.ZDefsM

@[expose] public section

namespace RingCSP.Zamir

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecCont RingCSPSpecZamir RingCSP.Cont RingCSP.Cont.SC

private theorem ZStateSize_encNat_len (x : ℕ) : (encNat x).length = 2 * Nat.size x + 1 := by
  simp [encNat, Nat.size_eq_bits_len]; ring

private theorem ZStateSize_len_le_enc (l : List ℕ) : l.length ≤ (encNats l).length := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [encNats, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    have : 1 ≤ (encNat x).length := by simp [encNat]
    omega

private theorem ZStateSize_size_le_enc (l : List ℕ) (x : ℕ) (hx : x ∈ l) :
    Nat.size x ≤ (encNats l).length := by
  have h1 : (encNat x).length ≤ (encNats l).length := by
    unfold encNats
    rw [List.length_flatMap]
    exact List.le_sum_of_mem (List.mem_map.2 ⟨x, hx, rfl⟩)
  rw [ZStateSize_encNat_len] at h1
  omega

private theorem ZStateSize_size_mem_le (l : List ℕ) (x : ℕ) (hx : x ∈ l) :
    size x ≤ (encNats l).length + 1 := by
  have := ZStateSize_size_le_enc l x hx
  simp only [size_nat]; omega

private theorem ZStateSize_len_flatten {α : Type} (f : α → List ℕ) (es : List α)
    (h : ∀ a ∈ es, 1 ≤ (f a).length) : es.length ≤ (es.map f).flatten.length := by
  induction es with
  | nil => simp
  | cons a es ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons]
    have h1 := h a (by simp)
    have h2 := ih (fun b hb => h b (by simp [hb]))
    omega

private theorem ZStateSize_len_mem_flatten {α : Type} (f : α → List ℕ) (es : List α) (a : α)
    (ha : a ∈ es) : (f a).length ≤ (es.map f).flatten.length := by
  rw [List.length_flatten]
  exact List.le_sum_of_mem (List.mem_map.2 ⟨f a, List.mem_map.2 ⟨a, ha, rfl⟩, rfl⟩)

private theorem ZStateSize_mem_nats (I : LECInst) (e : ℕ × ℕ × List (ℕ × ℕ)) (he : e ∈ I.edges) :
    e.1 ∈ I.nats ∧ e.2.1 ∈ I.nats ∧ e.2.2.length ≤ I.nats.length ∧
      ∀ p ∈ e.2.2, p.1 ∈ I.nats ∧ p.2 ∈ I.nats := by
  have key : ∀ x ∈ [e.1, e.2.1, e.2.2.length] ++ e.2.2.flatMap (fun p => [p.1, p.2]),
      x ∈ I.nats := by
    intro x hx
    unfold LECInst.nats
    exact List.mem_append_right _ (List.mem_flatten.2 ⟨_, List.mem_map.2 ⟨e, he, rfl⟩, hx⟩)
  have hlen : e.2.2.length ≤ I.nats.length := by
    have h1 := ZStateSize_len_mem_flatten
      (fun e : ℕ × ℕ × List (ℕ × ℕ) =>
        [e.1, e.2.1, e.2.2.length] ++ e.2.2.flatMap (fun p => [p.1, p.2])) I.edges e he
    have h2 : (e.2.2.flatMap (fun p => [p.1, p.2])).length = 2 * e.2.2.length := by
      simp [List.length_flatMap, List.map_const', List.sum_replicate] <;> omega
    simp only [List.length_append, List.length_cons, List.length_nil, h2] at h1
    unfold LECInst.nats
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  refine ⟨key _ (by simp), key _ (by simp), hlen, fun p hp => ?_⟩
  exact ⟨key _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨p, hp, by simp⟩)),
    key _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨p, hp, by simp⟩))⟩

private theorem ZStateSize_size_list_le {α : Type} [HasSize α] (l : List α) (B : ℕ)
    (h : ∀ x ∈ l, size x ≤ B) : size l ≤ l.length * (B + 1) + 1 := by
  rw [size_list]
  have := List.sum_le_length_nsmul (l.map fun x => size x + 1) (B + 1) (by
    intro b hb
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hb
    have := h x hx; omega)
  rw [List.length_map, smul_eq_mul] at this
  omega

private theorem ZStateSize_size_nat_le (n : ℕ) : size n ≤ n + 1 := by
  have : n.size ≤ n := Nat.size_le.2 n.lt_two_pow_self
  simp only [size_nat]; omega

private theorem ZStateSize_foldr_max (l : List ℕ) : l.foldr max 0 = 0 ∨ l.foldr max 0 ∈ l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldr_cons]
    rcases max_choice a (l.foldr max 0) with h | h
    · rw [h]; exact Or.inr (by simp)
    · rw [h]
      rcases ih with h' | h'
      · exact Or.inl h'
      · exact Or.inr (by simp [h'])

private theorem ZStateSize_pair_lt (u c N : ℕ) (hu : Nat.size u ≤ N) (hc : Nat.size c ≤ N) :
    Nat.pair u c < 2 ^ (2 * N + 2) := by
  have hu' : u < 2 ^ N := Nat.size_le.1 hu
  have hc' : c < 2 ^ N := Nat.size_le.1 hc
  have hmx : max u c + 1 ≤ 2 ^ N := by
    have := max_lt hu' hc'
    omega
  have h2 : (max u c + 1) ^ 2 ≤ 2 ^ (2 * N + 2) := by
    calc (max u c + 1) ^ 2 ≤ (2 ^ N) ^ 2 := Nat.pow_le_pow_left hmx 2
      _ ≤ 2 ^ (2 * N + 2) := by
        rw [← pow_mul]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  exact lt_of_lt_of_le (Nat.pair_lt_max_add_one_sq u c) h2

private theorem ZStateSize_two_pow_size (n : ℕ) : 2 ^ Nat.size n ≤ 2 * n + 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hs : 0 < Nat.size n := Nat.size_pos.2 hn
    have h2 : 2 ^ (Nat.size n - 1) ≤ n := (Nat.lt_size (m := Nat.size n - 1) (n := n)).1 (by omega)
    have h3 : 2 ^ Nat.size n = 2 * 2 ^ (Nat.size n - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [h3]; omega

private theorem ZStateSize_forall2_le (B : ℕ) (r bs : List ℕ) (hb : ∀ b ∈ bs, b ≤ B)
    (h : List.Forall₂ (· ≤ ·) r bs) : ∀ x ∈ r, x ≤ B := by
  induction h with
  | nil => simp
  | cons hab _ ih =>
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact le_trans hab (hb _ (by simp))
    · exact ih (fun c hc => hb c (by simp [hc])) x hx

theorem m_le_enc (I : LECInst) : I.m ≤ (encNats I.nats).length := by
  have h1 : I.m ≤ I.nats.length := by
    have h2 := ZStateSize_len_flatten
      (fun e : ℕ × ℕ × List (ℕ × ℕ) =>
        [e.1, e.2.1, e.2.2.length] ++ e.2.2.flatMap (fun p => [p.1, p.2])) I.edges
      (by intro a _; simp)
    unfold LECInst.nats
    simp only [List.length_append, List.length_cons, List.length_nil]
    unfold LECInst.m
    omega
  have h3 := ZStateSize_len_le_enc I.nats
  omega

theorem size_W_le_enc (I : LECInst) : Nat.size I.W ≤ (encNats I.nats).length := by
  exact ZStateSize_size_le_enc I.nats I.W (by simp [LECInst.nats])

theorem zL_le_enc (I : LECInst) : zL (ofLEC I) ≤ 2 * (encNats I.nats).length + 2 := by
  have hcode : ∀ c ∈ zCodes (ofLEC I), c < 2 ^ (2 * (encNats I.nats).length + 2) := by
    intro c hc
    simp only [zCodes, ofLEC, List.mem_flatMap] at hc
    obtain ⟨e, he, p, hp, hc⟩ := hc
    obtain ⟨h1, h2, -, hp'⟩ := ZStateSize_mem_nats I e he
    obtain ⟨h3, -⟩ := hp' p hp
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ZStateSize_pair_lt _ _ _ (ZStateSize_size_le_enc _ _ h1)
        (ZStateSize_size_le_enc _ _ h3)
    · exact ZStateSize_pair_lt _ _ _ (ZStateSize_size_le_enc _ _ h2)
        (ZStateSize_size_le_enc _ _ h3)
  unfold zL
  apply Nat.size_le.2
  rcases ZStateSize_foldr_max (zCodes (ofLEC I)) with h | h
  · rw [h]; positivity
  · exact hcode _ h

theorem size_zMw_le (I : LECInst) : Nat.size (zMw (ofLEC I)) ≤ 2 * (encNats I.nats).length + 2 := by
  have hm := ZStateSize_size_le_enc I.nats I.edges.length (by simp [LECInst.nats])
  have hW := ZStateSize_size_le_enc I.nats I.W (by simp [LECInst.nats])
  have hm' := Nat.size_le.1 hm
  have hW' := Nat.size_le.1 hW
  have hz : zMw (ofLEC I) = I.edges.length * I.W + 1 := rfl
  apply Nat.size_le.2
  rw [hz]
  have h3 : (I.edges.length + 1) * (I.W + 1) ≤ 2 ^ (encNats I.nats).length *
      2 ^ (encNats I.nats).length := Nat.mul_le_mul hm' hW'
  have h4 : 2 ^ (encNats I.nats).length * 2 ^ (encNats I.nats).length <
      2 ^ (2 * (encNats I.nats).length + 2) := by
    rw [← pow_add]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  nlinarith

private theorem ZStateSize_size_t (I : LECInst) (K : ℕ) (hK1 : 1 ≤ K)
    (hmK : I.edges.length ≤ K) (hNK : (encNats I.nats).length ≤ K) :
    size (ofLEC I) ≤ 16 * K ^ 3 := by
  have hK3 : K ≤ K ^ 3 := Nat.le_self_pow (by norm_num) K
  have hK1' : 1 ≤ K ^ 3 := Nat.one_le_pow _ _ hK1
  have hlenN : ∀ e ∈ I.edges, e.2.2.length ≤ (encNats I.nats).length := fun e he =>
    le_trans (ZStateSize_mem_nats I e he).2.2.1 (ZStateSize_len_le_enc I.nats)
  have e1 : size (ofLEC I) = size I.n + (size I.W + size I.edges) := by
    simp only [ofLEC, size_prod]
  have hn := ZStateSize_size_mem_le I.nats I.n (by simp [LECInst.nats])
  have hW := ZStateSize_size_mem_le I.nats I.W (by simp [LECInst.nats])
  have hE : ∀ e ∈ I.edges, size e ≤
      2 * (encNats I.nats).length ^ 2 + 5 * (encNats I.nats).length + 3 := by
    intro e he
    obtain ⟨h1, h2, -, h4⟩ := ZStateSize_mem_nats I e he
    have hu := ZStateSize_size_mem_le _ _ h1
    have hv := ZStateSize_size_mem_le _ _ h2
    have hp : ∀ p ∈ e.2.2, size p ≤ 2 * ((encNats I.nats).length + 1) := by
      intro p hp
      obtain ⟨h5, h6⟩ := h4 p hp
      have h7 := ZStateSize_size_mem_le _ _ h5
      have h8 := ZStateSize_size_mem_le _ _ h6
      simp only [size_prod]; omega
    have hL := ZStateSize_size_list_le e.2.2 (2 * ((encNats I.nats).length + 1)) hp
    have e2 : size e = size e.1 + (size e.2.1 + size e.2.2) := by
      simp only [size_prod]
    have hLN : e.2.2.length * (2 * ((encNats I.nats).length + 1) + 1) ≤
        (encNats I.nats).length * (2 * ((encNats I.nats).length + 1) + 1) :=
      Nat.mul_le_mul_right _ (hlenN e he)
    nlinarith
  have hEd := ZStateSize_size_list_le I.edges _ hE
  have hNN : (encNats I.nats).length * (encNats I.nats).length ≤ K * K :=
    Nat.mul_le_mul hNK hNK
  have hEK : I.edges.length * (2 * (encNats I.nats).length ^ 2 + 5 * (encNats I.nats).length
      + 3 + 1) ≤ K * (11 * K ^ 2) := by
    apply Nat.mul_le_mul hmK
    nlinarith
  nlinarith

private theorem ZStateSize_P1 (I : LECInst) (K : ℕ) (hK1 : 1 ≤ K)
    (hmK : I.edges.length ≤ K) (hNK : (encNats I.nats).length ≤ K) :
    zP1 (ofLEC I) ≤ 44 * K ^ 3 := by
  have hzm : zm (ofLEC I) = I.edges.length := rfl
  have hK1' : 1 ≤ K ^ 3 := Nat.one_le_pow _ _ hK1
  have h := (zP1_spec (ofLEC I)).2.2
  rw [hzm] at h
  have hL := zL_le_enc I
  have hm2 : I.edges.length * I.edges.length ≤ K * K := Nat.mul_le_mul hmK hmK
  have hL' : zL (ofLEC I) + 1 ≤ 5 * K := by omega
  have h6 : 4 * (I.edges.length * I.edges.length) * (zL (ofLEC I) + 1) ≤
      4 * (K * K) * (5 * K) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 4 hm2) hL'
  nlinarith

private theorem ZStateSize_E (I : LECInst) (K : ℕ) (hmK : I.edges.length ≤ K) :
    zEm (zm (ofLEC I)) ≤ 2 * K := by
  show Nat.size (2 * I.edges.length) ≤ 2 * K
  have : Nat.size (2 * I.edges.length) ≤ 2 * I.edges.length :=
    Nat.size_le.2 Nat.lt_two_pow_self
  omega

private theorem ZStateSize_B (I : LECInst) (K : ℕ) (hK1 : 1 ≤ K) (hmK : I.edges.length ≤ K) :
    zBm (zm (ofLEC I)) ≤ 3 * K := by
  show 2 * I.edges.length / zSm I.edges.length + 1 ≤ 3 * K
  have := Nat.div_le_self (2 * I.edges.length) (zSm I.edges.length)
  omega

private theorem ZStateSize_Q (I : LECInst) (K : ℕ) (hK1 : 1 ≤ K)
    (hmK : I.edges.length ≤ K) (e : ℕ) (he : e ≤ zEm (zm (ofLEC I))) :
    zQ (ofLEC I) e ≤ 350 * K ^ 4 := by
  have hzm : zm (ofLEC I) = I.edges.length := rfl
  have h1 := (zQ_spec (ofLEC I) e).2.2
  have hc : zCell (ofLEC I) e ≤ 4 ^ zEm (zm (ofLEC I)) :=
    Nat.pow_le_pow_right (by norm_num) (min_le_right _ _)
  have h5 : 2 ^ zEm (zm (ofLEC I)) ≤ 5 * K := by
    have h2 := ZStateSize_two_pow_size (2 * I.edges.length)
    have h6 : zEm (zm (ofLEC I)) = Nat.size (2 * I.edges.length) := by
      unfold zEm; rw [hzm]
    rw [h6]
    omega
  have h4 : (4:ℕ) ^ zEm (zm (ofLEC I)) ≤ 25 * K ^ 2 := by
    have e4 : (4:ℕ) ^ zEm (zm (ofLEC I)) =
        2 ^ zEm (zm (ofLEC I)) * 2 ^ zEm (zm (ofLEC I)) := by
      rw [← mul_pow]; norm_num
    rw [e4]
    have := Nat.mul_le_mul h5 h5
    nlinarith
  have hL2 : zL2m (zm (ofLEC I)) ≤ 5 * K ^ 2 := by
    unfold zL2m zK2m
    rw [hzm]
    have h1 : Nat.size (max 1 (4 * I.edges.length * I.edges.length)) ≤
        max 1 (4 * I.edges.length * I.edges.length) :=
      Nat.size_le.2 Nat.lt_two_pow_self
    have h2 : max 1 (4 * I.edges.length * I.edges.length) ≤ 5 * K ^ 2 := by
      apply max_le
      · nlinarith
      · nlinarith
    omega
  have hc2 : zCell (ofLEC I) e ≤ 25 * K ^ 2 := le_trans hc h4
  have hcalc : zCell (ofLEC I) e * (2 * zL2m (zm (ofLEC I)) + 4) ≤
      25 * K ^ 2 * (2 * (5 * K ^ 2) + 4) :=
    Nat.mul_le_mul hc2 (by omega)
  have hK2 : K ^ 2 ≤ K ^ 4 := Nat.pow_le_pow_right hK1 (by norm_num)
  nlinarith

private theorem ZStateSize_outB (I : LECInst) (K : ℕ) (hK1 : 1 ≤ K)
    (hmK : I.edges.length ≤ K) (hNK : (encNats I.nats).length ≤ K) :
    ∀ b ∈ outB (ofLEC I), b ≤ 44 * K ^ 3 := by
  have hP1 := ZStateSize_P1 I K hK1 hmK hNK
  have hE_le := ZStateSize_E I K hmK
  have hK3 : K ≤ K ^ 3 := Nat.le_self_pow (by norm_num) K
  intro b hb
  rcases List.mem_append.1 hb with h | h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h <;> rw [h]
    all_goals exact le_trans (Nat.sub_le _ _) hP1
  · obtain ⟨-, rfl⟩ := List.mem_replicate.1 h
    exact le_trans hE_le (by omega)

private theorem ZStateSize_r (I : LECInst) (K : ℕ) (hK1 : 1 ≤ K)
    (hmK : I.edges.length ≤ K) (hNK : (encNats I.nats).length ≤ K) :
    ∀ r ∈ boundedLists (outB (ofLEC I)), size r ≤ 300 * K ^ 4 := by
  have houtB := ZStateSize_outB I K hK1 hmK hNK
  have hB_le := ZStateSize_B I K hK1 hmK
  have hK4 : K ^ 3 ≤ K ^ 4 := Nat.pow_le_pow_right hK1 (by norm_num)
  have hK4' : K ≤ K ^ 4 := Nat.le_self_pow (by norm_num : (4:ℕ) ≠ 0) K
  have hK1'' : 1 ≤ K ^ 4 := Nat.one_le_pow _ _ hK1
  intro r hr
  obtain ⟨hlen, -, -, -, -, -⟩ := outB_mem (ofLEC I) r hr
  have hent : ∀ x ∈ r, size x ≤ 44 * K ^ 3 + 1 := by
    intro x hx
    have h1 := ZStateSize_forall2_le _ r _ houtB ((mem_boundedLists_iff _ _).1 hr) x hx
    have h2 := ZStateSize_size_nat_le x
    omega
  have h := ZStateSize_size_list_le r (44 * K ^ 3 + 1) hent
  rw [hlen] at h
  have hB := Nat.mul_le_mul_right (44 * K ^ 3 + 1 + 1) hB_le
  nlinarith

private theorem ZStateSize_r' (I : LECInst) (K : ℕ) (hK1 : 1 ≤ K)
    (hmK : I.edges.length ≤ K) (hNK : (encNats I.nats).length ≤ K) :
    ∀ r ∈ boundedLists (outB (ofLEC I)), ∀ r' ∈ boundedLists (inB (ofLEC I) r),
      size r' ≤ 2200 * K ^ 5 := by
  have hB_le := ZStateSize_B I K hK1 hmK
  have hK5 : 1 ≤ K ^ 5 := Nat.one_le_pow _ _ hK1
  have hinB : ∀ r ∈ boundedLists (outB (ofLEC I)), ∀ b ∈ inB (ofLEC I) r,
      b ≤ 350 * K ^ 4 := by
    intro r hr b hb
    obtain ⟨-, -, hEb, -⟩ := outB_mem (ofLEC I) r hr
    unfold inB at hb
    obtain ⟨e, he, hb⟩ := List.mem_flatMap.1 hb
    have hQe := ZStateSize_Q I K hK1 hmK e (hEb e he)
    have hb2 : b ≤ zQ (ofLEC I) e := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with h | h <;> omega
    omega
  intro r hr r' hr'
  obtain ⟨-, hEs, -, -⟩ := outB_mem (ofLEC I) r hr
  obtain ⟨hlen', -⟩ := inB_mem (ofLEC I) r r' hr'
  have hent : ∀ x ∈ r', size x ≤ 350 * K ^ 4 + 1 := by
    intro x hx
    have h1 := ZStateSize_forall2_le _ r' _ (hinB r hr) ((mem_boundedLists_iff _ _).1 hr') x hx
    have h2 := ZStateSize_size_nat_le x
    omega
  have h := ZStateSize_size_list_le r' (350 * K ^ 4 + 1) hent
  rw [hlen', hEs] at h
  have hB := Nat.mul_le_mul_right (350 * K ^ 4 + 1 + 1) (Nat.mul_le_mul_left 2 hB_le)
  have hKK : K ≤ K ^ 5 := Nat.le_self_pow (by norm_num : (5:ℕ) ≠ 0) K
  nlinarith

/-- The loop points are polynomial in `m + |input|`. -/
theorem zState_size : ∃ C : ℕ, ∀ I : LECInst, I.WellFormed →
    (∀ r ∈ boundedLists (outB (ofLEC I)),
      size ((ofLEC I, r) : ZO) ≤ C * (I.m + (encNats I.nats).length + 1) ^ C) ∧
    ∀ r ∈ boundedLists (outB (ofLEC I)), ∀ r' ∈ boundedLists (inB (ofLEC I) r),
      size (((ofLEC I, r), r') : ZI) ≤ C * (I.m + (encNats I.nats).length + 1) ^ C := by
  refine ⟨3000, fun I _ => ?_⟩
  obtain ⟨K, hKdef⟩ : ∃ K, K = I.m + (encNats I.nats).length + 1 := ⟨_, rfl⟩
  rw [← hKdef]
  have hmdef : I.m = I.edges.length := rfl
  have hK1 : 1 ≤ K := by omega
  have hmK : I.edges.length ≤ K := by omega
  have hNK : (encNats I.nats).length ≤ K := by omega
  have hsT := ZStateSize_size_t I K hK1 hmK hNK
  have hR := ZStateSize_r I K hK1 hmK hNK
  have hR' := ZStateSize_r' I K hK1 hmK hNK
  have hK3 : K ^ 3 ≤ K ^ 5 := Nat.pow_le_pow_right hK1 (by norm_num)
  have hK4 : K ^ 4 ≤ K ^ 5 := Nat.pow_le_pow_right hK1 (by norm_num)
  have hK5 : K ^ 5 ≤ K ^ 3000 := Nat.pow_le_pow_right hK1 (by norm_num)
  generalize K ^ 3000 = M at hK5 ⊢
  refine ⟨fun r hr => ?_, fun r hr r' hr' => ?_⟩
  · have e1 : size ((ofLEC I, r) : ZO) = size (ofLEC I) + size r := size_prod _
    rw [e1]
    have := hR r hr
    linarith
  · have e1 : size (((ofLEC I, r), r') : ZI) = size (ofLEC I, r) + size r' := size_prod _
    have e2 : size ((ofLEC I, r) : ZO) = size (ofLEC I) + size r := size_prod _
    rw [e1, e2]
    have := hR r hr
    have := hR' r hr r' hr'
    linarith

end RingCSP.Zamir
