module

public import RingCSP.Cont.TDefs

@[expose] public section

namespace RingCSP.Cont

open Finset RingCSPSpecCont

private lemma TA_find (p : ℕ → Bool) (m a : ℕ) (h : (List.range m).find? p = some a) :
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

private lemma TA_tZ (n : ℕ) : n ≤ tZ n ^ 3 ∧ ∀ w ≤ n, n ≤ w ^ 3 → tZ n ≤ w := by
  unfold tZ
  rcases h : (List.range (n + 1)).find? (fun z => decide (n ≤ z ^ 3)) with _ | a
  · exfalso
    have := List.find?_eq_none.1 h n (List.mem_range.2 (by omega))
    simp at this
    have : n ≤ n ^ 3 := Nat.le_self_pow (by norm_num) n
    omega
  · obtain ⟨h1, _, h3⟩ := TA_find _ _ _ h
    simp only [Option.getD_some]
    exact ⟨by simpa using h1, fun w hw hpw => h3 w (by omega) (by simpa using hpw)⟩

private lemma TA_grp (n z h : ℕ) : grpCard n z h ≤ n / z + 1 := by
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

private lemma TA_list_sum (n : ℕ) (f : ℕ → ℕ) : ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ k ih => simp [List.range_succ, Finset.sum_range_succ, ih]

private lemma TA_len_filter (n : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((List.range n).filter fun w => decide (P w)).length = ∑ w ∈ range n, if P w then 1 else 0 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih, Finset.sum_range_succ]
    by_cases h : P k <;> simp [h]

private lemma TA_dom_le (G : Digraph) (ℓ p q : ℕ) : (tDom G ℓ p q).length ≤ G.n ^ 3 := by
  unfold tDom
  rw [List.length_flatMap, TA_list_sum]
  calc _ ≤ ∑ u ∈ range G.n, G.n ^ 2 := by
        refine Finset.sum_le_sum fun u _ => ?_
        rw [List.length_flatMap, TA_list_sum]
        calc _ ≤ ∑ v ∈ range G.n, G.n := by
              refine Finset.sum_le_sum fun v _ => ?_
              rw [List.length_map]
              exact (List.length_filter_le _ _).trans (by simp)
          _ = G.n ^ 2 := by simp; ring
    _ = G.n ^ 3 := by simp; ring

private lemma TA_sum_flatMap {α : Type*} (l : List α) (f : α → List ℕ) :
    (l.flatMap f).sum = (l.map fun a => (f a).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]

private lemma TA_sum_filter {α : Type*} (l : List α) (P : α → Bool) (f : α → ℕ) :
    ((l.filter P).map f).sum = (l.map fun b => if P b then f b else 0).sum := by
  induction l with
  | nil => simp
  | cons a l ih => by_cases h : P a <;> simp [h, ih]

private lemma TA_bList_sum (δ z : ℕ) (g : ℕ × ℕ × ℕ → ℕ) :
    ((bList δ z).map g).sum = ∑ ℓ ∈ range δ, ∑ p ∈ range z, ∑ q ∈ range z, g (ℓ, p, q) := by
  unfold bList
  rw [List.map_flatMap, TA_sum_flatMap, TA_list_sum]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [List.map_flatMap, TA_sum_flatMap, TA_list_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [List.map_map, TA_list_sum]
  rfl

private lemma TA_scope_len (G : Digraph) (r : List ℕ) (h : ℕ) :
    (tScope G r h).length = ∑ ℓ ∈ range (tDelta G.n), ∑ p ∈ range (tZ G.n), ∑ q ∈ range (tZ G.n),
      if p = h ∨ q = h then bBits G r (ℓ, p, q) else 0 := by
  unfold tScope scBlocks
  rw [List.length_flatMap]
  simp only [List.length_map, List.length_range]
  rw [TA_sum_filter, TA_bList_sum]
  simp

private lemma TA_blk (E r K : ℕ) (hE : E ≤ 2 ^ K) : blkBits E r ≤ r * K := by
  unfold blkBits
  apply Nat.clog_le_of_le_pow
  calc E.choose r ≤ E ^ r := Nat.choose_le_pow E r
    _ ≤ (2 ^ K) ^ r := Nat.pow_le_pow_left hE r
    _ = 2 ^ (r * K) := by rw [← pow_mul, mul_comm]

private lemma TA_scope_nat (G : Digraph) (r : List ℕ) (hok : GuessOK G.n (tDelta G.n) (tZ G.n) r)
    (h : ℕ) (hh : h < tZ G.n) : (tScope G r h).length ≤
      tDelta G.n * (Nat.clog 2 (G.n ^ 3) * grpCard G.n (tZ G.n) h) := by
  rw [TA_scope_len]
  set K := Nat.clog 2 (G.n ^ 3)
  have hK : G.n ^ 3 ≤ 2 ^ K := Nat.le_pow_clog one_lt_two _
  calc _ ≤ ∑ ℓ ∈ range (tDelta G.n), K * grpCard G.n (tZ G.n) h := by
        refine Finset.sum_le_sum fun ℓ hℓ => ?_
        have hg := (hok ℓ (mem_range.1 hℓ)).2 h hh
        calc _ ≤ ∑ p ∈ range (tZ G.n), ∑ q ∈ range (tZ G.n),
              K * (if p = h ∨ q = h then rAt (tZ G.n) r ℓ p q else 0) := by
              refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => ?_
              split_ifs
              · rw [mul_comm]; exact TA_blk _ _ _ ((TA_dom_le G ℓ p q).trans hK)
              · simp
          _ ≤ K * grpCard G.n (tZ G.n) h := by
              simp_rw [← Finset.mul_sum]
              exact Nat.mul_le_mul_left _ hg
    _ = _ := by simp

private lemma TA_cuberoot (n z : ℕ) (h : n ≤ z ^ 3) : (n : ℝ) ^ (1 / 3 : ℝ) ≤ z := by
  have h' : (n : ℝ) ≤ (z : ℝ) ^ 3 := by exact_mod_cast h
  calc (n : ℝ) ^ (1 / 3 : ℝ) ≤ ((z : ℝ) ^ 3) ^ (1 / 3 : ℝ) :=
        Real.rpow_le_rpow (by positivity) h' (by norm_num)
    _ = z := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num

private lemma TA_div_z (n z : ℕ) (hn : 1 ≤ n) (h : n ≤ z ^ 3) :
    (n : ℝ) / z ≤ (n : ℝ) ^ (2 / 3 : ℝ) := by
  have h1 := TA_cuberoot n z h
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hpos : (0 : ℝ) < (n : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hn0 _
  have hz : (0 : ℝ) < z := lt_of_lt_of_le hpos h1
  rw [div_le_iff₀ hz]
  have : (n : ℝ) = (n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_add hn0]; norm_num
  conv_lhs => rw [this]
  gcongr

theorem tScope_le : ∃ a₂ : ℝ, ∀ G : Digraph, G.WellFormed → padN G.n = G.n →
    ∀ r ∈ tGuesses G, ∀ h < tZ G.n,
      ((tScope G r h).length : ℝ) ≤ a₂ * (G.n : ℝ) ^ (2 / 3 : ℝ) * Real.logb 2 (G.n + 4) ^ 2 := by
  refine ⟨8, fun G _ hP r hr h hh => ?_⟩
  have hok : GuessOK G.n (tDelta G.n) (tZ G.n) r := by
    unfold tGuesses at hr; simpa using (List.mem_filter.1 hr).2
  have hnat := TA_scope_nat G r hok h hh
  set n := G.n
  set δ := tDelta n
  set K := Nat.clog 2 (n ^ 3)
  have hn' : n = 2 ^ δ + 1 := by rw [← hP]; rfl
  have hn1 : 1 ≤ n := by rw [hn']; exact Nat.le_add_left _ _
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  set y := Real.logb 2 (n + 4)
  have hy2 : (2 : ℝ) ≤ y := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]; norm_num
  have hlogn : Real.logb 2 n ≤ y := Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)
  have hδ : (δ : ℝ) ≤ y := by
    have h1 : δ ≤ Nat.log 2 n := Nat.le_log_of_pow_le one_lt_two (by omega)
    have h2 := Real.natLog_le_logb n 2
    push_cast at h2
    have : (δ : ℝ) ≤ Nat.log 2 n := by exact_mod_cast h1
    linarith
  have hK : (K : ℝ) ≤ 4 * y := by
    rcases le_or_gt (n ^ 3) 1 with h1 | h1
    · have : K = 0 := Nat.clog_of_right_le_one h1 2
      rw [this]; push_cast; linarith
    · have h2 : 2 ^ K.pred < n ^ 3 := Nat.pow_pred_clog_lt_self 2 h1
      have h3 : (2 : ℝ) ^ (K.pred : ℝ) < (n : ℝ) ^ 3 := by
        rw [Real.rpow_natCast]; exact_mod_cast h2
      have h4 : (K.pred : ℝ) < Real.logb 2 ((n : ℝ) ^ 3) := by
        rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity)]; exact h3
      rw [Real.logb_pow] at h4
      have h5 : (K : ℝ) ≤ K.pred + 1 := by
        have : K ≤ K.pred + 1 := by rw [Nat.pred_eq_sub_one]; omega
        exact_mod_cast this
      push_cast at h4
      linarith
  have hZ := TA_tZ n
  have hQ : (grpCard n (tZ n) h : ℝ) ≤ 2 * (n : ℝ) ^ (2 / 3 : ℝ) := by
    have h1 : grpCard n (tZ n) h ≤ n / tZ n + 1 := TA_grp n (tZ n) h
    have h2 : ((n / tZ n : ℕ) : ℝ) ≤ (n : ℝ) / tZ n := Nat.cast_div_le
    have h3 := TA_div_z n (tZ n) hn1 hZ.1
    have h4 : (1 : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) := Real.one_le_rpow hnr (by norm_num)
    have : (grpCard n (tZ n) h : ℝ) ≤ ((n / tZ n : ℕ) : ℝ) + 1 := by exact_mod_cast h1
    linarith
  have hc : ((tScope G r h).length : ℝ) ≤ δ * (K * grpCard n (tZ n) h) := by exact_mod_cast hnat
  refine hc.trans ?_
  have h0 : (0 : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) := by positivity
  calc (δ : ℝ) * (K * grpCard n (tZ n) h) ≤ y * (4 * y * (2 * (n : ℝ) ^ (2 / 3 : ℝ))) := by
        gcongr
    _ = 8 * (n : ℝ) ^ (2 / 3 : ℝ) * y ^ 2 := by ring

private lemma TA_flat {α : Type*} (a b : ℕ) (F : ℕ → ℕ → α) :
    (List.range a).flatMap (fun i => (List.range b).map (F i)) =
      (List.range (a * b)).map (fun k => F (k / b) (k % b)) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [List.range_succ, List.flatMap_append, ih, show (a + 1) * b = a * b + b by ring,
      List.range_add, List.map_append, List.map_map]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    congr 1
    apply List.map_congr_left
    intro j hj
    have hj := List.mem_range.1 hj
    simp only [Function.comp]
    have hb : 0 < b := by omega
    rw [show (a * b + j) / b = a by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt hj]; simp,
      show (a * b + j) % b = j by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]]

private def TA_phi (z k : ℕ) : ℕ × ℕ × ℕ := (k / (z * z), (k % (z * z)) / z, (k % (z * z)) % z)

private lemma TA_bList (δ z : ℕ) :
    bList δ z = (List.range (δ * (z * z))).map (TA_phi z) := by
  unfold bList
  have : ∀ ℓ : ℕ, (List.range z).flatMap (fun p => (List.range z).map fun q => (ℓ, p, q)) =
      (List.range (z * z)).map (fun k => (ℓ, k / z, k % z)) := fun ℓ =>
    TA_flat z z (fun p q => (ℓ, p, q))
  simp_rw [this]
  rw [TA_flat δ (z * z) (fun ℓ k => (ℓ, k / z, k % z))]
  rfl

private lemma TA_bIdx (z k : ℕ) :
    bIdx z (TA_phi z k).1 (TA_phi z k).2.1 (TA_phi z k).2.2 = k := by
  unfold bIdx TA_phi
  simp only
  have h1 := Nat.div_add_mod (k % (z * z)) z
  have h2 := Nat.div_add_mod k (z * z)
  calc (k / (z * z) * z + k % (z * z) / z) * z + k % (z * z) % z
      = z * z * (k / (z * z)) + (z * (k % (z * z) / z) + k % (z * z) % z) := by ring
    _ = k := by rw [h1, h2]

private lemma TA_partial_uniq (g : ℕ → ℕ) (i j x : ℕ)
    (hi : ∑ t ∈ range i, g t ≤ x ∧ x < ∑ t ∈ range i, g t + g i)
    (hj : ∑ t ∈ range j, g t ≤ x ∧ x < ∑ t ∈ range j, g t + g j) : i = j := by
  by_contra hne
  wlog h : i < j generalizing i j
  · exact this j i hj hi (Ne.symm hne) (by omega)
  have : ∑ t ∈ range (i + 1), g t ≤ ∑ t ∈ range j, g t :=
    Finset.sum_le_sum_of_subset (range_subset_range.2 h)
  rw [Finset.sum_range_succ] at this
  omega

private lemma TA_mem_scope (G : Digraph) (r : List ℕ) (h x : ℕ) (hx : x ∈ tScope G r h) :
    ∃ k < tDelta G.n * (tZ G.n * tZ G.n),
      ((TA_phi (tZ G.n) k).2.1 = h ∨ (TA_phi (tZ G.n) k).2.2 = h) ∧
      ∑ t ∈ range k, bBits G r (TA_phi (tZ G.n) t) ≤ x ∧
      x < ∑ t ∈ range k, bBits G r (TA_phi (tZ G.n) t) + bBits G r (TA_phi (tZ G.n) k) := by
  unfold tScope scBlocks at hx
  rw [List.mem_flatMap] at hx
  obtain ⟨b, hb, hxb⟩ := hx
  rw [List.mem_filter, TA_bList, List.mem_map] at hb
  obtain ⟨⟨k, hk, rfl⟩, hph⟩ := hb
  have hk := List.mem_range.1 hk
  have hz : 0 < tZ G.n := by
    rcases Nat.eq_zero_or_pos (tZ G.n) with h0 | h0
    · rw [h0] at hk; simp at hk
    · exact h0
  rw [List.mem_map] at hxb
  obtain ⟨t, ht, rfl⟩ := hxb
  have ht := List.mem_range.1 ht
  have hoff : bOff G r (TA_phi (tZ G.n) k) = ∑ t ∈ range k, bBits G r (TA_phi (tZ G.n) t) := by
    unfold bOff
    rw [TA_bIdx, TA_bList, ← List.map_take, List.take_range, min_eq_left hk.le,
      List.map_map]
    exact TA_list_sum k _
  refine ⟨k, hk, by simpa using hph, ?_, ?_⟩ <;> omega

theorem tScope_two (G : Digraph) (r : List ℕ) (x : ℕ) :
    ((List.range (tZ G.n)).filter fun h => decide (x ∈ tScope G r h)).length ≤ 2 := by
  set S := (List.range (tZ G.n)).filter fun h => decide (x ∈ tScope G r h)
  have hnd : S.Nodup := List.nodup_range.filter _
  by_cases h0 : S = []
  · rw [h0]; simp
  obtain ⟨h₀, hh₀⟩ := List.exists_mem_of_ne_nil S h0
  obtain ⟨k₀, -, -, hk₀⟩ := TA_mem_scope G r h₀ x (by simpa [S] using (List.mem_filter.1 hh₀).2)
  rw [← List.toFinset_card_of_nodup hnd]
  calc S.toFinset.card ≤ ({(TA_phi (tZ G.n) k₀).2.1, (TA_phi (tZ G.n) k₀).2.2} : Finset ℕ).card := by
        apply card_le_card
        intro h hh
        rw [List.mem_toFinset] at hh
        obtain ⟨k, -, hkh, hk⟩ := TA_mem_scope G r h x (by simpa [S] using (List.mem_filter.1 hh).2)
        have := TA_partial_uniq (fun t => bBits G r (TA_phi (tZ G.n) t)) k k₀ x hk hk₀
        subst this
        rcases hkh with e | e <;> simp [e]
    _ ≤ 2 := card_le_two

private lemma TA_allLists (k B : ℕ) : (allLists k B).length = (B + 1) ^ k := by
  induction k with
  | zero => simp [allLists]
  | succ k ih =>
    simp only [allLists, List.length_flatMap, List.length_map, ih, TA_list_sum]
    simp [pow_succ, mul_comm]

private lemma TA_clog_le (m : ℕ) : (Nat.clog 2 m : ℝ) ≤ Real.logb 2 m + 1 ∧ 0 ≤ Real.logb 2 m := by
  rcases le_or_gt m 1 with h | h
  · have : Nat.clog 2 m = 0 := Nat.clog_of_right_le_one h 2
    rw [this]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h with h0 | h0 <;> subst h0 <;> simp
  · have h2 : 2 ^ (Nat.clog 2 m).pred < m := Nat.pow_pred_clog_lt_self 2 h
    have h3 : (2 : ℝ) ^ ((Nat.clog 2 m).pred : ℝ) < m := by
      rw [Real.rpow_natCast]; exact_mod_cast h2
    have hm : (0 : ℝ) < m := by positivity
    have h4 : ((Nat.clog 2 m).pred : ℝ) < Real.logb 2 m := by
      rw [Real.lt_logb_iff_rpow_lt (by norm_num) hm]; exact h3
    have h5 : (Nat.clog 2 m : ℝ) ≤ (Nat.clog 2 m).pred + 1 := by
      have : Nat.clog 2 m ≤ (Nat.clog 2 m).pred + 1 := by rw [Nat.pred_eq_sub_one]; omega
      exact_mod_cast this
    refine ⟨by linarith, ?_⟩
    apply Real.logb_nonneg (by norm_num)
    have : (1 : ℝ) < m := by exact_mod_cast h
    linarith

theorem tGuesses_le : ∃ a₃ : ℝ, ∀ G : Digraph, 1 ≤ G.n →
    ((tGuesses G).length : ℝ) ≤ 2 ^ (a₃ * (G.n : ℝ) ^ (2 / 3 : ℝ) * Real.logb 2 (G.n + 4) ^ 2) := by
  refine ⟨8, fun G hn => ?_⟩
  set n := G.n
  set δ := tDelta n
  set z := tZ n
  set k := δ * z * z
  have hlen : (tGuesses G).length ≤ (n + 1) ^ k := by
    unfold tGuesses
    exact (List.length_filter_le _ _).trans (TA_allLists _ _).le
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set y := Real.logb 2 (n + 4)
  have hy2 : (2 : ℝ) ≤ y := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]; norm_num
  -- δ ≤ 2y
  have hδ : (δ : ℝ) ≤ 2 * y := by
    have hc := TA_clog_le (n - 1)
    have hle : Real.logb 2 ((n - 1 : ℕ) : ℝ) ≤ y := by
      rcases Nat.eq_zero_or_pos (n - 1) with h0 | h0
      · rw [h0]; simp; linarith
      · apply Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast h0)
        have : ((n - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
        linarith
    have : (δ : ℝ) ≤ max 1 ((Nat.clog 2 (n - 1) : ℕ) : ℝ) := by
      simp only [δ, tDelta]; push_cast; exact le_rfl
    exact this.trans (max_le (by linarith) (by linarith [hc.1]))
  -- z ≤ 2 n^{1/3}
  have hn0 : (0 : ℝ) < n := by linarith
  set c := (n : ℝ) ^ (1 / 3 : ℝ)
  have hc1 : 1 ≤ c := Real.one_le_rpow hnr (by norm_num)
  have hc3 : c ^ 3 = n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  have hcn : c ≤ n := by
    have : c ≤ c ^ 3 := by
      have : c * 1 ≤ c * c ^ 2 := mul_le_mul_of_nonneg_left (one_le_pow₀ hc1) (by linarith)
      nlinarith
    linarith
  set w := ⌈c⌉₊
  have hwn : w ≤ n := Nat.ceil_le.2 hcn
  have hw3 : n ≤ w ^ 3 := by
    have h1 : c ≤ w := Nat.le_ceil c
    have h2 : (n : ℝ) ≤ (w : ℝ) ^ 3 := by
      rw [← hc3]; exact pow_le_pow_left₀ (by linarith) h1 3
    exact_mod_cast h2
  have hzw : z ≤ w := (TA_tZ n).2 w hwn hw3
  have hz : (z : ℝ) ≤ 2 * c := by
    have h1 : (z : ℝ) ≤ w := by exact_mod_cast hzw
    have h2 : (w : ℝ) < c + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have hc2 : c ^ 2 = (n : ℝ) ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  have hz2 : (z : ℝ) * z ≤ 4 * (n : ℝ) ^ (2 / 3 : ℝ) := by
    rw [← hc2]; have : (0 : ℝ) ≤ z := by positivity
    nlinarith
  -- logb (n+1) ≤ y
  have hl1 : Real.logb 2 ((n : ℝ) + 1) ≤ y :=
    Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)
  have hl0 : 0 ≤ Real.logb 2 ((n : ℝ) + 1) := Real.logb_nonneg (by norm_num) (by linarith)
  have hcast : ((tGuesses G).length : ℝ) ≤ ((n : ℝ) + 1) ^ k := by exact_mod_cast hlen
  refine hcast.trans ?_
  have : ((n : ℝ) + 1) ^ k = (2 : ℝ) ^ (Real.logb 2 ((n : ℝ) + 1) * k) := by
    rw [Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (by linarith),
      Real.rpow_natCast]
  rw [this]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hk : (k : ℝ) = δ * (z * z) := by simp only [k]; push_cast; ring
  rw [hk]
  have hδ0 : (0 : ℝ) ≤ δ := by positivity
  have hzz : (0 : ℝ) ≤ z * z := by positivity
  calc Real.logb 2 ((n : ℝ) + 1) * (δ * (z * z)) ≤ y * (2 * y * (4 * (n : ℝ) ^ (2 / 3 : ℝ))) := by
        gcongr
    _ = 8 * (n : ℝ) ^ (2 / 3 : ℝ) * y ^ 2 := by ring

private lemma TA_filter_mem (S : Finset ℕ) (l : List (ℕ × ℕ × ℕ)) :
    (l.filter fun a => decide (a.1 ∈ S)).length =
      ∑ v ∈ S, (l.filter fun a => decide (a.1 = v)).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.filter_cons]
    by_cases h : a.1 ∈ S
    · simp only [h, decide_true, ite_true, List.length_cons, ih]
      rw [← Finset.sum_erase_add _ _ h]
      rw [← Finset.sum_erase_add _ _ h]
      simp only [decide_true, ite_true, List.length_cons]
      have : ∀ v ∈ S.erase a.1, (if decide (a.1 = v) = true then a :: l.filter (fun a => decide (a.1 = v))
          else l.filter (fun a => decide (a.1 = v))).length = (l.filter (fun a => decide (a.1 = v))).length := by
        intro v hv
        have : a.1 ≠ v := fun e => by simp [e] at hv
        simp [this]
      rw [Finset.sum_congr rfl this]; ring
    · simp only [h, decide_false, Bool.false_eq_true, ite_false, ih]
      apply Finset.sum_congr rfl
      intro v hv
      have : a.1 ≠ v := fun e => h (e ▸ hv)
      simp [this]

private lemma TA_map_getD (l : List (ℕ × ℕ × ℕ)) (d : ℕ × ℕ × ℕ) :
    (List.range l.length).map (fun i => l.getD i d) = l := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [List.getElem?_eq_getElem h2]

private lemma TA_outIdx (G : Digraph) (v : ℕ) :
    (outIdx G v).length = (G.arcs.filter fun a => decide (a.1 = v)).length := by
  conv_rhs => rw [← TA_map_getD G.arcs (0, 0, 0)]
  rw [List.filter_map, List.length_map]
  rfl

private lemma TA_choice (os : List (List ℕ)) :
    (choiceLists os).length = (os.map List.length).prod := by
  induction os with
  | nil => simp [choiceLists]
  | cons o os ih =>
    simp only [choiceLists, List.length_flatMap, List.length_map, ih, List.map_cons, List.prod_cons]
    simp

private lemma TA_branch_nat (G : Digraph) :
    (tBranches G).length ≤ G.arcs.length ^ (highV G).length ∧
      (highV G).length * (tDeg G.n + 1) ≤ G.arcs.length := by
  have hnd : (highV G).Nodup := List.nodup_range.filter _
  have hle : ∀ v, (outIdx G v).length ≤ G.arcs.length := fun v =>
    (List.length_filter_le _ _).trans (by simp)
  constructor
  · unfold tBranches
    rw [List.length_map, TA_choice, List.map_map]
    refine (List.prod_le_pow_length _ G.arcs.length ?_).trans (le_of_eq (by simp))
    intro x hx
    obtain ⟨v, _, rfl⟩ := List.mem_map.1 hx
    exact hle v
  · set S := (highV G).toFinset
    have hS : S.card = (highV G).length := List.toFinset_card_of_nodup hnd
    have h1 : S.card * (tDeg G.n + 1) ≤ ∑ v ∈ S, (outIdx G v).length := by
      rw [← smul_eq_mul]
      apply Finset.card_nsmul_le_sum
      intro v hv
      have := (List.mem_filter.1 (List.mem_toFinset.1 hv)).2
      simp at this; omega
    have h2 : ∑ v ∈ S, (outIdx G v).length ≤ G.arcs.length := by
      simp_rw [TA_outIdx]
      rw [← TA_filter_mem]
      exact List.length_filter_le _ _
    rw [← hS]; omega

private lemma TA_logb_le (x : ℝ) (hx : 0 < x) : Real.logb 2 x ≤ 2 * x := by
  have h1 := Real.log_le_sub_one_of_pos hx
  have h2 := Real.log_two_gt_d9
  rw [Real.logb, div_le_iff₀ (by linarith)]
  nlinarith

theorem tBranches_le (a : ℕ) : ∃ a₄ : ℝ, ∀ G : Digraph, G.WellFormed → 1 ≤ G.n →
    (G.arcs.length : ℝ) ≤ a * G.n * Real.logb 2 (G.n + 4) ^ 2 →
      ((tBranches G).length : ℝ) ≤ 2 ^ (a₄ * G.n / Real.logb 2 (G.n + 4)) := by
  refine ⟨256 * a * (2 * a + 5), fun G _ hn hm => ?_⟩
  obtain ⟨hB, hH⟩ := TA_branch_nat G
  set n := G.n
  set m := G.arcs.length
  set H := (highV G).length
  set Δ := tDeg n
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set y := Real.logb 2 (n + 4)
  have hy2 : (2 : ℝ) ≤ y := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]; norm_num
  have ha0 : (0 : ℝ) ≤ a := by positivity
  have hexp : (0 : ℝ) ≤ 256 * a * (2 * a + 5) * n / y := by positivity
  rcases Nat.eq_zero_or_pos H with hH0 | hH0
  · have : (tBranches G).length ≤ 1 := by rw [hH0] at hB; simpa using hB
    have h1 : ((tBranches G).length : ℝ) ≤ 1 := by exact_mod_cast this
    exact h1.trans (Real.one_le_rpow (by norm_num) hexp)
  -- H ≥ 1
  have hm2 : Δ + 1 ≤ m := by nlinarith
  have hΔ1 : 1 ≤ Δ := Nat.one_le_pow _ _ (by omega)
  have hmr : (2 : ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
  have hBr : ((tBranches G).length : ℝ) ≤ (m : ℝ) ^ H := by exact_mod_cast hB
  refine hBr.trans ?_
  have hpow : (m : ℝ) ^ H = (2 : ℝ) ^ (Real.logb 2 m * H) := by
    rw [Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (by linarith),
      Real.rpow_natCast]
  rw [hpow]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  -- the real estimate
  have hHr : (H : ℝ) * (Δ + 1) ≤ m := by exact_mod_cast hH
  have ha1 : (1 : ℝ) ≤ a := by
    rcases Nat.eq_zero_or_pos a with h0 | h0
    · rw [h0] at hm; simp at hm; linarith
    · exact_mod_cast h0
  have hlogm : Real.logb 2 m ≤ (2 * a + 5) * y := by
    have hpos : (0 : ℝ) < a * n * y ^ 2 := by positivity
    have h1 : Real.logb 2 m ≤ Real.logb 2 (a * n * y ^ 2) :=
      Real.logb_le_logb_of_le (by norm_num) (by linarith) hm
    rw [Real.logb_mul (by positivity) (by positivity), Real.logb_mul (by positivity) (by positivity),
      Real.logb_pow] at h1
    have h2 := TA_logb_le a (by linarith)
    have h3 : Real.logb 2 n ≤ y := Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)
    have h4 := TA_logb_le y (by linarith)
    push_cast at h1
    nlinarith
  have hlogm0 : 0 ≤ Real.logb 2 m := Real.logb_nonneg (by norm_num) (by linarith)
  have hΔy : y ^ 4 ≤ 256 * ((Δ : ℝ) + 1) := by
    have hlam : y ≤ 4 * ((Nat.log 2 n : ℝ) + 1) := by
      have h1 : y ≤ Real.logb 2 (8 * n) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) (by linarith)
      rw [Real.logb_mul (by norm_num) (by linarith)] at h1
      have h8 : Real.logb 2 (8 : ℝ) = 3 := by
        rw [show (8 : ℝ) = 2 ^ (3 : ℝ) by norm_num, Real.logb_rpow (by norm_num) (by norm_num)]
      have h2 : Real.logb 2 n < Nat.log 2 n + 1 := by
        rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by linarith)]
        have := Nat.lt_pow_succ_log_self one_lt_two n
        have h' : ((n : ℕ) : ℝ) < ((2 ^ (Nat.log 2 n + 1) : ℕ) : ℝ) := by exact_mod_cast this
        push_cast at h'
        rw [show ((Nat.log 2 n : ℝ) + 1) = ((Nat.log 2 n + 1 : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_natCast]
        exact h'
      have : (0 : ℝ) ≤ Nat.log 2 n := by positivity
      linarith
    have hΔ : (Δ : ℝ) = ((Nat.log 2 n : ℝ) + 1) ^ 4 := by simp only [Δ, tDeg]; push_cast; ring
    have hy0 : (0 : ℝ) ≤ y := by linarith
    have : y ^ 4 ≤ (4 * ((Nat.log 2 n : ℝ) + 1)) ^ 4 := pow_le_pow_left₀ hy0 hlam 4
    rw [hΔ]; nlinarith
  -- combine: logb m * H * y ≤ 256 a (2a+5) n
  have hy0 : (0 : ℝ) < y := by linarith
  have hD0 : (0 : ℝ) < (Δ : ℝ) + 1 := by positivity
  rw [le_div_iff₀ hy0]
  have key : Real.logb 2 m * H * y * ((Δ : ℝ) + 1) ≤ 256 * a * (2 * a + 5) * n * ((Δ : ℝ) + 1) := by
    calc Real.logb 2 m * H * y * ((Δ : ℝ) + 1) = Real.logb 2 m * y * (H * ((Δ : ℝ) + 1)) := by ring
      _ ≤ ((2 * a + 5) * y) * y * (a * n * y ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hlogm hy0.le) (hHr.trans hm) (by positivity)
            (by positivity)
      _ = a * (2 * a + 5) * n * y ^ 4 := by ring
      _ ≤ a * (2 * a + 5) * n * (256 * ((Δ : ℝ) + 1)) := by gcongr
      _ = _ := by ring
  have := le_of_mul_le_mul_right key hD0
  linarith

end RingCSP.Cont
