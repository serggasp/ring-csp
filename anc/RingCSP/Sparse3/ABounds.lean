module

public import RingCSP.Sparse3.APair
public import RingCSP.Sparse3.HSpec

@[expose] public section

namespace RingCSP.Sparse3

open Finset RingCSPSpecOaiSparsify RingCSPSpecSparsify

theorem ABounds_nonempty (F : CNF) (h0 : F.contains [] = false) : ∀ C ∈ F, C ≠ [] := by
  intro C hC hCe
  subst hCe
  have h1 := List.contains_iff_mem.2 hC
  rw [h0] at h1
  exact absurd h1 (by decide)

theorem ABounds_lit_lt (n : ℕ) (l : Lit) (hl : l.1 < n) : litNat l < 2 * n := by
  unfold litNat
  split_ifs <;> omega

theorem ABounds_split {α : Type} (L : List α) (p q r : α → Bool)
    (h : ∀ a ∈ L, p a = true → q a = true ∨ r a = true) :
    (L.filter p).length ≤ (L.filter q).length + (L.filter r).length := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have ih' := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    have ha := h a (by simp)
    by_cases hp : p a = true <;> by_cases hq : q a = true <;> by_cases hr : r a = true <;>
      simp_all <;> omega

theorem ABounds_gamma_nonneg (k : ℕ) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    0 ≤ hsGamma k ε := by
  unfold hsGamma
  apply mul_nonneg (by norm_num)
  apply pow_nonneg
  apply mul_nonneg (by positivity)
  apply Real.logb_nonneg (by norm_num)
  rw [le_div_iff₀ hε0]
  linarith [Real.add_one_le_exp 1]

theorem ABounds_wf (k n : ℕ) (F : CNF) (hk : 2 ≤ k) (hF : OnVars n F) (hK : IsK k F)
    (h0 : F.contains [] = false) : HsWF (2 * n) k (litHG n F) := by
  unfold HsWF
  intro E hE
  unfold litHG at hE
  rcases List.mem_append.mp hE with hE | hE
  · obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hE
    refine ⟨fun h => ABounds_nonempty F h0 C hC (List.map_eq_nil_iff.mp h), ?_, ?_⟩
    · calc (C.map litNat).toFinset.card ≤ (C.map litNat).length := List.toFinset_card_le _
        _ = C.length := List.length_map _
        _ ≤ k := hK C hC
    · intro v hv
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hv
      exact ABounds_lit_lt n l (hF C hC l hl)
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hE
    rw [List.mem_range] at hv
    refine ⟨List.cons_ne_nil _ _, ?_, ?_⟩
    · calc ([2 * v, 2 * v + 1] : List ℕ).toFinset.card ≤ ([2 * v, 2 * v + 1] : List ℕ).length :=
            List.toFinset_card_le _
        _ = 2 := rfl
        _ ≤ k := hk
    · intro w hw
      simp at hw
      omega

theorem ABounds_entry (k n t : ℕ) (F : CNF) (hk : 2 ≤ k) (hkn : k ≤ n) (hF : OnVars n F)
    (hK : IsK k F) (h0 : F.contains [] = false) (L : List (List ℕ × List (List ℕ)))
    (hL : HsListSpec (2 * n) k (2 ^ (t + 1)) (litHG n F) L) (x : List ℕ × List (List ℕ))
    (hx : x ∈ L) :
    OnVars n (cnfOfPair x) ∧ IsK k (cnfOfPair x) ∧
      ((cnfOfPair x).length : ℝ) ≤ (1 + 3 * hsGamma k (1 / (2 : ℝ) ^ (t + 1))) * n + 3 ^ k ∧
      ∀ v, occ (cnfOfPair x) v ≤ 2 * hsDelta k (1 / (2 : ℝ) ^ (t + 1)) + 1 + 3 ^ k := by
  have hcast : ((2 ^ (t + 1) : ℕ) : ℝ) = (2 : ℝ) ^ (t + 1) := by norm_num
  have hε0 : (0 : ℝ) < 1 / (2 : ℝ) ^ (t + 1) := by positivity
  have hε1 : (1 : ℝ) / (2 : ℝ) ^ (t + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact one_le_pow₀ (by norm_num)
  have hγ0 := ABounds_gamma_nonneg k (1 / (2 : ℝ) ^ (t + 1)) hε0 hε1
  have hL' := hL
  unfold HsListSpec at hL'
  obtain ⟨-, hxs, hpart, -⟩ := hL'
  rw [hcast] at hxs
  obtain ⟨hpw, hxv, -, hEs, hlenE, hdeg⟩ := hxs x hx
  simp only [Nat.cast_mul, Nat.cast_ofNat] at hlenE
  have hnd1 : x.1.Nodup := hpw.imp (fun h => ne_of_lt h)
  have hsub : x.1.toFinset ⊆ range (2 * n) := by
    intro m hm
    rw [Finset.mem_range]
    exact hxv m (List.mem_toFinset.mp hm)
  -- no pair `{2v, 2v+1}` lies in `x.1` (the partition property at `I = x.1`)
  have hind : ∀ E ∈ litHG n F, ¬ E.toFinset ⊆ x.1.toFinset := by
    intro E hEE
    refine (hpart x.1.toFinset hsub).mpr ⟨x, hx, subset_refl _, fun E' hE' hsub' => ?_⟩ E hEE
    rw [Finset.sdiff_self] at hsub'
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil E' (hEs E' hE').1
    have := hsub' (List.mem_toFinset.mpr ha)
    simp at this
  have hpair : ∀ v, v < n → ¬ ([2 * v, 2 * v + 1] : List ℕ).toFinset ⊆ x.1.toFinset := by
    intro v hv
    have hmem : ([2 * v, 2 * v + 1] : List ℕ) ∈ litHG n F := by
      unfold litHG
      exact List.mem_append_right _ (List.mem_map.mpr ⟨v, List.mem_range.mpr hv, rfl⟩)
    exact hind _ hmem
  have hindep : ∀ v, v < n → ¬ (2 * v ∈ x.1 ∧ 2 * v + 1 ∈ x.1) := by
    rintro v hv ⟨h1, h2⟩
    apply hpair v hv
    intro w hw
    have hw' : w = 2 * v ∨ w = 2 * v + 1 := by simpa using hw
    rcases hw' with rfl | rfl
    · exact List.mem_toFinset.mpr h1
    · exact List.mem_toFinset.mpr h2
  have hpairs : ∀ a ∈ x.1, ∀ b ∈ x.1, a / 2 = b / 2 → a = b := by
    intro a ha b hb hab
    by_contra hne
    have ha' := hxv a ha
    have hb' := hxv b hb
    have hcase : (a = 2 * (a / 2) ∧ b = 2 * (a / 2) + 1) ∨
        (a = 2 * (a / 2) + 1 ∧ b = 2 * (a / 2)) := by omega
    rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hindep (a / 2) (by omega) ⟨by rw [← h1]; exact ha, by rw [← h2]; exact hb⟩
    · exact hindep (a / 2) (by omega) ⟨by rw [← h2]; exact hb, by rw [← h1]; exact ha⟩
  have hlen1 : x.1.length ≤ n := by
    rw [← List.toFinset_card_of_nodup hnd1]
    have hinj : Set.InjOn (fun m : ℕ => m / 2) (x.1.toFinset : Set ℕ) := by
      intro a ha b hb hab
      exact hpairs a (List.mem_toFinset.mp (Finset.mem_coe.mp ha)) b
        (List.mem_toFinset.mp (Finset.mem_coe.mp hb)) hab
    have hmap : Set.MapsTo (fun m : ℕ => m / 2) (x.1.toFinset : Set ℕ) (range n : Set ℕ) := by
      intro a ha
      have := hxv a (List.mem_toFinset.mp (Finset.mem_coe.mp ha))
      simp only [Finset.mem_coe, Finset.mem_range]
      omega
    have := Finset.card_le_card_of_injOn (fun m : ℕ => m / 2) hmap hinj
    simpa using this
  have hU : ∀ v, (x.1.filter fun m => m / 2 == v).length ≤ 1 := by
    intro v
    rw [← List.toFinset_card_of_nodup (hnd1.filter _), Finset.card_le_one]
    intro a ha b hb
    rw [List.mem_toFinset, List.mem_filter] at ha hb
    have h1 : a / 2 = v := by simpa using ha.2
    have h2 : b / 2 = v := by simpa using hb.2
    exact hpairs a ha.1 b hb.1 (h1.trans h2.symm)
  have hocc : ∀ v, occ (cnfOfPair x) v ≤ 2 * hsDelta k (1 / (2 : ℝ) ^ (t + 1)) + 1 + 3 ^ k := by
    intro v
    have hA : ((x.1.map fun m => [natLit (negL m)]).filter
        fun C => C.any fun l => l.1 == v).length ≤ 1 := by
      rw [List.filter_map, List.length_map]
      have hf : ∀ m, ((fun C : Clause => C.any fun l => l.1 == v) ∘
          fun m => [natLit (negL m)]) m = (m / 2 == v) := by
        intro m
        have h1 : (natLit (negL m)).1 = m / 2 := (ALit_negL m).2.2.2
        simp only [Function.comp, List.any_cons, List.any_nil, Bool.or_false, h1]
      have hfilt : x.1.filter ((fun C : Clause => C.any fun l => l.1 == v) ∘
          fun m => [natLit (negL m)]) = x.1.filter (fun m => m / 2 == v) :=
        List.filter_congr (fun m _ => hf m)
      rw [hfilt]
      exact hU v
    have hB : (((x.2.filter fun e => !complL e).map fun e => e.map natLit).filter
        fun C => C.any fun l => l.1 == v).length ≤ 2 * hsDelta k (1 / (2 : ℝ) ^ (t + 1)) := by
      rw [List.filter_map, List.length_map, List.filter_filter]
      refine le_trans (ABounds_split x.2 _ (fun E => decide (2 * v ∈ E))
        (fun E => decide (2 * v + 1 ∈ E)) ?_) ?_
      · intro E hE hp
        simp only [Function.comp, Bool.and_eq_true, List.any_eq_true, List.mem_map,
          beq_iff_eq] at hp
        obtain ⟨⟨l, ⟨m, hm, rfl⟩, hl⟩, -⟩ := hp
        have hl' : m / 2 = v := hl
        have hmv : m = 2 * v ∨ m = 2 * v + 1 := by omega
        rcases hmv with rfl | rfl
        · exact Or.inl (decide_eq_true hm)
        · exact Or.inr (decide_eq_true hm)
      · have h1 := hdeg (2 * v)
        have h2 := hdeg (2 * v + 1)
        omega
    unfold occ cnfOfPair
    rw [List.filter_append, List.length_append]
    refine le_trans (Nat.add_le_add hA hB) ?_
    have h3 : 0 ≤ 3 ^ k := Nat.zero_le _
    omega
  have hlen : ((cnfOfPair x).length : ℝ) ≤
      (1 + 3 * hsGamma k (1 / (2 : ℝ) ^ (t + 1))) * n + 3 ^ k := by
    have hnat : (cnfOfPair x).length ≤ x.1.length + x.2.length := by
      unfold cnfOfPair
      rw [List.length_append, List.length_map, List.length_map]
      have := List.length_filter_le (fun e => !complL e) x.2
      omega
    have hreal : ((cnfOfPair x).length : ℝ) ≤ (x.1.length : ℝ) + (x.2.length : ℝ) := by
      exact_mod_cast hnat
    have hl1 : (x.1.length : ℝ) ≤ n := by exact_mod_cast hlen1
    have hkn' : (k : ℝ) ≤ n := by exact_mod_cast hkn
    have hpow : (0 : ℝ) ≤ 3 ^ k := by positivity
    have hγk : hsGamma k (1 / (2 : ℝ) ^ (t + 1)) * k ≤ hsGamma k (1 / (2 : ℝ) ^ (t + 1)) * n :=
      mul_le_mul_of_nonneg_left hkn' hγ0
    nlinarith [hlenE, hγk, hreal, hl1, hpow]
  have hV : OnVars n (cnfOfPair x) := by
    intro C hC l hl
    unfold cnfOfPair at hC
    rcases List.mem_append.mp hC with hC | hC
    · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hC
      rw [List.mem_singleton.mp hl]
      have h1 : (natLit (negL m)).1 = m / 2 := (ALit_negL m).2.2.2
      show (natLit (negL m)).1 < n
      rw [h1]
      have := hxv m hm
      omega
    · obtain ⟨E, hE, rfl⟩ := List.mem_map.mp hC
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hl
      have := (hEs E (List.mem_filter.mp hE).1).2.2.2.1 m hm
      show m / 2 < n
      omega
  have hK' : IsK k (cnfOfPair x) := by
    intro C hC
    unfold cnfOfPair at hC
    rcases List.mem_append.mp hC with hC | hC
    · obtain ⟨m, -, rfl⟩ := List.mem_map.mp hC
      simp only [List.length_singleton]
      omega
    · obtain ⟨E, hE, rfl⟩ := List.mem_map.mp hC
      rw [List.length_map]
      exact (hEs E (List.mem_filter.mp hE).1).2.2.1
  exact ⟨hV, hK', hlen, hocc⟩

end RingCSP.Sparse3
