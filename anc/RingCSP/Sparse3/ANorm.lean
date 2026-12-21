module

public import RingCSP.Sparse3.APair
public import RingCSP.Sparse3.HBHyp

@[expose] public section

namespace RingCSP.Sparse3

open Finset RingCSPSpecOaiSparsify

private theorem ANorm_lt (n : ℕ) (l : Lit) (h : l.1 < n) : litNat l < 2 * n := by
  unfold litNat; split <;> omega

private theorem ANorm_div (m m' : ℕ) (h : m / 2 = m' / 2) (hne : m ≠ m') : m' = negL m := by
  unfold negL; split <;> omega

private theorem ANorm_complF (e : List ℕ) : complL e = false ↔ ∀ m ∈ e, negL m ∉ e := by
  simp [complL]

/-- The literal lists of `normF F`. -/
private def ANorm_E (F : CNF) : List (List ℕ) :=
  hdedup ((F.map fun C => canonL (C.map litNat)).filter fun e => !complL e)

private theorem ANorm_memE (F : CNF) (e : List ℕ) :
    e ∈ ANorm_E F ↔ (∃ C ∈ F, canonL (C.map litNat) = e) ∧ complL e = false := by
  unfold ANorm_E
  rw [(HBHyp_hdedup _).2]
  simp [List.mem_filter, List.mem_map]

private theorem ANorm_props (n : ℕ) (F : CNF) (hF : OnVars n F) (e : List ℕ) (he : e ∈ ANorm_E F) :
    e.Pairwise (· < ·) ∧ (∀ m ∈ e, m < 2 * n) ∧ ∀ m ∈ e, negL m ∉ e := by
  obtain ⟨⟨C, hC, rfl⟩, hc⟩ := (ANorm_memE F e).1 he
  refine ⟨(HBSet_canonL _).1, ?_, (ANorm_complF _).1 hc⟩
  intro m hm
  have : m ∈ (C.map litNat).toFinset := by
    rw [← (HBSet_canonL _).2]; exact List.mem_toFinset.2 hm
  rw [List.mem_toFinset, List.mem_map] at this
  obtain ⟨l, hl, rfl⟩ := this
  exact ANorm_lt n l (hF C hC l hl)

private theorem ANorm_len (n : ℕ) (e : List ℕ) (hp : e.Pairwise (· < ·)) (hlt : ∀ m ∈ e, m < 2 * n)
    (hc : ∀ m ∈ e, negL m ∉ e) : e.length ≤ n := by
  have hnd : (e.map (· / 2)).Nodup := by
    rw [List.nodup_map_iff_inj_on (List.Pairwise.nodup (hp.imp (fun h => Nat.ne_of_lt h)))]
    intro x hx y hy hxy
    by_contra hne
    exact hc x hx (ANorm_div x y hxy hne ▸ hy)
  have hsub : (e.map (· / 2)).toFinset ⊆ range n := by
    intro v hv
    rw [List.mem_toFinset, List.mem_map] at hv
    obtain ⟨m, hm, rfl⟩ := hv
    have := hlt m hm
    simp only [Finset.mem_range]; omega
  have := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd, List.length_map, Finset.card_range] at this
  exact this

private def ANorm_f (n : ℕ) (e : List ℕ) : Fin n → Fin 3 :=
  fun v => if 2 * v.1 ∈ e then 1 else if 2 * v.1 + 1 ∈ e then 2 else 0

private theorem ANorm_f_mem (n : ℕ) (e e' : List ℕ) (hlt : ∀ m ∈ e, m < 2 * n)
    (hc : ∀ m ∈ e, negL m ∉ e) (hf : ANorm_f n e = ANorm_f n e') (m : ℕ) (hm : m ∈ e) : m ∈ e' := by
  have hv : m / 2 < n := by have := hlt m hm; omega
  have := congrFun hf ⟨m / 2, hv⟩
  unfold ANorm_f at this
  rcases Nat.mod_two_eq_zero_or_one m with h | h
  · have h2 : 2 * (m / 2) = m := by omega
    simp only [h2, hm, ite_true] at this
    split_ifs at this with h3 h4
    · exact h3
    · exact absurd this (by decide)
    · exact absurd this (by decide)
  · have h2 : 2 * (m / 2) + 1 = m := by omega
    have hn : 2 * (m / 2) ∉ e := by
      intro h'
      apply hc _ h'
      have : negL (2 * (m / 2)) = m := by unfold negL; split <;> omega
      rw [this]; exact hm
    simp only [h2, hm, hn, ite_true, ite_false] at this
    split_ifs at this with h3 h4
    · exact absurd this (by decide)
    · exact h4
    · exact absurd this (by decide)

theorem ANorm_main (k n : ℕ) (F : CNF) (hn : n < k) (hF : OnVars n F) :
    OnVars n (normF F) ∧ IsK k (normF F) ∧ (normF F).length ≤ 3 ^ n ∧
      (∀ v, occ (normF F) v ≤ 3 ^ n) ∧ ∀ a : ℕ → Bool, Sat a F ↔ Sat a (normF F) := by
  have hN : normF F = (ANorm_E F).map fun e => e.map natLit := rfl
  have hlen : (normF F).length ≤ 3 ^ n := by
    rw [hN, List.length_map, ← List.toFinset_card_of_nodup (show (ANorm_E F).Nodup from (HBHyp_hdedup _).1)]
    have := Finset.card_le_card_of_injOn (ANorm_f n) (s := (ANorm_E F).toFinset)
      (t := (Finset.univ : Finset (Fin n → Fin 3))) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
      (by
        intro e he e' he' hf
        rw [Finset.mem_coe, List.mem_toFinset] at he he'
        obtain ⟨hp, hlt, hc⟩ := ANorm_props n F hF e he
        obtain ⟨hp', hlt', hc'⟩ := ANorm_props n F hF e' he'
        rw [HBSet_ext e e' hp hp']
        ext m
        simp only [List.mem_toFinset]
        exact ⟨ANorm_f_mem n e e' hlt hc hf m, ANorm_f_mem n e' e hlt' hc' hf.symm m⟩)
    simpa [Fintype.card_fun] using this
  refine ⟨?_, ?_, hlen, ?_, ?_⟩
  · intro C hC l hl
    rw [hN, List.mem_map] at hC
    obtain ⟨e, he, rfl⟩ := hC
    rw [List.mem_map] at hl
    obtain ⟨m, hm, rfl⟩ := hl
    have := (ANorm_props n F hF e he).2.1 m hm
    show m / 2 < n
    omega
  · intro C hC
    rw [hN, List.mem_map] at hC
    obtain ⟨e, he, rfl⟩ := hC
    obtain ⟨hp, hlt, hc⟩ := ANorm_props n F hF e he
    rw [List.length_map]
    have := ANorm_len n e hp hlt hc
    omega
  · intro v
    exact le_trans (List.length_filter_le _ _) hlen
  · intro a
    -- the clause condition through `canonL`
    have hP : ∀ C : Clause, (∃ m ∈ canonL (C.map litNat), satLit a (natLit m)) ↔ ∃ l ∈ C, satLit a l := by
      intro C
      have hmem : ∀ m, m ∈ canonL (C.map litNat) ↔ m ∈ C.map litNat := by
        intro m
        rw [← List.mem_toFinset, (HBSet_canonL _).2, List.mem_toFinset]
      simp only [hmem, List.mem_map]
      constructor
      · rintro ⟨_, ⟨l, hl, rfl⟩, h⟩
        exact ⟨l, hl, by rwa [ALit_natLit] at h⟩
      · rintro ⟨l, hl, h⟩
        exact ⟨_, ⟨l, hl, rfl⟩, by rwa [ALit_natLit]⟩
    have hT : ∀ e : List ℕ, complL e = true → ∃ m ∈ e, satLit a (natLit m) := by
      intro e he
      simp only [complL, List.any_eq_true, List.contains_iff_mem] at he
      obtain ⟨m, hm, hm'⟩ := he
      by_cases h : satLit a (natLit m)
      · exact ⟨m, hm, h⟩
      · refine ⟨negL m, hm', ?_⟩
        rw [(ALit_negL m).1]
        unfold satLit at h ⊢
        cases hb : (natLit m).2 <;> simp_all
    constructor
    · intro hs C hC
      rw [hN, List.mem_map] at hC
      obtain ⟨e, he, rfl⟩ := hC
      obtain ⟨⟨C', hC', rfl⟩, _⟩ := (ANorm_memE F e).1 he
      obtain ⟨m, hm, h⟩ := (hP C').2 (hs C' hC')
      exact ⟨_, List.mem_map_of_mem hm, h⟩
    · intro hs C hC
      rw [← hP]
      cases hc : complL (canonL (C.map litNat))
      · have he : canonL (C.map litNat) ∈ ANorm_E F := (ANorm_memE F _).2 ⟨⟨C, hC, rfl⟩, hc⟩
        obtain ⟨l, hl, h⟩ := hs _ (hN ▸ List.mem_map_of_mem he)
        rw [List.mem_map] at hl
        obtain ⟨m, hm, rfl⟩ := hl
        exact ⟨m, hm, h⟩
      · exact hT _ hc

end RingCSP.Sparse3
