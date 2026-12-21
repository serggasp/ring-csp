module

public import RingCSP.Par.IsoSingular
public import RingCSP.Par.IsoExists

@[expose] public section

namespace RingCSP.Par

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecWRate RingCSPSpecParity

open Classical in
theorem isolation_card {n K : ℕ} (𝓕 : Finset (Finset (Fin n))) (h : 𝓕.Nonempty) :
    (K - n) * K ^ n ≤
      K * (Finset.univ.filter fun ω : Fin n → Fin K => IsoUnique 𝓕 ω).card := by
  classical
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n → Fin K))) (p := fun ω => IsoUnique 𝓕 ω)
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at hsplit
  have hsub : Finset.univ.filter (fun ω : Fin n → Fin K => ¬ IsoUnique 𝓕 ω) ⊆
      Finset.univ.biUnion fun v : Fin n =>
        Finset.univ.filter fun ω : Fin n → Fin K => Singular 𝓕 ω v := by
    intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
    obtain ⟨v, hv⟩ := exists_singular_of_not_isoUnique 𝓕 h ω hω
    simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
    exact ⟨v, hv⟩
  have hbad : (Finset.univ.filter (fun ω : Fin n → Fin K => ¬ IsoUnique 𝓕 ω)).card * K
      ≤ n * K ^ n := by
    have hc := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    calc _ ≤ (∑ v : Fin n, (Finset.univ.filter fun ω : Fin n → Fin K =>
            Singular 𝓕 ω v).card) * K := Nat.mul_le_mul_right _ hc
      _ = ∑ v : Fin n, (Finset.univ.filter fun ω : Fin n → Fin K =>
            Singular 𝓕 ω v).card * K := Finset.sum_mul _ _ _
      _ ≤ ∑ _v : Fin n, K ^ n := Finset.sum_le_sum fun v _ => card_singular_mul_le 𝓕 v
      _ = n * K ^ n := by simp
  set G := (Finset.univ.filter fun ω : Fin n → Fin K => IsoUnique 𝓕 ω).card
  set B := (Finset.univ.filter (fun ω : Fin n → Fin K => ¬ IsoUnique 𝓕 ω)).card
  set P := K ^ n
  have hKG : K * G + K * B = K * P := by rw [← mul_add, hsplit]
  rcases le_total n K with hle | hle
  · have hkn : (K - n) * P + n * P = K * P := by rw [← add_mul, Nat.sub_add_cancel hle]
    nlinarith
  · have : K - n = 0 := by omega
    rw [this, zero_mul]
    exact Nat.zero_le _

theorem prob_isoUnique {n : ℕ} (𝓕 : Finset (Finset (Fin n))) (h : 𝓕.Nonempty) :
    1 / 2 ≤ prob (n := n) (fun ω => IsoUnique 𝓕 ω) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · unfold prob
    classical
    obtain ⟨X, hX⟩ := h
    have hmem : (fun i : Fin 0 => i.elim0 : Fin 0 → Fin (2 * 0)) ∈
        Finset.univ.filter fun ω : Fin 0 → Fin (2 * 0) => IsoUnique 𝓕 ω := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, X, hX, fun Y _ hne => ?_⟩
      exact absurd (by ext x; exact x.elim0) hne
    have hpos := Finset.card_pos.mpr ⟨_, hmem⟩
    have hpos' : (1 : ℚ) ≤ ((Finset.univ.filter fun ω : Fin 0 → Fin (2 * 0) =>
        IsoUnique 𝓕 ω).card : ℚ) := by exact_mod_cast hpos
    have hc : Fintype.card (Fin 0 → Fin (2 * 0)) = 1 := by simp
    rw [hc, Nat.cast_one, div_one]
    linarith
  · classical
    have h1 := isolation_card (K := 2 * n) 𝓕 h
    have h2 : 2 * n - n = n := by omega
    rw [h2] at h1
    have h3 : n * (2 * n) ^ n ≤ n * (2 * (Finset.univ.filter fun ω : Fin n → Fin (2 * n) =>
        IsoUnique 𝓕 ω).card) := by
      linarith [h1]
    have h4 := Nat.le_of_mul_le_mul_left h3 hn
    unfold prob
    simp only [Fintype.card_fun, Fintype.card_fin]
    rw [le_div_iff₀ (by positivity)]
    have h5 : ((2 * n) ^ n : ℚ) ≤ 2 * ((Finset.univ.filter fun ω : Fin n → Fin (2 * n) =>
        IsoUnique 𝓕 ω).card : ℚ) := by
      exact_mod_cast h4
    push_cast at h5 ⊢
    linarith

end RingCSP.Par
