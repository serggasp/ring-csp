module

public import RingCSP.Steps.S33Params
import VariableBound.Params.Ineq

@[expose] public section

namespace RingCSP.Steps

open Finset RingCSPSpecSteps PaddedDescent.F Groundwork

private theorem S32_count (L : List (List ℕ)) (p : List ℕ → Bool) :
    (Finset.univ.filter fun j : Fin L.length => p (L.get j) = true).card = (L.filter p).length := by
  rw [Finset.card_filter]
  induction L with
  | nil => simp
  | cons a L ih =>
    have := Fin.sum_univ_succ (n := L.length) (fun i => if p ((a :: L).get i) = true then 1 else 0)
    simp only [List.length_cons] at this ⊢
    rw [this]
    simp only [List.get_eq_getElem, Fin.val_zero, List.getElem_cons_zero,
      Fin.val_succ, List.getElem_cons_succ] at ih ⊢
    rw [ih, List.filter_cons]
    split <;> simp_all; omega

private theorem S32_card (n : ℕ) (F : FmlS) (hF : FmlOK n F) : (fmlSet n F).card = F.length := by
  unfold fmlSet
  rw [List.toFinset_card_of_nodup hF.1, List.length_map]

private theorem S32_m_le (n k Δ : ℕ) (Φ : Finset (Clause n)) (hk : ∀ E ∈ Φ, ClauseOK k E)
    (hΔ : ∀ v : Fin n, (Φ.filter fun E => v ∈ cvars E).card ≤ Δ) : Φ.card ≤ Δ * n := by
  classical
  have hsub : Φ ⊆ (Finset.univ : Finset (Fin n)).biUnion fun v => Φ.filter fun E => v ∈ cvars E := by
    intro E hE
    obtain ⟨l, hl⟩ := (hk E hE).1
    rw [Finset.mem_biUnion]
    refine ⟨l.1, Finset.mem_univ _, Finset.mem_filter.2 ⟨hE, ?_⟩⟩
    unfold cvars
    exact Finset.mem_image_of_mem _ hl
  calc Φ.card ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ v : Fin n, (Φ.filter fun E => v ∈ cvars E).card := Finset.card_biUnion_le
    _ ≤ ∑ _v : Fin n, Δ := Finset.sum_le_sum fun v _ => hΔ v
    _ = Δ * n := by simp [mul_comm]

/-- Membership of `toCl (F.get i)` in a check is membership of the index `i`. -/
private theorem S32_mem (n : ℕ) (F : FmlS) (hF : FmlOK n F) (l : List ℕ) (i : Fin F.length) :
    toCl n (F.get i) ∈ ((l.filterMap fun i => F[i]?).map (toCl n)).toFinset ↔ (i : ℕ) ∈ l := by
  simp only [List.mem_toFinset, List.mem_map, List.mem_filterMap]
  constructor
  · rintro ⟨C, ⟨i', hi', hC⟩, hE⟩
    obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.1 hC
    have := (List.Nodup.getElem_inj_iff hF.1 (i := i') (j := i)
      (hi := by simpa using hlt) (hj := by simp)).1 (by simpa using hE)
    exact this ▸ hi'
  · intro hi
    exact ⟨F.get i, ⟨i, hi, by simp⟩, rfl⟩

theorem light_of_struct (n k Δ nb : ℕ) (F : FmlS) (hF : FmlOK n F) (hS : SettingP n k Δ nb (fmlSet n F))
    (hm : nb < (fmlSet n F).card) (L : List (List ℕ))
    (hL : VariableBound.StructD F.length nb (parA n nb F).2.2.1 (parA n nb F).2.2.2 L) :
    Light n Δ (fmlSet n F) (chkOf n F L) := by
  classical
  obtain ⟨hR, hT, h10, htb⟩ := parA_spec n k Δ nb F hF hS hm
  obtain ⟨_, hk, hΔ, hn40, hdeg, _, h1, _⟩ := hS
  obtain ⟨hLlen, hLl, hLload⟩ := hL
  have hcard := S32_card n F hF
  have hmΔ : F.length ≤ Δ * n := hcard ▸ S32_m_le n k Δ _ hk hdeg
  have hlg : 2 ≤ Real.logb 2 (2 * Δ) := VariableBound.Ineq.two_le_lg hΔ
  refine ⟨hLlen.trans h10, ?_, ?_, ?_⟩
  · intro j E hE
    simp only [chkOf, List.mem_toFinset, List.mem_map, List.mem_filterMap] at hE
    obtain ⟨C, ⟨i, _, hC⟩, rfl⟩ := hE
    unfold fmlSet
    exact List.mem_toFinset.2 (List.mem_map_of_mem (List.mem_of_getElem? hC))
  · intro j
    have hle : (chkOf n F L j).card ≤ (L.get j).length := by
      unfold chkOf
      refine (List.toFinset_card_le _).trans ?_
      rw [List.length_map]
      exact List.length_filterMap_le _ _
    obtain ⟨_, _, hs⟩ := hLl (L.get j) (List.get_mem L j)
    have hnb : (n : ℝ) < 2 * Real.logb 2 (2 * Δ) * nb := by
      rw [div_lt_iff₀ (by linarith)] at h1; linarith
    have hs' : (nb : ℝ) * (L.get j).length ≤ 16 * F.length := by exact_mod_cast hs
    have hm' : (F.length : ℝ) ≤ Δ * n := by exact_mod_cast hmΔ
    have hΔ' : (2 : ℝ) ≤ Δ := by exact_mod_cast hΔ
    have hnbpos : (0 : ℝ) < nb := by
      have : (0 : ℝ) ≤ n := by positivity
      nlinarith
    have hle' : ((chkOf n F L j).card : ℝ) ≤ (L.get j).length := by exact_mod_cast hle
    have : (nb : ℝ) * (L.get j).length < nb * (32 * Δ * Real.logb 2 (2 * Δ)) := by
      nlinarith
    have := lt_of_mul_lt_mul_left this hnbpos.le
    linarith
  · intro E hE
    unfold fmlSet at hE
    obtain ⟨C, hC, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hE)
    obtain ⟨i, rfl⟩ := List.get_of_mem hC
    have heq : (univ.filter fun j => toCl n (F.get i) ∈ chkOf n F L j) =
        univ.filter fun j : Fin L.length => (L.get j).contains (i : ℕ) = true := by
      ext j
      simp only [mem_filter, mem_univ, true_and, chkOf, S32_mem n F hF, List.contains_iff_mem]
    rw [heq, S32_count L (fun l => l.contains (i : ℕ))]
    have h := hLload i i.2
    have h' : (((L.filter fun l => l.contains (i : ℕ)).length : ℕ) : ℝ) ≤ (parA n nb F).2.2.2 + 2 := by
      exact_mod_cast h
    rw [hcard]
    linarith

end RingCSP.Steps
