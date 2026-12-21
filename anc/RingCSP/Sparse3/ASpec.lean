module

public import RingCSP.Sparse3.ANorm
public import RingCSP.Sparse3.ABounds
public import RingCSP.Sparse3.HBFrozen

@[expose] public section

namespace RingCSP.Sparse3

open Finset RingCSPSpecOaiSparsify RingCSPSpecSparsify

private theorem ASpec_gamma_nonneg (k t : ℕ) : 0 ≤ hsGamma k (1 / (2 : ℝ) ^ (t + 1)) := by
  unfold hsGamma
  have hp : (0 : ℝ) < 1 / (2 : ℝ) ^ (t + 1) := by positivity
  have hle : (1 / (2 : ℝ) ^ (t + 1)) ≤ 1 := by
    rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  have hlog : 0 ≤ Real.logb 2 (4 * Real.exp 1 / (1 / (2 : ℝ) ^ (t + 1))) := by
    apply Real.logb_nonneg (by norm_num)
    rw [le_div_iff₀ hp]
    have : (1 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ); linarith
    nlinarith
  have : 0 ≤ 64 * (k : ℝ) ^ 2 / (1 / (2 : ℝ) ^ (t + 1)) := by positivity
  have := mul_nonneg this hlog
  positivity

private theorem ASpec_len (n k t : ℕ) (x : ℝ) (hx : x ≤ (2 : ℝ) ^ ((2 * n + k : ℝ) / (2 ^ (t + 1) : ℕ))) :
    x ≤ (2 : ℝ) ^ ((n : ℝ) / 2 ^ t) * 2 ^ k := by
  refine hx.trans ?_
  have hsplit : ((2 * n + k : ℝ) / (2 ^ (t + 1) : ℕ)) = (n : ℝ) / 2 ^ t + (k : ℝ) / 2 ^ (t + 1) := by
    push_cast; rw [pow_succ]; field_simp
  rw [hsplit, Real.rpow_add (by norm_num)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Real.rpow_natCast 2 k]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  apply div_le_self (by positivity) (one_le_pow₀ (by norm_num))

theorem ASpec_main (k n t : ℕ) (F : CNF) (hk : 2 ≤ k) (hn : 1 ≤ n) (ht : 1 ≤ t)
    (hF : OnVars n F) (hK : IsK k F) :
    ((lemAList k n t F).length : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / 2 ^ t) * 2 ^ k ∧
    (∀ G ∈ lemAList k n t F, OnVars n G ∧ IsK k G ∧
      (G.length : ℝ) ≤ (1 + 3 * hsGamma k (1 / (2 : ℝ) ^ (t + 1))) * n + 3 ^ k ∧
      ∀ v, occ G v ≤ 2 * hsDelta k (1 / (2 : ℝ) ^ (t + 1)) + 1 + 3 ^ k) ∧
    (∀ a : ℕ → Bool, Sat a F ↔ ∃ G ∈ lemAList k n t F, Sat a G) ∧
    (∀ (a : ℕ → Bool) (i j : ℕ) (hi : i < (lemAList k n t F).length)
        (hj : j < (lemAList k n t F).length),
      Sat a (lemAList k n t F)[i] → Sat a (lemAList k n t F)[j] → i = j) := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) / 2 ^ t) * 2 ^ k := by positivity
  by_cases hnk : n < k
  · have hdef : lemAList k n t F = [normF F] := by simp [lemAList, hnk]
    rw [hdef]
    obtain ⟨h1, h2, h3, h4, h5⟩ := ANorm_main k n F hnk hF
    have h3k : (3 : ℕ) ^ n ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) hnk.le
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [List.length_singleton, Nat.cast_one]
      exact one_le_mul_of_one_le_of_one_le
        (Real.one_le_rpow (by norm_num) (by positivity)) (one_le_pow₀ (by norm_num))
    · intro G hG
      rw [List.mem_singleton] at hG
      subst hG
      refine ⟨h1, h2, ?_, fun v => ?_⟩
      · have hg := ASpec_gamma_nonneg k t
        have : ((normF F).length : ℝ) ≤ 3 ^ k := by exact_mod_cast h3.trans h3k
        have : 0 ≤ (1 + 3 * hsGamma k (1 / (2 : ℝ) ^ (t + 1))) * n := by positivity
        linarith
      · have := h4 v; omega
    · intro a; rw [h5 a]; simp
    · intro a i j hi hj _ _
      simp only [List.length_singleton] at hi hj
      omega
  · have hkn : k ≤ n := by omega
    by_cases h0 : F.contains [] = true
    · have hdef : lemAList k n t F = [] := by rw [lemAList]; simp only [hnk, h0, ↓reduceIte]
      rw [hdef]
      refine ⟨by simpa using hpos.le, by simp, ?_, by simp⟩
      intro a
      simp only [List.not_mem_nil, false_and, exists_false, iff_false]
      intro hs
      obtain ⟨l, hl, _⟩ := hs [] (List.contains_iff_mem.1 h0)
      simp at hl
    · have h0' : F.contains [] = false := by simpa using h0
      have hdef : lemAList k n t F =
          (hsListL (2 * n) k (2 ^ (t + 1)) (litHG n F)).map cnfOfPair := by
        rw [lemAList]; simp only [hnk, h0', ↓reduceIte, Bool.false_eq_true]
      rw [hdef]
      set L := hsListL (2 * n) k (2 ^ (t + 1)) (litHG n F) with hLdef
      have hL : HsListSpec (2 * n) k (2 ^ (t + 1)) (litHG n F) L :=
        HBFrozen_main (2 * n) k (2 ^ (t + 1)) (litHG n F) hk (Nat.one_le_two_pow)
          (ABounds_wf k n F hk hF hK h0')
      obtain ⟨hlen, hshape, hpart, huniq⟩ := hL
      have hsat : ∀ (a : ℕ → Bool) (x : List ℕ × List (List ℕ)), x ∈ L →
          (Sat a (cnfOfPair x) ↔ x.1.toFinset ⊆ APair_fs n a ∧
            ∀ E ∈ x.2, ¬ E.toFinset ⊆ APair_fs n a \ x.1.toFinset) := by
        intro a x hx
        obtain ⟨_, h1, _, h2, _, _⟩ := hshape x hx
        exact APair_satPair n x h1 (fun E hE => (h2 E hE).2.2.2.1)
          (fun E hE => (h2 E hE).2.2.2.2) a
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [List.length_map]
        apply ASpec_len n k t
        convert hlen using 3
        push_cast; ring
      · intro G hG
        rw [List.mem_map] at hG
        obtain ⟨x, hx, rfl⟩ := hG
        exact ABounds_entry k n t F hk hkn hF hK h0' L (hLdef ▸ ⟨hlen, hshape, hpart, huniq⟩) x hx
      · intro a
        rw [APair_satF n F hF a, hpart _ (APair_fs_sub n a)]
        simp only [List.mem_map, exists_exists_and_eq_and]
        constructor
        · rintro ⟨x, hx, h⟩; exact ⟨x, hx, (hsat a x hx).2 h⟩
        · rintro ⟨x, hx, h⟩; exact ⟨x, hx, (hsat a x hx).1 h⟩
      · intro a i j hi hj hsi hsj
        rw [List.length_map] at hi hj
        rw [List.getElem_map] at hsi hsj
        obtain ⟨hi1, hi2⟩ := (hsat a _ (List.getElem_mem hi)).1 hsi
        obtain ⟨hj1, hj2⟩ := (hsat a _ (List.getElem_mem hj)).1 hsj
        exact huniq _ i j hi hj (APair_fs_sub n a) hi1 hi2 hj1 hj2

end RingCSP.Sparse3
