module

public import RingCSP.Chrom.ChDefs

@[expose] public section

namespace RingCSP.Chrom

open RingCSPSpec RingCSPSpecUniform RingCSPSpecValue RingCSPSpecChrom RingCSP.Value RingCSP.Unif Groundwork

private theorem BruteSem_idxIn_cons (y : ℕ) (ys : List ℕ) (x : ℕ) :
    idxIn (y :: ys) x = if y = x then 0 else idxIn ys x + 1 := by
  unfold idxIn
  by_cases h : y = x
  · subst h; simp
  · simp [h]

private theorem BruteSem_idxIn_get {vs : List ℕ} {x : ℕ} (hx : x ∈ vs) :
    ∃ h : idxIn vs x < vs.length, vs[idxIn vs x] = x := by
  induction vs with
  | nil => simp at hx
  | cons y ys ih =>
    by_cases h : y = x
    · subst h
      have e : idxIn (y :: ys) y = 0 := by rw [BruteSem_idxIn_cons]; simp
      refine ⟨by rw [e]; simp, ?_⟩
      simp [e]
    · have hx' : x ∈ ys := by
        rcases List.mem_cons.mp hx with h' | h'
        · exact absurd h'.symm h
        · exact h'
      obtain ⟨hl, hg⟩ := ih hx'
      have e : idxIn (y :: ys) x = idxIn ys x + 1 := by rw [BruteSem_idxIn_cons]; simp [h]
      refine ⟨by rw [e]; simpa using hl, ?_⟩
      simp [e, hg]

private theorem BruteSem_ofDigits_lt {q : ℕ} (hq : 1 ≤ q) :
    ∀ L : List ℕ, (∀ a ∈ L, a < q) → Nat.ofDigits q L < q ^ L.length
  | [], _ => by simp
  | a :: L, h => by
    have ha : a < q := h a (by simp)
    have hr := BruteSem_ofDigits_lt hq L (fun b hb => h b (by simp [hb]))
    rw [Nat.ofDigits_cons, List.length_cons, pow_succ]
    have : q * Nat.ofDigits q L + q ≤ q * q ^ L.length := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hr
    nlinarith

private theorem BruteSem_ofDigits_digit {q : ℕ} (hq : 1 ≤ q) :
    ∀ (L : List ℕ), (∀ a ∈ L, a < q) → ∀ (j : ℕ) (hj : j < L.length),
      Nat.ofDigits q L / q ^ j % q = L[j]
  | [], _, j, hj => by simp at hj
  | a :: L, h, j, hj => by
    have ha : a < q := h a (by simp)
    have hL : ∀ b ∈ L, b < q := fun b hb => h b (by simp [hb])
    rw [Nat.ofDigits_cons]
    cases j with
    | zero =>
      simp only [pow_zero, Nat.div_one, List.getElem_cons_zero]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
    | succ j =>
      have hq0 : 0 < q := hq
      have hdiv : (a + q * Nat.ofDigits q L) / q = Nat.ofDigits q L := by
        rw [Nat.add_mul_div_left _ _ hq0, Nat.div_eq_of_lt ha, zero_add]
      rw [pow_succ, mul_comm (q ^ j) q, ← Nat.div_div_eq_div_mul, hdiv]
      simpa using BruteSem_ofDigits_digit hq L hL j (by simpa using hj)

/-- **H13.** -/
theorem brute_iff (s : CoreSt) (hs : StInv s) (hq : 1 ≤ s.1) :
    (List.range (s.1 ^ s.2.1.length)).any (bruteOK s) = true ↔ StCol s := by
  constructor
  · intro h
    obtain ⟨y, -, hy⟩ := List.any_eq_true.mp h
    refine ⟨colOf s y, fun x _ => Nat.mod_lt _ hq, fun e he => ?_⟩
    have := List.all_eq_true.mp hy e he
    simpa using this
  · rintro ⟨φ, hφ, hE⟩
    set L := s.2.1.map φ with hLdef
    have hL : ∀ a ∈ L, a < s.1 := by
      intro a ha
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
      exact hφ x hx
    have hcol : ∀ x ∈ s.2.1, colOf s (Nat.ofDigits s.1 L) x = φ x := by
      intro x hx
      obtain ⟨hl, hg⟩ := BruteSem_idxIn_get hx
      unfold colOf
      rw [BruteSem_ofDigits_digit hq L hL _ (by simpa [L] using hl)]
      simp [L, hg]
    refine List.any_eq_true.mpr ⟨Nat.ofDigits s.1 L, ?_, ?_⟩
    · rw [List.mem_range]
      simpa [L] using BruteSem_ofDigits_lt hq L hL
    · refine List.all_eq_true.mpr fun e he => ?_
      have h1 := hs.2 e he
      rw [hcol _ h1.1, hcol _ h1.2.1]
      simpa using hE e he

end RingCSP.Chrom
