module

public import RingCSP.SpecLastB
public import RingCSP.LastB.Defs
public import RingCSP.LastB.DfaBond

@[expose] public section

namespace RingCSP.LastB

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecA3 RingCSPSpecSpace RingCSPSpecSpaceLogW RingCSPSpecSpaceLogW2 RingCSPSpecLastB

/-- A run that follows a given state sequence `G` (for the first `r` letters). -/
theorem BondClause_run {χ r : ℕ} (δ : ℕ → Fin χ → Fin 2 → Option (Fin χ)) (q0 : Fin χ)
    (Y : ℕ → Fin 2) (G : ℕ → Fin χ) (h0 : G 0 = q0)
    (hs : ∀ k < r, δ k (G k) (Y k) = some (G (k + 1))) :
    ∀ k ≤ r, dfaRun δ q0 Y k = some (G k) := by
  intro k
  induction k with
  | zero => intro _; rw [dfaRun_zero, h0]
  | succ k ih =>
    intro hk
    rw [dfaRun_succ, ih (by omega)]
    exact hs k (by omega)

/-- `dfaVal` read off a state sequence. -/
theorem BondClause_dfaVal {R : Type} [CommRing R] {r χ : ℕ}
    (δ : ℕ → Fin χ → Fin 2 → Option (Fin χ)) (q0 : Fin χ) (out : Fin χ → R)
    (y : Fin r → Fin 2) (G : ℕ → Fin χ) (h0 : G 0 = q0)
    (hs : ∀ k < r, δ k (G k) (extendY y k) = some (G (k + 1))) :
    dfaVal δ q0 out y = out (G r) := by
  unfold dfaVal
  rw [BondClause_run δ q0 (extendY y) G h0 hs r le_rfl]
  rfl

/-- Parity automaton: the transition adds the letter mod `2`. -/
def BondClause_parD : ℕ → Fin 2 → Fin 2 → Option (Fin 2) :=
  fun _ q b => some ⟨(q.val + b.val) % 2, Nat.mod_lt _ (by norm_num)⟩

/-- Parity state sequence: `Σ_{t<k} y_t mod 2`. -/
def BondClause_parG {r : ℕ} (y : Fin r → Fin 2) (k : ℕ) : Fin 2 :=
  ⟨(∑ t ∈ Finset.range k, ((extendY y t : Fin 2) : ℕ)) % 2, Nat.mod_lt _ (by norm_num)⟩

theorem parity_bond (R : Type) [CommRing R] {r : ℕ} (hr : 1 ≤ r) (b : ℕ) :
    HasBondDim R r 2 (parityFn R b) := by
  have hfun : parityFn R (r := r) b =
      dfaVal (r := r) BondClause_parD 0 (fun q : Fin 2 => if q.val = b % 2 then (1 : R) else 0) := by
    funext y
    have h0 : BondClause_parG y 0 = 0 := by
      apply Fin.ext
      simp [BondClause_parG]
    have hs : ∀ k < r, BondClause_parD k (BondClause_parG y k) (extendY y k) =
        some (BondClause_parG y (k + 1)) := by
      intro k _
      simp only [BondClause_parD, BondClause_parG]
      congr 1
      apply Fin.ext
      simp only [Finset.sum_range_succ]
      omega
    rw [BondClause_dfaVal BondClause_parD 0 _ y (BondClause_parG y) h0 hs]
    simp only [parityFn, BondClause_parG, numOnes_eq_sum_range]
    split_ifs <;> simp_all
  rw [hfun]
  exact dfa_hasBondDim R hr _ _ _

/-- Clause automaton: state `1` once a literal is satisfied. -/
def BondClause_cD {r : ℕ} (s : Fin r → Fin 2) : ℕ → Fin 2 → Fin 2 → Option (Fin 2) :=
  fun k q b => if h : k < r then some (if q = 1 ∨ b = s ⟨k, h⟩ then 1 else 0) else some q

/-- Clause state sequence: `1` iff some literal among the first `k` is satisfied. -/
def BondClause_cG {r : ℕ} (s : Fin r → Fin 2) (y : Fin r → Fin 2) (k : ℕ) : Fin 2 :=
  if ∃ i : Fin r, i.val < k ∧ y i = s i then 1 else 0

theorem BondClause_ext {r : ℕ} (y : Fin r → Fin 2) {k : ℕ} (hk : k < r) :
    extendY y k = y ⟨k, hk⟩ := by
  simp [extendY, hk]

theorem BondClause_clause_hs {r : ℕ} (s y : Fin r → Fin 2) :
    ∀ k < r, BondClause_cD s k (BondClause_cG s y k) (extendY y k) =
      some (BondClause_cG s y (k + 1)) := by
  intro k hk
  rw [BondClause_ext y hk]
  unfold BondClause_cD
  rw [dif_pos hk]
  congr 1
  by_cases hP : ∃ i : Fin r, i.val < k ∧ y i = s i
  · have hP' : ∃ i : Fin r, i.val < k + 1 ∧ y i = s i := by
      obtain ⟨i, hi, h⟩ := hP
      exact ⟨i, by omega, h⟩
    have hG : BondClause_cG s y k = 1 := by
      unfold BondClause_cG; rw [if_pos hP]
    have hG' : BondClause_cG s y (k + 1) = 1 := by
      unfold BondClause_cG; rw [if_pos hP']
    rw [hG, hG']
    simp
  · by_cases hl : y ⟨k, hk⟩ = s ⟨k, hk⟩
    · have hP' : ∃ i : Fin r, i.val < k + 1 ∧ y i = s i := ⟨⟨k, hk⟩, Nat.lt_succ_self k, hl⟩
      have hG : BondClause_cG s y k = 0 := by
        unfold BondClause_cG; rw [if_neg hP]
      have hG' : BondClause_cG s y (k + 1) = 1 := by
        unfold BondClause_cG; rw [if_pos hP']
      rw [hG, hG']
      simp [hl]
    · have hP' : ¬ ∃ i : Fin r, i.val < k + 1 ∧ y i = s i := by
        rintro ⟨i, hi, h⟩
        have : i.val < k ∨ i.val = k := by omega
        rcases this with h1 | h1
        · exact hP ⟨i, h1, h⟩
        · have : i = ⟨k, hk⟩ := Fin.ext h1
          subst this
          exact hl h
      have hG : BondClause_cG s y k = 0 := by
        unfold BondClause_cG; rw [if_neg hP]
      have hG' : BondClause_cG s y (k + 1) = 0 := by
        unfold BondClause_cG; rw [if_neg hP']
      rw [hG, hG']
      simp [hl]

theorem clause_bond (R : Type) [CommRing R] {r : ℕ} (hr : 1 ≤ r) (s : Fin r → Fin 2) :
    HasBondDim R r 2 (clauseFn R s) := by
  have hfun : clauseFn R s =
      dfaVal (BondClause_cD s) 0 (fun q : Fin 2 => if q = 1 then (1 : R) else 0) := by
    funext y
    have h0 : BondClause_cG s y 0 = 0 := by
      simp [BondClause_cG]
    rw [BondClause_dfaVal (BondClause_cD s) 0 _ y (BondClause_cG s y) h0
      (BondClause_clause_hs s y)]
    by_cases hP : ∃ i : Fin r, y i = s i
    · have hP' : ∃ i : Fin r, i.val < r ∧ y i = s i := by
        obtain ⟨i, h⟩ := hP
        exact ⟨i, i.isLt, h⟩
      simp [clauseFn, BondClause_cG, hP]
    · have hP' : ¬ ∃ i : Fin r, i.val < r ∧ y i = s i := by
        rintro ⟨i, _, h⟩
        exact hP ⟨i, h⟩
      simp [clauseFn, BondClause_cG, hP]
  rw [hfun]
  exact dfa_hasBondDim R hr _ _ _

theorem clausePow_bond (R : Type) [CommRing R] {r : ℕ} (hr : 1 ≤ r) (t : R) (a : ℕ)
    (s : Fin r → Fin 2) : HasBondDim R r 2 (clausePowFn t a s) := by
  have hfun : clausePowFn t a s =
      dfaVal (BondClause_cD s) 0 (fun q : Fin 2 => if q = 1 then t ^ a else (1 : R)) := by
    funext y
    have h0 : BondClause_cG s y 0 = 0 := by
      simp [BondClause_cG]
    rw [BondClause_dfaVal (BondClause_cD s) 0 _ y (BondClause_cG s y) h0
      (BondClause_clause_hs s y)]
    by_cases hP : ∃ i : Fin r, y i = s i
    · have hP' : ∃ i : Fin r, i.val < r ∧ y i = s i := by
        obtain ⟨i, h⟩ := hP
        exact ⟨i, i.isLt, h⟩
      simp [clausePowFn, BondClause_cG, hP]
    · have hP' : ¬ ∃ i : Fin r, i.val < r ∧ y i = s i := by
        rintro ⟨i, _, h⟩
        exact hP ⟨i, h⟩
      simp [clausePowFn, BondClause_cG, hP]
  rw [hfun]
  exact dfa_hasBondDim R hr _ _ _

end RingCSP.LastB
