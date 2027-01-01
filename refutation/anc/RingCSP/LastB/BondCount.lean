module

public import RingCSP.SpecLastB
public import RingCSP.LastB.Defs
public import RingCSP.LastB.DfaBond

@[expose] public section

namespace RingCSP.LastB

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecA3 RingCSPSpecSpace RingCSPSpecSpaceLogW RingCSPSpecSpaceLogW2 RingCSPSpecLastB

/-- Counter transition on `Fin 2`: the count of ones so far, dead once it reaches `2`. -/
def BondCount_d2 : ℕ → Fin 2 → Fin 2 → Option (Fin 2) :=
  fun _ q b => if h : q.val + b.val < 2 then some ⟨q.val + b.val, h⟩ else none

/-- Capped counter transition on `Fin (h + 1)`: `min h` of the count so far. -/
def BondCount_dm (h : ℕ) : ℕ → Fin (h + 1) → Fin 2 → Option (Fin (h + 1)) :=
  fun _ q b => some ⟨min h (q.val + b.val), Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩

theorem BondCount_val {R : Type} [CommRing R] {χ r : ℕ}
    (δ : ℕ → Fin χ → Fin 2 → Option (Fin χ)) (q0 : Fin χ) (out : Fin χ → R) (g : ℕ → R)
    (hout : ∀ q, out q = g q.val) (y : Fin r → Fin 2) :
    dfaVal δ q0 out y = (((dfaRun δ q0 (extendY y) r).map Fin.val).map g).getD 0 := by
  have e : (dfaRun δ q0 (extendY y) r).map out =
      ((dfaRun δ q0 (extendY y) r).map Fin.val).map g := by
    rw [Option.map_map]
    congr 1
    funext q
    exact hout q
  unfold dfaVal
  rw [e]

theorem BondCount_run2 {r : ℕ} (y : Fin r → Fin 2) (k : ℕ) :
    (dfaRun BondCount_d2 (0 : Fin 2) (extendY y) k).map Fin.val =
      if ∑ t ∈ Finset.range k, ((extendY y t : Fin 2) : ℕ) < 2 then
        some (∑ t ∈ Finset.range k, ((extendY y t : Fin 2) : ℕ)) else none := by
  induction k with
  | zero => simp [dfaRun_zero]
  | succ k ih =>
    rw [Finset.sum_range_succ, dfaRun_succ]
    by_cases hk : ∑ t ∈ Finset.range k, ((extendY y t : Fin 2) : ℕ) < 2
    · rw [if_pos hk] at ih
      rcases hd : dfaRun BondCount_d2 (0 : Fin 2) (extendY y) k with _ | q
      · rw [hd] at ih; simp at ih
      · rw [hd] at ih
        have hq : (q : ℕ) = ∑ t ∈ Finset.range k, ((extendY y t : Fin 2) : ℕ) := by
          simpa using ih
        show (BondCount_d2 k q (extendY y k)).map Fin.val = _
        unfold BondCount_d2
        split_ifs <;> simp_all <;> omega
    · rw [if_neg hk] at ih
      rw [if_neg (by omega)]
      rcases hd : dfaRun BondCount_d2 (0 : Fin 2) (extendY y) k with _ | q
      · rfl
      · rw [hd] at ih; simp at ih

theorem BondCount_runm (h : ℕ) {r : ℕ} (y : Fin r → Fin 2) (k : ℕ) :
    (dfaRun (BondCount_dm h) (0 : Fin (h + 1)) (extendY y) k).map Fin.val =
      some (min h (∑ t ∈ Finset.range k, ((extendY y t : Fin 2) : ℕ))) := by
  induction k with
  | zero => simp [dfaRun_zero]
  | succ k ih =>
    rw [Finset.sum_range_succ, dfaRun_succ]
    rcases hd : dfaRun (BondCount_dm h) (0 : Fin (h + 1)) (extendY y) k with _ | q
    · rw [hd] at ih; simp at ih
    · rw [hd] at ih
      have hq : (q : ℕ) = min h (∑ t ∈ Finset.range k, ((extendY y t : Fin 2) : ℕ)) := by
        simpa using ih
      show (BondCount_dm h k q (extendY y k)).map Fin.val = _
      unfold BondCount_dm
      simp only [Option.map_some, hq]
      congr 1
      omega

theorem exactlyOne_bond (R : Type) [CommRing R] {r : ℕ} (hr : 1 ≤ r) :
    HasBondDim R r 2 (exactlyOneFn R) := by
  have hf : exactlyOneFn R = dfaVal (r := r) BondCount_d2 (0 : Fin 2)
      (fun q : Fin 2 => if (q : ℕ) = 1 then (1 : R) else 0) := by
    funext y
    rw [BondCount_val BondCount_d2 (0 : Fin 2) _ (fun n => if n = 1 then (1 : R) else 0)
      (fun q => rfl) y, BondCount_run2 y, ← numOnes_eq_sum_range]
    unfold exactlyOneFn
    by_cases h : numOnes y < 2
    · rw [if_pos h]
      simp only [Option.map_some, Option.getD_some]
    · rw [if_neg h]
      simp only [Option.map_none, Option.getD_none]
      rw [if_neg (show numOnes y ≠ 1 by omega)]
  rw [hf]
  exact dfa_hasBondDim R hr BondCount_d2 (0 : Fin 2)
    (fun q : Fin 2 => if (q : ℕ) = 1 then (1 : R) else 0)

theorem atMostOne_bond (R : Type) [CommRing R] {r : ℕ} (hr : 1 ≤ r) :
    HasBondDim R r 2 (atMostOneFn R) := by
  have hf : atMostOneFn R = dfaVal (r := r) BondCount_d2 (0 : Fin 2) (fun _ : Fin 2 => (1 : R)) := by
    funext y
    rw [BondCount_val BondCount_d2 (0 : Fin 2) (fun _ : Fin 2 => (1 : R)) (fun _ => (1 : R))
      (fun q => rfl) y, BondCount_run2 y, ← numOnes_eq_sum_range]
    unfold atMostOneFn
    by_cases h : numOnes y < 2
    · rw [if_pos h]
      simp only [Option.map_some, Option.getD_some]
      rw [if_pos (show numOnes y ≤ 1 by omega)]
    · rw [if_neg h]
      simp only [Option.map_none, Option.getD_none]
      rw [if_neg (show ¬ numOnes y ≤ 1 by omega)]
  rw [hf]
  exact dfa_hasBondDim R hr BondCount_d2 (0 : Fin 2) (fun _ : Fin 2 => (1 : R))

theorem minCount_bond (R : Type) [CommRing R] {r : ℕ} (hr : 1 ≤ r) (h : ℕ) (hh : 1 ≤ h)
    (g : ℕ → R) : HasBondDim R r (h + 1) (minCountFn h g) := by
  have hf : minCountFn h g = dfaVal (r := r) (BondCount_dm h) (0 : Fin (h + 1)) (fun q => g q.val) := by
    funext y
    rw [BondCount_val (BondCount_dm h) (0 : Fin (h + 1)) (fun q => g q.val) g (fun q => rfl) y,
      BondCount_runm h y, ← numOnes_eq_sum_range]
    rfl
  rw [hf]
  exact dfa_hasBondDim R hr (BondCount_dm h) (0 : Fin (h + 1)) (fun q => g q.val)

end RingCSP.LastB
