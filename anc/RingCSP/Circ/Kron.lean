module

public import RingCSP.Circ.MDefs

@[expose] public section

namespace RingCSP.Circ

open RingCSPSpec RingCSPSpecUniform RingCSPSpecCircuits RingCSPSpecHamSparse RingCSP.Unif RingCSP.Value RingCSP.Cont RingCSP.Rcsp Groundwork
/-- Shift of the Kronecker sum over `ℤ`. -/
theorem Z1_sum_shift (K : ℕ) : ∀ (l : List ℤ) (s : ℕ),
    (l.mapIdx fun i a => a * 2 ^ (K * (i + s))).sum
      = 2 ^ (K * s) * (l.mapIdx fun i a => a * 2 ^ (K * i)).sum := by
  intro l
  induction l with
  | nil => intro s; simp
  | cons a l ih =>
    intro s
    have h1 := ih (s + 1)
    have h2 := ih 1
    have e1 : ∀ i : ℕ, i + 1 + s = i + (s + 1) := fun i => by omega
    simp only [List.mapIdx_cons, List.sum_cons, e1]
    rw [h1, h2]
    simp only [zero_add, Nat.mul_zero, pow_zero, mul_one]
    ring

/-- Shift of the polynomial sum. -/
theorem Z1_poly_shift (l : List ℤ) : ∀ s : ℕ,
    (l.mapIdx fun i a => Polynomial.C a * Polynomial.X ^ (i + s)).sum
      = Polynomial.X ^ s * (l.mapIdx fun i a => Polynomial.C a * Polynomial.X ^ i).sum := by
  induction l with
  | nil => intro s; simp
  | cons a l ih =>
    intro s
    have h1 := ih (s + 1)
    have h2 := ih 1
    have e1 : ∀ i : ℕ, i + 1 + s = i + (s + 1) := fun i => by omega
    simp only [List.mapIdx_cons, List.sum_cons, e1, zero_add, pow_zero, mul_one]
    rw [h1]
    simp only [pow_one] at h2
    rw [h2]
    ring

theorem Z1_polyOf_cons (a : ℤ) (l : List ℤ) :
    polyOf (a :: l) = Polynomial.C a + Polynomial.X * polyOf l := by
  unfold polyOf
  simp only [List.mapIdx_cons, List.sum_cons, pow_zero, mul_one]
  rw [Z1_poly_shift l 1, pow_one]

theorem Z1_coeff_polyOf (l : List ℤ) : ∀ n : ℕ, (polyOf l).coeff n = l.getD n 0 := by
  induction l with
  | nil => intro n; simp [polyOf]
  | cons a l ih =>
    intro n
    rw [Z1_polyOf_cons]
    cases n with
    | zero => rw [Polynomial.coeff_add, Polynomial.coeff_X_mul_zero, Polynomial.coeff_C]; simp
    | succ n =>
      rw [Polynomial.coeff_add, Polynomial.coeff_X_mul, ih, Polynomial.coeff_C]; simp

theorem Z1_kron_C (K N : ℕ) (a : ℤ) : kronHom K N (Polynomial.C a) = (a : ZMod (2 ^ N)) := by
  simp [kronHom]

theorem Z1_kron_X (K N : ℕ) : kronHom K N Polynomial.X = (2 : ZMod (2 ^ N)) ^ K := by
  simp [kronHom]

theorem Z1_cast_sum (K N : ℕ) : ∀ l : List ℤ,
    (((l.mapIdx fun i a => a * 2 ^ (K * i)).sum : ℤ) : ZMod (2 ^ N)) = kronHom K N (polyOf l) := by
  intro l
  induction l with
  | nil => simp [polyOf]
  | cons a l ih =>
    have h := Z1_sum_shift K l 1
    rw [Z1_polyOf_cons, map_add, map_mul, Z1_kron_C, Z1_kron_X, ← ih]
    simp only [List.mapIdx_cons, List.sum_cons, Nat.mul_zero, pow_zero, mul_one]
    rw [h]
    simp only [Nat.mul_one]
    push_cast
    ring

theorem packZ_cast (K N : ℕ) (l : List ℤ) :
    ((packZ K N l : ℕ) : ZMod (2 ^ N)) = kronHom K N (polyOf l) := by
  rw [← Z1_cast_sum K N l]
  have hc : ((2 ^ N : ℕ) : ℤ) = (2 : ℤ) ^ N := by push_cast; rfl
  have h0 : 0 ≤ (l.mapIdx fun i a => a * 2 ^ (K * i)).sum % (2 : ℤ) ^ N :=
    Int.emod_nonneg _ (by positivity)
  have key : ((packZ K N l : ℕ) : ℤ) = (l.mapIdx fun i a => a * 2 ^ (K * i)).sum % (2 : ℤ) ^ N :=
    Int.toNat_of_nonneg h0
  rw [← Int.cast_natCast, key, ← hc, ZMod.intCast_mod]

theorem packZ_lt (K N : ℕ) (l : List ℤ) : packZ K N l < 2 ^ N := by
  have h0 : 0 ≤ (l.mapIdx fun i a => a * 2 ^ (K * i)).sum % (2 : ℤ) ^ N :=
    Int.emod_nonneg _ (by positivity)
  have h1 : (l.mapIdx fun i a => a * 2 ^ (K * i)).sum % (2 : ℤ) ^ N < ((2 ^ N : ℕ) : ℤ) := by
    push_cast
    exact Int.emod_lt_of_pos _ (by positivity)
  exact (Int.toNat_lt' (by positivity)).2 h1

/-- The list-monad coercion `List ℕ → List ℤ` in the body of `signedDigits` is a `map` (Z1). -/
theorem Z1_coe_bind (xs : List ℕ) :
    (do let a ← xs; pure (a : ℤ) : List ℤ) = List.map (fun a : ℕ => (a : ℤ)) xs := by
  induction xs with
  | nil => rfl
  | cons a t ih => simp [List.map_eq_flatMap] at ih ⊢

theorem signedDigits_length (K D N Z : ℕ) : (signedDigits K D N Z).length = D + 1 := by
  unfold signedDigits digitsK
  rw [Z1_coe_bind]
  simp

/-- Sum over `range m` of a list map. -/
theorem Z1_listsum_range (m : ℕ) (f : ℕ → ℕ) :
    ((List.range m).map f).sum = ∑ e ∈ Finset.range m, f e := by
  induction m with
  | zero => simp
  | succ m ih => simp [List.range_succ, Finset.sum_range_succ, ih]

theorem signedDigits_eq (K D N Z : ℕ) (hK : 2 ≤ K) (hN : N = K * (D + 1)) (P : Polynomial ℤ)
    (hdeg : P.natDegree ≤ D) (hc : ∀ e, |P.coeff e| < 2 ^ (K - 2)) (hZ : Z < 2 ^ N)
    (hZv : ((Z : ℕ) : ZMod (2 ^ N)) = kronHom K N P) :
    polyOf (signedDigits K D N Z) = P := by
  subst hN
  obtain ⟨c, hcdef⟩ : ∃ c : ℕ → ℕ, ∀ e, c e =
      if e ≤ D then ((P.coeff e + 2 ^ (K - 2) : ℤ)).toNat else 0 := ⟨_, fun _ => rfl⟩
  have hKT : (2 : ℕ) ^ K = 4 * 2 ^ (K - 2) := by
    rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_add]
    congr 1
    omega
  have hKT' : (2 : ℤ) ^ K = 4 * 2 ^ (K - 2) := by exact_mod_cast hKT
  -- the coefficients are nonnegative after the shift, and below `2^K`
  have hnn : ∀ e, 0 ≤ P.coeff e + 2 ^ (K - 2) := fun e => by
    have := (abs_lt.1 (hc e)).1; linarith
  have hc' : ∀ e ≤ D, c e < 2 ^ K := by
    intro e he
    rw [hcdef, if_pos he, Int.toNat_lt' (by positivity)]
    push_cast
    rw [hKT']
    have := (abs_lt.1 (hc e)).2
    have hpos : (0 : ℤ) < 2 ^ (K - 2) := by positivity
    linarith
  have hE : ∀ e, D + 1 ≤ e → c e = 0 := fun e he => by
    rw [hcdef, if_neg (by omega)]
  -- the Kronecker sum of `P` as a finite sum
  have hk : kronHom K (K * (D + 1)) P
      = ∑ e ∈ Finset.range (D + 1), ((P.coeff e : ℤ) : ZMod (2 ^ (K * (D + 1)))) * (2 : ZMod (2 ^ (K * (D + 1)))) ^ (K * e) := by
    have := Polynomial.eval₂_eq_sum_range' (Int.castRingHom (ZMod (2 ^ (K * (D + 1))))) (p := P)
      (n := D + 1) (by omega) ((2 : ZMod (2 ^ (K * (D + 1)))) ^ K)
    unfold kronHom
    rw [Polynomial.coe_eval₂RingHom, this]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← pow_mul]
    simp
  have hsh : shiftC K D = ∑ e ∈ Finset.range (D + 1), 2 ^ (K - 2 + K * e) := by
    unfold shiftC
    exact Z1_listsum_range _ _
  have key : (((Z + shiftC K D : ℕ)) : ZMod (2 ^ (K * (D + 1))))
      = (((∑ e ∈ Finset.range (D + 1), c e * 2 ^ (K * e) : ℕ)) : ZMod (2 ^ (K * (D + 1)))) := by
    rw [Nat.cast_add, hZv, hk, hsh, Nat.cast_sum, Nat.cast_sum]
    push_cast
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e he => ?_
    have he' : e ≤ D := by simp at he; omega
    rw [hcdef, if_pos he']
    have hcast : (((P.coeff e + 2 ^ (K - 2) : ℤ).toNat : ℕ) : ZMod (2 ^ (K * (D + 1))))
        = (P.coeff e : ZMod (2 ^ (K * (D + 1)))) + 2 ^ (K - 2) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (hnn e)]
      push_cast
      ring
    rw [hcast, pow_add]
    ring
  have hZ2 : (Z + shiftC K D) % 2 ^ (K * (D + 1)) % 2 ^ (K * (D + 1))
      = (∑ e ∈ Finset.range (D + 1), c e * 2 ^ (K * e)) % 2 ^ (K * (D + 1)) := by
    rw [Nat.mod_mod]
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).1 key
  have hdig : digitsK K D ((Z + shiftC K D) % 2 ^ (K * (D + 1)))
      = (List.range (D + 1)).map c :=
    digitsK_eq K D (D + 1) c hc' hE _ hZ2
  have hL : signedDigits K D (K * (D + 1)) Z
      = (List.range (D + 1)).map (fun e => (c e : ℤ) - 2 ^ (K - 2)) := by
    unfold signedDigits
    rw [hdig, Z1_coe_bind]
    simp only [List.map_map, Function.comp_def]
  rw [hL]
  refine Polynomial.ext fun n => ?_
  rw [Z1_coeff_polyOf, List.getD_eq_getElem?_getD]
  by_cases hn : n ≤ D
  · have hlt : n < D + 1 := by omega
    rw [List.getElem?_map, List.getElem?_range hlt]
    simp only [Option.map_some, Option.getD_some]
    rw [hcdef, if_pos hn, Int.toNat_of_nonneg (hnn n)]
    ring
  · rw [List.getElem?_eq_none (by simp; omega)]
    show (0 : ℤ) = P.coeff n
    exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm

end RingCSP.Circ
