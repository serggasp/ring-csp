module

public import RingCSP.Cont.IODefs
public import RingCSP.Group3.Bridge

@[expose] public section

namespace RingCSP.Cont

open Groundwork

private theorem IOBridge_ceil (a R : ℝ) (J : ℕ) (ha : 0 < a) (hR : 0 ≤ R) :
    ((⌈(2:ℝ) ^ (a * R)⌉₊ : ℕ) : ℝ) ^ J ≤ 2 ^ J * ⌈(2 : ℝ) ^ ((a * J + 1) * R)⌉₊ := by
  have h1 : (1:ℝ) ≤ (2:ℝ) ^ (a * R) := Real.one_le_rpow (by norm_num) (by positivity)
  have hN : ((⌈(2:ℝ) ^ (a * R)⌉₊ : ℕ) : ℝ) ≤ 2 * (2:ℝ) ^ (a * R) := by
    have := Nat.ceil_lt_add_one (show (0:ℝ) ≤ (2:ℝ) ^ (a * R) by positivity)
    linarith
  have hP : ((2:ℝ) ^ (a * R)) ^ J ≤ (2 : ℝ) ^ ((a * J + 1) * R) := by
    rw [← Real.rpow_mul_natCast (by norm_num)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    nlinarith
  calc ((⌈(2:ℝ) ^ (a * R)⌉₊ : ℕ) : ℝ) ^ J ≤ (2 * (2:ℝ) ^ (a * R)) ^ J :=
        pow_le_pow_left₀ (by positivity) hN J
    _ = 2 ^ J * ((2:ℝ) ^ (a * R)) ^ J := mul_pow _ _ _
    _ ≤ 2 ^ J * ⌈(2 : ℝ) ^ ((a * J + 1) * R)⌉₊ := by
        gcongr; exact hP.trans (Nat.le_ceil _)

private theorem IOBridge_nat (C q c e N P len T S : ℕ) (hN : 1 ≤ N) (hlen : len ≤ P)
    (hT : T ≤ c * N * (P + 1) ^ e) (hS : S ≤ c * N * (P + 1) ^ e) :
    C * (q * (T + 1) * (len + S + 1) ^ q + len + 1) ^ 2 ≤
      (C * (q * 2 ^ q + 1) ^ 2 * (c + 1) ^ (2 * q + 2)) * N ^ (2 * q + 2) *
        (P + 1) ^ ((e + 1) * (2 * q + 2)) := by
  set Y := P + 1 with hY
  have hY1 : 1 ≤ Y := by omega
  set D := (c + 1) * N * Y ^ (e + 1) with hD
  have hYe : 1 ≤ Y ^ e := Nat.one_le_pow _ _ hY1
  have hB : c * N * Y ^ e + 1 ≤ D := by
    have : Y ^ (e + 1) = Y ^ e * Y := pow_succ _ _
    rw [hD, this]
    have h1 : 1 ≤ N * Y ^ e := Nat.mul_pos hN hYe
    nlinarith
  have hYD : Y ≤ D := by
    rw [hD]
    have : Y ≤ Y ^ (e + 1) := by
      calc Y = Y ^ 1 := (pow_one Y).symm
        _ ≤ _ := Nat.pow_le_pow_right hY1 (by omega)
    calc Y ≤ Y ^ (e + 1) := this
      _ = 1 * 1 * Y ^ (e + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (by omega) hN) le_rfl
  have hD1 : 1 ≤ D := le_trans hY1 hYD
  have h1 : T + 1 ≤ D := by omega
  have h2 : len + S + 1 ≤ 2 * D := by omega
  have h3 : q * (T + 1) * (len + S + 1) ^ q + len + 1 ≤ (q * 2 ^ q + 1) * D ^ (q + 1) := by
    have p1 : (len + S + 1) ^ q ≤ 2 ^ q * D ^ q := by
      calc (len + S + 1) ^ q ≤ (2 * D) ^ q := Nat.pow_le_pow_left h2 q
        _ = _ := mul_pow _ _ _
    have p2 : q * (T + 1) * (len + S + 1) ^ q ≤ q * D * (2 ^ q * D ^ q) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) p1
    have p3 : q * D * (2 ^ q * D ^ q) = q * 2 ^ q * D ^ (q + 1) := by ring
    have p4 : len + 1 ≤ D ^ (q + 1) := by
      calc len + 1 ≤ D := by omega
        _ = D ^ 1 := (pow_one D).symm
        _ ≤ _ := Nat.pow_le_pow_right hD1 (by omega)
    have : (q * 2 ^ q + 1) * D ^ (q + 1) = q * 2 ^ q * D ^ (q + 1) + D ^ (q + 1) := by ring
    omega
  calc C * (q * (T + 1) * (len + S + 1) ^ q + len + 1) ^ 2
      ≤ C * ((q * 2 ^ q + 1) * D ^ (q + 1)) ^ 2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h3 2)
    _ = _ := by
        rw [hD]
        simp only [mul_pow, ← pow_mul]
        ring

theorem bridge_arith (C q c e : ℕ) (c₀ : ℝ) (hc₀ : 0 < c₀) :
    ∃ c₀' : ℝ, 0 < c₀' ∧ ∃ c' e' : ℕ, ∀ (r : ℝ) (P len T S : ℕ), 0 ≤ r → len ≤ P →
      T ≤ c * ⌈(2 : ℝ) ^ (c₀ * r)⌉₊ * (P + 1) ^ e →
      S ≤ c * ⌈(2 : ℝ) ^ (c₀ * r)⌉₊ * (P + 1) ^ e →
      C * (q * (T + 1) * (len + S + 1) ^ q + len + 1) ^ 2 ≤
        c' * ⌈(2 : ℝ) ^ (c₀' * r)⌉₊ * (P + 1) ^ e' := by
  set J := 2 * q + 2
  refine ⟨c₀ * J + 1, by positivity,
    C * (q * 2 ^ q + 1) ^ 2 * (c + 1) ^ J * 2 ^ J, (e + 1) * J, ?_⟩
  intro r P len T S hr hlen hT hS
  set N := ⌈(2:ℝ) ^ (c₀ * r)⌉₊ with hNdef
  have h1 : (1:ℝ) ≤ (2:ℝ) ^ (c₀ * r) := Real.one_le_rpow (by norm_num) (by positivity)
  have hN1 : 1 ≤ N := by
    rw [hNdef, Nat.one_le_ceil_iff]; linarith
  have key := IOBridge_nat C q c e N P len T S hN1 hlen hT hS
  have hc : N ^ J ≤ 2 ^ J * ⌈(2 : ℝ) ^ ((c₀ * J + 1) * r)⌉₊ := by
    have := IOBridge_ceil c₀ r J hc₀ hr
    rw [← hNdef] at this
    exact_mod_cast this
  calc _ ≤ _ := key
    _ ≤ C * (q * 2 ^ q + 1) ^ 2 * (c + 1) ^ J *
          (2 ^ J * ⌈(2 : ℝ) ^ ((c₀ * J + 1) * r)⌉₊) * (P + 1) ^ ((e + 1) * J) := by
        gcongr
    _ = _ := by ring

theorem io_bridge (M : Stepped (List Bool) (List Bool)) [IsPolyT M] (c₀ : ℝ) (hc₀ : 0 < c₀)
    (c e : ℕ) :
    ∃ c₀' : ℝ, 0 < c₀' ∧
      ∃ (Γ : Type) (_ : Inhabited Γ) (_ : Fintype Γ) (_ : DecidableEq Γ) (_ : Nontrivial Γ)
        (TM : Cslib.Turing.SingleTapeTM Γ) (enc : Bool → Γ) (c' e' : ℕ),
        Function.Injective enc ∧
        ∀ (x w : List Bool) (r : ℝ) (P T S : ℕ), 0 ≤ r → x.length ≤ P → M.Runs x T S w →
          T ≤ c * ⌈(2 : ℝ) ^ (c₀ * r)⌉₊ * (P + 1) ^ e →
          S ≤ c * ⌈(2 : ℝ) ^ (c₀ * r)⌉₊ * (P + 1) ^ e →
          TM.OutputsWithinTime (x.map enc) (w.map enc)
            (c' * ⌈(2 : ℝ) ^ (c₀' * r)⌉₊ * (P + 1) ^ e') := by
  obtain ⟨Γ, i1, i2, i3, i4, TM, enc, C, q, hinj, hTM⟩ := RingCSP.Group3.stepped_singleTape M
  obtain ⟨c₀', hc₀', c', e', har⟩ := bridge_arith C q c e c₀ hc₀
  refine ⟨c₀', hc₀', Γ, i1, i2, i3, i4, TM, enc, c', e', hinj, fun x w r P T S hr hx hrun hT hS => ?_⟩
  have hM := hTM _ _ _ _ hrun
  refine Relation.RelatesWithinSteps.mono ?_ hM
  exact har r P x.length T S hr hx hT hS

end RingCSP.Cont
