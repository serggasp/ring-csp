module

public import RingCSP.Space2.BridgeSp
public import RingCSP.SpecSpace3
public import RingCSP.WFree.WAppDefs

@[expose] public section

namespace RingCSP.WFree

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecCont RingCSPSpecSpace2 RingCSPSpecSpace3 RingCSP.Cont
  RingCSP.ContSp RingCSP.Cont.TM RingCSP.Cont.Y

/-- Helper: the polynomial space arithmetic (copy of `S11_space_arith`). -/
private theorem B1_space_arith (C q c e : ℕ) :
    ∃ c' e' : ℕ, ∀ (P len S : ℕ), len ≤ P → S ≤ c * (P + 1) ^ e →
      C * (q * (len + S + 1) ^ q + len + 1) ≤ c' * (P + 1) ^ e' := by
  refine ⟨C * (q + 1) * (c + 1) ^ (q + 1), (e + 1) * (q + 1), ?_⟩
  intro P len S hlen hS
  set Y := P + 1 with hY
  have hY1 : 1 ≤ Y := by omega
  set D := (c + 1) * Y ^ (e + 1) with hD
  have hYe : Y ≤ Y ^ (e + 1) := Nat.le_self_pow (Nat.succ_ne_zero e) Y
  have hcY : c * Y ^ e ≤ c * Y ^ (e + 1) :=
    Nat.mul_le_mul_left c (Nat.pow_le_pow_right hY1 (by omega))
  have hD' : D = Y ^ (e + 1) + c * Y ^ (e + 1) := by rw [hD]; ring
  have hX : len + S + 1 ≤ D := by omega
  have hD1 : Y ≤ D := by omega
  have hXq : (len + S + 1) ^ q ≤ D ^ (q + 1) :=
    le_trans (Nat.pow_le_pow_left hX q) (Nat.pow_le_pow_right (by omega) (by omega))
  have hlenq : len + 1 ≤ D ^ (q + 1) :=
    le_trans (by omega) (Nat.le_self_pow (Nat.succ_ne_zero q) D)
  have hmain : q * (len + S + 1) ^ q + len + 1 ≤ (q + 1) * D ^ (q + 1) := by
    have h1 : q * (len + S + 1) ^ q ≤ q * D ^ (q + 1) := Nat.mul_le_mul_left q hXq
    have h2 : (q + 1) * D ^ (q + 1) = q * D ^ (q + 1) + D ^ (q + 1) := by ring
    omega
  calc C * (q * (len + S + 1) ^ q + len + 1) ≤ C * ((q + 1) * D ^ (q + 1)) :=
        Nat.mul_le_mul_left C hmain
    _ = C * (q + 1) * (c + 1) ^ (q + 1) * Y ^ ((e + 1) * (q + 1)) := by
        rw [hD, mul_pow, ← pow_mul]; ring

/-- **B1.** `io_bridge_space` with a time parameter `P` and a smaller space parameter `Ps`. -/
theorem io_bridge_space2 (M : Stepped (List Bool) (List Bool)) [IsPolyT M] (c₀ : ℝ)
    (hc₀ : 0 < c₀) (c e : ℕ) :
    ∃ c₀' : ℝ, 0 < c₀' ∧
      ∃ (Γ : Type) (_ : Inhabited Γ) (_ : Fintype Γ) (_ : DecidableEq Γ) (_ : Nontrivial Γ)
        (TM : Cslib.Turing.SingleTapeTM Γ) (enc : Bool → Γ) (c' e' : ℕ),
        Function.Injective enc ∧
        ∀ (x w : List Bool) (r : ℝ) (P Ps T S : ℕ), 0 ≤ r → x.length ≤ Ps → Ps ≤ P →
          M.Runs x T S w →
          T ≤ c * ⌈(2 : ℝ) ^ (c₀ * r)⌉₊ * (P + 1) ^ e →
          S ≤ c * (Ps + 1) ^ e →
          OutputsWithinTimeSpace TM (x.map enc) (w.map enc)
            (c' * ⌈(2 : ℝ) ^ (c₀' * r)⌉₊ * (P + 1) ^ e') (c' * (Ps + 1) ^ e') := by
  obtain ⟨Γ, i1, i2, i3, i4, TM, enc, C, q, hinj, hTM⟩ :=
    RingCSP.Space2.stepped_singleTape_space M
  obtain ⟨c₀', hc₀', ct, et, hart⟩ := RingCSP.Cont.bridge_arith C q c e c₀ hc₀
  obtain ⟨cs, es, hsp⟩ := B1_space_arith C q c e
  refine ⟨c₀', hc₀', Γ, i1, i2, i3, i4, TM, enc, ct + cs, max et es, hinj, ?_⟩
  intro x w r P Ps T S hr hx hPs hrun hT hS
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (c₀ * r) := Real.one_le_rpow (by norm_num) (by positivity)
  have hN1 : 1 ≤ ⌈(2 : ℝ) ^ (c₀ * r)⌉₊ := by
    rw [Nat.one_le_ceil_iff]; linarith
  have hcN : c * 1 ≤ c * ⌈(2 : ℝ) ^ (c₀ * r)⌉₊ := Nat.mul_le_mul_left c hN1
  have hPP : (Ps + 1) ^ e ≤ (P + 1) ^ e := Nat.pow_le_pow_left (by omega) e
  have hS' : S ≤ c * ⌈(2 : ℝ) ^ (c₀ * r)⌉₊ * (P + 1) ^ e := by
    calc S ≤ c * (Ps + 1) ^ e := hS
      _ ≤ c * (P + 1) ^ e := Nat.mul_le_mul_left c hPP
      _ = (c * 1) * (P + 1) ^ e := by ring
      _ ≤ (c * ⌈(2 : ℝ) ^ (c₀ * r)⌉₊) * (P + 1) ^ e := Nat.mul_le_mul hcN le_rfl
  have hxP : x.length ≤ P := le_trans hx hPs
  have ht := hart r P x.length T S hr hxP hT hS'
  have hsp' := hsp Ps x.length S hx hS
  have hM := hTM x T S w hrun
  have hct : ct ≤ ct + cs := by omega
  have hcs : cs ≤ ct + cs := by omega
  have hetmax : (P + 1) ^ et ≤ (P + 1) ^ (max et es) :=
    Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  have hesmax : (Ps + 1) ^ es ≤ (Ps + 1) ^ (max et es) :=
    Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  refine RingCSP.Space2.OutputsWithinTimeSpace.mono hM ?_ ?_
  · exact le_trans ht (Nat.mul_le_mul (Nat.mul_le_mul hct le_rfl) hetmax)
  · exact le_trans hsp' (Nat.mul_le_mul hcs hesmax)

end RingCSP.WFree
