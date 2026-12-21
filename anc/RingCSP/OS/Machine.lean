module

public import RingCSP.OS.Defs
public import RingCSP.Group3.Bridge
public import ToTuring.Poly.IsPoly

@[expose] public section

namespace RingCSP.OS

open RingCSPSpecOaiSparsify Groundwork

theorem TMOn.mono {α : Type} {inp out : α → List Bool} {T T' : α → ℕ} (h : TMOn inp out T)
    (hT : ∀ x, T x ≤ T' x) : TMOn inp out T' := by
  obtain ⟨Γ, i1, i2, i3, i4, M, enc, hinj, hM⟩ := h
  exact ⟨Γ, i1, i2, i3, i4, M, enc, hinj, fun x => Relation.RelatesWithinSteps.mono (hT x) (hM x)⟩

/-- The arithmetic: a bound `S ≤ K (L + 1)^d` on the space turns the bridge bound (one step,
space `S`) into a polynomial in `L + 1`. -/
private theorem Machine_arith (C q K d L S : ℕ) (hd : 1 ≤ d) (hS : S ≤ K * (L + 1) ^ d) :
    C * (q * (1 + 1) * (L + S + 1) ^ q + L + 1) ^ 2 ≤
      (C * (2 * q * (K + 1) ^ q + 1) ^ 2) * (L + 1) ^ (2 * (d * q + 1)) := by
  have hN1 : 1 ≤ L + 1 := by omega
  have hNd : L + 1 ≤ (L + 1) ^ d := by
    calc L + 1 = (L + 1) ^ 1 := (pow_one _).symm
      _ ≤ (L + 1) ^ d := Nat.pow_le_pow_right hN1 hd
  have hsum : L + S + 1 ≤ (K + 1) * (L + 1) ^ d := by
    have h1 : (K + 1) * (L + 1) ^ d = K * (L + 1) ^ d + (L + 1) ^ d := by ring
    omega
  have hpow1 : (L + S + 1) ^ q ≤ (K + 1) ^ q * (L + 1) ^ (d * q) := by
    calc (L + S + 1) ^ q ≤ ((K + 1) * (L + 1) ^ d) ^ q := Nat.pow_le_pow_left hsum q
      _ = (K + 1) ^ q * (L + 1) ^ (d * q) := by rw [mul_pow, ← pow_mul]
  have h2 : (L + 1) ^ (d * q) ≤ (L + 1) ^ (d * q + 1) :=
    Nat.pow_le_pow_right hN1 (by omega)
  have h3 : L + 1 ≤ (L + 1) ^ (d * q + 1) := by
    calc L + 1 = (L + 1) ^ 1 := (pow_one _).symm
      _ ≤ (L + 1) ^ (d * q + 1) := Nat.pow_le_pow_right hN1 (by omega)
  have hinner : q * (1 + 1) * (L + S + 1) ^ q + L + 1 ≤
      (2 * q * (K + 1) ^ q + 1) * (L + 1) ^ (d * q + 1) := by
    have hA : q * (1 + 1) * (L + S + 1) ^ q ≤ q * (1 + 1) * ((K + 1) ^ q * (L + 1) ^ (d * q)) :=
      Nat.mul_le_mul_left _ hpow1
    have hB : q * (1 + 1) * ((K + 1) ^ q * (L + 1) ^ (d * q)) ≤
        (q * (1 + 1) * (K + 1) ^ q) * (L + 1) ^ (d * q + 1) := by
      have e : q * (1 + 1) * ((K + 1) ^ q * (L + 1) ^ (d * q)) =
          (q * (1 + 1) * (K + 1) ^ q) * (L + 1) ^ (d * q) := by ring
      rw [e]
      exact Nat.mul_le_mul_left _ h2
    have hE : (2 * q * (K + 1) ^ q + 1) * (L + 1) ^ (d * q + 1) =
        (q * (1 + 1) * (K + 1) ^ q) * (L + 1) ^ (d * q + 1) + (L + 1) ^ (d * q + 1) := by ring
    omega
  calc C * (q * (1 + 1) * (L + S + 1) ^ q + L + 1) ^ 2
      ≤ C * ((2 * q * (K + 1) ^ q + 1) * (L + 1) ^ (d * q + 1)) ^ 2 :=
        Nat.mul_le_mul_left C (Nat.pow_le_pow_left hinner 2)
    _ = (C * (2 * q * (K + 1) ^ q + 1) ^ 2) * (L + 1) ^ (2 * (d * q + 1)) := by
        rw [mul_pow, ← pow_mul]; ring

theorem tmOn_of_polyT {α : Type} (f : List Bool → List Bool) (hf : PolyT f)
    (inp out : α → List Bool) (h : ∀ x, f (inp x) = out x) :
    ∃ c e : ℕ, TMOn inp out (fun x => c * ((inp x).length + 1) ^ e) := by
  obtain ⟨c1, hl⟩ : ∃ c1 : ℕ, ∀ x, len (f x) ≤ c1 * (len x + 1) ^ c1 := by
    obtain ⟨P, c1, _, hl⟩ := hf
    exact ⟨c1, hl⟩
  have := Groundwork.IsPolyT.ofFun hf
  obtain ⟨Γ, i1, i2, i3, i4, TM, enc, C, q, hinj, hTM⟩ :=
    RingCSP.Group3.stepped_singleTape (Stepped.ofFun f)
  have hsize : ∀ x, max (Groundwork.size (inp x)) (Groundwork.size (f (inp x))) + 1 ≤
      (3 + c1 * 3 ^ c1) * ((inp x).length + 1) ^ (c1 + 1) := by
    intro x
    have hN1 : 1 ≤ (inp x).length + 1 := by omega
    have hPd : 1 ≤ ((inp x).length + 1) ^ (c1 + 1) := Nat.one_le_pow _ _ hN1
    have hNc : ((inp x).length + 1) ^ c1 ≤ ((inp x).length + 1) ^ (c1 + 1) :=
      Nat.pow_le_pow_right hN1 (by omega)
    have hNP : (inp x).length + 1 ≤ ((inp x).length + 1) ^ (c1 + 1) := by
      calc (inp x).length + 1 = ((inp x).length + 1) ^ 1 := (pow_one _).symm
        _ ≤ ((inp x).length + 1) ^ (c1 + 1) := Nat.pow_le_pow_right hN1 (by omega)
    have hsa : Groundwork.size (inp x) = 2 * (inp x).length + 1 :=
      Groundwork.Prog.size_bools _
    have hsf : Groundwork.size (f (inp x)) = 2 * (f (inp x)).length + 1 :=
      Groundwork.Prog.size_bools _
    have hlf := hl (inp x)
    rw [len_bools, len_bools] at hlf
    have h3 : (3 * (inp x).length + 2 + 1) ^ c1 = 3 ^ c1 * ((inp x).length + 1) ^ c1 := by
      rw [show 3 * (inp x).length + 2 + 1 = 3 * ((inp x).length + 1) by ring, mul_pow]
    rw [h3] at hlf
    have hK : c1 * (3 ^ c1 * ((inp x).length + 1) ^ c1) =
        (c1 * 3 ^ c1) * ((inp x).length + 1) ^ c1 := by ring
    rw [hK] at hlf
    have hK2 : (c1 * 3 ^ c1) * ((inp x).length + 1) ^ c1 ≤
        (c1 * 3 ^ c1) * ((inp x).length + 1) ^ (c1 + 1) := Nat.mul_le_mul_left _ hNc
    rw [hsa, hsf]
    have hA : 2 * (inp x).length + 1 ≤ 2 * ((inp x).length + 1) ^ (c1 + 1) := by omega
    have hB : 2 * (f (inp x)).length + 1 ≤ (c1 * 3 ^ c1) * ((inp x).length + 1) ^ (c1 + 1) := by
      omega
    have hC : (3 + c1 * 3 ^ c1) * ((inp x).length + 1) ^ (c1 + 1) =
        2 * ((inp x).length + 1) ^ (c1 + 1) + (c1 * 3 ^ c1) * ((inp x).length + 1) ^ (c1 + 1)
          + ((inp x).length + 1) ^ (c1 + 1) := by ring
    have hmax : max (2 * (inp x).length + 1) (2 * (f (inp x)).length + 1) ≤
        2 * ((inp x).length + 1) ^ (c1 + 1) + (c1 * 3 ^ c1) * ((inp x).length + 1) ^ (c1 + 1) := by
      apply max_le <;> omega
    omega
  refine ⟨C * (2 * q * (3 + c1 * 3 ^ c1 + 1) ^ q + 1) ^ 2, 2 * ((c1 + 1) * q + 1), ?_⟩
  refine ⟨Γ, i1, i2, i3, i4, TM, enc, hinj, fun x => ?_⟩
  rw [← h x]
  have hb := hTM (inp x) 1 (max (Groundwork.size (inp x)) (Groundwork.size (f (inp x))) + 1)
    (f (inp x)) (Stepped.ofFun_runs f (inp x))
  exact Relation.RelatesWithinSteps.mono
    (Machine_arith C q (3 + c1 * 3 ^ c1) (c1 + 1) (inp x).length _ (by omega) (hsize x)) hb

end RingCSP.OS
