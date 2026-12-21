module

public import RingCSP.SpecSteps
public import RingCSP.Rcsp.PcA2Sum
public import RingCSP.Steps.S02ThreeId
public import RingCSP.Steps.S04ModesPairing

@[expose] public section

namespace RingCSP.Steps

open Finset MvPolynomial RingCSPSpecSteps RingCSP.Rcsp RingCSP.Rcsp.Pc

private lemma S08_eP_mem {E : ℕ} (ν : Nat.Partition E) : eP ν ∈ VE E := by
  have h := eM_mem_VE ν.parts
  rw [ν.parts_sum] at h
  exact h

private lemma S08_hall_sum_right {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : V)
    (g : ι → V) : hall f (∑ i ∈ s, g i) = ∑ i ∈ s, hall f (g i) := by
  induction s using Finset.induction_on with
  | empty => simpa using hall_smul_right 0 f 0
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hall_add_right, ih]

theorem pex_sum (lam h : ℕ) (hl : 1 ≤ lam) (hh : 1 ≤ h) (hp : 2 ^ lam ≤ pcount h)
    (μ : ℕ → Nat.Partition h) (hμ : ∀ x y, x < 2 ^ lam → y < 2 ^ lam → μ x = μ y → x = y)
    (x y u v : ℕ) (hx : x < 2 ^ lam) (hy : y < 2 ^ lam) (hu : u < 2 ^ lam) (hv : v < 2 ^ lam) :
    ∑ θ ∈ Icc (-(2 * (h : ℤ))) (2 * h), Aex h μ θ x y u v = if x = v ∧ y = u then 1 else 0 := by
  have hb : eP (μ v) ∈ VE h := S08_eP_mem (μ v)
  have hd : dualF h (μ x) ∈ VE h := dualF_mem_VE h (μ x)
  obtain ⟨-, -, c, hvop, hsum3⟩ :=
    lemThreeIdentities h hh (eP (μ v)) hb (Phi (dualF h (μ x))) (Phi_WtLe _ h hd)
  have hc : c = hall (dualF h (μ x)) (eP (μ v)) :=
    MvPolynomial.C_injective _ _ (hvop.symm.trans (vop_Phi _ _ h hd hb))
  have hq : ∑ θ ∈ Icc (-(2 * (h : ℤ))) (2 * h), Aex h μ θ x y u v
      = hall (dualF h (μ u)) (c • eP (μ y)) := by
    unfold Aex
    rw [← hsum3 (eP (μ y)) (S08_eP_mem (μ y)), S08_hall_sum_right]
  rw [hq, hall_smul_right, hc, hall_dualF, hall_dualF]
  have e1 : μ x = μ v ↔ x = v := ⟨fun e => hμ x v hx hv e, fun e => by rw [e]⟩
  have e2 : μ u = μ y ↔ y = u := ⟨fun e => (hμ u y hu hy e).symm, fun e => by rw [e]⟩
  by_cases hxv : x = v <;> by_cases hyu : y = u <;> simp [e1, e2, hxv, hyu]

end RingCSP.Steps
