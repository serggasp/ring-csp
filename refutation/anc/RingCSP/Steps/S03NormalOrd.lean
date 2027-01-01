module

public import RingCSP.SpecSteps
public import RingCSP.Rcsp.PcC1Ode
public import RingCSP.Rcsp.PcO1Vop
public import RingCSP.Rcsp.PcC1Sym
public import RingCSP.Rcsp.PcO0Nord

@[expose] public section

namespace RingCSP.Steps

open Finset MvPolynomial RingCSPSpecSteps RingCSP.Rcsp RingCSP.Rcsp.Pc

private theorem FILE_wcast (d : ℕ →₀ ℕ) :
    (d.sum fun i n => n • ((i : ℤ) + 1)) = ((Finsupp.weight wt d : ℕ) : ℤ) := by
  rw [Finsupp.weight_apply]
  simp only [Finsupp.sum, wt, smul_eq_mul, nsmul_eq_mul]
  push_cast
  rfl

private theorem FILE_aeval_hom (φ : ℕ → Sym) (w' : ℕ → ℤ) (c : ℤ)
    (hφ : ∀ i, IsWeightedHomogeneous swt (φ i) (w' i))
    (hw : ∀ d : ℕ →₀ ℕ, (d.sum fun i n => n • w' i) = c * ((Finsupp.weight wt d : ℕ) : ℤ))
    {p : V} {a : ℕ} (hp : IsWeightedHomogeneous wt p a) :
    IsWeightedHomogeneous swt (aeval φ p) (c * a) := by
  rw [p.as_sum, map_sum]
  have : ∀ d ∈ p.support, aeval φ (monomial d (p.coeff d)) ∈
      weightedHomogeneousSubmodule ℚ swt (c * a) := by
    intro d hd
    rw [mem_weightedHomogeneousSubmodule, aeval_monomial, algebraMap_eq]
    have hda : Finsupp.weight wt d = a := hp (mem_support_iff.mp hd)
    have h1 : IsWeightedHomogeneous swt (d.prod fun i k => φ i ^ k) (d.sum fun i n => n • w' i) :=
      IsWeightedHomogeneous.prod _ _ _ fun i _ => (hφ i).pow _
    rw [hw, hda] at h1
    exact h1.C_mul _
  exact Submodule.sum_mem _ this

private theorem FILE_mulSym_mem {p : V} {a : ℕ} (hp : p ∈ VE a) :
    mulSym p ∈ weightedHomogeneousSubmodule ℚ swt (a : ℤ) := by
  rw [VE, mem_weightedHomogeneousSubmodule] at hp
  rw [mem_weightedHomogeneousSubmodule]
  have := FILE_aeval_hom (fun i => X (Sum.inl i)) (fun i => (i : ℤ) + 1) 1
    (fun i => by simpa [swt] using isWeightedHomogeneous_X ℚ swt (Sum.inl i))
    (fun d => by rw [FILE_wcast, one_mul]) hp
  rwa [one_mul] at this

private theorem FILE_perpSym_mem {p : V} {b : ℕ} (hp : p ∈ VE b) :
    perpSym p ∈ weightedHomogeneousSubmodule ℚ swt (-(b : ℤ)) := by
  rw [VE, mem_weightedHomogeneousSubmodule] at hp
  rw [mem_weightedHomogeneousSubmodule]
  have := FILE_aeval_hom (fun i => ((i : ℚ) + 1) • X (Sum.inr i)) (fun i => -((i : ℤ) + 1)) (-1)
    (fun i => by
      rw [smul_eq_C_mul]
      exact IsWeightedHomogeneous.C_mul
        (by simpa [swt] using isWeightedHomogeneous_X ℚ swt (Sum.inr i)) _)
    (fun d => by
      rw [← FILE_wcast]
      simp only [Finsupp.sum, nsmul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring) hp
  rwa [neg_one_mul] at this

private theorem FILE_VE_mul {a b : ℕ} {f g : V} (hf : f ∈ VE a) (hg : g ∈ VE b) :
    f * g ∈ VE (a + b) := by
  rw [VE, mem_weightedHomogeneousSubmodule] at *
  exact hf.mul hg

/-- The weight-`r` part of `t̂(A) ĝ^⊥(B)`: it is the whole symbol if the weight `a - b` equals `r`. -/
private theorem FILE_scomp_term (r : ℤ) {A B : V} {a b : ℕ} (hA : A ∈ VE a) (hB : B ∈ VE b) :
    scomp r (mulSym A * perpSym B) =
      if (a : ℤ) - (b : ℤ) = r then mulSym A * perpSym B else 0 := by
  classical
  have hm : mulSym A * perpSym B ∈ weightedHomogeneousSubmodule ℚ swt ((a : ℤ) + -(b : ℤ)) :=
    weightedHomogeneousSubmodule_mul swt _ _
      (Submodule.mul_mem_mul (FILE_mulSym_mem hA) (FILE_perpSym_mem hB))
  have hiff : r = (a : ℤ) + -(b : ℤ) ↔ (a : ℤ) - (b : ℤ) = r := by
    constructor <;> intro h <;> omega
  rw [scomp, weightedHomogeneousComponent_of_mem hm]
  by_cases h : (a : ℤ) - (b : ℤ) = r
  · rw [if_pos (hiff.mpr h), if_pos h]
  · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]

private theorem FILE_nord_term (r : ℤ) {A B : V} {a b : ℕ} (hA : A ∈ VE a) (hB : B ∈ VE b)
    (q : V) :
    Nord (scomp r (mulSym A * perpSym B)) q =
      if (a : ℤ) - (b : ℤ) = r then A * perp B q else 0 := by
  rw [FILE_scomp_term r hA hB]
  split_ifs
  · exact Nord_mulSym_perpSym A B q
  · simp

theorem lemNormalOrdering : LemNormalOrdering := by
  intro n E T r hT q hq
  rw [vop_trunc (hN n) r E E T q hq le_rfl hT]
  have hsplit : ∀ S : Sym, Yhat E T (hN n) - S ∈ Jtr E T →
      Nord (scomp r (Yhat E T (hN n))) q = Nord (scomp r S) q := by
    intro S hS
    have h0 := Nord_scomp_Jtr E T r hT hS hq
    have hsum : scomp r (Yhat E T (hN n)) = scomp r S + scomp r (Yhat E T (hN n) - S) := by
      rw [← map_add]
      congr 1
      abel
    rw [hsum, map_add, LinearMap.add_apply, h0, add_zero]
  rw [hsplit _ (Yhat_hN n E T)]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
  apply Finset.sum_congr rfl; intro n1 _
  apply Finset.sum_congr rfl; intro n2 _
  apply Finset.sum_congr rfl; intro p1 _
  apply Finset.sum_congr rfl; intro p2 _
  apply Finset.sum_congr rfl; intro m _
  rw [FILE_nord_term r (FILE_VE_mul (hN_mem_VE n1) (eN_mem_VE n2))
    (FILE_VE_mul (hN_mem_VE p1) (eN_mem_VE p2)) q]
  split_ifs with h
  · rfl
  · exact smul_zero _

end RingCSP.Steps
