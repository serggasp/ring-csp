module

public import RingCSP.Rcsp.PiecesDefs
public import RingCSP.Rcsp.PcD1Leibniz
public import RingCSP.Rcsp.PcD2PerpHE
public import RingCSP.Rcsp.PcN3Lam

@[expose] public section

namespace RingCSP.Rcsp.Pc

open MvPolynomial

private lemma PcD3PerpLam_eM_cons (a : ℕ) (s : Multiset ℕ) : eM (a ::ₘ s) = eN a * eM s := by
  simp [eM]

private lemma PcD3PerpLam_eN_eN (m n : ℕ) : perp (eN m) (eN n) ∈ Lam := by
  rw [perp_eN_eN]
  split_ifs
  · exact eN_mem_Lam _
  · exact Submodule.zero_mem _

/-- `e_n^⊥ (e_s)` lies in `Λ`, for all `n`. -/
private lemma PcD3PerpLam_eN_eM (s : Multiset ℕ) (n : ℕ) : perp (eN n) (eM s) ∈ Lam := by
  induction s using Multiset.induction_on generalizing n with
  | empty =>
    have h : eM 0 = eN 0 := by simp [eM, eN_zero]
    rw [h]
    exact PcD3PerpLam_eN_eN n 0
  | cons a s ih =>
    rw [PcD3PerpLam_eM_cons, perp_eN_mul]
    exact Submodule.sum_mem _ fun i _ => Lam_mul (PcD3PerpLam_eN_eN i a) (ih (n - i))

/-- `e_n^⊥` maps `Λ` into `Λ`. -/
private lemma PcD3PerpLam_eN_Lam (n : ℕ) {x : V} (hx : x ∈ Lam) : perp (eN n) x ∈ Lam := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨s, rfl⟩ := hy
    exact PcD3PerpLam_eN_eM s n
  | zero =>
    rw [map_zero]
    exact Submodule.zero_mem _
  | add y z _ _ hy hz =>
    rw [map_add]
    exact Submodule.add_mem _ hy hz
  | smul r y _ hy =>
    rw [map_zsmul]
    exact Submodule.smul_mem _ r hy

/-- `e_s^⊥` maps `Λ` into `Λ`. -/
private lemma PcD3PerpLam_eM_Lam (s : Multiset ℕ) {g : V} (hg : g ∈ Lam) :
    perp (eM s) g ∈ Lam := by
  induction s using Multiset.induction_on with
  | empty =>
    simpa [eM] using hg
  | cons a s ih =>
    rw [PcD3PerpLam_eM_cons, perp_mul_apply]
    exact PcD3PerpLam_eN_Lam a ih

theorem perp_mem_Lam {f g : V} (hf : f ∈ Lam) (hg : g ∈ Lam) : perp f g ∈ Lam := by
  induction hf using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨s, rfl⟩ := hy
    exact PcD3PerpLam_eM_Lam s hg
  | zero =>
    rw [map_zero, LinearMap.zero_apply]
    exact Submodule.zero_mem _
  | add y z _ _ hy hz =>
    rw [map_add, LinearMap.add_apply]
    exact Submodule.add_mem _ hy hz
  | smul r y _ hy =>
    rw [map_zsmul, LinearMap.smul_apply]
    exact Submodule.smul_mem _ r hy

end RingCSP.Rcsp.Pc
