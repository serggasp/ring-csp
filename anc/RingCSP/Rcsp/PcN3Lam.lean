module

public import RingCSP.Rcsp.PiecesDefs

@[expose] public section

namespace RingCSP.Rcsp.Pc

open MvPolynomial

private lemma PcN3Lam_eM_mul_eM (s s' : Multiset ℕ) : eM s * eM s' = eM (s + s') := by
  unfold eM
  rw [Multiset.map_add, Multiset.prod_add]

theorem one_mem_Lam : (1 : V) ∈ Lam := by
  have h : (1 : V) = eM 0 := by simp [eM]
  rw [h]
  exact Submodule.subset_span ⟨0, rfl⟩

theorem eM_mem_Lam (s : Multiset ℕ) : eM s ∈ Lam :=
  Submodule.subset_span ⟨s, rfl⟩

theorem eN_mem_Lam (n : ℕ) : eN n ∈ Lam := by
  have h : eN n = eM {n} := by simp [eM]
  rw [h]
  exact eM_mem_Lam _

theorem Lam_mul {f g : V} (hf : f ∈ Lam) (hg : g ∈ Lam) : f * g ∈ Lam := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s, rfl⟩ := hx
    induction hg using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨s', rfl⟩ := hy
      rw [PcN3Lam_eM_mul_eM]
      exact eM_mem_Lam _
    | zero => simp
    | add y z _ _ hy hz => rw [mul_add]; exact Submodule.add_mem _ hy hz
    | smul n y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ n hy
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
  | smul n x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ n hx

end RingCSP.Rcsp.Pc
