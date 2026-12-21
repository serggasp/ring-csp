module

public import RingCSP.A3.A3Defs

@[expose] public section

namespace RingCSP.A3

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecA3 Algolean.Algorithms

theorem sos_concat {N n : ℕ} (k : ℕ → ℕ) (Fs Fs' : (θ : ℕ) → Fin (k θ) → Fin N → Fin N → ℤ)
    (h : sqNorms ℤ N = ∑ θ ∈ Finset.range n, ∑ i, bilin (Fs θ i) * bilin (Fs' θ i)) :
    ∃ F F' : Fin (∑ θ ∈ Finset.range n, k θ) → Fin N → Fin N → ℤ,
      SosIdentity N _ F F' := by
  classical
  have hsum : ∑ θ ∈ Finset.range n, k θ = ∑ θ : Fin n, k θ :=
    (Fin.sum_univ_eq_sum_range k n).symm
  let e : Fin (∑ θ ∈ Finset.range n, k θ) ≃ (Σ θ : Fin n, Fin (k θ)) :=
    (finCongr hsum).trans finSigmaFinEquiv.symm
  refine ⟨fun j => Fs (e j).1 (e j).2, fun j => Fs' (e j).1 (e j).2, ?_⟩
  unfold SosIdentity
  rw [h]
  have hsig : ∑ θ ∈ Finset.range n, ∑ i, bilin (Fs θ i) * bilin (Fs' θ i)
      = ∑ p : (Σ θ : Fin n, Fin (k θ)), bilin (Fs p.1 p.2) * bilin (Fs' p.1 p.2) := by
    rw [Fintype.sum_sigma, ← Fin.sum_univ_eq_sum_range
      (fun θ => ∑ i : Fin (k θ), bilin (Fs θ i) * bilin (Fs' θ i)) n]
  rw [hsig]
  exact (Equiv.sum_comp e (fun p => bilin (Fs p.1 p.2) * bilin (Fs' p.1 p.2))).symm

end RingCSP.A3
