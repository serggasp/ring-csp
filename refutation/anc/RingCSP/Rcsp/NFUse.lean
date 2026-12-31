module

public import RingCSP.Rcsp.GIToNF
public import RingCSP.Rcsp.OracleSubst

@[expose] public section

namespace RingCSP.Rcsp

variable {O : Type}

theorem cost_Z_of_achievable {K : ℕ} {e κ : ℝ} (hA : Achievable K e κ) (G : GI O)
    (σ : G.ι ≃ Fin K) (lam : ℕ) (hlam : 1 ≤ lam)
    (hcard : ∀ a b : G.ι, a ≠ b → Fintype.card (G.D s(a, b)) ≤ 2 ^ lam) (t : ℕ)
    (ht : G.FCost t) :
    OCost G.Z (⌊κ * (2 : ℝ) ^ (e * (K : ℝ) ^ 2 * lam)⌋₊ * (t + 2) + 2) := by
  by_cases h : ∀ a b : G.ι, a ≠ b → 0 < Fintype.card (G.D s(a, b))
  · have hd : ∀ E : Sym2 (Fin K), ¬ E.IsDiag →
        1 ≤ G.toNFd σ E ∧ G.toNFd σ E ≤ 2 ^ lam := by
      intro E hE
      induction E using Sym2.ind
      next x y =>
        have hne : x ≠ y := fun h' => hE (Sym2.mk_isDiag_iff.2 h')
        have hne' : σ.symm x ≠ σ.symm y := fun h' => hne (σ.symm.injective h')
        simp only [GI.toNFd, Sym2.map_mk]
        exact ⟨h _ _ hne', hcard _ _ hne'⟩
    have h1 := hA lam hlam (G.toNFd σ) hd
    have h2 := OCost.subst (g := G.toNFenv σ) (t := t) h1 (fun o => ht _ _)
    exact OCost.congr h2 (fun R _ env => (G.Z_eq_subst_toNF σ R env).symm)
  · push Not at h
    obtain ⟨a, b, hab, hz⟩ := h
    have hE : IsEmpty (G.D s(a, b)) := Fintype.card_eq_zero_iff.1 (Nat.le_zero.1 hz)
    have hZ : OVal.Eq G.Z OVal.zero := fun R _ env =>
      Finset.sum_eq_zero (fun x _ => (IsEmpty.false (x ⟨s(a, b), G.mk_not_isDiag hab.symm⟩)).elim)
    exact OCost.congr (cost_zero.mono (by omega)) (fun R _ env => (hZ R env).symm)

end RingCSP.Rcsp
