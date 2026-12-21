module

public import RingCSP.Alg.GIRelabel

@[expose] public section

namespace RingCSP.Alg

open RingCSP.Rcsp

variable {R : Type} [CommRing R]

theorem ZNF_eq_nfCG (K : ℕ) (dN : ℕ → ℕ → ℕ) (env : NFO K (toSym2 K dN) → R) :
    ZNF K (toSym2 K dN) R env = (nfCG K dN env).Z := by
  refine (CG_Z_eq_GI_Z (nfGI K (toSym2 K dN)) env (nfCG K dN env) (Equiv.refl _)
    (toSym2 K dN) (fun e => Equiv.refl _) ?_ ?_).symm
  · intro a b hab
    have h : (a : ℕ) < b := hab
    show dN a b = toSym2 K dN s((⟨a, a.2⟩ : Fin K), (⟨b, b.2⟩ : Fin K))
    simp only [toSym2, Sym2.lift_mk]
    rw [min_eq_left h.le, max_eq_right h.le]
  · intro a z
    have ha : (a : ℕ) < K := a.2
    unfold nfCG nfGI
    dsimp only
    refine (dif_pos ha).trans ((dif_pos ?hw).trans ?_)
    case hw =>
      intro b
      rw [dif_pos b.1.isLt]
      split_ifs with h2
      · exact Fin.isLt _
      · exfalso
        apply b.2
        apply Fin.ext
        exact congrArg Fin.val (not_not.mp h2)
    show env _ = env _
    congr 1
    refine Sigma.ext rfl (heq_of_eq (funext fun b => Fin.ext ?_))
    have hne : (⟨(b.1 : ℕ), b.1.isLt⟩ : Fin K) ≠ a := fun h => b.2 (Fin.ext (congrArg Fin.val h))
    simp only [dif_pos b.1.isLt, dif_pos hne]
    rfl

theorem nfCG_nfEnvOf (G : CG R) : (nfCG G.N G.d (nfEnvOf G.N G.d G.F)).Z = G.Z := by
  refine (CG_Z_eq_GI_Z G.toGI (fun o => G.F o.1 o.2) (nfCG G.N G.d (nfEnvOf G.N G.d G.F))
    (Equiv.refl _) (toSym2 G.N G.d) (fun e => Equiv.refl _) ?_ ?_).trans (toGI_Z G)
  · intro a b hab
    have h : (a : ℕ) < b := hab
    show G.d a b = toSym2 G.N G.d s((⟨a, a.2⟩ : Fin G.N), (⟨b, b.2⟩ : Fin G.N))
    simp only [toSym2, Sym2.lift_mk]
    rw [min_eq_left h.le, max_eq_right h.le]
  · intro a z
    have ha : (a : ℕ) < G.N := a.2
    unfold nfCG
    dsimp only
    refine (dif_pos ha).trans ((dif_pos ?hw).trans ?_)
    case hw =>
      intro b
      rw [dif_pos b.1.isLt]
      split_ifs with h2
      · exact Fin.isLt _
      · exfalso
        apply b.2
        apply Fin.ext
        exact congrArg Fin.val (not_not.mp h2)
    unfold CG.toGI nfEnvOf
    dsimp only
    congr 1
    funext b
    dsimp only
    split_ifs with h1 h2 h3 h4 <;> first | rfl | contradiction

theorem ZNF_nfEnvOf (G : CG R) : ZNF G.N (toSym2 G.N G.d) R (nfEnvOf G.N G.d G.F) = G.Z := by
  rw [ZNF_eq_nfCG, nfCG_nfEnvOf]

end RingCSP.Alg
