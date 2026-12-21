module

public import RingCSP.Rcsp.GI

@[expose] public section

namespace RingCSP.Rcsp.GI

variable {O : Type} (G : GI O)

private lemma sym2_map_symm_map {K : ℕ} (σ : G.ι ≃ Fin K) (z : Sym2 G.ι) :
    (z.map σ).map σ.symm = z := by
  simp [Sym2.map_map]

private lemma sym2_map_map_symm {K : ℕ} (σ : G.ι ≃ Fin K) (z : Sym2 (Fin K)) :
    (z.map σ.symm).map σ = z := by
  simp [Sym2.map_map]

private lemma not_isDiag_map {K : ℕ} (σ : G.ι ≃ Fin K) (z : Sym2 G.ι) (h : ¬ z.IsDiag) :
    ¬ (z.map σ).IsDiag :=
  fun h' => h ((Sym2.isDiag_map σ.injective).1 h')

/-- The edge of `G` lying over a non-diagonal edge of `Fin K`. -/
private noncomputable def preEdge {K : ℕ} (σ : G.ι ≃ Fin K)
    (E : {E : Sym2 (Fin K) // ¬ E.IsDiag}) : G.Edge :=
  ⟨E.1.map σ.symm, fun h => E.2 ((Sym2.isDiag_map σ.symm.injective).1 h)⟩

private lemma map_preEdge {K : ℕ} (σ : G.ι ≃ Fin K) (E : {E : Sym2 (Fin K) // ¬ E.IsDiag}) :
    (preEdge G σ E).1.map σ = E.1 := by
  show (E.1.map σ.symm).map σ = E.1
  exact sym2_map_map_symm G σ E.1

private lemma card_map {K : ℕ} (σ : G.ι ≃ Fin K) (e : G.Edge) :
    G.toNFd σ (e.1.map σ) = Fintype.card (G.D e.1) := by
  simp only [toNFd, sym2_map_symm_map G σ e.1]

/-- A graph-instance assignment, read as an assignment of the normal form. -/
private noncomputable def toAsgK {K : ℕ} (σ : G.ι ≃ Fin K) (x : G.Asg) :
    (E : {E : Sym2 (Fin K) // ¬ E.IsDiag}) → Fin (G.toNFd σ E.1) :=
  fun E => Fintype.equivFin (G.D (preEdge G σ E).1) (x (preEdge G σ E))

private lemma toAsgK_val {K : ℕ} (σ : G.ι ≃ Fin K) (x : G.Asg) (e : G.Edge)
    (E : {E : Sym2 (Fin K) // ¬ E.IsDiag}) (hE : E.1 = e.1.map σ) :
    ((toAsgK G σ x E : Fin _) : ℕ) = ((Fintype.equivFin (G.D e.1) (x e) : Fin _) : ℕ) := by
  have h : preEdge G σ E = e :=
    Subtype.ext (by show E.1.map σ.symm = e.1; rw [hE, sym2_map_symm_map G σ e.1])
  subst h
  rfl

private lemma symm_of_val {α : Type} [Fintype α] {n : ℕ} (h : n = Fintype.card α)
    (y : Fin n) (w : α) (hv : (y : ℕ) = ((Fintype.equivFin α w : Fin _) : ℕ)) :
    (Fintype.equivFin α).symm (Fin.cast h y) = w := by
  apply (Fintype.equivFin α).injective
  apply Fin.ext
  simp [hv]

private lemma toAsgK_bij {K : ℕ} (σ : G.ι ≃ Fin K) : Function.Bijective (toAsgK G σ) := by
  constructor
  · intro x x' hxx
    funext e
    have hE : ¬ (e.1.map σ).IsDiag := not_isDiag_map G σ e.1 e.2
    have h1 : ((toAsgK G σ x ⟨e.1.map σ, hE⟩ : Fin _) : ℕ) =
        ((toAsgK G σ x' ⟨e.1.map σ, hE⟩ : Fin _) : ℕ) := by rw [hxx]
    rw [toAsgK_val G σ x e ⟨e.1.map σ, hE⟩ rfl, toAsgK_val G σ x' e ⟨e.1.map σ, hE⟩ rfl] at h1
    exact (Fintype.equivFin _).injective (Fin.ext h1)
  · intro y
    refine ⟨fun e => (Fintype.equivFin (G.D e.1)).symm
      (Fin.cast (card_map G σ e) (y ⟨e.1.map σ, not_isDiag_map G σ e.1 e.2⟩)), ?_⟩
    funext E
    apply Fin.ext
    rw [toAsgK_val G σ _ (preEdge G σ E) E (map_preEdge G σ E).symm]
    simp only [Equiv.apply_symm_apply, Fin.val_cast]
    exact congrArg (fun z => ((y z : Fin _) : ℕ))
      (Subtype.ext (map_preEdge G σ E))

private lemma notDiag_fin {K : ℕ} (σ : G.ι ≃ Fin K) (k : Fin K) (c : G.ι)
    (hc : c ≠ σ.symm k) : ¬ (s(k, σ c) : Sym2 (Fin K)).IsDiag := fun h => by
  rw [Sym2.mk_isDiag_iff] at h
  exact hc (by rw [h, Equiv.symm_apply_apply])

theorem Z_eq_subst_toNF {K : ℕ} (σ : G.ι ≃ Fin K) :
    OVal.Eq G.Z (OVal.subst (ZNF K (G.toNFd σ)) (G.toNFenv σ)) := by
  intro R _ env
  show _ = ∑ y : (nfGI K (G.toNFd σ)).Asg,
    ∏ a : Fin K, G.toNFenv σ ⟨a, GI.nbr (nfGI K (G.toNFd σ)) y a⟩ R env
  refine Fintype.sum_bijective (toAsgK G σ) (toAsgK_bij G σ) _ _ (fun x => ?_)
  refine Eq.symm (Fintype.prod_equiv σ.symm _ _ (fun k => ?_))
  refine congrArg (fun f => G.F (σ.symm k) f R env) (funext fun b => ?_)
  refine symm_of_val _ _ _ ?_
  exact toAsgK_val G σ x ⟨s(σ.symm k, b.1), G.mk_not_isDiag b.2⟩
    ⟨s(k, σ b.1), notDiag_fin G σ k b.1 b.2⟩
    (by simp)

end RingCSP.Rcsp.GI
