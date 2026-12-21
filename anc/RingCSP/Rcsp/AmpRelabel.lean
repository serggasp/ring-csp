module

public import RingCSP.Rcsp.GridDefs
public import RingCSP.Rcsp.OracleSubst

@[expose] public section

namespace RingCSP.Rcsp

open GI

private theorem sym_nd {α : Type} {a b : α} (h : a ≠ b) : ¬ (s(a, b) : Sym2 α).IsDiag := by
  rw [Sym2.mk_isDiag_iff]; exact h

theorem symm_ne {g : ℕ} (a : Grid.Cell g)
    (b : {b : Fin (g * g) // b ≠ finProdFinEquiv a}) : finProdFinEquiv.symm b.1 ≠ a :=
  fun h => b.2 (finProdFinEquiv.symm_apply_eq.1 h)

private theorem sym_map_symm {g : ℕ} (a : Grid.Cell g) (b : Fin (g * g)) :
    (s(a, finProdFinEquiv.symm b)).map finProdFinEquiv = s(finProdFinEquiv a, b) := by
  simp only [Sym2.map_mk, Equiv.apply_symm_apply]

/-- Edges of the grid mapped to edges of the normal form. -/
private def sigE (g : ℕ) :
    {E : Sym2 (Grid.Cell g) // ¬ E.IsDiag} ≃ {E : Sym2 (Fin (g * g)) // ¬ E.IsDiag} where
  toFun E := ⟨E.1.map finProdFinEquiv, fun h => E.2 ((Sym2.isDiag_map finProdFinEquiv.injective).1 h)⟩
  invFun E := ⟨E.1.map finProdFinEquiv.symm,
    fun h => E.2 ((Sym2.isDiag_map finProdFinEquiv.symm.injective).1 h)⟩
  left_inv E := Subtype.ext (by
    show Sym2.map _ (Sym2.map _ E.1) = E.1
    rw [Sym2.map_map, Equiv.symm_comp_self]
    exact congrFun Sym2.map_id _)
  right_inv E := Subtype.ext (by
    show Sym2.map _ (Sym2.map _ E.1) = E.1
    rw [Sym2.map_map, Equiv.self_comp_symm]
    exact congrFun Sym2.map_id _)

/-- The edge bijection transports assignments: the grid assignments to the normal-form ones. -/
private def phi {g : ℕ} (d : Sym2 (Fin (g * g)) → ℕ) :
    (Grid.gridGI (g := g) (fun E : Sym2 (Grid.Cell g) => d (E.map finProdFinEquiv))).Asg ≃
      (nfGI (g * g) d).Asg :=
  Equiv.piCongrLeft (fun E' : {E : Sym2 (Fin (g * g)) // ¬ E.IsDiag} => Fin (d E'.1)) (sigE g)

private theorem phi_val {g : ℕ} (d : Sym2 (Fin (g * g)) → ℕ)
    (x : (Grid.gridGI (g := g) (fun E : Sym2 (Grid.Cell g) => d (E.map finProdFinEquiv))).Asg)
    (E : {E : Sym2 (Grid.Cell g) // ¬ E.IsDiag}) (E' : {E : Sym2 (Fin (g * g)) // ¬ E.IsDiag})
    (h : sigE g E = E') : (phi d x E').val = (x E).val := by
  subst h
  show Fin.val ((Equiv.piCongrLeft (fun E' : {E : Sym2 (Fin (g * g)) // ¬ E.IsDiag} => Fin (d E'.1))
    (sigE g)) x (sigE g E)) = Fin.val (x E)
  exact congrArg Fin.val (Equiv.piCongrLeft_apply_apply
    (fun E' : {E : Sym2 (Fin (g * g)) // ¬ E.IsDiag} => Fin (d E'.1)) (sigE g) x E)

/-- The function of the normal-form constraint of `e a`, computed from the grid oracle `o`. -/
def zsymm {g : ℕ} (d : Sym2 (Fin (g * g)) → ℕ)
    (o : Grid.GO (g := g) (fun E : Sym2 (Grid.Cell g) => d (E.map finProdFinEquiv)))
    (b : {b : Fin (g * g) // b ≠ finProdFinEquiv o.1}) : Fin (d s(finProdFinEquiv o.1, b.1)) :=
  ⟨(o.2 ⟨finProdFinEquiv.symm b.1, symm_ne o.1 b⟩).val, by
    have h := (o.2 ⟨finProdFinEquiv.symm b.1, symm_ne o.1 b⟩).isLt
    simpa only [Sym2.map_mk, Equiv.apply_symm_apply] using h⟩

/-- The substitution map: a grid oracle answer becomes a normal-form oracle answer (cost 1). -/
def gmap {g : ℕ} (d : Sym2 (Fin (g * g)) → ℕ) :
    Grid.GO (g := g) (fun E : Sym2 (Grid.Cell g) => d (E.map finProdFinEquiv)) →
      OVal (NFO (g * g) d) :=
  fun o => OVal.ev ⟨finProdFinEquiv o.1, zsymm d o⟩

theorem gmap_apply {g : ℕ} (d : Sym2 (Fin (g * g)) → ℕ)
    (o : Grid.GO (g := g) (fun E : Sym2 (Grid.Cell g) => d (E.map finProdFinEquiv)))
    (R : Type) [CommRing R] (env : NFO (g * g) d → R) :
    gmap d o R env = env ⟨finProdFinEquiv o.1, zsymm d o⟩ := rfl

private theorem prod_relabel {g : ℕ} {R : Type} [CommRing R] (F : Fin (g * g) → R) :
    ∏ a : Fin (g * g), F a = ∏ a : Grid.Cell g, F (finProdFinEquiv a) :=
  (Equiv.prod_comp finProdFinEquiv F).symm

private theorem term_eq {g : ℕ} (d : Sym2 (Fin (g * g)) → ℕ) (R : Type) [CommRing R]
    (env : NFO (g * g) d → R)
    (x : (Grid.gridGI (g := g) (fun E : Sym2 (Grid.Cell g) => d (E.map finProdFinEquiv))).Asg) :
    ∏ a : Grid.Cell g, gmap d ⟨a, (Grid.gridGI (g := g)
        (fun E : Sym2 (Grid.Cell g) => d (E.map finProdFinEquiv))).nbr x a⟩ R env
      = ∏ a : Fin (g * g), env ⟨a, (nfGI (g * g) d).nbr (phi d x) a⟩ := by
  rw [prod_relabel]
  refine Finset.prod_congr rfl (fun a _ => ?_)
  rw [gmap_apply]
  congr 1
  refine Sigma.ext rfl (heq_of_eq (funext fun b => Fin.ext ?_))
  exact (phi_val d x ⟨s(a, finProdFinEquiv.symm b.1), sym_nd (symm_ne a b).symm⟩
    ⟨s(finProdFinEquiv a, b.1), sym_nd (fun h => b.2 h.symm)⟩
    (Subtype.ext (sym_map_symm a b.1))).symm

private theorem key {g : ℕ} (d : Sym2 (Fin (g * g)) → ℕ) (R : Type) [CommRing R]
    (env : NFO (g * g) d → R) :
    (Grid.gridGI (g := g) (fun E : Sym2 (Grid.Cell g) => d (E.map finProdFinEquiv))).Z R
        (fun o => gmap d o R env) = ZNF (g * g) d R env := by
  show ∑ x : (Grid.gridGI (g := g) (fun E : Sym2 (Grid.Cell g) => d (E.map finProdFinEquiv))).Asg,
      ∏ a : Grid.Cell g, gmap d ⟨a, (Grid.gridGI (g := g)
        (fun E : Sym2 (Grid.Cell g) => d (E.map finProdFinEquiv))).nbr x a⟩ R env
    = ∑ y : (nfGI (g * g) d).Asg, ∏ a : Fin (g * g), env ⟨a, (nfGI (g * g) d).nbr y a⟩
  exact Fintype.sum_equiv (phi d) _ _ (fun x => term_eq d R env x)

/-- Public form of `key`: the grid instance with oracles answered through `gmap` has
the partition function of the normal form on `Fin (g*g)`. -/
theorem Z_grid_eq_ZNF {g : ℕ} (d : Sym2 (Fin (g * g)) → ℕ) (R : Type) [CommRing R]
    (env : NFO (g * g) d → R) :
    (Grid.gridGI (g := g) (fun E : Sym2 (Grid.Cell g) => d (E.map finProdFinEquiv))).Z R
        (fun o => gmap d o R env) = ZNF (g * g) d R env :=
  key d R env

theorem cost_ZNF_of_grid (g : ℕ) (d : Sym2 (Fin (g * g)) → ℕ) (T : ℕ)
    (h : OCost (Grid.gridGI (g := g) (fun e => d (e.map finProdFinEquiv))).Z T) :
    OCost (ZNF (g * g) d) (3 * T + 2) := by
  have hg : ∀ o, OCost (gmap d o) 1 := fun o => cost_ev _
  have h2 := OCost.subst h hg
  have h3 : OCost (ZNF (g * g) d) (T * (1 + 2) + 2) :=
    OCost.congr h2 (fun R _ env => key d R env)
  exact OCost.mono h3 (le_of_eq (by ring))

end RingCSP.Rcsp
