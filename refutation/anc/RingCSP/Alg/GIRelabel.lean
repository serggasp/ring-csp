module

public import RingCSP.Alg.CGDefs

@[expose] public section

namespace RingCSP.Alg

open RingCSP.Rcsp

section GIRelabelAux

variable {O : Type} (G : GI O) {R : Type} (C : CG R)
  (σ : G.ι ≃ Fin C.N) (dd : Sym2 G.ι → ℕ) (enc : ∀ e, G.D e ≃ Fin (dd e))

private lemma GIRelabel_notDiag (p : C.Edge) :
    ¬ (s(σ.symm p.1.1, σ.symm p.1.2) : Sym2 G.ι).IsDiag := by
  rw [Sym2.mk_isDiag_iff]
  intro h
  exact (ne_of_lt p.2) (σ.symm.injective h)

/-- The edge of `G` over the pair `p`. -/
private def GIRelabel_edge (p : C.Edge) : G.Edge :=
  ⟨s(σ.symm p.1.1, σ.symm p.1.2), GIRelabel_notDiag G C σ p⟩

private lemma GIRelabel_encval (x : G.Asg) (e e' : G.Edge) (h : e.1 = e'.1) :
    ((enc e.1 (x e)) : ℕ) = ((enc e'.1 (x e')) : ℕ) := by
  obtain ⟨e, he⟩ := e
  obtain ⟨e', he'⟩ := e'
  simp only at h
  subst h
  rfl

private lemma GIRelabel_rep (e : G.Edge) : ∃ p : C.Edge, e.1 = s(σ.symm p.1.1, σ.symm p.1.2) := by
  obtain ⟨z, hz⟩ := e
  induction z using Sym2.ind with
  | h u v =>
    have huv : σ u ≠ σ v := fun h => hz (by rw [Sym2.mk_isDiag_iff]; exact σ.injective h)
    rcases lt_or_gt_of_ne huv with h | h
    · exact ⟨⟨(σ u, σ v), h⟩, by simp⟩
    · exact ⟨⟨(σ v, σ u), h⟩, by simp [Sym2.eq_swap]⟩

private lemma GIRelabel_uniq (p q : C.Edge)
    (h : (s(σ.symm p.1.1, σ.symm p.1.2) : Sym2 G.ι) = s(σ.symm q.1.1, σ.symm q.1.2)) : p = q := by
  rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Subtype.ext (Prod.ext (σ.symm.injective h1) (σ.symm.injective h2))
  · have h1 := σ.symm.injective h1
    have h2 := σ.symm.injective h2
    exact absurd (lt_trans p.2 (h1 ▸ h2 ▸ q.2)) (lt_irrefl _)

variable (hd : ∀ a b : Fin C.N, a < b → C.d a b = dd s(σ.symm a, σ.symm b))

/-- A graph-instance assignment as an assignment of `C`. -/
private def GIRelabel_Φ (x : G.Asg) : C.Asg := fun p =>
  Fin.cast (hd p.1.1 p.1.2 p.2).symm (enc _ (x (GIRelabel_edge G C σ p)))

private lemma GIRelabel_Φ_val (x : G.Asg) (p : C.Edge) :
    ((GIRelabel_Φ G C σ dd enc hd x p) : ℕ) = (enc _ (x (GIRelabel_edge G C σ p)) : ℕ) := rfl

private lemma GIRelabel_Φ_bij : Function.Bijective (GIRelabel_Φ G C σ dd enc hd) := by
  constructor
  · intro x x' hxx
    funext e
    obtain ⟨p, hp⟩ := GIRelabel_rep G C σ e
    have h1 := congrArg (fun y => ((y p : Fin _) : ℕ)) hxx
    simp only [GIRelabel_Φ_val] at h1
    rw [← GIRelabel_encval G dd enc x e _ hp, ← GIRelabel_encval G dd enc x' e _ hp] at h1
    exact (enc _).injective (Fin.ext h1)
  · intro y
    refine ⟨fun e => (enc e.1).symm ⟨(y (Classical.choose (GIRelabel_rep G C σ e)) : ℕ), ?_⟩, ?_⟩
    · have h := (y (Classical.choose (GIRelabel_rep G C σ e))).isLt
      refine lt_of_lt_of_eq h ?_
      rw [hd _ _ (Classical.choose (GIRelabel_rep G C σ e)).2,
        ← Classical.choose_spec (GIRelabel_rep G C σ e)]
    · funext p
      apply Fin.ext
      rw [GIRelabel_Φ_val, Equiv.apply_symm_apply]
      show ((y (Classical.choose (GIRelabel_rep G C σ (GIRelabel_edge G C σ p))) : Fin _) : ℕ) = _
      rw [GIRelabel_uniq G C σ _ _
        (Classical.choose_spec (GIRelabel_rep G C σ (GIRelabel_edge G C σ p))).symm]

end GIRelabelAux

theorem CG_Z_eq_GI_Z {O : Type} (G : GI O) {R : Type} [CommRing R] (env : O → R) (C : CG R)
    (σ : G.ι ≃ Fin C.N) (dd : Sym2 G.ι → ℕ) (enc : ∀ e, G.D e ≃ Fin (dd e))
    (hd : ∀ a b : Fin C.N, a < b → C.d a b = dd s(σ.symm a, σ.symm b))
    (hF : ∀ (a : Fin C.N) (z : (b : {b : G.ι // b ≠ σ.symm a}) → G.D s(σ.symm a, b.1)),
      C.F a (fun b =>
        if h : b < C.N then
          (if h' : (⟨b, h⟩ : Fin C.N) ≠ a then
            (enc _ (z ⟨σ.symm ⟨b, h⟩, fun e => h' (σ.symm.injective e)⟩)).val
          else 0)
        else 0) = G.F (σ.symm a) z R env) :
    C.Z = G.Z R env := by
  symm
  show ∑ x : G.Asg, ∏ a, G.F a (G.nbr x a) R env = ∑ y : C.Asg, ∏ a : Fin C.N, C.F a (C.sym y a)
  refine Fintype.sum_bijective (GIRelabel_Φ G C σ dd enc hd) (GIRelabel_Φ_bij G C σ dd enc hd)
    _ _ (fun x => ?_)
  refine Eq.symm (Fintype.prod_equiv σ.symm _ _ (fun k => ?_))
  rw [← hF k (G.nbr x (σ.symm k))]
  congr 1
  funext b
  unfold CG.sym CG.val
  by_cases hb : b < C.N
  · by_cases hbk : (⟨b, hb⟩ : Fin C.N) ≠ k
    · have hne : (k : ℕ) ≠ b := fun h => hbk (Fin.ext h.symm)
      have hc : min (k : ℕ) b < max (k : ℕ) b ∧ max (k : ℕ) b < C.N :=
        ⟨by omega, by omega⟩
      rw [dite_eq_left_of_eq_true (eq_true hc), dite_eq_left_of_eq_true (eq_true hb), dite_eq_left_of_eq_true (eq_true hbk), GIRelabel_Φ_val]
      refine GIRelabel_encval G dd enc x _
        ⟨s(σ.symm k, σ.symm ⟨b, hb⟩), G.mk_not_isDiag (fun e => hbk (σ.symm.injective e))⟩ ?_
      show s(σ.symm ⟨min (k : ℕ) b, lt_trans hc.1 hc.2⟩, σ.symm ⟨max (k : ℕ) b, hc.2⟩) =
        s(σ.symm k, σ.symm ⟨b, hb⟩)
      rcases lt_or_gt_of_ne hne with h | h
      · have e1 : (⟨min (k : ℕ) b, lt_trans hc.1 hc.2⟩ : Fin C.N) = k :=
          Fin.ext (min_eq_left h.le)
        have e2 : (⟨max (k : ℕ) b, hc.2⟩ : Fin C.N) = ⟨b, hb⟩ :=
          Fin.ext (max_eq_right h.le)
        rw [e1, e2]
      · have e1 : (⟨min (k : ℕ) b, lt_trans hc.1 hc.2⟩ : Fin C.N) = ⟨b, hb⟩ :=
          Fin.ext (min_eq_right h.le)
        have e2 : (⟨max (k : ℕ) b, hc.2⟩ : Fin C.N) = k :=
          Fin.ext (max_eq_left h.le)
        rw [e1, e2, Sym2.eq_swap]
    · have hkb : (k : ℕ) = b := by
        simp only [ne_eq, not_not] at hbk; rw [← hbk]
      have hc : ¬ (min (k : ℕ) b < max (k : ℕ) b ∧ max (k : ℕ) b < C.N) := by
        rw [hkb]; simp
      rw [dite_eq_right_of_eq_false (eq_false hc), dite_eq_left_of_eq_true (eq_true hb), dite_eq_right_of_eq_false (eq_false hbk)]
  · have hc : ¬ (min (k : ℕ) b < max (k : ℕ) b ∧ max (k : ℕ) b < C.N) := by
      intro h; omega
    rw [dite_eq_right_of_eq_false (eq_false hc), dite_eq_right_of_eq_false (eq_false hb)]

/-- A concrete instance is its own Part A graph instance `toGI`, with oracles answered by `F`. -/
theorem toGI_Z {R : Type} [CommRing R] (C : CG R) :
    C.toGI.Z R (fun o => C.F o.1 o.2) = C.Z := by
  refine (CG_Z_eq_GI_Z C.toGI (fun o => C.F o.1 o.2) C (Equiv.refl _) (toSym2 C.N C.d)
    (fun _ => Equiv.refl _) (fun a b hab => ?_) (fun a z => rfl)).symm
  show C.d a b = C.d (min a.1 b.1) (max a.1 b.1)
  rw [min_eq_left (Fin.le_def.1 hab.le), max_eq_right (Fin.le_def.1 hab.le)]

end RingCSP.Alg
