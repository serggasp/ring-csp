module

public import RingCSP.Rcsp.GI

@[expose] public section

namespace RingCSP.Rcsp.GI

variable {O : Type} (G : GI O) {κ : Type} [Fintype κ] [DecidableEq κ] (π : G.ι → κ)

private theorem diag_exists {α : Type} (E : Sym2 α) (h : E.IsDiag) : ∃ A, E = s(A, A) := by
  induction E using Sym2.ind with
  | h a b => exact ⟨a, by rw [Sym2.mk_isDiag_iff.1 h]⟩

private theorem diag_choose_eq {E : Sym2 κ} {A : κ} (hd : E.IsDiag) (h : E = s(A, A)) :
    Classical.choose (diag_exists E hd) = A := by
  have h1 := (Classical.choose_spec (diag_exists E hd)).symm.trans h
  rcases Sym2.eq_iff.1 h1 with ⟨h2, _⟩ | ⟨h2, _⟩ <;> exact h2

private theorem inner_eq (y : (A : κ) → G.InnerAsg π A) (e : G.Edge) {A c : κ}
    (h : e.1.map π = s(c, c)) (h' : e.1.map π = s(A, A)) (hc : c = A) :
    y c ⟨e, h⟩ = y A ⟨e, h'⟩ := by
  subst hc
  rfl

/-- Reassemble an assignment of `G` from the merged and the inner assignments. -/
private noncomputable def mergeAsg (p : (G.merge π).Asg × ((A : κ) → G.InnerAsg π A)) : G.Asg :=
  fun e =>
    if h : (e.1.map π).IsDiag then
      p.2 (Classical.choose (diag_exists _ h)) ⟨e, Classical.choose_spec (diag_exists _ h)⟩
    else
      p.1 ⟨e.1.map π, h⟩ ⟨e, rfl⟩

/-- Split an assignment of `G` into the merged and the inner assignments. -/
private def splitAsg (x : G.Asg) : (G.merge π).Asg × ((A : κ) → G.InnerAsg π A) :=
  (fun _ e => x e.1, fun _ e => x e.1)

private theorem mergeAsg_splitAsg (x : G.Asg) : mergeAsg G π (splitAsg G π x) = x := by
  funext e
  unfold mergeAsg splitAsg
  dsimp only
  split_ifs with h
  · rfl
  · rfl

private theorem mergeAsg_z (z : (G.merge π).Asg) (y : (A : κ) → G.InnerAsg π A)
    (e : G.Edge) (E : {E : Sym2 κ // ¬ E.IsDiag}) (h : e.1.map π = E.1) :
    mergeAsg G π (z, y) e = z E ⟨e, h⟩ := by
  obtain ⟨E, hE⟩ := E
  change e.1.map π = E at h
  subst h
  unfold mergeAsg
  dsimp only
  rw [dif_neg hE]
  rfl

private theorem mergeAsg_y (z : (G.merge π).Asg) (y : (A : κ) → G.InnerAsg π A)
    (A : κ) (e : G.inner π A) : mergeAsg G π (z, y) e.1 = y A e := by
  have hd : (e.1.1.map π).IsDiag := by rw [e.2, Sym2.mk_isDiag_iff]
  unfold mergeAsg
  dsimp only
  rw [dif_pos hd]
  exact inner_eq G π y e.1 _ e.2 (diag_choose_eq hd e.2)

private theorem splitAsg_mergeAsg (p : (G.merge π).Asg × ((A : κ) → G.InnerAsg π A)) :
    splitAsg G π (mergeAsg G π p) = p := by
  obtain ⟨z, y⟩ := p
  refine Prod.ext ?_ ?_
  · funext E e
    exact mergeAsg_z G π z y e.1 E e.2
  · funext A e
    exact mergeAsg_y G π z y A e

private noncomputable def splitEquiv : G.Asg ≃ (G.merge π).Asg × ((A : κ) → G.InnerAsg π A) where
  toFun := splitAsg G π
  invFun := mergeAsg G π
  left_inv := mergeAsg_splitAsg G π
  right_inv := splitAsg_mergeAsg G π

private theorem mergeVal_eq (p : (G.merge π).Asg × ((A : κ) → G.InnerAsg π A)) (a : G.ι) :
    G.mergeVal π (π a) ((G.merge π).nbr p.1 (π a)) (p.2 (π a)) ⟨a, rfl⟩
      = G.nbr (mergeAsg G π p) a := by
  funext b
  by_cases hb : π b.1 = π a
  · have hE : (s(a, b.1) : Sym2 G.ι).map π = s(π a, π a) := by
      rw [Sym2.map_mk, hb]
    have hd : ((s(a, b.1) : Sym2 G.ι).map π).IsDiag := by rw [hE, Sym2.mk_isDiag_iff]
    unfold GI.mergeVal
    rw [dif_pos hb]
    unfold GI.nbr mergeAsg
    dsimp only
    rw [dif_pos hd]
    exact inner_eq G π p.2 ⟨s(a, b.1), G.mk_not_isDiag b.2⟩ hE _ (diag_choose_eq hd hE).symm
  · have hd : ¬ ((s(a, b.1) : Sym2 G.ι).map π).IsDiag := by
      rw [Sym2.map_mk, Sym2.mk_isDiag_iff]
      exact fun h => hb h.symm
    unfold GI.mergeVal
    rw [dif_neg hb]
    unfold GI.nbr mergeAsg
    dsimp only
    rw [dif_neg hd]
    rfl

/-- The summand of the merged partition function at a pair of merged and inner assignments. -/
private def Phi (R : Type) [CommRing R] (env : O → R)
    (p : (G.merge π).Asg × ((A : κ) → G.InnerAsg π A)) : R :=
  ∏ a : G.ι, G.F a (G.mergeVal π (π a) ((G.merge π).nbr p.1 (π a)) (p.2 (π a)) ⟨a, rfl⟩) R env

private theorem prod_fiber {M : Type} [CommMonoid M] {ι α : Type} [Fintype ι] [Fintype α]
    [DecidableEq α] (p : ι → α) (f : (A : α) → {a : ι // p a = A} → M) :
    ∏ A : α, ∏ a : {a : ι // p a = A}, f A a = ∏ a : ι, f (p a) ⟨a, rfl⟩ := by
  rw [← Fintype.prod_fiberwise p (fun a => f (p a) ⟨a, rfl⟩)]
  refine Finset.prod_congr rfl (fun A _ => Finset.prod_congr rfl (fun a _ => ?_))
  obtain ⟨a, ha⟩ := a
  subst ha
  rfl

theorem Z_merge : OVal.Eq (G.merge π).Z G.Z := by
  intro R _ env
  show (∑ w : (G.merge π).Asg, ∏ A : κ, ∑ y : G.InnerAsg π A,
      ∏ a : {a : G.ι // π a = A}, G.F a.1 (G.mergeVal π A ((G.merge π).nbr w A) y a) R env)
      = ∑ x : G.Asg, ∏ a : G.ι, G.F a (G.nbr x a) R env
  have h1 : ∀ w : (G.merge π).Asg, (∏ A : κ, ∑ y : G.InnerAsg π A,
      ∏ a : {a : G.ι // π a = A}, G.F a.1 (G.mergeVal π A ((G.merge π).nbr w A) y a) R env)
      = ∑ Y : (A : κ) → G.InnerAsg π A, Phi G π R env (w, Y) := by
    intro w
    rw [Fintype.prod_sum]
    refine Fintype.sum_congr _ _ (fun Y => ?_)
    exact prod_fiber π (fun A a => G.F a.1 (G.mergeVal π A ((G.merge π).nbr w A) (Y A) a) R env)
  have hsplit : ∀ x : G.Asg, (∏ a : G.ι, G.F a (G.nbr x a) R env)
      = Phi G π R env (splitAsg G π x) := by
    intro x
    unfold Phi
    refine Finset.prod_congr rfl (fun a _ => ?_)
    rw [mergeVal_eq G π (splitAsg G π x) a, mergeAsg_splitAsg]
  calc (∑ w : (G.merge π).Asg, ∏ A : κ, ∑ y : G.InnerAsg π A,
      ∏ a : {a : G.ι // π a = A}, G.F a.1 (G.mergeVal π A ((G.merge π).nbr w A) y a) R env)
      = ∑ w : (G.merge π).Asg, ∑ Y : (A : κ) → G.InnerAsg π A, Phi G π R env (w, Y) :=
        Fintype.sum_congr _ _ h1
    _ = ∑ p : (G.merge π).Asg × ((A : κ) → G.InnerAsg π A), Phi G π R env p :=
        (Fintype.sum_prod_type (Phi G π R env)).symm
    _ = ∑ x : G.Asg, ∏ a : G.ι, G.F a (G.nbr x a) R env :=
        (Fintype.sum_equiv (splitEquiv G π) (fun x => ∏ a : G.ι, G.F a (G.nbr x a) R env)
          (Phi G π R env) hsplit).symm

end RingCSP.Rcsp.GI
