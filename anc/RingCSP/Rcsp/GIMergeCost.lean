module

public import RingCSP.Rcsp.GI
public import RingCSP.Rcsp.OracleSum

@[expose] public section

namespace RingCSP.Rcsp.GI

variable {O : Type} (G : GI O) {κ : Type} [Fintype κ] [DecidableEq κ] (π : G.ι → κ)

theorem card_merge_D (E : Sym2 κ) :
    Fintype.card ((G.merge π).D E) = ∏ e : G.edgesOver π E, Fintype.card (G.D e.1.1) := by
  exact Fintype.card_pi

theorem card_innerAsg (A : κ) :
    Fintype.card (G.InnerAsg π A) = ∏ e : G.inner π A, Fintype.card (G.D e.1.1) := by
  exact Fintype.card_pi

theorem cost_merge_F {t : ℕ} (h : G.FCost t) (A : κ)
    (z : (B : {B : κ // B ≠ A}) → (G.merge π).D s(A, B.1)) :
    OCost ((G.merge π).F A z)
      (Fintype.card (G.InnerAsg π A) * (Fintype.card {a : G.ι // π a = A} * (t + 1) + 2) + 1) := by
  have hprod : ∀ y : G.InnerAsg π A,
      OCost (OVal.prod (Finset.univ : Finset {a : G.ι // π a = A}) fun a =>
        G.F a.1 (G.mergeVal π A z y a)) (Fintype.card {a : G.ι // π a = A} * (t + 1) + 1) := by
    intro y
    have := cost_prod (O := O) (Finset.univ : Finset {a : G.ι // π a = A})
      (fun a => G.F a.1 (G.mergeVal π A z y a)) t (fun a _ => h a.1 _)
    rw [Finset.card_univ] at this
    exact this
  have hsum := cost_sum (O := O) (Finset.univ : Finset (G.InnerAsg π A))
    (fun y => OVal.prod (Finset.univ : Finset {a : G.ι // π a = A}) fun a =>
        G.F a.1 (G.mergeVal π A z y a))
    (Fintype.card {a : G.ι // π a = A} * (t + 1) + 1) (fun y _ => hprod y)
  rw [Finset.card_univ] at hsum
  exact hsum

end RingCSP.Rcsp.GI
