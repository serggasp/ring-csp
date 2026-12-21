module

public import RingCSP.Rcsp.Oracle

/-!
# Graph instances, merging and the normal form (definitions only)

A *graph instance* `GI O` is a read-twice Ring CSP instance: its constraints are the vertices
`ι`, and every unordered pair `e` of distinct vertices carries one variable with a finite domain
`D e` (several variables shared by the same two constraints are packed into one; a pair that
shares no variable has a one-element domain). The function of vertex `a` sees the values of the
edges at `a`. Values are `OVal O`, so a graph instance may have functions computed by
subprograms over the oracles `O`.

* `GI.Z`: the partition function.
* `GI.merge π`: merging along `π : ι → κ` (paper `sec:operations`, `eq:merge`): the variable of
  a pair of classes packs all variables between them; variables inside a class are summed out.
* `NFO`, `nfGI`, `ZNF`: normal-form instances with `K` constraints and edge domain sizes `d`
  (paper `sec:normal`), and `Achievable` (paper `def:achievable`), in a form where the domain
  sizes may be any `d E ≤ 2^λ`.
* `GI.toNFd`, `GI.toNFenv`: a graph instance on `K` vertices, read as a normal-form instance.
-/

@[expose] public section

namespace RingCSP.Rcsp

/-- A graph instance (read-twice instance) with values over the oracles `O`. -/
structure GI (O : Type) where
  /-- The constraints. -/
  ι : Type
  [fι : Fintype ι]
  [dι : DecidableEq ι]
  /-- The domain of the variable on an unordered pair of constraints. -/
  D : Sym2 ι → Type
  [fD : ∀ e, Fintype (D e)]
  [dD : ∀ e, DecidableEq (D e)]
  /-- The constraint function of `a`, given the values of the edges at `a`. -/
  F : (a : ι) → ((b : {b : ι // b ≠ a}) → D s(a, b.1)) → OVal O

attribute [instance] GI.fι GI.dι GI.fD GI.dD

namespace GI

variable {O : Type} (G : GI O)

/-- The edges: unordered pairs of distinct constraints. -/
abbrev Edge : Type := {e : Sym2 G.ι // ¬ e.IsDiag}

theorem mk_not_isDiag {a b : G.ι} (h : b ≠ a) : ¬ (s(a, b) : Sym2 G.ι).IsDiag := by
  rw [Sym2.mk_isDiag_iff]; exact fun h' => h h'.symm

/-- Full assignments: a value for every edge. -/
abbrev Asg : Type := (e : G.Edge) → G.D e.1

/-- The values seen by constraint `a`. -/
def nbr (x : G.Asg) (a : G.ι) : (b : {b : G.ι // b ≠ a}) → G.D s(a, b.1) :=
  fun b => x ⟨s(a, b.1), G.mk_not_isDiag b.2⟩

/-- The partition function `Σ_x Π_a F_a(x at a)`. -/
def Z : OVal O := fun R _ env => ∑ x : G.Asg, ∏ a, G.F a (G.nbr x a) R env

/-- Every constraint function has a program of length at most `t`. -/
def FCost (t : ℕ) : Prop := ∀ a z, OCost (G.F a z) t

/-! ### Merging -/

section Merge

variable {κ : Type} [Fintype κ] [DecidableEq κ] (π : G.ι → κ)

/-- The edges of `G` whose ends are mapped by `π` to the pair `E`. -/
abbrev edgesOver (E : Sym2 κ) : Type := {e : G.Edge // e.1.map π = E}

/-- The edges internal to the class `A`. -/
abbrev inner (A : κ) : Type := G.edgesOver π s(A, A)

/-- Assignments to the edges internal to `A`. -/
abbrev InnerAsg (A : κ) : Type := (e : G.inner π A) → G.D e.1.1

omit [Fintype κ] [DecidableEq κ] in
theorem map_mk_eq {a b : G.ι} {A B : κ} (ha : π a = A) (hb : π b = B) :
    (s(a, b) : Sym2 G.ι).map π = s(A, B) := by
  simp [Sym2.map_mk, ha, hb]

/-- The value, seen from `a` in class `A`, of the edge to `b`: inside the class it comes from
`y`, otherwise from the packed variable of the pair of classes. -/
def mergeVal (A : κ) (z : (B : {B : κ // B ≠ A}) → ((e : G.edgesOver π s(A, B.1)) → G.D e.1.1))
    (y : G.InnerAsg π A) (a : {a : G.ι // π a = A}) (b : {b : G.ι // b ≠ a.1}) :
    G.D s(a.1, b.1) :=
  if hb : π b.1 = A then
    y ⟨⟨s(a.1, b.1), G.mk_not_isDiag b.2⟩, G.map_mk_eq π a.2 hb⟩
  else
    z ⟨π b.1, hb⟩ ⟨⟨s(a.1, b.1), G.mk_not_isDiag b.2⟩, G.map_mk_eq π a.2 rfl⟩

/-- The merged instance `G/π`. -/
def merge : GI O where
  ι := κ
  D E := (e : G.edgesOver π E) → G.D e.1.1
  F A z := OVal.sum (Finset.univ : Finset (G.InnerAsg π A)) fun y =>
    OVal.prod (Finset.univ : Finset {a : G.ι // π a = A}) fun a =>
      G.F a.1 (G.mergeVal π A z y a)

instance instFintypeMergeD (E : Sym2 κ) : Fintype ((G.merge π).D E) :=
  inferInstanceAs (Fintype ((e : G.edgesOver π E) → G.D e.1.1))

instance instDecEqMergeD (E : Sym2 κ) : DecidableEq ((G.merge π).D E) :=
  inferInstanceAs (DecidableEq ((e : G.edgesOver π E) → G.D e.1.1))

end Merge

/-! ### Relabelling a graph instance on `K` vertices as a normal-form instance -/

end GI

/-! ### Normal form -/

/-- The oracles of a normal-form instance: a constraint `a` and values of its `K - 1` edges. -/
abbrev NFO (K : ℕ) (d : Sym2 (Fin K) → ℕ) : Type :=
  (a : Fin K) × ((b : {b : Fin K // b ≠ a}) → Fin (d s(a, b.1)))

/-- The normal-form instance with `K` constraints and edge domains `Fin (d e)`; its constraint
functions are the oracles. -/
def nfGI (K : ℕ) (d : Sym2 (Fin K) → ℕ) : GI (NFO K d) where
  ι := Fin K
  D e := Fin (d e)
  F a z := OVal.ev ⟨a, z⟩

/-- The partition function of the normal-form instance, as a value over its oracles. -/
def ZNF (K : ℕ) (d : Sym2 (Fin K) → ℕ) : OVal (NFO K d) := (nfGI K d).Z

/-- Paper `def:achievable`, for straight-line programs: for every integer `λ ≥ 1` and all edge
domain sizes `d E ≤ 2^λ`, the partition function of the normal form has a program of length at
most `κ · 2^{e K² λ}`. (The paper embeds domains into `{0,1}^λ`; allowing every size in
`[1, 2^λ]` is equivalent and avoids the embedding.) -/
def Achievable (K : ℕ) (e κ : ℝ) : Prop :=
  ∀ lam : ℕ, 1 ≤ lam → ∀ d : Sym2 (Fin K) → ℕ, (∀ E, ¬ E.IsDiag → 1 ≤ d E ∧ d E ≤ 2 ^ lam) →
    OCost (ZNF K d) ⌊κ * (2 : ℝ) ^ (e * (K : ℝ) ^ 2 * lam)⌋₊

namespace GI

variable {O : Type} (G : GI O) {K : ℕ} (σ : G.ι ≃ Fin K)

/-- Edge domain sizes of `G` relabelled along `σ`. -/
noncomputable def toNFd : Sym2 (Fin K) → ℕ := fun E => Fintype.card (G.D (E.map σ.symm))

theorem toNFd_mk (a : Fin K) (b : G.ι) :
    G.toNFd σ s(a, σ b) = Fintype.card (G.D s(σ.symm a, b)) := by
  simp [toNFd, Sym2.map_mk]

/-- The constraint functions of `G`, as answers to the oracles of the normal form: decode the
edge values through `Fintype.equivFin`. -/
noncomputable def toNFenv : NFO K (G.toNFd σ) → OVal O := fun o =>
  G.F (σ.symm o.1) fun b =>
    (Fintype.equivFin (G.D s(σ.symm o.1, b.1))).symm
      (Fin.cast (G.toNFd_mk σ o.1 b.1)
        (o.2 ⟨σ b.1, fun h => b.2 (σ.eq_symm_apply.2 h)⟩))

end GI

end RingCSP.Rcsp
