module

public import RingCSP.SpecSparsify

@[expose] public section

namespace RingCSP.Sparse

open Finset RingCSPSpecSparsify

/-! ## Campos–Samotij -/

section CS

variable {V : Type} [Fintype V] [DecidableEq V]

/-- `∂_L H^s = {E \ L : L ⊆ E ∈ H, |E| = s}`. -/
def sLink (L : Finset V) (H : Hyp V) (s : ℕ) : Hyp V :=
  (H.filter fun E => E.card = s ∧ L ⊆ E).image fun E => E \ L

/-- `C = {v : {v} ∉ H}`. -/
def cSet (H : Hyp V) : Finset V := univ.filter fun v => ({v} : Finset V) ∉ H

/-- `H^{>1}`: the edges with at least two elements. -/
def big (H : Hyp V) : Hyp V := H.filter fun E => 2 ≤ E.card

/-- `F` lies in the up-set `⟨H⟩`. -/
def InUp (H : Hyp V) (F : Finset V) : Prop := ∃ E ∈ H, E ⊆ F

instance (H : Hyp V) (F : Finset V) : Decidable (InUp H F) := by
  unfold InUp; infer_instance

/-- A candidate pair of step (2c). -/
def CSGood (r : ℕ) (p : ℚ) (H : Hyp V) (s : ℕ) (L : Finset V) : Prop :=
  2 ≤ s ∧ s ≤ r ∧ L.Nonempty ∧ L ∉ H ∧ 1 / (4 * (r : ℚ)) < pw p (sLink L H s)

/-- A query rule that follows the algorithm of Campos and Samotij (with any tie-breaking). -/
def IsCSRule (r : ℕ) (p : ℚ) (R : QueryRule V) : Prop :=
  ∀ S H, (R S H = none ↔
      (pw p (big H) ≤ p * (cSet H).card ∨ ¬ ∃ s L, CSGood r p H s L)) ∧
    ∀ Q F, R S H = some (Q, F) → ∃ s, CSGood r p H s Q ∧ F = sLink Q H s ∧
      (∀ s' L', CSGood r p H s' L' → s ≤ s') ∧
      (∀ L', CSGood r p H s L' → Q ⊆ L' → L' = Q)

open Classical in
/-- One CS rule: least `s`, then an `L` of largest size among the good `L` for this `s`. -/
noncomputable def csRule (r : ℕ) (p : ℚ) : QueryRule V := fun _ H =>
  if pw p (big H) ≤ p * (cSet H).card then none else
  if h : ∃ s L, CSGood r p H s L then
    let s := Nat.find h
    have hs : ∃ L, CSGood r p H s L := Nat.find_spec h
    let A : Finset (Finset V) := univ.filter fun L => CSGood r p H s L
    have hA : A.Nonempty := by
      obtain ⟨L, hL⟩ := hs
      exact ⟨L, by simp [A, hL]⟩
    let L := Classical.choose (Finset.exists_max_image A Finset.card hA)
    some (L, sLink L H s)
  else none

/-- The invariant of the runs of a CS rule on an `r`-uniform `H₀`: the current hypergraph is an
antichain of nonempty edges of size `≤ r`, and every edge of `H₀` contains one of its edges. -/
def CSInv (r : ℕ) (H₀ H : Hyp V) : Prop :=
  IsAntichain (· ⊆ ·) (H : Set (Finset V)) ∧ (∀ E ∈ H, E.Nonempty ∧ E.card ≤ r) ∧
    ∀ E ∈ H₀, InUp H E

end CS

/-! ## The degree rule -/

section Deg

variable {V : Type} [Fintype V] [DecidableEq V]

/-- A query rule that queries some element `v ∉ S'` of degree `> Δ` with `Q = {v}` and the whole
link, and stops when there is none. -/
def IsDegRule (Δ : ℕ) (R : QueryRule V) : Prop :=
  ∀ S G, (R S G = none ↔ ∀ v, v ∉ S → deg G v ≤ Δ) ∧
    ∀ Q F, R S G = some (Q, F) →
      ∃ v, v ∉ S ∧ Δ < deg G v ∧ Q = {v} ∧ F = link {v} G

open Classical in
/-- One degree rule. -/
noncomputable def degRule (Δ : ℕ) : QueryRule V := fun S G =>
  if h : ∃ v, v ∉ S ∧ Δ < deg G v then
    some ({Classical.choose h}, link {Classical.choose h} G)
  else none

end Deg

/-! ## Padding and the list of `prop:hypergraph-sparsify` -/

section HS

variable {V : Type} [Fintype V] [DecidableEq V]

/-- `V⁺ = V ∪ D`, `D = {v_1, …, v_{k−1}}`. -/
abbrev VP (V : Type) (k : ℕ) : Type := V ⊕ Fin (k - 1)

/-- `E ∪ {v_1, …, v_{k−|E|}}`. -/
def padE (k : ℕ) (E : Finset V) : Finset (VP V k) :=
  E.disjSum (univ.filter fun i : Fin (k - 1) => i.val < k - E.card)

/-- `H⁺`. -/
def hPlus (k : ℕ) (H : Hyp V) : Hyp (VP V k) := H.image (padE k)

/-- `I ∪ D` for `I ⊆ V`. -/
def withD (k : ℕ) (I : Finset V) : Finset (VP V k) := I.disjSum univ

/-- The binary entropy `h(θ) = −θ log₂ θ − (1 − θ) log₂(1 − θ)`. -/
noncomputable def binEnt (θ : ℝ) : ℝ := -θ * Real.logb 2 θ - (1 - θ) * Real.logb 2 (1 - θ)

/-- `θ = ε / (4 log₂(4e/ε))`. -/
noncomputable def hsTheta (ε : ℝ) : ℝ := ε / (4 * Real.logb 2 (4 * Real.exp 1 / ε))

open Classical in
/-- The least `t` with `2^{−t} ≤ θ/(8k²)` (`0` if there is none, which happens only for
`ε ≤ 0`). -/
noncomputable def hsT (k : ℕ) (ε : ℝ) : ℕ :=
  if h : ∃ t : ℕ, ((1 : ℝ) / 2) ^ t ≤ hsTheta ε / (8 * (k : ℝ) ^ 2) then Nat.find h else 0

/-- `p`: the largest power of two with `p ≤ θ/(8k²)`. -/
noncomputable def hsP (k : ℕ) (ε : ℝ) : ℚ := (1 / 2) ^ hsT k ε

/-- The number of steps of the CS runs on `V⁺`. -/
def hsT1 (V : Type) [Fintype V] (k : ℕ) : ℕ :=
  ∑ j ∈ range k, (Fintype.card (VP V k)).choose j

/-- The run of a first-stage rule `R₁` (in the proof, a CS rule for `k` and `p = hsP k ε`) for
`H⁺` on `S ⊆ V⁺`. -/
noncomputable def hsRun1 (k : ℕ) (R₁ : QueryRule (VP V k)) (H : Hyp V) (S : Finset (VP V k)) :
    Finset (VP V k) × Hyp (VP V k) :=
  runN R₁ (hPlus k H) S (hsT1 V k)

/-- `G_S = {E \ (S ∪ D) : E ∈ H_S}`, a hypergraph on `V`. -/
noncomputable def hsG (k : ℕ) (R₁ : QueryRule (VP V k)) (H : Hyp V) (S : Finset (VP V k)) :
    Hyp V :=
  (hsRun1 k R₁ H S).2.image fun E => E.toLeft \ S.toLeft

/-- The elements of degree `> Δ` in `G_S`. -/
noncomputable def hsHi (k : ℕ) (ε : ℝ) (R₁ : QueryRule (VP V k)) (H : Hyp V)
    (S : Finset (VP V k)) : Finset V :=
  univ.filter fun v => hsDelta k ε < deg (hsG k R₁ H S) v

/-- The run of a second-stage rule `R₂` (in the proof, a degree rule for `Δ = hsDelta k ε`) on
`G_S` and `S''`. -/
noncomputable def hsRun2 (k : ℕ) (R₁ : QueryRule (VP V k)) (R₂ : QueryRule V) (H : Hyp V)
    (S : Finset (VP V k)) (S'' : Finset V) : Finset V × Hyp V :=
  runN R₂ (hsG k R₁ H S) S'' (Fintype.card V)

/-- The hypergraph of the pair `(S, S'')`: `{E \ S'' : E ∈ G''_{S''}}`. -/
noncomputable def hsOutH (k : ℕ) (R₁ : QueryRule (VP V k)) (R₂ : QueryRule V) (H : Hyp V)
    (S : Finset (VP V k)) (S'' : Finset V) : Hyp V :=
  (hsRun2 k R₁ R₂ H S S'').2.image fun E => E \ S''

open Classical in
/-- The pairs `(S, S'')`: `S` a closed set of the first stage with `|S| ≤ 8k²p|V⁺|` and
`∅ ∉ G_S`, `S''` a closed set of the second stage inside the high-degree elements with
`∅ ∉ H''`. -/
noncomputable def hsPairs (k : ℕ) (ε : ℝ) (R₁ : QueryRule (VP V k)) (R₂ : QueryRule V)
    (H : Hyp V) : Finset (Finset (VP V k) × Finset V) :=
  ((univ : Finset (Finset (VP V k))).filter fun S =>
      (S.card : ℝ) ≤ 8 * (k : ℝ) ^ 2 * (hsP k ε : ℝ) * Fintype.card (VP V k) ∧
        (hsRun1 k R₁ H S).1 = S ∧ ∅ ∉ hsG k R₁ H S).biUnion fun S =>
    ((hsHi k ε R₁ H S).powerset.filter fun S'' =>
        (hsRun2 k R₁ R₂ H S S'').1 = S'' ∧ ∅ ∉ hsOutH k R₁ R₂ H S S'').image fun S'' => (S, S'')

/-- The list of `prop:hypergraph-sparsify` for the rules `R₁`, `R₂`: `((S \ D) ∪ S'', H'')` for
the pairs. The proof uses it with `R₁ = csRule k (hsP k ε)` and `R₂ = degRule (hsDelta k ε)`;
the statements of HG7 and HG8 hold for every CS rule `R₁` and every degree rule `R₂` (phase 2
needs computable ones). -/
noncomputable def hsList (k : ℕ) (ε : ℝ) (R₁ : QueryRule (VP V k)) (R₂ : QueryRule V)
    (H : Hyp V) : List (Finset V × Hyp V) :=
  (hsPairs k ε R₁ R₂ H).toList.map fun x => (x.1.toLeft ∪ x.2, hsOutH k R₁ R₂ H x.1 x.2)

end HS

/-! ## Lopsided families -/

section Lop

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] {μ : ℕ}

/-- `⟨ξ, η⟩`: the sum of the products of equal coordinates in the basis `b`. -/
def ip (b : Module.Basis (Fin μ) (ZMod 2) F) (ξ η : F) : ZMod 2 :=
  ∑ i, b.repr ξ i * b.repr η i

/-- `(−1)^z` for `z ∈ ZMod 2`, as an integer. -/
def chi (z : ZMod 2) : ℤ := if z = 0 then 1 else -1

/-- `g_{ξ,η} = {v ∈ [N] : ⟨ξ^v, η⟩ = 1}`. -/
def lopG (b : Module.Basis (Fin μ) (ZMod 2) F) (N : ℕ) (ξ η : F) : Finset ℕ :=
  (Icc 1 N).filter fun v => ip b (ξ ^ v) η = 1

/-- The family `{h^{-1}(C) ∩ g_{ξ,η}}` over the entries `h` of `𝓗_{N,c}`, the sets `C ⊆ [c]`
with `|C| ≤ a` and the pairs `(ξ, η)`. -/
def lopFam (b : Module.Basis (Fin μ) (ZMod 2) F) (N a c : ℕ) : Finset (Finset ℕ) :=
  (((hashList N).toFinset ×ˢ ((Icc 1 c).powerset.filter fun C => C.card ≤ a)) ×ˢ
      (univ : Finset (F × F))).image fun x =>
    ((Icc 1 N).filter fun v => hashApply N c x.1.1 v ∈ x.1.2) ∩ lopG b N x.2.1 x.2.2

end Lop

end RingCSP.Sparse
