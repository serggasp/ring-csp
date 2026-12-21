/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
-- Modified for ring-csp: definitions copied from
-- External/FormalMathEth/proof/variables/VariableBound/Net/Val.lean (namespace changed to
-- RingCSP.WR.ValC, made public); no definition body changed.
module

public import VariableBound.Net.Defs

/-!
# Definitions of `VariableBound/Net/Val.lean`

The definitions `st`, `base`, `ownC`, `prof`, `wz`, `Gd` of the ported file, which are private
there, copied verbatim so that units of `RingCSP/WR` can state lemmas about them (unit WR-V1 copies
the proofs).
-/

@[expose] public section

namespace RingCSP.WR.ValC

open Groundwork Groundwork.Prog Finset PaddedDescent.F VariableBound.Net
open PaddedDescent.F.Mark (Cl qv vio WfL ext)

/-- The setting of the node a: the values of its variables, then the marks of the objects that touch
it. -/
def st (g n : ℕ) (D : Dat) (σ : ℕ → Bool) (P : Finset ℕ) (a : ℕ) : List Bool :=
  (List.range (qv g n)).map (fun r => σ (a * qv g n + r)) ++ (tch g n D a).map fun e => decide (e ∈ P)

/-- The value bits of variables numbered n or more are 0, and a marked object has all its literals
at a false. -/
def base (g n : ℕ) (D : Dat) (a : ℕ) (z : List Bool) : Bool :=
  ((List.range (qv g n)).all fun r => decide (a * qv g n + r < n) || !(z.getD r false)) &&
    ((tch g n D a).all fun e => !(mark g n D a z e) ||
      (clOf D e).all fun l => !(l.1 / qv g n == a) || (z.getD (l.1 % qv g n) false != l.2))

/-- The number of marked objects of kind i that the node a owns, in the setting z. -/
def ownC (g n : ℕ) (D : Dat) (a i : ℕ) (z : List Bool) : ℕ :=
  ((tch g n D a).filter fun e => (obAt D e).1 == i && ownB g n D e a && mark g n D a z e).length

/-- The setting z of the node a has the numbers that the profile y prescribes. -/
def prof (g n : ℕ) (D : Dat) (y a : ℕ) (z : List Bool) : Bool :=
  ((List.range 2).all fun i => ownC g n D a i z == mu g D y a a i) &&
    ((List.range g).all fun a' => a' == a || (List.range 2).all fun i => (str g n D a a' i z).count true == mu g D y a a' i)

/-- ∏_(j : h(j) = a) σ_(q_j), times, for F only, (−1)^q, where q is the number of marked clauses
owned by a. -/
def wz (g n : ℕ) (D : Dat) (fl : Bool) (a : ℕ) (z : List Bool) : ℤ :=
  (((List.range D.2.length).filter fun j => home g j == a).map fun j => ParityChecks.sig (qj g n D a z j)).prod *
    (bif fl then (-1) ^ ownC g n D a 0 z else 1)

/-- The family z of settings is good: at every node `base` holds, and any two nodes a < a' give
the same marks to the objects with the test {a, a'}. -/
def Gd (g n : ℕ) (D : Dat) (z : Fin g → List Bool) : Prop :=
  (∀ a : Fin g, base g n D a (z a) = true) ∧
    ∀ a a' : Fin g, a < a' → ∀ i < 2, str g n D a a' i (z a) = str g n D a' a i (z a')

end RingCSP.WR.ValC
