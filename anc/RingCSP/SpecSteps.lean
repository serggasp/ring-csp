/-
Ring CSP paper, Lean specification "Steps" (statements only, no proofs).

Purpose. Some intermediate steps of the paper are proved only inside larger proofs and had no Lean
statement of their own: the lemmas of `sec:pieces`, `lem:profile-sum`, `prop:checks`,
`prop:linkages` and `prop:ham-csp`. This file states each of them as its own `Prop`. The proofs are in `RingCSP/Steps/` (assembled in
`RingCSP/Steps/Final.lean`).

Reused frozen definitions (statements about these objects are statements about the definitions
below):
* `RingCSP/Rcsp/PiecesDefs.lean` (symmetric functions, `sec:pieces`): `V = ℚ[t_1, t_2, …]` as
  `MvPolynomial ℕ ℚ` with `t k = X (k-1)` of weight `k`; `VE E` (the paper's `V_E`); `hN`, `eN`
  (`h_n`, `e_n` by Newton's identities); `eP β` (`e_β`); `Lam` (the paper's `V_ℤ`, the `ℤ`-span of
  the products of the `e_n`); `perp f` (`f^⊥`); `hall` (the Hall inner product); `vop a r` (the
  mode `a[r]`, defined through normally ordered symbols at `ϖ = 1`, see below); `abr` (`a⟨i⟩`);
  `Qs`, `QsSwap` (`Π_θ`, `Π'_θ` of `eq:pi-theta`); `Phi` (the paper's `Ξ`); `coordE E β` (the
  `e_β`-coordinate on `V_E`); `dualF E β` (one dual basis `f_β`); `mulSym`, `perpSym`.
* `RingCSP/Unif/PcUDefs.lean`, `RingCSP/Unif/UPDefs.lean`: the table type `PTab` of the pieces and its
  readers `Af`, `frf`, `hrf`, `fcf`, `hcf`, `crf`, `ccf`, and its encoding (`Enc PTab`).
* `RingCSP/Cont/HDefs.lean`, `RingCSP/Cont/TDefs.lean`, `RingCSP/Cont/TMDefs.lean`: digraphs
  (`RingCSPSpecCont.Digraph`), arcs by index (`arcAt`), linkages (`IsLinkage`, `LinkElig`, `HClass`),
  the machine input type `TC` and `toDig`.
* The port of the Anthropic ETH preprint ([Claude2026ETH](https://github.com/anthropics/formal-math/tree/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth); `External/FormalMathEth/`): `PolyT`, `Unary`, `Enc`,
  `Stepped`, `Stepped.Runs` and `IsPolyT`, and the formula type `Fml`.

Models.
* `sec:pieces`: the paper's objects are formal series in `ϖ`, `ζ`, `z`. Everything is graded, so the
  coefficient of a power of `ϖ` is determined by the degree; the Lean objects are taken at `ϖ = 1`
  and the series identities are stated coefficientwise (see each statement).
* Costs: `lem:pieces`(c) in the model of the uniform layer (`PolyT` in a unary pad, as for its
  callers in `RingCSP/Unif`); `prop:linkages` (membership) in the `Stepped` model of `RingCSP/Cont`
  (`Groundwork.Stepped` with `Nonempty (IsPolyT M)`: initialisation, every step and the output are
  `PolyT` maps, and states are encoded linearly in their size; `Runs` counts steps and bounds the
  size of all states), as for its caller `lem:cycle-containers`; `prop:checks`(a) with
  `PolyT` and an oracle, as in Step 2 of Appendix D of the port; `prop:ham-csp` (evaluation of a
  constraint) with `PolyT`, as for its caller `thm:tsp`.
* `lem:profile-sum`, `prop:checks`(b): the setting of `def:profile-network` is defined below from
  scratch (clauses are finite sets of literals over `Fin n`). A profile instance is not encoded as a
  `RingCSPSpec.Shape`; its partition function, its constraint widths and its total width are defined
  directly from the paper's definition (variables `z_{a,b}` for `a < b`, one constraint per group).

Statements and deviations, per label. "(D)" marks a deviation from the paper.

* `lem:dual-basis` (`LemDualBasis`). (a) `{e_β : β ⊢ E}` is a basis of `V_E` (`EBasisCond`), every
  `q ∈ V_ℤ ∩ V_E` is `Σ_β coordE_β(q) e_β` with integer coordinates; (b) `q^⊥ V_ℤ ⊆ V_ℤ`; (c) a dual
  family exists, and every family `f` in `V_E` with `⟨f_β, e_{β'}⟩ = [β = β']` lies in `V_ℤ` and gives
  the coordinates `coordE_β(q) = ⟨f_β, q⟩` on `V_E`.
* `lem:locality` (`LemLocality`). For `a ∈ V_{h'}`, `b ∈ V_h`, `H = h' + h ≥ 1`, the coefficient of
  `ϖ^P ζ^Q` of `(ϖ - ζ)^N Y(a,ϖ) Y(b,ζ)` is the operator `locL N a h' b h P Q` (a finite sum of
  products of modes) and that of `(ϖ - ζ)^N Y(b,ζ) Y(a,ϖ)` is `locR`. The two identities of
  `eq:locality` are stated coefficientwise: `locL H = locR H`, and `locL (H-1) - locR (H-1)` is
  `C · Id` at `P + Q = -1` and `0` otherwise (the coefficients of `δ(ϖ, ζ)`), with
  `C = a[-h] b ∈ V_0 = ℚ`.
* `lem:three-identities` (`LemThreeIdentities`): (i)–(iii) for `h ≥ 1`, `b ∈ V_h`, and `a` with all
  degrees `≤ h`; (iii) with `a[-h] b = C c` a constant.
* `lem:normal-ordering` (`LemNormalOrdering`): the coefficient of `z^n` at `ϖ = 1`, on `V_E`, of the
  degree-`r` part: `h_n[r] q = Σ c · h_{n₁} e_{n₂} (h_{p₁} e_{p₂})^⊥ q` over `n₁ + n₂ - p₁ - p₂ = r`,
  with `c = C(n₁, m) (-1)^{n₂} · (-1)^{p₂} C(-p₂, n - m)` from `H(1+z) E(-1) H^⊥(1) E^⊥(-(1+z)^{-1})`
  (`C(-p₂, j) = (-1)^j C(p₂ + j - 1, j)`). The sums are truncated at `n₁ + n₂ ≤ T` and
  `p₁ + p₂ ≤ E` for any `T ≥ E + r`; the omitted terms vanish on `V_E`. (D) `ϖ = 1` and the
  coefficientwise form (equivalent by homogeneity).
* `lem:modes-integral` (`LemModesIntegral`), `lem:pairing` (`LemPairing`): as in the paper.
* `lem:pieces-explicit` (`LemPiecesExplicit`): for every `λ, h ≥ 1` with `p(h) ≥ 2^λ` and every map
  `μ` injective on `{0, …, 2^λ - 1}` (the strings of `{0,1}^λ`, read as numbers), the pieces
  `A_θ = ⟨f_{μ(u)}, Π_θ(a_x, b_v) e_{μ(y)}⟩` with `f = dualF`. The decompositions are given by
  finite label types of the stated sizes and integer-valued functions.
* `lem:pieces` (`LemPieces`): one constant `c₀ ≥ 1`, and one `PolyT` map `F` from a unary pad and
  `λ` to a table `PTab`, such that for every `λ ≥ 1` and every pad of length `≥ 2^{c₀ λ}`, the table
  `F (pad, λ)` has `N ≤ (2λ)^{c₀}` pieces (`I_λ = {0, …, N-1}`) with (a), (b) (rank bound
  `c^row_θ + c^col_θ ≤ 2√2 λ + c₀ log₂(2λ)`), and all values below `2^{(2λ)^{c₀}}` in absolute value,
  i.e. integers of at most `(2λ)^{c₀}` bits: exactly the bit bound of `lem:pieces`(c), not a weaker
  one. (c) is the `PolyT` clause: the whole table, hence every value, is computed in time
  polynomial in `2^{c₀ λ}`; this is equivalent to the paper's time `2^{c₀ λ}` up to the choice of
  `c₀`. `λ` is an input in binary (the pad carries the length). (D) `x, y, u, v` are numbers below
  `2^λ` (the pieces are `0` outside); the index set is `{0, …, N-1}`, not `{-2h, …, 2h}`; the table
  may depend on the pad (every table computed from a long enough pad has the properties).
* `lem:profile-sum` (`LemProfileSum`): both identities, over a commutative ring `R` for `i = 0` and
  over `ℤ` for `i = 1`, and the count of profiles; also `S^ϱ_f(𝒟) = S_f(𝒟)` for
  `ϱ ≥ Σ_j |𝒟_j|` (the paper's `S_f = S^∞_f` in the setting of `def:profile-network`, stated for
  finite `ϱ`). The count is over all symmetric profiles with entries in `{0, …, m + Σ_j |𝒟_j|}`,
  not only the admissible ones (stronger). (D) checks `j ∈ {0, …, ℓ-1}` (0-based) with
  `home(j) = j mod g`; any assignment of the variables to groups (the size bound `⌈n/g⌉` is only
  needed in `prop:checks`); `n̄` arbitrary (the setting's conditions on `n̄` are not needed); `ϱ` is
  finite. Profiles store `μ_{a,a,κ} = 0`.
* `prop:checks` (`PropChecksA`, `PropChecksB`). (b) as in the paper, logarithms to base 2. (a): the
  formula is given as a list `F : Fml` of clauses (pairs (variable, value)), lists of checks as
  lists of lists of clause indices; a search map `srch pad ev n n̄ F` (`n`, `n̄` in unary;
  `n̄` is part of the setting and fixes `f₁`), polynomial-time in the pad and
  the formula whenever the oracle `ev` is (`PolyT`, as `StCertSearchD` of the port), and correct
  for every oracle that answers `S_{f₁}` on light lists: it returns a light list with
  `S_{f₁} = 0`, and its result depends only on the answers to at most `10n(32m)^4 + 2` light lists.
  (D) "time polynomial in `n + m`" is the `PolyT` clause with a pad of length `c (n+m+1)^c`.
  (D) the search does not read `Δ` or `k`; its result is light for every `Δ` of the setting
  (every `Δ` with `SettingP n k Δ n̄ Φ`), so the statement quantifies `Δ` after the search.
* `prop:linkages` (`PropLinkages`). `ω : ℕ → ℤ` on the arc indices, injective on arc sets
  (`SetInj`); the family `𝒮_ω` (`memW`); downward closure; the count with `ℓ_c = ⌈n/log₂² n⌉`,
  `d_c = 4(3n/ℓ_c)²`; membership by a polynomial-time `Stepped` machine (`Nonempty (IsPolyT M)`) in
  `c (m+2)^{2|S|+2}` steps (`m ≤ n²` arcs, so `n^{O(|S|)}`) and polynomial space. The step bound
  has no factor polynomial in the size of `ω`: in the `Stepped` model every step is one `PolyT`
  map, whose cost is polynomial in the size of the state (which contains `ω`), so the paper's
  factor "polynomial in the size of `G` and `ω`" is carried by the model, not by the step count.
  (D) the machine clause is stated for `ω ≥ 0` given as the arc weights of the input digraph, and
  assumes only `ClassInj` (distinct values on distinct arc sets of equal size), which is weaker
  than `SetInj`. Integer `ω` reduces to this by adding a constant `K` to every arc: this does not
  change `𝒮_ω` (all linkages of one class have the same number of arcs) and preserves `ClassInj`
  (on sets of size `s` the sums change by `sK`), while `SetInj` is not preserved by shifts. This is
  needed for the negative weights `2^m wt − 2^{m−i}` of `lem:cycle-containers`. (D) the input type
  `TC` of the machine carries a unary pad (`TC = DigT × List Unit`, as in `RingCSP/Cont`), which the
  machine does not need; the space bound counts it.
* `prop:ham-csp` (`PropHamCsp`): existential, as in the paper: groups `v ↦ grp v < z`, a finite set
  `K` of instances named by lists `r` of numbers, Boolean variables in blocks `X_{ℓ,p,q}` with an
  injective block decoding, scopes as lists of variables, constraint values computed by one `PolyT`
  evaluator from `(G.nats ++ r, c, values of the scope)`. Encoding is a bijection in the form:
  every Hamiltonian cycle is encoded by exactly one satisfying pair `(r, φ)`, and every satisfying
  pair encodes exactly one Hamiltonian cycle. Bounds as in the paper (`log = log₂`, `n ≥ 3`), and
  in addition: every `r ∈ K` has entries `≤ n` and length `L` with `L log₂(n+1) ≤ c n / log₂ n`,
  and every instance has at most `c n` constraints. Computability ("one can compute"): `PolyT`
  maps of `G.nats` (and `r`, a constraint index, a block, the values of the variables) that decide
  membership in `K`, and compute `z`, the groups, `N`, `ncon`, the scopes and the block decoding.
  With the length bound, `K` is listed in time `2^{O(n / log n)}` by testing the at most
  `(n+1)^L ≤ 2^{cn/log n}` lists of each length `L` in range. (D) the start vertex is `v₀ = 0`;
  out-degree `≤ ⌈(log₂ n)^4⌉`; the listing of `K` is stated as a membership test with a size bound,
  not as a listing machine.
-/
module

public import RingCSP.Unif.UPDefs
public import RingCSP.Cont.TMDefs

@[expose] public section

namespace RingCSPSpecSteps

open Finset MvPolynomial RingCSP.Rcsp RingCSP.Rcsp.Pc Groundwork

/-! ## `sec:pieces` -/

/-- Paper `lem:dual-basis`. -/
def LemDualBasis : Prop :=
  ∀ E : ℕ,
    (EBasisCond E ∧
      ∀ q ∈ VE E, q ∈ Lam →
        q = ∑ β : Nat.Partition E, coordE E β q • eP β ∧
          ∀ β : Nat.Partition E, ∃ z : ℤ, coordE E β q = z) ∧
    (∀ q ∈ Lam, ∀ f ∈ Lam, perp q f ∈ Lam) ∧
    (∃ f : Nat.Partition E → V, (∀ β, f β ∈ VE E) ∧
      ∀ β β', hall (f β) (eP β') = if β = β' then 1 else 0) ∧
    ∀ f : Nat.Partition E → V, (∀ β, f β ∈ VE E) →
      (∀ β β', hall (f β) (eP β') = if β = β' then 1 else 0) →
      ∀ β, f β ∈ Lam ∧ ∀ q ∈ VE E, coordE E β q = hall (f β) q

/-- The coefficient of `ϖ^P ζ^Q` in `(ϖ - ζ)^N Y(a, ϖ) Y(b, ζ)` for `a ∈ V_{h'}`, `b ∈ V_h`
(`Y(a, ϖ) = Σ_r a[r] ϖ^{r-h'}`). -/
noncomputable def locL (N : ℕ) (a : V) (h' : ℕ) (b : V) (h : ℕ) (P Q : ℤ) : V →ₗ[ℚ] V :=
  ∑ i ∈ range (N + 1), ((-1 : ℚ) ^ i * (N.choose i : ℚ)) •
    (vop a (P - ((N : ℤ) - i) + h') ∘ₗ vop b (Q - i + h))

/-- The coefficient of `ϖ^P ζ^Q` in `(ϖ - ζ)^N Y(b, ζ) Y(a, ϖ)`. -/
noncomputable def locR (N : ℕ) (a : V) (h' : ℕ) (b : V) (h : ℕ) (P Q : ℤ) : V →ₗ[ℚ] V :=
  ∑ i ∈ range (N + 1), ((-1 : ℚ) ^ i * (N.choose i : ℚ)) •
    (vop b (Q - i + h) ∘ₗ vop a (P - ((N : ℤ) - i) + h'))

/-- Paper `lem:locality`, coefficientwise. -/
def LemLocality : Prop :=
  ∀ h h' : ℕ, 1 ≤ h' + h → ∀ a ∈ VE h', ∀ b ∈ VE h,
    vop a (-(h : ℤ)) b = C ((vop a (-(h : ℤ)) b).coeff 0) ∧
    (∀ P Q : ℤ, locL (h' + h) a h' b h P Q = locR (h' + h) a h' b h P Q) ∧
    ∀ P Q : ℤ, locL (h' + h - 1) a h' b h P Q - locR (h' + h - 1) a h' b h P Q =
      if P + Q = -1 then (vop a (-(h : ℤ)) b).coeff 0 • LinearMap.id else 0

/-- Paper `lem:three-identities`. -/
def LemThreeIdentities : Prop :=
  ∀ h : ℕ, 1 ≤ h → ∀ b ∈ VE h, ∀ a : V, WtLe a h →
    (∀ θ : ℤ, Qs a b h θ = QsSwap a b h θ) ∧
    (∀ θ : ℤ, 2 * (h : ℤ) < |θ| → ∀ f ∈ VE h, Qs a b h θ f = 0) ∧
    ∃ c : ℚ, vop a (-(h : ℤ)) b = C c ∧
      ∀ f ∈ VE h, ∑ θ ∈ Icc (-(2 * (h : ℤ))) (2 * h), Qs a b h θ f = c • f

/-- The coefficient `C(n₁, m) (-1)^{n₂} (-1)^{p₂} C(-p₂, n - m)` of `lem:normal-ordering`. -/
def noCoef (n n₁ n₂ p₂ m : ℕ) : ℚ :=
  (n₁.choose m : ℚ) * (-1 : ℚ) ^ (n₂ + p₂) *
    ((-1 : ℚ) ^ (n - m) * ((p₂ + (n - m) - 1).choose (n - m) : ℚ))

/-- Paper `lem:normal-ordering`, coefficient of `z^n` at `ϖ = 1`, degree-`r` part, on `V_E`. -/
def LemNormalOrdering : Prop :=
  ∀ (n E T : ℕ) (r : ℤ), (E : ℤ) + r ≤ T → ∀ q ∈ VE E,
    vop (hN n) r q =
      ∑ n₁ ∈ range (T + 1), ∑ n₂ ∈ range (T + 1 - n₁), ∑ p₁ ∈ range (E + 1),
        ∑ p₂ ∈ range (E + 1 - p₁), ∑ m ∈ range (n + 1),
          if ((n₁ + n₂ : ℕ) : ℤ) - ((p₁ + p₂ : ℕ) : ℤ) = r then
            noCoef n n₁ n₂ p₂ m • (hN n₁ * eN n₂ * perp (hN p₁ * eN p₂) q)
          else 0

/-- Paper `lem:modes-integral`. -/
def LemModesIntegral : Prop :=
  ∀ a ∈ Lam, ∀ r : ℤ, ∀ f ∈ Lam, vop a r f ∈ Lam

/-- Paper `lem:pairing`. -/
def LemPairing : Prop :=
  (∀ f ∈ Lam, Phi f ∈ Lam) ∧
    ∀ h : ℕ, ∀ f ∈ VE h, ∀ b ∈ VE h, vop (Phi f) (-(h : ℤ)) b = C (hall f b)

/-- The pieces of `eq:pieces-explicit`: `A_θ(x,y,u,v) = ⟨f_{μ(u)}, Π_θ(a_x, b_v) e_{μ(y)}⟩` with
`a_x = Ξ(f_{μ(x)})`, `b_v = e_{μ(v)}`. -/
noncomputable def Aex (h : ℕ) (μ : ℕ → Nat.Partition h) (θ : ℤ) (x y u v : ℕ) : ℚ :=
  hall (dualF h (μ u)) (Qs (Phi (dualF h (μ x))) (eP (μ v)) h θ (eP (μ y)))

/-- Paper `lem:pieces-explicit`. -/
def LemPiecesExplicit : Prop :=
  ∀ lam h : ℕ, 1 ≤ lam → 1 ≤ h → 2 ^ lam ≤ pcount h → ∀ μ : ℕ → Nat.Partition h,
    (∀ x y, x < 2 ^ lam → y < 2 ^ lam → μ x = μ y → x = y) →
    (∀ x y u v, x < 2 ^ lam → y < 2 ^ lam → u < 2 ^ lam → v < 2 ^ lam →
      ∑ θ ∈ Icc (-(2 * (h : ℤ))) (2 * h), Aex h μ θ x y u v = if x = v ∧ y = u then 1 else 0) ∧
    ∀ θ : ℤ, |θ| ≤ 2 * (h : ℤ) →
      (∃ (ι : Type) (_ : Fintype ι), Fintype.card ι ≤ (2 * h + 1) * pcount (2 * (h : ℤ) + θ).toNat ∧
        ∃ F G : ℕ → ℕ → ι → ℤ, ∀ x y u v, x < 2 ^ lam → y < 2 ^ lam → u < 2 ^ lam →
          v < 2 ^ lam → Aex h μ θ x y u v = ∑ l, ((F x y l * G u v l : ℤ) : ℚ)) ∧
      (∃ (ι : Type) (_ : Fintype ι), Fintype.card ι ≤ (2 * h + 1) * pcount (2 * (h : ℤ) - θ).toNat ∧
        ∃ F G : ℕ → ℕ → ι → ℤ, ∀ x y u v, x < 2 ^ lam → y < 2 ^ lam → u < 2 ^ lam →
          v < 2 ^ lam → Aex h μ θ x y u v = ∑ l, ((F x u l * G y v l : ℤ) : ℚ))

/-- The properties (a)–(b) and the value bound of `lem:pieces` for one table. -/
def PiecesTable (c₀ lam : ℕ) (t : RingCSP.Unif.PTab) : Prop :=
  t.lam = lam ∧ 1 ≤ t.N ∧ t.N ≤ (2 * lam) ^ c₀ ∧
    (∀ x y u v, x < 2 ^ lam → y < 2 ^ lam → u < 2 ^ lam → v < 2 ^ lam →
      ∑ θ ∈ range t.N, t.Af θ x y u v = if x = v ∧ y = u then 1 else 0) ∧
    (∀ θ < t.N, ∀ x y u v, x < 2 ^ lam → y < 2 ^ lam → u < 2 ^ lam → v < 2 ^ lam →
      t.Af θ x y u v = ∑ l ∈ range (2 ^ t.crf θ), t.frf θ x y l * t.hrf θ u v l) ∧
    (∀ θ < t.N, ∀ x y u v, x < 2 ^ lam → y < 2 ^ lam → u < 2 ^ lam → v < 2 ^ lam →
      t.Af θ x y u v = ∑ l ∈ range (2 ^ t.ccf θ), t.fcf θ x u l * t.hcf θ y v l) ∧
    (∀ θ < t.N, ((t.crf θ + t.ccf θ : ℕ) : ℝ) ≤
      2 * Real.sqrt 2 * lam + c₀ * Real.logb 2 (2 * (lam : ℝ))) ∧
    (∀ θ < t.N, ∀ x y u v, |t.Af θ x y u v| < 2 ^ ((2 * lam) ^ c₀)) ∧
    (∀ θ < t.N, ∀ a b l, |t.frf θ a b l| < 2 ^ ((2 * lam) ^ c₀)) ∧
    (∀ θ < t.N, ∀ a b l, |t.hrf θ a b l| < 2 ^ ((2 * lam) ^ c₀)) ∧
    (∀ θ < t.N, ∀ a b l, |t.fcf θ a b l| < 2 ^ ((2 * lam) ^ c₀)) ∧
    (∀ θ < t.N, ∀ a b l, |t.hcf θ a b l| < 2 ^ ((2 * lam) ^ c₀))

/-- Paper `lem:pieces`: (a), (b), the bit sizes, and (c) as a polynomial-time map of a pad of
length `2^{c₀ λ}`. -/
def LemPieces : Prop :=
  ∃ c₀ : ℕ, 1 ≤ c₀ ∧ ∃ F : List Unit × ℕ → RingCSP.Unif.PTab, PolyT F ∧
    ∀ lam : ℕ, 1 ≤ lam → ∀ pad : List Unit, 2 ^ (c₀ * lam) ≤ pad.length →
      PiecesTable c₀ lam (F (pad, lam))

/-! ## The setting of `def:profile-network` -/

section Profile

variable {n : ℕ}

/-- A literal `(v, b)`: it is satisfied by `φ` iff `φ v = b`. -/
abbrev Lit (n : ℕ) : Type := Fin n × Bool

/-- A clause: a finite set of literals. -/
abbrev Clause (n : ℕ) : Type := Finset (Lit n)

/-- Assignments. -/
abbrev Asg (n : ℕ) : Type := Fin n → Bool

/-- The variables of a clause. -/
def cvars (E : Clause n) : Finset (Fin n) := E.image Prod.fst

/-- A clause of width at most `k`: nonempty, distinct variables, at most `k` literals. -/
def ClauseOK (k : ℕ) (E : Clause n) : Prop := E.Nonempty ∧ (cvars E).card = E.card ∧ E.card ≤ k

/-- `φ` violates `E`. -/
def Viol (φ : Asg n) (E : Clause n) : Prop := ∀ l ∈ E, φ l.1 ≠ l.2

instance (φ : Asg n) (E : Clause n) : Decidable (Viol φ E) := by unfold Viol; infer_instance

/-- `𝒱(φ)`: the clauses of `Φ` violated by `φ`. -/
def violSet (Φ : Finset (Clause n)) (φ : Asg n) : Finset (Clause n) := Φ.filter (Viol φ)

/-- `α_0 = 1`, `α_i = (-1)^i 2^{i-1}`. -/
def alphaC (i : ℕ) : ℤ := if i = 0 then 1 else (-1) ^ i * 2 ^ (i - 1)

/-- `S^ϱ_f(𝒟)` for a list `D : Fin ℓ → checks`. -/
def Strunc {R : Type} [CommRing R] (Φ : Finset (Clause n)) {ℓ : ℕ} (D : Fin ℓ → Finset (Clause n))
    (f : Asg n → R) (ρ : ℕ) : R :=
  ∑ φ : Asg n, f φ * ∑ P ∈ Fintype.piFinset (fun j => (D j ∩ violSet Φ φ).powerset),
    if ∑ j, (P j).card ≤ ρ then ((∏ j, alphaC (P j).card : ℤ) : R) else 0

/-- `S_f(𝒟)` (no truncation). -/
def Sfull {R : Type} [CommRing R] (Φ : Finset (Clause n)) {ℓ : ℕ} (D : Fin ℓ → Finset (Clause n))
    (f : Asg n → R) : R :=
  ∑ φ : Asg n, f φ * ∏ j, if Even (D j ∩ violSet Φ φ).card then (1 : R) else 0

/-- `ψ₀(φ) = Σ_{Π ⊆ 𝒱(φ), |Π| ≤ n̄} (-1)^{|Π|}`. -/
def psi0 (Φ : Finset (Clause n)) (nb : ℕ) (φ : Asg n) : ℤ :=
  ∑ P ∈ (violSet Φ φ).powerset, if P.card ≤ nb then (-1) ^ P.card else 0

/-- `ψ₁(φ) = C(|𝒱(φ)|, n̄ + 1)`. -/
def psi1 (Φ : Finset (Clause n)) (nb : ℕ) (φ : Asg n) : ℤ := ((violSet Φ φ).card.choose (nb + 1) : ℤ)

/-- `f₀ = ψ₀ ∏_v u_v`. -/
def f0 {R : Type} [CommRing R] (Φ : Finset (Clause n)) (nb : ℕ) (u : Fin n → Bool → R)
    (φ : Asg n) : R := (psi0 Φ nb φ : R) * ∏ v, u v (φ v)

/-- Objects: clauses (kind 0) and pairs `(E, j)` (kind 1). -/
abbrev Obj (n ℓ : ℕ) : Type := Clause n ⊕ (Clause n × Fin ℓ)

/-- The kind of an object. -/
def kind {ℓ : ℕ} : Obj n ℓ → ℕ := Sum.elim (fun _ => 0) (fun _ => 1)

/-- The clause of an object. -/
def oCl {ℓ : ℕ} : Obj n ℓ → Clause n := Sum.elim id Prod.fst

/-- All objects of `(Φ, 𝒟)`. -/
def objs (Φ : Finset (Clause n)) {ℓ : ℕ} (D : Fin ℓ → Finset (Clause n)) : Finset (Obj n ℓ) :=
  Φ.image Sum.inl ∪ univ.biUnion fun j => (D j).image fun E => Sum.inr (E, j)

variable {g : ℕ}

/-- The home of check `j` (0-based): `j mod g`. -/
def home (hg : 0 < g) {ℓ : ℕ} (j : Fin ℓ) : Fin g := ⟨j % g, Nat.mod_lt _ hg⟩

/-- The groups touched by an object. -/
def touch (hg : 0 < g) (grp : Fin n → Fin g) {ℓ : ℕ} (o : Obj n ℓ) : Finset (Fin g) :=
  (cvars (oCl o)).image grp ∪ Sum.elim (fun _ => ∅) (fun p => {home hg p.2}) o

/-- `a` is the owner of `o` (the least group it touches). -/
def IsOwner (hg : 0 < g) (grp : Fin n → Fin g) {ℓ : ℕ} (o : Obj n ℓ) (a : Fin g) : Prop :=
  a ∈ touch hg grp o ∧ ∀ b ∈ touch hg grp o, a ≤ b

instance (hg : 0 < g) (grp : Fin n → Fin g) {ℓ : ℕ} (o : Obj n ℓ) (a : Fin g) :
    Decidable (IsOwner hg grp o a) := by unfold IsOwner; infer_instance

/-- The tests of `o`: the pairs `(a_i, a_{i+1})` of consecutive touched groups `a_1 < … < a_t`. -/
def tests (hg : 0 < g) (grp : Fin n → Fin g) {ℓ : ℕ} (o : Obj n ℓ) : Finset (Fin g × Fin g) :=
  let L := (touch hg grp o).sort (· ≤ ·)
  (L.zip L.tail).toFinset

/-- The pair `{a, b}` as `(min, max)`. -/
def ord (a b : Fin g) : Fin g × Fin g := if a < b then (a, b) else (b, a)

/-- The objects of kind `κ` with the test `p`. -/
def testObjs (hg : 0 < g) (grp : Fin n → Fin g) (Φ : Finset (Clause n)) {ℓ : ℕ}
    (D : Fin ℓ → Finset (Clause n)) (p : Fin g × Fin g) (κ : ℕ) : Finset (Obj n ℓ) :=
  (objs Φ D).filter fun o => kind o = κ ∧ p ∈ tests hg grp o

/-- `𝓜_a`: the objects that touch group `a`. -/
def objsAt (hg : 0 < g) (grp : Fin n → Fin g) (Φ : Finset (Clause n)) {ℓ : ℕ}
    (D : Fin ℓ → Finset (Clause n)) (a : Fin g) : Finset (Obj n ℓ) :=
  (objs Φ D).filter fun o => a ∈ touch hg grp o

/-- Assignments of the variables of group `a`. -/
abbrev GAsg (grp : Fin n → Fin g) (a : Fin g) : Type := {v : Fin n // grp v = a} → Bool

/-- The settings of group `a`: an assignment of `V_a` and a set of marked objects of `𝓜_a`. -/
def settings (hg : 0 < g) (grp : Fin n → Fin g) (Φ : Finset (Clause n)) {ℓ : ℕ}
    (D : Fin ℓ → Finset (Clause n)) (a : Fin g) : Finset (GAsg grp a × Finset (Obj n ℓ)) :=
  univ ×ˢ (objsAt hg grp Φ D a).powerset

/-- `φ_a` satisfies a literal of the clause of a marked object. -/
def Blocked (grp : Fin n → Fin g) {ℓ : ℕ} (a : Fin g) (s : GAsg grp a × Finset (Obj n ℓ)) :
    Prop :=
  ∃ o ∈ s.2, ∃ l ∈ oCl o, ∃ h : grp l.1 = a, s.1 ⟨l.1, h⟩ = l.2

instance (grp : Fin n → Fin g) {ℓ : ℕ} (a : Fin g) (s : GAsg grp a × Finset (Obj n ℓ)) :
    Decidable (Blocked grp a s) := by unfold Blocked; infer_instance

/-- `o` is a pair `(E, j)` of check `j`. -/
def IsPairOf {ℓ : ℕ} (j : Fin ℓ) (o : Obj n ℓ) : Prop := Sum.elim (fun _ => False) (fun p => p.2 = j) o

instance {ℓ : ℕ} (j : Fin ℓ) (o : Obj n ℓ) : Decidable (IsPairOf j o) := by
  unfold IsPairOf; cases o <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> infer_instance

/-- `𝒲^1_a`. -/
def W1 (hg : 0 < g) (grp : Fin n → Fin g) {ℓ : ℕ} (a : Fin g)
    (s : GAsg grp a × Finset (Obj n ℓ)) : ℤ :=
  if Blocked grp a s then 0 else
    ∏ j ∈ univ.filter (fun j : Fin ℓ => home hg j = a), alphaC (s.2.filter (IsPairOf j)).card

/-- `𝒲^0_a`. -/
def W0 {R : Type} [CommRing R] (hg : 0 < g) (grp : Fin n → Fin g) (u : Fin n → Bool → R) {ℓ : ℕ}
    (a : Fin g) (s : GAsg grp a × Finset (Obj n ℓ)) : R :=
  (((-1 : ℤ) ^ (s.2.filter fun o => kind o = 0 ∧ IsOwner hg grp o a).card * W1 hg grp a s : ℤ) : R) *
    ∏ v : {v : Fin n // grp v = a}, u v (s.1 v)

/-- Profiles with entries in `{0, …, M}`: `μ_{a,κ}` and `μ_{a,b,κ}` (`κ ∈ {0, 1}`). -/
abbrev Prof (g M : ℕ) : Type := (Fin g → Fin 2 → Fin (M + 1)) × (Fin g → Fin g → Fin 2 → Fin (M + 1))

/-- `μ_{a,b,κ} = μ_{b,a,κ}`, and `μ_{a,a,κ} = 0` (unused entries). -/
def ProfSym {M : ℕ} (μ : Prof g M) : Prop :=
  (∀ a b κ, μ.2 a b κ = μ.2 b a κ) ∧ ∀ a κ, (μ.2 a a κ : ℕ) = 0

/-- The setting `s` of group `a` belongs to `μ`. -/
def Belongs (hg : 0 < g) (grp : Fin n → Fin g) {ℓ : ℕ} {M : ℕ} (μ : Prof g M) (a : Fin g)
    (s : GAsg grp a × Finset (Obj n ℓ)) : Prop :=
  ∀ κ : Fin 2, (s.2.filter fun o => kind o = (κ : ℕ) ∧ IsOwner hg grp o a).card = (μ.1 a κ : ℕ) ∧
    ∀ b, b ≠ a → (s.2.filter fun o => kind o = (κ : ℕ) ∧ ord a b ∈ tests hg grp o).card = (μ.2 a b κ : ℕ)

/-- `μ` is admissible for `f_i` (`i = 0`: `Σ_a μ_{a,0} ≤ n̄`; `i = 1`: `= n̄ + 1`). -/
def Admissible (hg : 0 < g) (grp : Fin n → Fin g) (Φ : Finset (Clause n)) {ℓ : ℕ}
    (D : Fin ℓ → Finset (Clause n)) (k nb ρ : ℕ) (i : ℕ) {M : ℕ} (μ : Prof g M) : Prop :=
  ProfSym μ ∧
    (∀ a b : Fin g, a < b → ∀ κ : Fin 2, (μ.2 a b κ : ℕ) ≤ (testObjs hg grp Φ D (a, b) κ).card) ∧
    (∀ κ : Fin 2, ∑ p ∈ univ.filter (fun p : Fin g × Fin g => p.1 < p.2), (μ.2 p.1 p.2 κ : ℕ) ≤
      (k - 1 + (κ : ℕ)) * ∑ a, (μ.1 a κ : ℕ)) ∧
    ∑ a, (μ.1 a 1 : ℕ) ≤ ρ ∧
    (if i = 0 then ∑ a, (μ.1 a 0 : ℕ) ≤ nb else ∑ a, (μ.1 a 0 : ℕ) = nb + 1)

/-- The domain of `z_{a,b}` (`p = (a, b)`, `a < b`): pairs `(M₀, M₁)` of sets of `μ_{a,b,κ}`
objects of kind `κ` with the test `p`. -/
def zdom (hg : 0 < g) (grp : Fin n → Fin g) (Φ : Finset (Clause n)) {ℓ : ℕ}
    (D : Fin ℓ → Finset (Clause n)) {M : ℕ} (μ : Prof g M) (p : Fin g × Fin g) :
    Finset (Finset (Obj n ℓ) × Finset (Obj n ℓ)) :=
  if p.1 < p.2 then
    (testObjs hg grp Φ D p 0).powersetCard (μ.2 p.1 p.2 0) ×ˢ
      (testObjs hg grp Φ D p 1).powersetCard (μ.2 p.1 p.2 1)
  else {(∅, ∅)}

/-- The value of the constraint of group `a` at `z`, with setting values `Wt`. -/
noncomputable def cvalP {R : Type} [CommRing R] (hg : 0 < g) (grp : Fin n → Fin g) (Φ : Finset (Clause n))
    {ℓ : ℕ} (D : Fin ℓ → Finset (Clause n)) {M : ℕ} (μ : Prof g M)
    (Wt : (a : Fin g) → GAsg grp a × Finset (Obj n ℓ) → R) (a : Fin g)
    (z : Fin g × Fin g → Finset (Obj n ℓ) × Finset (Obj n ℓ)) : R := by
  classical
  exact ∑ s ∈ (settings hg grp Φ D a).filter (fun s => Belongs hg grp μ a s ∧
      ∀ b, b ≠ a → (s.2.filter fun o => kind o = 0 ∧ ord a b ∈ tests hg grp o) = (z (ord a b)).1 ∧
        (s.2.filter fun o => kind o = 1 ∧ ord a b ∈ tests hg grp o) = (z (ord a b)).2),
    Wt a s

/-- The partition function `Z(𝓘_μ)` with setting values `Wt`. -/
noncomputable def Zprof {R : Type} [CommRing R] (hg : 0 < g) (grp : Fin n → Fin g) (Φ : Finset (Clause n))
    {ℓ : ℕ} (D : Fin ℓ → Finset (Clause n)) {M : ℕ} (μ : Prof g M)
    (Wt : (a : Fin g) → GAsg grp a × Finset (Obj n ℓ) → R) : R :=
  ∑ z ∈ Fintype.piFinset (zdom hg grp Φ D μ), ∏ a, cvalP hg grp Φ D μ Wt a z

/-- The width of the variable `z_p`. -/
noncomputable def zwidth (hg : 0 < g) (grp : Fin n → Fin g) (Φ : Finset (Clause n)) {ℓ : ℕ}
    (D : Fin ℓ → Finset (Clause n)) {M : ℕ} (μ : Prof g M) (p : Fin g × Fin g) : ℝ :=
  Real.logb 2 (zdom hg grp Φ D μ p).card

/-- The width of the constraint of group `a`: its scope is `{z_{a,b} : b ≠ a}`. -/
noncomputable def cwidthP (hg : 0 < g) (grp : Fin n → Fin g) (Φ : Finset (Clause n)) {ℓ : ℕ}
    (D : Fin ℓ → Finset (Clause n)) {M : ℕ} (μ : Prof g M) (a : Fin g) : ℝ :=
  ∑ b ∈ univ.filter (· ≠ a), zwidth hg grp Φ D μ (ord a b)

/-- The total width of `𝓘_μ`. -/
noncomputable def twidthP (hg : 0 < g) (grp : Fin n → Fin g) (Φ : Finset (Clause n)) {ℓ : ℕ}
    (D : Fin ℓ → Finset (Clause n)) {M : ℕ} (μ : Prof g M) : ℝ :=
  ∑ a, cwidthP hg grp Φ D μ a

/-- The bound `m + Σ_j |𝒟_j|` on the entries of a profile. -/
def Mbound (Φ : Finset (Clause n)) {ℓ : ℕ} (D : Fin ℓ → Finset (Clause n)) : ℕ :=
  Φ.card + ∑ j, (D j).card

open Classical in
/-- Paper `lem:profile-sum` (both identities and the count of profiles), and `S^ϱ_f = S_f` for
`ϱ ≥ Σ_j |𝒟_j|` (`S_f = S^∞_f` of the setting of `def:profile-network`). -/
def LemProfileSum : Prop :=
  ∀ (n k g ℓ nb ρ : ℕ) (hg : 0 < g) (grp : Fin n → Fin g) (Φ : Finset (Clause n))
    (D : Fin ℓ → Finset (Clause n)), (∀ E ∈ Φ, ClauseOK k E) → (∀ j, D j ⊆ Φ) →
    (∀ (R : Type) [CommRing R] (u : Fin n → Bool → R),
      Strunc Φ D (f0 Φ nb u) ρ =
        ∑ μ ∈ univ.filter (fun μ : Prof g (Mbound Φ D) => Admissible hg grp Φ D k nb ρ 0 μ),
          Zprof hg grp Φ D μ (fun a s => W0 hg grp u a s)) ∧
    Strunc Φ D (fun φ => psi1 Φ nb φ) ρ =
        ∑ μ ∈ univ.filter (fun μ : Prof g (Mbound Φ D) => Admissible hg grp Φ D k nb ρ 1 μ),
          Zprof hg grp Φ D μ (fun a s => W1 hg grp a s) ∧
    (univ.filter fun μ : Prof g (Mbound Φ D) => ProfSym μ).card ≤
      (Φ.card + 1 + ∑ j, (D j).card) ^ (g ^ 2 + g) ∧
    ∀ (R : Type) [CommRing R] (f : Asg n → R), ∑ j, (D j).card ≤ ρ → Strunc Φ D f ρ = Sfull Φ D f

/-! ## `prop:checks` -/

/-- The standing assumptions of the setting of `def:profile-network` on `Φ`, `Δ` and `n̄`. -/
def SettingP (n k Δ nb : ℕ) (Φ : Finset (Clause n)) : Prop :=
  1 ≤ Φ.card ∧ (∀ E ∈ Φ, ClauseOK k E) ∧ 2 ≤ Δ ∧
    40 * Real.logb 2 (2 * Δ) ≤ n ∧ (∀ v : Fin n, (Φ.filter fun E => v ∈ cvars E).card ≤ Δ) ∧
    (∃ e : ℕ, nb = 2 ^ e) ∧ (n : ℝ) / (2 * Real.logb 2 (2 * Δ)) < nb ∧
    (nb : ℝ) ≤ n / Real.logb 2 (2 * Δ)

/-- A light list of checks. -/
def Light (n Δ : ℕ) (Φ : Finset (Clause n)) {ℓ : ℕ} (D : Fin ℓ → Finset (Clause n)) : Prop :=
  ℓ ≤ 10 * n ∧ (∀ j, D j ⊆ Φ) ∧ (∀ j, ((D j).card : ℝ) < 32 * Δ * Real.logb 2 (2 * Δ)) ∧
    ∀ E ∈ Φ, ((univ.filter fun j => E ∈ D j).card : ℝ) ≤
      Real.logb 2 Φ.card + 33 * Real.logb 2 (2 * Δ) + 3

/-- `P₀` of `eq:setting-bound`. -/
noncomputable def P0 (n m Δ g : ℕ) : ℝ :=
  (⌈(n : ℝ) / g⌉₊ : ℝ) * (1 + Δ * (Real.logb 2 m + 33 * Real.logb 2 (2 * Δ) + 4)) +
    (⌈10 * (n : ℝ) / g⌉₊ : ℝ) * (32 * Δ * Real.logb 2 (2 * Δ))

open Classical in
/-- Paper `prop:checks`(b). -/
def PropChecksB : Prop :=
  ∀ (n k Δ nb g ℓ ρ : ℕ) (Φ : Finset (Clause n)) (D : Fin ℓ → Finset (Clause n)) (hg : 0 < g)
    (grp : Fin n → Fin g), SettingP n k Δ nb Φ → 2 ≤ g → g ≤ n →
    (∀ a : Fin g, ((univ.filter fun v => grp v = a).card : ℝ) ≤ ⌈(n : ℝ) / g⌉₊) →
    Light n Δ Φ D → max 1 ℓ ≤ ρ → ∀ i ∈ ({0, 1} : Finset ℕ), ∀ μ : Prof g (Mbound Φ D),
    Admissible hg grp Φ D k nb ρ i μ →
      twidthP hg grp Φ D μ ≤
          6 * (k - 1 : ℕ) * (n + Real.logb 2 (2 * Δ)) +
            2 * k * ρ * Real.logb 2 (96 * Δ * Real.logb 2 (2 * Δ)) ∧
        (∀ a, cwidthP hg grp Φ D μ a ≤ 2 * P0 n Φ.card Δ g) ∧
        ∀ a, ((settings hg grp Φ D a).card : ℝ) ≤ 2 ^ P0 n Φ.card Δ g

/-- Formulas as lists of clauses, each a list of literals `(variable, value)` (the port's `Fml`). -/
abbrev FmlS : Type := List (List (ℕ × Bool))

/-- The clause of a list `C` of literals (variables `≥ n` dropped). -/
def toCl (n : ℕ) (C : List (ℕ × Bool)) : Clause n :=
  (C.filterMap fun l => if h : l.1 < n then some (⟨l.1, h⟩, l.2) else none).toFinset

/-- The set of clauses of a formula. -/
def fmlSet (n : ℕ) (F : FmlS) : Finset (Clause n) := (F.map (toCl n)).toFinset

/-- A list of checks given by lists of clause indices, as `Fin ℓ → checks`. -/
def chkOf (n : ℕ) (F : FmlS) (L : List (List ℕ)) : Fin L.length → Finset (Clause n) :=
  fun j => (((L.get j).filterMap fun i => F[i]?).map (toCl n)).toFinset

/-- `F` is a formula on the variables `0, …, n-1` without repeated clauses. -/
def FmlOK (n : ℕ) (F : FmlS) : Prop :=
  (F.map (toCl n)).Nodup ∧ ∀ C ∈ F, ∀ l ∈ C, l.1 < n

/-- Paper `prop:checks`(a): a deterministic polynomial-time search with an oracle for `S_{f₁}`. -/
def PropChecksA : Prop :=
  ∃ srch : List Unit → (List (List ℕ) → ℤ) → ℕ → ℕ → FmlS → List (List ℕ),
    (∀ (α : Type) [Enc α] (pad : α → List Unit) (ev : α → List (List ℕ) → ℤ) (nn nbb : α → ℕ)
        (F : α → FmlS), PolyT pad → PolyT (fun p : α × List (List ℕ) => ev p.1 p.2) → Unary nn →
        Unary nbb → PolyT F → PolyT fun x => srch (pad x) (ev x) (nn x) (nbb x) (F x)) ∧
    ∃ c : ℕ, ∀ (n k Δ nb : ℕ) (F : FmlS), FmlOK n F → SettingP n k Δ nb (fmlSet n F) →
      nb < (fmlSet n F).card → ∀ pad : List Unit,
      c * (n + F.length + 1) ^ c ≤ pad.length → ∀ ev : List (List ℕ) → ℤ,
      (∀ L, Light n Δ (fmlSet n F) (chkOf n F L) →
        ev L = Sfull (fmlSet n F) (chkOf n F L) (fun φ => psi1 (fmlSet n F) nb φ)) →
      Light n Δ (fmlSet n F) (chkOf n F (srch pad ev n nb F)) ∧
        Sfull (fmlSet n F) (chkOf n F (srch pad ev n nb F)) (fun φ => psi1 (fmlSet n F) nb φ) = 0 ∧
        ∃ Q : List (List (List ℕ)), Q.length ≤ 10 * n * (32 * (fmlSet n F).card) ^ 4 + 2 ∧
          (∀ L ∈ Q, Light n Δ (fmlSet n F) (chkOf n F L)) ∧
          ∀ ev' : List (List ℕ) → ℤ, (∀ L ∈ Q, ev' L = ev L) → srch pad ev' n nb F = srch pad ev n nb F

end Profile

/-! ## `prop:linkages` -/

section Linkages

open RingCSPSpecCont RingCSP.Cont

/-- `ω` takes distinct values on distinct sets of arcs of `G`. -/
def SetInj (G : Digraph) (ω : ℕ → ℤ) : Prop :=
  ∀ S ⊆ range G.arcs.length, ∀ T ⊆ range G.arcs.length, ∑ i ∈ S, ω i = ∑ i ∈ T, ω i → S = T

/-- `ω` takes distinct values on distinct sets of arcs of `G` of the same size (preserved by
adding a constant to every arc). -/
def ClassInj (G : Digraph) (w : ℕ → ℤ) : Prop :=
  ∀ S ⊆ range G.arcs.length, ∀ T ⊆ range G.arcs.length, S.card = T.card →
    ∑ i ∈ S, w i = ∑ i ∈ T, w i → S = T

/-- `𝒮_ω`: `∅` and the compatible `(X,Y)`-linkages through `I` of least `ω`. -/
def memW (G : Digraph) (ω : ℕ → ℤ) (S : Finset ℕ) : Prop :=
  S = ∅ ∨ ∃ k : HClass, LinkElig G k S ∧ ∀ S', LinkElig G k S' → ∑ i ∈ S, ω i ≤ ∑ i ∈ S', ω i

/-- `ℓ_c = ⌈n / log₂² n⌉`. -/
noncomputable def ellC (n : ℕ) : ℕ := ⌈(n : ℝ) / Real.logb 2 n ^ 2⌉₊

/-- `d_c = 4 (3n/ℓ_c)²`. -/
noncomputable def dC (n : ℕ) : ℝ := 4 * (3 * (n : ℝ) / ellC n) ^ 2

open Classical in
/-- Paper `prop:linkages`. -/
def PropLinkages : Prop :=
  (∀ (G : Digraph), G.WellFormed → ∀ ω : ℕ → ℤ, SetInj G ω →
    (∀ S T, memW G ω S → T ⊆ S → memW G ω T) ∧
    (4 ≤ G.n → ((((range G.arcs.length).powerset.filter fun S =>
        S.card ≤ ellC G.n ∧ memW G ω S).card : ℕ) : ℝ) < dC G.n ^ ellC G.n)) ∧
  ∃ (M : Stepped (RingCSP.Cont.TM.TC × List ℕ) Bool) (c : ℕ), Nonempty (IsPolyT M) ∧
  ∀ (x : RingCSP.Cont.TM.TC) (q : List ℕ),
    (toDig x.1).WellFormed → ClassInj (toDig x.1) (fun i => (arcC (toDig x.1) i : ℤ)) → q.Nodup →
    (∀ i ∈ q, i < (toDig x.1).arcs.length) →
    ∃ T Sp : ℕ, M.Runs (x, q) T Sp
        (decide (memW (toDig x.1) (fun i => (arcC (toDig x.1) i : ℤ)) q.toFinset)) ∧
      T ≤ c * ((toDig x.1).arcs.length + 2) ^ (2 * q.length + 2) ∧
      Sp ≤ c * (size x + size q + 2) ^ c

end Linkages

/-! ## `prop:ham-csp` -/

section HamCsp

open RingCSPSpecCont

/-- The positions `𝒫_ℓ` of the triples of level `ℓ` (for `n = 2^η + 1`). -/
def posTri (η ℓ : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (range (2 ^ ℓ)).image fun i =>
    (i * 2 ^ (η - ℓ), i * 2 ^ (η - ℓ) + 2 ^ (η - ℓ - 1), (i + 1) * 2 ^ (η - ℓ))

/-- The vertex `v_i = s^i(0)` of a Hamiltonian cycle `s`. -/
def cycV (G : Digraph) (s : Fin G.n → Fin G.n) (i : ℕ) : ℕ :=
  if h : 0 < G.n then ((s^[i] ⟨0, h⟩ : Fin G.n) : ℕ) else 0

/-- `𝒯_ℓ`: the triples of level `ℓ` of the cycle `s`. -/
def cycTri (G : Digraph) (η : ℕ) (s : Fin G.n → Fin G.n) (ℓ : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (posTri η ℓ).image fun t => (cycV G s t.1, cycV G s t.2.1, cycV G s t.2.2)

/-- Paper `prop:ham-csp`. -/
def PropHamCsp : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ ev : List ℕ × ℕ × List ℕ → Bool, PolyT ev ∧
  ∃ (inK : List ℕ × List ℕ → Bool) (zf : List ℕ → ℕ) (grpf : List ℕ × ℕ → ℕ)
    (Nf : List ℕ × List ℕ → ℕ) (nconf : List ℕ × List ℕ → ℕ) (scf : List ℕ × List ℕ × ℕ → List ℕ)
    (decf : List ℕ × List ℕ × (ℕ × ℕ × ℕ) × List Bool → Option (List (ℕ × ℕ × ℕ))),
    PolyT inK ∧ PolyT zf ∧ PolyT grpf ∧ PolyT Nf ∧ PolyT nconf ∧ PolyT scf ∧ PolyT decf ∧
  ∀ (G : Digraph) (η : ℕ), G.WellFormed → G.n = 2 ^ η + 1 → 1 ≤ η →
    (∀ v < G.n, ((List.range G.arcs.length).filter fun i => (G.arcs.getD i (0, 0, 0)).1 = v).length ≤
      ⌈Real.logb 2 G.n ^ 4⌉₊) →
    ∃ (z : ℕ) (grp : ℕ → ℕ) (K : Finset (List ℕ)) (N : List ℕ → ℕ)
      (blk : (r : List ℕ) → ℕ × ℕ × ℕ → Finset (Fin (N r)))
      (dec : (r : List ℕ) → ℕ × ℕ × ℕ → (Fin (N r) → Bool) → Option (Finset (ℕ × ℕ × ℕ)))
      (ncon : List ℕ → ℕ) (scope : (r : List ℕ) → ℕ → List (Fin (N r))),
      (∀ v < G.n, grp v < z) ∧
      -- blocks: disjoint, covering, decoded from their own bits, injectively
      (∀ r ∈ K, ∀ b b', b ≠ b' → Disjoint (blk r b) (blk r b')) ∧
      (∀ r ∈ K, ∀ x : Fin (N r), ∃ ℓ < η, ∃ p < z, ∃ q < z, x ∈ blk r (ℓ, p, q)) ∧
      (∀ r ∈ K, ∀ b φ φ', (∀ x ∈ blk r b, φ x = φ' x) → dec r b φ = dec r b φ') ∧
      (∀ r ∈ K, ∀ b φ φ' T, dec r b φ = some T → dec r b φ' = some T → ∀ x ∈ blk r b, φ x = φ' x) ∧
      -- the encoding is a bijection onto the satisfying assignments
      (let Sat : (r : List ℕ) → (Fin (N r) → Bool) → Prop := fun r φ =>
          r ∈ K ∧ ∀ c' < ncon r, ev (G.nats ++ r, c', (scope r c').map fun x => (φ x).toNat) = true
       let Encd : (s : Fin G.n → Fin G.n) → (r : List ℕ) → (Fin (N r) → Bool) → Prop := fun s r φ =>
          ∀ ℓ < η, ∀ p < z, ∀ q < z, dec r (ℓ, p, q) φ =
            some ((cycTri G η s ℓ).filter fun t => grp t.2.1 = p ∧ grp t.2.2 = q)
       (∀ s, G.IsHam s → ∃ r φ, Sat r φ ∧ Encd s r φ ∧
          ∀ r' φ', Sat r' φ' → Encd s r' φ' → r' = r ∧ HEq φ' φ) ∧
       (∀ r φ, Sat r φ → ∃ s, G.IsHam s ∧ Encd s r φ ∧ ∀ s', G.IsHam s' → Encd s' r φ → s' = s)) ∧
      -- computability: membership in `K`, groups, numbers of variables and constraints, scopes,
      -- block decoding
      (∀ r, inK (G.nats, r) = true ↔ r ∈ K) ∧
      zf G.nats = z ∧ (∀ v < G.n, grpf (G.nats, v) = grp v) ∧
      (∀ r ∈ K, Nf (G.nats, r) = N r ∧ nconf (G.nats, r) = ncon r ∧
        (∀ c' < ncon r, scf (G.nats, r, c') = (scope r c').map Fin.val) ∧
        ∀ ℓ < η, ∀ p < z, ∀ q < z, ∀ φ : Fin (N r) → Bool,
          (decf (G.nats, r, (ℓ, p, q), List.ofFn φ)).map List.toFinset = dec r (ℓ, p, q) φ) ∧
      -- sizes
      ((K.card : ℝ) ≤ 2 ^ (c * G.n / Real.logb 2 G.n)) ∧
      (∀ r ∈ K, ((r.length : ℝ) * Real.logb 2 (G.n + 1) ≤ c * G.n / Real.logb 2 G.n) ∧
        ∀ a ∈ r, a ≤ G.n) ∧
      (∀ r ∈ K, (ncon r : ℝ) ≤ c * G.n) ∧
      (∀ r ∈ K, (N r : ℝ) ≤ c * G.n * Real.logb 2 (Real.logb 2 G.n) ^ 2) ∧
      (∀ r ∈ K, ∀ c' < ncon r, ((scope r c').length : ℝ) ≤
        c * (G.n : ℝ) ^ (2 / 3 : ℝ) * Real.logb 2 G.n ^ 2) ∧
      (∀ r ∈ K, ∀ x : Fin (N r), ((List.range (ncon r)).filter fun c' => x ∈ scope r c').length ≤ 4) ∧
      (∀ r ∈ K, ∀ h < z, ∀ ℓ ∈ ({0, η - 1} : Finset ℕ), ∃ c' < ncon r,
        ∀ p < z, ∀ x ∈ blk r (ℓ, p, h), x ∈ scope r c')

end HamCsp

end RingCSPSpecSteps
