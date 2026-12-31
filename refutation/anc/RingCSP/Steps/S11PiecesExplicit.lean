module

public import RingCSP.SpecSteps
public import RingCSP.Steps.S08PExSum
public import RingCSP.Steps.S09PExRow
public import RingCSP.Steps.S10PExCol

@[expose] public section

namespace RingCSP.Steps

open Finset MvPolynomial RingCSPSpecSteps RingCSP.Rcsp RingCSP.Rcsp.Pc

theorem lemPiecesExplicit : LemPiecesExplicit := by
  intro lam h hl hh hp μ hμ
  refine ⟨fun x y u v hx hy hu hv => pex_sum lam h hl hh hp μ hμ x y u v hx hy hu hv,
    fun θ hθ => ⟨pex_row lam h hl hh hp μ hμ θ hθ, pex_col lam h hl hh hp μ hμ θ hθ⟩⟩

end RingCSP.Steps
