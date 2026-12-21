module

public import RingCSP.Sparse2.LTM
public import RingCSP.Sparse2.PPTM
public import RingCSP.Sparse2.PSTM
public import RingCSP.Sparse2.TPack
public import RingCSP.Sparse2.TCover
public import RingCSP.Sparse2.TImplies

@[expose] public section

namespace RingCSP.Sparse2

open RingCSPSpecSparsify RingCSPSpecSparsify2

/-- **Phase 2 of the sparsification section (2a–2d).** -/
theorem sparse2_targets : Sparse2Targets :=
  ⟨LTM_main, PPTM_main, PSTM_main, ⟨TPack_main, TCover_main⟩, TImplies_main⟩

end RingCSP.Sparse2
