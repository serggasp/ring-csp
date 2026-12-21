module

public import RingCSP.Sparse3.HSFinal
public import RingCSP.Sparse3.CFinal
public import RingCSP.Sparse3.AFinal

@[expose] public section

namespace RingCSP.Sparse3

/-- **Phases 2e and 2f of the sparsification section.** -/
theorem sparse3_targets :
    RingCSPSpecSparsify2.PropHypergraphSparsifyTM ∧ RingCSPSpecSparsify2.PropContainersListing ∧
      RingCSPSpecSparsify2.LemLemmaAFromHS :=
  ⟨HSFinal_main, CFinal_main, AFinal_main⟩

end RingCSP.Sparse3
