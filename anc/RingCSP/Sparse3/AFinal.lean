module

public import RingCSP.Sparse3.ASpec
public import RingCSP.Sparse3.APolyT
public import RingCSP.Sparse3.ARuns

@[expose] public section

namespace RingCSP.Sparse3

theorem AFinal_main : RingCSPSpecSparsify2.LemLemmaAFromHS := by
  unfold RingCSPSpecSparsify2.LemLemmaAFromHS
  intro k hk
  obtain ⟨c, e, hR⟩ := ARuns_main k hk
  refine ⟨lemAM k, c, e, APolyT_main k, fun n t F hn ht hF hK => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := ASpec_main k n t F hk hn ht hF hK
  refine ⟨lemAList k n t F, h1, h2, h3, h4, fun i => ?_⟩
  obtain ⟨T, S, hrun, hT, hS⟩ := hR n t F i hn ht hF hK
  exact ⟨T, S, hrun, hT, hS⟩

end RingCSP.Sparse3
