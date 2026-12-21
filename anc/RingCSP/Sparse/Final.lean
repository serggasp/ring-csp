module

public import RingCSP.Sparse.Partition
public import RingCSP.Sparse.CSThm
public import RingCSP.Sparse.HGThm
public import RingCSP.Sparse.FPThm
public import RingCSP.Sparse.HeavyThm
public import RingCSP.Sparse.Containers
public import RingCSP.Sparse.HashColl
public import RingCSP.Sparse.LopThm

@[expose] public section

namespace RingCSP.Sparse

open Finset RingCSPSpecSparsify

theorem phase1 : Phase1 :=
  ⟨lem_partition, thm_campos_samotij_a, prop_hypergraph_sparsify, lem_first_pieces,
    lem_heavy_containers, prop_containers, hash_universal, lem_lopsided⟩

end RingCSP.Sparse
