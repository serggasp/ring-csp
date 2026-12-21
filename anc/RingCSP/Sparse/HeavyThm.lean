module

public import RingCSP.Sparse.HeavyA
public import RingCSP.Sparse.HeavyB

@[expose] public section

namespace RingCSP.Sparse

open Finset RingCSPSpecSparsify

theorem lem_heavy_containers : LemHeavyContainers := by
  intro α _ U ℓ d 𝒜 hℓ hd h𝒜 hcard
  exact ⟨fun S hSU hS hall => HeavyA_cover U ℓ d 𝒜 hℓ hd h𝒜 hcard S hSU hS hall,
    fun Y hY => HeavyB_size U ℓ d 𝒜 hd h𝒜 Y hY⟩

end RingCSP.Sparse
