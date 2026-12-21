module

public import RingCSP.Par.ParDefs

@[expose] public section

namespace RingCSP.Par

open RingCSPSpec RingCSPSpecGroup2 RingCSPSpecProg RingCSPSpecWRate RingCSPSpecParity

private theorem osum_eq_of_not_mem {n K : ℕ} {ω ω' : Fin n → Fin K} {v : Fin n}
    (h : ∀ u, u ≠ v → ω u = ω' u) {Z : Finset (Fin n)} (hv : v ∉ Z) :
    osum ω Z = osum ω' Z := by
  unfold osum
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [h u (fun e => hv (e ▸ hu))]

private theorem osum_add_of_mem {n K : ℕ} {ω ω' : Fin n → Fin K} {v : Fin n}
    (h : ∀ u, u ≠ v → ω u = ω' u) {Z : Finset (Fin n)} (hv : v ∈ Z) :
    osum ω Z + (ω' v : ℕ) = osum ω' Z + (ω v : ℕ) := by
  unfold osum
  rw [← Finset.add_sum_erase _ _ hv, ← Finset.add_sum_erase _ (fun u => (ω' u : ℕ)) hv]
  have : ∑ u ∈ Z.erase v, (ω u : ℕ) = ∑ u ∈ Z.erase v, (ω' u : ℕ) :=
    Finset.sum_congr rfl fun u hu => by rw [h u (Finset.ne_of_mem_erase hu)]
  rw [this]; ring

private theorem singular_le {n K : ℕ} {𝓕 : Finset (Finset (Fin n))} {ω ω' : Fin n → Fin K}
    {v : Fin n} (h : ∀ u, u ≠ v → ω u = ω' u) (hs : Singular 𝓕 ω v) (hs' : Singular 𝓕 ω' v) :
    (ω' v : ℕ) ≤ ω v := by
  obtain ⟨X, hX, Y, hY, hvX, hvY, hXY, hmin⟩ := hs
  obtain ⟨X', hX', Y', hY', hvX', hvY', hXY', hmin'⟩ := hs'
  have h1 := hmin' Y hY
  have h2 := hmin X' hX'
  have h3 := osum_eq_of_not_mem h hvY
  have h4 := osum_add_of_mem h hvX'
  omega

open Classical in
theorem card_singular_mul_le {n K : ℕ} (𝓕 : Finset (Finset (Fin n))) (v : Fin n) :
    (Finset.univ.filter fun ω : Fin n → Fin K => Singular 𝓕 ω v).card * K ≤ K ^ n := by
  classical
  set S := Finset.univ.filter fun ω : Fin n → Fin K => Singular 𝓕 ω v
  have hc : (S ×ˢ (Finset.univ : Finset (Fin K))).card ≤ (Finset.univ : Finset (Fin n → Fin K)).card := by
    refine Finset.card_le_card_of_injOn (fun p => Function.update p.1 v p.2)
      (fun _ _ => Finset.mem_univ _) ?_
    rintro ⟨ω, c⟩ hp ⟨ω', c'⟩ hp' heq
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, S, Finset.mem_filter] at hp hp'
    simp only at heq
    have hc : c = c' := by
      have := congrFun heq v
      simpa using this
    have hoff : ∀ u, u ≠ v → ω u = ω' u := fun u hu => by
      have := congrFun heq u
      simpa [Function.update_of_ne hu] using this
    have hv : ω v = ω' v := Fin.ext (le_antisymm
      (singular_le (fun u hu => (hoff u hu).symm) hp'.1.2 hp.1.2)
      (singular_le hoff hp.1.2 hp'.1.2))
    have : ω = ω' := funext fun u => by
      by_cases hu : u = v
      · subst hu; exact hv
      · exact hoff u hu
    rw [this, hc]
  simpa [Finset.card_product, Fintype.card_fun] using hc

end RingCSP.Par
