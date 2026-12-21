module

public import RingCSP.TspRand.RDefs
public import RingCSP.TspRand.RDecodeIO

@[expose] public section

namespace RingCSP.TspRand

open Finset RingCSPSpecCont RingCSP.Cont RingCSP.ContSp

theorem arcIdxSet_inj (G : Digraph) (hwf : G.WellFormed) (s s' : Fin G.n → Fin G.n)
    (hs : G.IsHam s) (hs' : G.IsHam s') (h : arcIdxSet G s = arcIdxSet G s') : s = s' := by
  funext v
  obtain ⟨w, hw⟩ := hs.1 v
  obtain ⟨i, hi, hgi⟩ := List.getElem_of_mem hw
  have hat : arcAt G i = ((v : ℕ), (s v : ℕ)) := by
    unfold arcAt
    rw [List.getD_eq_getElem _ _ hi, hgi]
  have hmem : (⟨i, hi⟩ : Fin G.arcs.length) ∈ arcIdxSet G s := by
    unfold arcIdxSet
    rw [mem_filter]
    exact ⟨mem_univ _, v, hat⟩
  rw [h] at hmem
  unfold arcIdxSet at hmem
  rw [mem_filter] at hmem
  obtain ⟨_, v', hv'⟩ := hmem
  have e := hv'.symm.trans hat
  have h1 : (v' : ℕ) = (v : ℕ) := congrArg Prod.fst e
  have h2 : (s' v' : ℕ) = (s v : ℕ) := congrArg Prod.snd e
  have hv : v' = v := Fin.ext h1
  rw [hv] at h2
  exact Fin.ext h2.symm

theorem osum_arcIdxSet (G : Digraph) (ρ : Fin G.arcs.length → Fin (2 * G.arcs.length))
    (s : Fin G.n → Fin G.n) :
    RingCSP.Par.osum ρ (arcIdxSet G s) = ∑ i ∈ arcIdxSet G s, (rhoList ρ).getD (i : ℕ) 0 := by
  unfold RingCSP.Par.osum
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [rhoList_getD ρ (i : ℕ) i.isLt]

theorem hamFamMin_nonempty (G : Digraph) (h : ∃ s, G.IsHam s) : (hamFamMin G).Nonempty := by
  unfold hamFamMin
  classical
  obtain ⟨s1, hs1⟩ := h
  have hne : (univ.filter fun s : Fin G.n → Fin G.n => G.IsHam s).Nonempty :=
    ⟨s1, by simp [hs1]⟩
  obtain ⟨s0, hs0, hmin⟩ := Finset.exists_min_image _ (fun s => G.hamWt s) hne
  have hs0H : G.IsHam s0 := by simpa using hs0
  refine ⟨arcIdxSet G s0, ?_⟩
  simp only [mem_image, mem_filter, mem_univ, true_and]
  refine ⟨s0, ⟨hs0H, fun s' hs' => hmin s' ?_⟩, rfl⟩
  simpa using hs'

end RingCSP.TspRand
