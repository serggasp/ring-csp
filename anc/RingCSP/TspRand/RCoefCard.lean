module

public import RingCSP.TspRand.RDefs
public import RingCSP.TspRand.RFormat
public import RingCSP.TspRand.RDecode
public import RingCSP.TspRand.RSatOfMatch
public import RingCSP.TspRand.RMatchUniq
public import RingCSP.TspRand.RMatchExists
public import RingCSP.TspRand.RGuessOf

@[expose] public section

namespace RingCSP.TspRand

open Finset RingCSPSpecCont RingCSP.Cont RingCSP.ContSp

private theorem RCoefCard_bool (b : Bool) : decide (b.toNat = 1) = b := by cases b <;> rfl

private theorem RCoefCard_bitsFn_le (N : ℕ) (ψ : Fin N → Bool) (x : ℕ) : bitsFn N ψ x ≤ 1 := by
  unfold bitsFn
  split_ifs
  · cases ψ _ <;> simp
  · exact Nat.zero_le _

/-- **M09.** -/
theorem rCoef_eq_colCount (P : Digraph) (hwf : P.WellFormed) (hn : 2 ≤ P.n) (j : ℕ) :
    rCoef P j = colCount P j := by
  classical
  have hn1 : 1 ≤ P.n := by omega
  set L := (allLists (tZ P.n * tZ P.n) P.n).filter fun r => decide (rGood P r) with hL
  have hnd : L.Nodup := (TGen.allLists_nodup _ _).filter _
  have hmemL : ∀ r, r ∈ L ↔ r ∈ allLists (tZ P.n * tZ P.n) P.n ∧ rGood P r := by
    intro r; simp [hL]
  unfold rCoef
  rw [← hL]
  have hsum : (L.map fun r => gfCoef rEvG (rBCsp P r) j) = L.map fun r => rSatCount P r j := by
    refine List.map_congr_left fun r hr => ?_
    exact gfCoef_rBCsp P r j ((hmemL r).1 hr).2.1
  rw [hsum, ← List.sum_toFinset _ hnd]
  unfold rSatCount colCount
  rw [← Finset.card_sigma]
  have hmem : ∀ p : (r : List ℕ) × (Fin (rNv P r) → Bool),
      p ∈ L.toFinset.sigma (fun r => Finset.univ.filter fun φ : Fin (rNv P r) → Bool =>
        rSat P r (bitsFn (rNv P r) φ) j) ↔
        p.1 ∈ L ∧ rSat P p.1 (bitsFn (rNv P p.1) p.2) j := by
    intro p
    simp [Finset.mem_sigma]
  have hex : ∀ p : (r : List ℕ) × (Fin (rNv P r) → Bool), p.1 ∈ L ∧
      rSat P p.1 (bitsFn (rNv P p.1) p.2) j → ∃ x : (Fin P.n → Fin P.n) × (Fin P.n → Bool),
        ColCover P x.1 x.2 ∧ RMatch P p.1 (bitsFn (rNv P p.1) p.2) x.1 x.2 := by
    intro p hp
    obtain ⟨s, κ, h⟩ := colCover_of_sat P hwf hn1 p.1 (bitsFn _ p.2) j hp.2
    exact ⟨(s, κ), h⟩
  refine Finset.card_bij (fun p hpm => Classical.choose (hex p ((hmem p).1 hpm))) ?_ ?_ ?_
  · intro p hpm
    have hs := Classical.choose_spec (hex p ((hmem p).1 hpm))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hs.1, ?_⟩
    have h1 := sat_of_match P hwf p.1 _ _ _ hs.1 hs.2
    exact h1.2.symm.trans ((hmem p).1 hpm).2.2
  · intro p1 hp1 p2 hp2 heq
    have s1 := Classical.choose_spec (hex p1 ((hmem p1).1 hp1))
    have s2 := Classical.choose_spec (hex p2 ((hmem p2).1 hp2))
    rw [heq] at s1
    have g1 := ((hmemL _).1 ((hmem p1).1 hp1).1).2.2
    have g2 := ((hmemL _).1 ((hmem p2).1 hp2).1).2.2
    obtain ⟨r1, ψ1⟩ := p1
    obtain ⟨r2, ψ2⟩ := p2
    simp only at s1 s2 g1 g2
    have hr : r1 = r2 :=
      (rOf_of_match P hwf r1 g1 _ _ _ s1.1 s1.2).trans
        (rOf_of_match P hwf r2 g2 _ _ _ s2.1 s2.2).symm
    subst hr
    have hdet := match_phi_unique P r1 _ _ (RCoefCard_bitsFn_le _ _) (RCoefCard_bitsFn_le _ _)
      _ _ s1.2 s2.2
    have : ψ1 = ψ2 := by
      funext x
      have := hdet x x.2
      simp only [bitsFn, x.2, dite_true] at this
      rw [← RCoefCard_bool (ψ1 x), ← RCoefCard_bool (ψ2 x), this]
    subst this
    rfl
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨s, κ⟩ := x
    obtain ⟨hc, hw⟩ := hx
    obtain ⟨ψ, hψ⟩ := exists_match P hwf s κ hc
    have hm : (⟨rOf P s, ψ⟩ : (r : List ℕ) × (Fin (rNv P r) → Bool)) ∈
        L.toFinset.sigma (fun r => Finset.univ.filter fun φ : Fin (rNv P r) → Bool =>
          rSat P r (bitsFn (rNv P r) φ) j) := by
      rw [hmem]
      refine ⟨(hmemL _).2 ⟨rOf_mem P s, rOf_good P hwf s κ hc⟩, ?_⟩
      simp only
      rw [← hw]; exact sat_of_match P hwf _ _ s κ hc hψ
    refine ⟨_, hm, ?_⟩
    have s1 := Classical.choose_spec (hex _ ((hmem _).1 hm))
    have hu := match_cover_unique P hwf _ _ _ s _ κ s1.1 hc s1.2 hψ
    exact Prod.ext hu.1 hu.2

end RingCSP.TspRand
