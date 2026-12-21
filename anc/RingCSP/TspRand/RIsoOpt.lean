module

public import RingCSP.TspRand.RDefs
public import RingCSP.TspRand.RUniqueMin
public import RingCSP.TspRand.ROneSided
public import RingCSP.Cont.HSparsify
public import RingCSP.Cont.HMember
public import RingCSP.Cont.KMConts

@[expose] public section

namespace RingCSP.TspRand

open Finset RingCSPSpecCont RingCSP.Cont RingCSP.ContSp

private lemma RIsoOpt_arcWt_le (G : Digraph) (hwf : G.WellFormed) (u v : ℕ) :
    G.arcWt u v ≤ G.W := by
  unfold Digraph.arcWt
  cases h : G.arcs.find? (fun a => a.1 = u ∧ a.2.1 = v) with
  | none => simp
  | some a =>
    have hmem := List.mem_of_find?_eq_some h
    have := (hwf.1 a hmem).2.2.2
    simpa using this

private lemma RIsoOpt_hamWt_le (G : Digraph) (hwf : G.WellFormed) (s : Fin G.n → Fin G.n) :
    G.hamWt s ≤ G.n * G.W := by
  unfold Digraph.hamWt
  calc ∑ v : Fin G.n, G.arcWt (v : ℕ) (s v : ℕ) ≤ ∑ _v : Fin G.n, G.W :=
        Finset.sum_le_sum fun v _ => RIsoOpt_arcWt_le G hwf _ _
    _ = G.n * G.W := by simp [Finset.sum_const, Finset.card_univ]

private lemma RIsoOpt_rho {M : ℕ} (ρ : Fin M → Fin (2 * M)) :
    ∀ i < M, (rhoList ρ).getD i 0 < 2 * M := by
  intro i hi
  unfold rhoList
  rw [List.getD_eq_getElem _ _ (by simpa using hi)]
  simp

/-- **C06.** -/
theorem rAns_isOpt (G : Digraph) (hwf : G.WellFormed) (hn : 2 ≤ G.n)
    (ρ : Fin G.arcs.length → Fin (2 * G.arcs.length))
    (hiso : RingCSP.Par.IsoUnique (hamFamMin G) ρ) :
    IsOptMin (rAns G (rhoList ρ)) G.IsHam G.hamWt := by
  classical
  set G' := gW G (rhoList ρ) with hG'
  have hρ := RIsoOpt_rho ρ
  have hwf' : G'.WellFormed := gW_wf G hwf _ hρ
  have hn' : 2 ≤ G'.n := hn
  obtain ⟨s₀, hs₀, hmin₀, huniq⟩ := gW_unique_min G hwf hn ρ hiso
  have hs₀' : G'.IsHam s₀ := (gW_isHam G _ s₀).2 hs₀
  -- every Hamiltonian cycle of `G'` has new weight `≥ j₀`, with equality only for `s₀`
  have hlow : ∀ s : Fin G.n → Fin G.n, G'.IsHam s → G'.hamWt s₀ ≤ G'.hamWt s ∧
      (G'.hamWt s = G'.hamWt s₀ → s = s₀) := by
    intro s hs
    have hsG : G.IsHam s := (gW_isHam G _ s).1 hs
    by_cases hss : s = s₀
    · subst hss; exact ⟨le_rfl, fun _ => rfl⟩
    · have := huniq s hsG hss
      exact ⟨le_of_lt this, fun h => absurd h (ne_of_gt this)⟩
  -- the container
  have hdc : DownClosed G'.arcs.length (memH G') := memH_downClosed G' hwf'
  have hℓ : 1 ≤ hEll G'.n := (hEll_pos_le G'.n (by omega)).1
  obtain ⟨C, hC, i, hi, s', hs', hw'⟩ := ham_in_container G' hwf' hn' s₀ hs₀'
  have hCs : C ∈ contsSpec G'.arcs.length (hEll G'.n) (hD G'.n) (memH G') := by
    have h1 := contsSpec_toFinset G'.arcs.length (hEll G'.n) (hD G'.n) (memH G') hdc hℓ
    have h2 : C ∈ (contsSpec G'.arcs.length (hEll G'.n) (hD G'.n) (memH G')).toFinset := by
      rw [h1]; exact hC
    exact List.mem_toFinset.1 h2
  set P := restrictG G' (insert i C) with hP
  have hPwf : P.WellFormed := (restrictG_wellFormed G' hwf' (insert i C)).1
  have hPn : 2 ≤ P.n := hn
  obtain ⟨hs'G, hs'w⟩ := isHam_restrict G' hwf' (insert i C) s' hs'
  have hs'eq : s' = s₀ := by
    have h1 := hlow s' hs'G
    exact h1.2 (le_antisymm (hs'w ▸ hw') h1.1)
  subst hs'eq
  set j₀ := G'.hamWt s' with hj₀
  -- the Hamiltonian cycles of `P`
  have hPlow : ∀ s : Fin P.n → Fin P.n, P.IsHam s → j₀ ≤ P.hamWt s ∧
      (P.hamWt s = j₀ → s = s') := by
    intro s hs
    obtain ⟨hsG', hsw⟩ := isHam_restrict G' hwf' (insert i C) s hs
    rw [hsw]
    exact hlow s hsG'
  have hcnt : P.hamCount j₀ = 1 := by
    unfold Digraph.hamCount
    rw [Finset.card_eq_one]
    refine ⟨s', Finset.eq_singleton_iff_unique_mem.2 ⟨?_, ?_⟩⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hs', hs'w⟩
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      exact (hPlow s hs.1).2 hs.2
  have hcnt0 : ∀ k < j₀, P.hamCount k = 0 := by
    intro k hk
    unfold Digraph.hamCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro s - ⟨hs, hsw⟩
    have := (hPlow s hs).1
    omega
  have hodd : rCoef P j₀ % 2 = 1 := by
    rw [rCoef_parity P hPwf hPn j₀, hcnt]
  have hj₀le : j₀ ≤ P.n * P.W := by
    have := RIsoOpt_hamWt_le P hPwf s'
    rw [hs'w] at this
    exact this
  obtain ⟨v, hv, hvle⟩ := firstOddSpec_of_odd P j₀ hj₀le hodd
  obtain ⟨w, hw, hwle⟩ := rMinSpec_le G' C hCs i hi v hv
  -- `w ≥ j₀`
  have hwge : j₀ ≤ w := by
    obtain ⟨K, -, i2, -, hf⟩ := rMinSpec_some G' w hw
    set P2 := restrictG G' (insert i2 K) with hP2
    have hodd2 := (firstOddSpec_some P2 w hf).2.1
    have hP2wf : P2.WellFormed := (restrictG_wellFormed G' hwf' (insert i2 K)).1
    have hpar := rCoef_parity P2 hP2wf hn w
    have hpos : 0 < P2.hamCount w := by
      rcases Nat.eq_zero_or_pos (P2.hamCount w) with h0 | h0
      · rw [h0] at hpar; omega
      · exact h0
    unfold Digraph.hamCount at hpos
    obtain ⟨s, hs⟩ := Finset.card_pos.1 hpos
    have hs2 := (Finset.mem_filter.1 hs).2
    obtain ⟨hHam, hwt⟩ := isHam_restrict G' hwf' (insert i2 K) s hs2.1
    have h3 := (hlow s hHam).1
    have h4 : P2.hamWt s = w := hs2.2
    have h5 : P2.hamWt s = G'.hamWt s := hwt
    omega
  have hwj : w = j₀ := by omega
  subst hwj
  -- the division
  have hdiv : G'.hamWt s' / bMul G.n G.arcs.length = G.hamWt s' := by
    have h1 := gW_hamWt G hwf (rhoList ρ) s' hs₀
    have h2 := rho_sum_lt G hwf (rhoList ρ) hρ s' hs₀
    have hB : 0 < bMul G.n G.arcs.length := by unfold bMul; omega
    rw [h1, Nat.mul_add_div hB, Nat.div_eq_of_lt h2, Nat.add_zero]
  have hans : rAns G (rhoList ρ) = some (G.hamWt s') := by
    unfold rAns
    rw [← hG', hw]
    simp only [Option.map_some]
    rw [hdiv]
  rw [hans]
  refine ⟨⟨fun h => absurd h (by simp), fun h => absurd hs₀ (h s')⟩, ?_⟩
  intro w hw
  simp only [Option.some.injEq] at hw
  subst hw
  exact ⟨⟨s', hs₀, rfl⟩, fun x hx => hmin₀ x hx⟩

end RingCSP.TspRand
