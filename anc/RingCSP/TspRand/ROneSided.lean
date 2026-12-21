module

public import RingCSP.TspRand.RDefs
public import RingCSP.TspRand.RParity
public import RingCSP.TspRand.RFirstOdd
public import RingCSP.TspRand.RMinFold
public import RingCSP.TspRand.RGW
public import RingCSP.Cont.HSparsify

@[expose] public section

namespace RingCSP.TspRand

open Finset RingCSPSpecCont RingCSP.Cont RingCSP.ContSp

/-- **C03.** -/
theorem rAns_oneSided (G : Digraph) (hwf : G.WellFormed) (hn : 2 ≤ G.n) (ρ : List ℕ)
    (hρ : ∀ i < G.arcs.length, ρ.getD i 0 < 2 * G.arcs.length) :
    RingCSPSpecTspRand.OneSidedTsp G (rAns G ρ) := by
  intro w hw
  unfold rAns at hw
  obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 hw
  obtain ⟨K, -, i, -, hf⟩ := rMinSpec_some (gW G ρ) j hj
  set P := restrictG (gW G ρ) (insert i K) with hP
  have hodd := (firstOddSpec_some P j hf).2.1
  have hwf' : (gW G ρ).WellFormed := gW_wf G hwf ρ hρ
  have hPwf : P.WellFormed := (restrictG_wellFormed (gW G ρ) hwf' (insert i K)).1
  have hPn : 2 ≤ P.n := hn
  have hpar := rCoef_parity P hPwf hPn j
  have hcnt : 0 < P.hamCount j := by
    rcases Nat.eq_zero_or_pos (P.hamCount j) with h0 | h0
    · rw [h0] at hpar; omega
    · exact h0
  classical
  unfold Digraph.hamCount at hcnt
  obtain ⟨s, hs⟩ := Finset.card_pos.1 hcnt
  have hs' := (Finset.mem_filter.1 hs).2
  obtain ⟨hHam, hwt⟩ := isHam_restrict (gW G ρ) hwf' (insert i K) s hs'.1
  have hGH : G.IsHam s := (gW_isHam G ρ s).1 hHam
  refine ⟨s, hGH, ?_⟩
  have h1 := gW_hamWt G hwf ρ s hGH
  have hj' : (gW G ρ).hamWt s = j := hwt.symm.trans hs'.2
  have hB : 0 < bMul G.n G.arcs.length := by unfold bMul; omega
  rw [Nat.le_div_iff_mul_le hB]
  rw [← hj', h1]
  rw [Nat.mul_comm]
  exact Nat.le_add_right _ _

end RingCSP.TspRand
