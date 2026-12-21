module

public import RingCSP.Value.VDefs

@[expose] public section

namespace RingCSP.Value

open RingCSPSpec RingCSPSpecUniform RingCSPSpecValue RingCSP.Unif RingCSP.Rcsp Groundwork

/-- **V08.** A valid query reads its own values back. -/
theorem ysOf_assignOf (S : Shape) (q : UO) (hq : QueryOK S q) :
    ysOf S ⟨q.1, hq.1⟩ (assignOf S ⟨q.1, hq.1⟩ q.2) = q.2 := by
  obtain ⟨hm, hF⟩ := hq
  have hlen := hF.length_eq
  have hnd : (scopeList S ⟨q.1, hm⟩).Nodup := Finset.sort_nodup _ _
  apply List.ext_getElem
  · simp [ysOf, hlen]
  · intro j h1 h2
    have hj : j < (scopeList S ⟨q.1, hm⟩).length := by simpa [ysOf] using h1
    simp only [ysOf, assignOf, List.getElem_map, List.getElem_attach]
    rw [hnd.idxOf_getElem, List.getD_eq_getElem _ _ h2]
    exact Nat.mod_eq_of_lt (List.forall₂_iff_get.mp hF |>.2 j h2 hj)

/-- **V08.** On valid queries the oracle is `2^{K · costF}` in `ZMod (2^N)`. -/
theorem oracle_envS (S : Shape) (dom : List ℕ) (R : List VCon) (N K : ℕ) (q : UO)
    (hq : QueryOK S q) :
    ((oracleV N K dom R q : ℕ) : ZMod (2 ^ N)) =
      envS S (fun c y => (2 : ZMod (2 ^ N)) ^ (K * costF S dom R c y)) q := by
  have h := ysOf_assignOf S q hq
  obtain ⟨hm, _⟩ := hq
  have hc : costF S dom R ⟨q.1, hm⟩ (assignOf S ⟨q.1, hm⟩ q.2) = costQ dom R q := by
    simp only [costF]
    rw [h]
  simp only [envS, dite_eq_left, hm, hc, oracleV]
  split_ifs with hlt
  · push_cast; rfl
  · push Not at hlt
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hlt
    rw [ht, pow_add]
    have : ((2 ^ N : ℕ) : ZMod (2 ^ N)) = 0 := ZMod.natCast_self _
    push_cast at this
    simp [this]

end RingCSP.Value
