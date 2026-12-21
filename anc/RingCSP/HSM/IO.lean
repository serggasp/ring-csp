module

public import RingCSP.HSM.Defs
public import RingCSP.Cont.IODecode
public import RingCSP.Group3.Decode

@[expose] public section

namespace RingCSP.HSM

open RingCSPSpecHamSparse RingCSPSpecUniform Groundwork

theorem zdec_zcode (c : ℤ) : zdec (zcode c) = c := by
  unfold zdec zcode
  by_cases hc : 0 ≤ c
  · simp only [hc, ↓reduceIte]
    have h1 : (2 * c.natAbs) % 2 = 0 := by omega
    simp only [h1, ↓reduceIte]
    have h2 : 2 * c.natAbs / 2 = c.natAbs := by omega
    rw [h2, Int.natAbs_of_nonneg hc]
  · simp only [hc, ↓reduceIte]
    have hk : 1 ≤ c.natAbs := by omega
    have h1 : ¬ ((2 * c.natAbs - 1) % 2 = 0) := by omega
    simp only [h1, ↓reduceIte]
    have h2 : (2 * c.natAbs - 1 + 1) / 2 = c.natAbs := by omega
    rw [h2, Int.ofNat_natAbs_of_nonpos (by omega)]
    simp

/-- The digraph of the word `i :: G.nats` (parameter `i` as its vertex count, `G.n` as weight
bound), with the codes of the costs. -/
def B01_dig (G : ZDigraph) (i : ℕ) : RingCSPSpecCont.Digraph :=
  ⟨i, G.n, G.arcs.map fun a => (a.1, a.2.1, zcode a.2.2)⟩

theorem B01_nats (G : ZDigraph) (i : ℕ) : (B01_dig G i).nats = i :: G.nats := by
  simp [B01_dig, RingCSPSpecCont.Digraph.nats, ZDigraph.nats, Function.comp_def]

theorem B01_parse (D : RingCSPSpecCont.Digraph) : RingCSP.Cont.parseDig D.nats = (D.n, D.W, D.arcs) := by
  have h := RingCSP.Cont.toDig_parseDig D
  unfold RingCSP.Cont.toDig at h
  conv_rhs => rw [← h]

theorem hsDec_alsxInput (G : ZDigraph) (r i : ℕ) : hsDec (alsxInput G r i) = (hsI G r, i) := by
  have hL : RingCSP.Group3.decNats (alsxInput G r i) = r :: i :: G.nats := by
    unfold alsxInput
    rw [RingCSP.Group3.decNats_encNats]
  have hA : (B01_dig G i).arcs.map (fun a => (a.1, a.2.1, zdec a.2.2)) = G.arcs := by
    simp only [B01_dig, List.map_map, Function.comp_def, zdec_zcode]
    simp
  unfold hsDec
  rw [hL]
  simp only [List.drop_succ_cons, List.drop_zero, List.headD_cons]
  rw [← B01_nats G i, B01_parse]
  simp only [hsI]
  rw [hA]
  rfl

end RingCSP.HSM
