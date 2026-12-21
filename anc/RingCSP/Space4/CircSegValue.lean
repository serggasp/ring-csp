module

public import RingCSP.Space4.CircDefs
public import RingCSP.Circ.Runs
public import RingCSP.ContSp.EngSegValue

@[expose] public section

namespace RingCSP.Space4

open RingCSPSpec RingCSPSpecUniform RingCSPSpecCircuits RingCSP.Circ RingCSP.ContSp RingCSP.Unif RingCSP.UnifSeg
  RingCSP.Alg Groundwork

/-- The streaming core computes, modulo `2^N`, the value that the interpreter of `cirM` computes;
`cPost` turns it into the output word of the amplitude. -/
theorem cirSegCore_post (c1 : ℕ) (hc1 : C1OK c1) (cp x0 : ℕ) (φ : Polynomial ℤ) (hφ : φ.Monic)
    (hd : 1 ≤ φ.natDegree) (C : Circ (List ℚ)) (hC : C.Shape) (hcl : CoordsLen φ.natDegree C)
    (p : CPrep) (hp : cSel φ.natDegree (redOf φ) (exactInput C) = .inr p) :
    ∃ (N : List ℤ) (D : ℕ), 1 ≤ D ∧ N.length = φ.natDegree ∧
      ofFrac φ N D = amp (C.map (ofCoords φ)) ∧
      cPost φ.natDegree (redOf φ)
          (p, (((cirTS c1 cp).valF ((cirTS c1 cp).height (p, segRoot x0 cp (cWord p)))
            (p, segRoot x0 cp (cWord p)) : ZMod (cMod p)).val)) = exactOutput N D := by
  have hparse : cParse φ.natDegree (exactInput C) = toParsed C :=
    cParse_exactInput φ.natDegree hd C hC hcl
  -- the `.inr` branch of the selector
  have hI : idleOK (toParsed C) = true ∧ actQ (toParsed C) ≠ [] := by
    by_cases h1 : idleOK (toParsed C) = true
    · by_cases h2 : actQ (toParsed C) = []
      · exfalso
        simp [cSel, hparse, h1, h2] at hp
      · exact ⟨h1, h2⟩
    · exfalso
      simp [cSel, hparse, h1] at hp
  obtain ⟨p', hsel', hsd, -, -, -, -, henv⟩ := cSel_inr φ hφ hd C hC hcl hI.1 hI.2
  rw [hp] at hsel'
  cases hsel'
  set S := cShape (toParsed C) with hS_def
  have hredS : S.Reduced := by
    have hSC : S = cShape (C.map (ofCoords φ)) := by
      rw [hS_def, toParsed, cShape_map, cShape_map]
    rw [hSC]
    refine cShape_reduced (C.map (ofCoords φ)) (SelSem_shape_map _ C hC) ?_
    rw [Z2_actQ_map]
    rw [← Z2_actQ_map (fun l : List ℚ => l.map fun q => (q.num, q.den)) C]
    exact hI.2
  -- the root
  have hroot : segRoot x0 cp (cWord p) = topS x0 cp (sdata S) := by
    unfold segRoot cWord
    rw [hsd, ← RingCSP.Value.shapeNats_sdNats, decodeShape_enc]
  rw [hroot]
  set n0 := topS x0 cp (sdata S) with hn0
  set U := uTreeS c1 cp with hU
  have hh : (cirTS c1 cp).height (p, n0) = U.height n0 := rfl
  rw [hh]
  have hv := toTS_valF (R := ZMod (cMod p)) U cLf p n0
    (fun n _ => uTreeS_heightOK c1 cp n) (U.height n0) n0 .refl le_rfl
  have hv' : ((cirTS c1 cp).valF (U.height n0) (p, n0) : ZMod (cMod p)) =
      U.valU (fun o => ((cLf p o : ℤ) : ZMod (cMod p))) (U.height n0) n0 := hv
  rw [hv']
  have henv' : (fun o => (((cLf p o : ℤ)) : ZMod (cMod p))) = cEnv p := by
    funext o
    exact Int.cast_natCast (R := ZMod (cMod p)) _
  rw [henv']
  set f : Fns S (ZMod (2 ^ p.N)) := fun c y =>
    kronHom p.K p.N (polyOf (cValZ φ.natDegree (toParsed C) c.val (asgOf (toParsed C) c y)))
    with hf
  have hcong := valU_congr_reach U (cEnv p) (envS S f) n0
    (fun n hn hk => by
      have hq : QueryOK S (U.ev n) := queryOKS_of_reach c1 cp x0 S hredS n hn hk
      obtain ⟨h, hF⟩ := hq
      have hy := RingCSP.Value.ysOf_assignOf S (U.ev n) ⟨h, hF⟩
      unfold envS
      simp only [h, ↓reduceDIte]
      rw [hf]
      dsimp only
      rw [← henv ⟨(U.ev n).1, h⟩ (assignOf S ⟨(U.ev n).1, h⟩ (U.ev n).2), hy])
    (fun n _ => uTreeS_heightOK c1 cp n)
    (U.height n0) n0 .refl
  have htop := valS_top (R := ZMod (2 ^ p.N)) c1 cp x0 hc1 S hredS f
  have hlast : U.valU (cEnv p) (U.height n0) n0 =
      kronHom p.K p.N (cPartZ φ.natDegree (toParsed C)) := by
    rw [hcong, htop]
    unfold cPartZ
    rw [partitionFn_map]
  set Z := (U.valU (cEnv p) (U.height n0) n0 : ZMod (2 ^ p.N)).val with hZ_def
  have hZlt : Z < 2 ^ p.N := ZMod.val_lt _
  have hZv : ((Z : ℕ) : ZMod (2 ^ p.N)) = kronHom p.K p.N (cPartZ φ.natDegree (toParsed C)) := by
    rw [hZ_def, ZMod.natCast_zmod_val, hlast]
  exact cPost_eq φ hφ hd C hC hcl p Z hp hZlt hZv

end RingCSP.Space4
