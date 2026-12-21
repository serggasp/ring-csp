module

public import RingCSP.ContSp.ETransfer
public import RingCSP.ContSp.VCRSDefs
public import RingCSP.UnifSeg.SNCorrect
public import RingCSP.UnifSeg.SNReach
public import RingCSP.Value.CoreValue
public import RingCSP.Value.EnvAgree

@[expose] public section

namespace RingCSP.ContSp

open RingCSPSpec RingCSPSpecUniform RingCSPSpecValue RingCSP.Alg RingCSP.Unif RingCSP.UnifSeg RingCSP.Value Groundwork

private theorem VS1_inner (acc : List (List ℕ)) :
    ∀ (l : List ℕ) (x : ℕ) (vs : List ℕ),
      (x :: l).foldl scStep (acc, some (vs, l.length + 1)) = (acc ++ [vs ++ x :: l], none) := by
  intro l
  induction l with
  | nil => intro x vs; simp [scStep]
  | cons y t ih =>
    intro x vs
    rw [List.foldl_cons]
    have : scStep (acc, some (vs, (y :: t).length + 1)) x = (acc, some (vs ++ [x], t.length + 1)) := by
      simp [scStep]
    rw [this, ih]
    simp

private theorem VS1_outer :
    ∀ (ls : List (List ℕ)) (acc : List (List ℕ)),
      (ls.map fun l => l.length :: l).flatten.foldl scStep (acc, none) = (acc ++ ls, none) := by
  intro ls
  induction ls with
  | nil => intro acc; simp
  | cons l ls ih =>
    intro acc
    rw [List.map_cons, List.flatten_cons, List.foldl_append]
    cases l with
    | nil => simp [scStep, ih]
    | cons x t =>
      rw [List.foldl_cons]
      have : scStep (acc, none) (x :: t).length = (acc, some ([], t.length + 1)) := by
        simp [scStep]
      rw [this, VS1_inner, ih]
      simp

private theorem VS1_parseScopes (ls : List (List ℕ)) :
    parseScopes (ls.map fun l => l.length :: l).flatten = ls := by
  simp [parseScopes, VS1_outer]

/-- The parser inverts `shapeNats` (copy of S01). -/
private theorem VS1_parseShape_shapeNats (S : Shape) : parseShape (shapeNats S) = sdata S := by
  have hsc : (List.ofFn fun c => (scopeList S c).length :: (scopeList S c).map Fin.val) =
      (List.ofFn fun c => (scopeList S c).map Fin.val).map fun l => l.length :: l := by
    simp [List.map_ofFn, Function.comp_def]
  have hd : List.drop (2 + S.n) ([S.n, S.m] ++ (List.ofFn fun x => S.dom x) ++
      ((List.ofFn fun c => (scopeList S c).map Fin.val).map fun l => l.length :: l).flatten) =
      ((List.ofFn fun c => (scopeList S c).map Fin.val).map fun l => l.length :: l).flatten := by
    rw [List.append_assoc, ← List.drop_drop]
    show List.drop S.n ((List.ofFn fun x => S.dom x) ++ _) = _
    exact List.drop_left' (by simp)
  simp only [parseShape, shapeNats, sdata, hsc]
  rw [show ([S.n, S.m] ++ (List.ofFn fun x => S.dom x) ++
      ((List.ofFn fun c => (scopeList S c).map Fin.val).map fun l => l.length :: l).flatten).headD 0
      = S.n from rfl, hd, VS1_parseScopes]
  simp

/-- The bit decoder inverts the description (copy of S01). -/
private theorem VS1_decodeShape_enc (S : Shape) : decodeShape (encNats (shapeNats S)) = sdata S := by
  rw [decodeShape, RingCSP.Group3.decNats_encNats, VS1_parseShape_shapeNats]

/-- **V-S1.** The decision of the streaming core (full pad) is `vAns h I`. -/
theorem vSegCore_value (c1 : ℕ) (hc1 : C1OK c1) (cp x0 h : ℕ) (I : VInst) (hh : 1 ≤ h)
    (hI : I.WellFormed) (p : VPrep) (hp : vPrepT (h, toVT I) = .inr p) :
    RingCSP.ContSp.vDec ((p, List.replicate p.N ()),
      (((RingCSP.ContSp.toTS (uTreeS c1 cp) RingCSP.ContSp.vLf).valF
        ((RingCSP.ContSp.toTS (uTreeS c1 cp) RingCSP.ContSp.vLf).height
          ((p, List.replicate p.N ()), RingCSP.ContSp.segRoot x0 cp (vWord p)))
        ((p, List.replicate p.N ()), RingCSP.ContSp.segRoot x0 cp (vWord p)) :
          ZMod (2 ^ RingCSP.ContSp.vModE (p, List.replicate p.N ()))).val)) = vAns h I := by
  obtain ⟨hk, hR, -, hpe⟩ := vPrepT_inr hp
  have hwf : VWF I.dom (toVT I).2.2 := toVT_wf I hI
  have hdom : (toVT I).2.1 = I.dom := rfl
  rw [hdom] at hk hR hpe
  generalize hκ : kapV h I.dom (toVT I).2.2 = κ at hk hR hpe
  generalize hRdef : remV (h - κ) I.dom (toVT I).2.2 = R at hR hpe
  have hvalid := sdV_valid I.dom (toVT I).2.2 (h - κ) hwf (hRdef ▸ hR)
  rw [hRdef] at hvalid
  have hsd : sdata (vS I.dom R) = sdV I.dom R := sdata_shapeOfSD _ hvalid
  have hred : (vS I.dom R).Reduced := shapeOfSD_reduced _ hvalid
  have hm : (vS I.dom R).m = R.length := rfl
  have hpsd : p.sd = sdata (vS I.dom R) := by rw [hsd, hpe]; rfl
  have hpK : p.K = KV (sdata (vS I.dom R)) := by rw [hsd, hpe]; rfl
  have hph : p.h' = h - κ := by rw [hpe]; rfl
  have hpdom : p.dom = I.dom := by rw [hpe]; rfl
  have hpR : p.R = R := by rw [hpe]; rfl
  have hpN : p.N = p.K * (R.length * (h - κ) + 1) := by rw [hpe]; rfl
  have hcard : Fintype.card (vS I.dom R).FullAssign < 2 ^ p.K := hpK ▸ card_full_lt _
  have hword : segRoot x0 cp (vWord p) = topS x0 cp (sdata (vS I.dom R)) := by
    rw [segRoot, vWord, hpsd, ← shapeNats_sdNats, VS1_decodeShape_enc]
  have hmod : vModE (p, List.replicate p.N ()) = p.N := by
    simp [vModE]
  rw [hword]
  generalize he : (p, List.replicate p.N ()) = e at hmod ⊢
  have hmod' : vModE e = p.N := by rw [hmod]
  have he1 : e.1 = p := by rw [← he]
  rw [hmod']
  set S' := vS I.dom R with hS'
  set U := uTreeS c1 cp
  have hval := toTS_valF (R := ZMod (2 ^ p.N)) U vLf e (topS x0 cp (sdata S'))
    (fun n _ => uTreeS_heightOK c1 cp n) (U.height (topS x0 cp (sdata S')))
    (topS x0 cp (sdata S')) .refl le_rfl
  have hht : (toTS U vLf).height (e, topS x0 cp (sdata S')) = U.height (topS x0 cp (sdata S')) :=
    rfl
  rw [hht, hval]
  have hcong := valU_congr_reach U (fun o => ((vLf e o : ℤ) : ZMod (2 ^ p.N)))
    (envS S' (fun c y => (2 : ZMod (2 ^ p.N)) ^ (p.K * costF S' I.dom R c y)))
    (topS x0 cp (sdata S')) (fun n hn hk => by
      have hq := queryOKS_of_reach c1 cp x0 S' hred n hn hk
      rw [← oracle_envS S' I.dom R p.N p.K _ hq, vLf, hmod', he1, hpdom, hpR]
      push_cast; rfl) (fun n _ => uTreeS_heightOK c1 cp n)
    (U.height (topS x0 cp (sdata S'))) _ .refl
  rw [hcong, valS_top c1 cp x0 hc1 S' hred, partitionFn_pow]
  have hlt : gZ S' p.K (costF S' I.dom R) < 2 ^ p.N := by
    have := gZ_lt S' p.K (h - κ) (costF S' I.dom R) hcard
      (fun c y => by
        have := costF_le S' I.dom (toVT I).2.2 (h - κ) c y
        rwa [hRdef] at this)
    rwa [hm, ← hpN] at this
  rw [ZMod.val_natCast_of_lt hlt, vDec, he1, hph]
  rw [Bool.eq_iff_iff, decide_eq_true_iff, vAns_eq_true, Nat.lt_size, gZ_ge_iff _ _ _ _ hcard,
    hasCost_iff_costR h I hI (hκ ▸ hk), hκ, hRdef]
  have := (transfer_iff I.dom (toVT I).2.2 (h - κ) (h - κ) hwf (hRdef ▸ hR)).symm
  rwa [hRdef] at this

end RingCSP.ContSp
