module

public import RingCSP.ContSp.ETransfer
public import RingCSP.UnifSeg.SNCorrect
public import RingCSP.UnifSeg.SNReach
public import RingCSP.Cont.EGen
public import RingCSP.Cont.EKron
public import RingCSP.Cont.EShape
public import RingCSP.Cont.EReduce

@[expose] public section

namespace RingCSP.ContSp

open RingCSPSpec RingCSPSpecUniform RingCSP.Alg RingCSP.Unif RingCSP.UnifSeg RingCSP.Cont RingCSP.Value
  Groundwork

private theorem E3_Dpairs (acc : List (List Bool)) (cur bs : List Bool) :
    (bs.flatMap fun b => [true, b]).foldl RingCSP.Group3.decStep (acc, cur, false) = (acc, cur ++ bs, false) := by
  induction bs generalizing cur with
  | nil => simp
  | cons b bs ih =>
    rw [List.flatMap_cons, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, RingCSP.Group3.decStep, ite_true, Bool.false_eq_true, ite_false]
    rw [ih]; simp

private theorem E3_DencNat (acc : List (List Bool)) (k : ℕ) :
    (encNat k).foldl RingCSP.Group3.decStep (acc, [], false) = (acc ++ [Nat.bits k], [], false) := by
  rw [encNat, List.foldl_append, E3_Dpairs]
  simp [RingCSP.Group3.decStep]

private theorem E3_DencNats (acc : List (List Bool)) (l : List ℕ) :
    (encNats l).foldl RingCSP.Group3.decStep (acc, [], false) = (acc ++ l.map Nat.bits, [], false) := by
  induction l generalizing acc with
  | nil => simp [encNats]
  | cons k l ih =>
    have : encNats (k :: l) = encNat k ++ encNats l := by simp [encNats]
    rw [this, List.foldl_append, E3_DencNat, ih]
    simp

/-- (copied from `Group3/Decode.lean`) The decoder inverts `encNats`. -/
private theorem E3_decNats_encNats (l : List ℕ) : RingCSP.Group3.decNats (encNats l) = l := by
  rw [RingCSP.Group3.decNats, E3_DencNats]
  simp only [List.nil_append, List.map_map]
  conv_rhs => rw [← List.map_id l]
  apply List.map_congr_left
  intro k _
  exact PolyT.bval_bits k

private theorem E3_inner (acc : List (List ℕ)) :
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

private theorem E3_outer :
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
      rw [this, E3_inner, ih]
      simp

private theorem E3_parseScopes (ls : List (List ℕ)) :
    parseScopes (ls.map fun l => l.length :: l).flatten = ls := by
  simp [parseScopes, E3_outer]

/-- (copied from `Unif/SParse.lean`) The parser inverts `shapeNats`. -/
private theorem E3_parseShape_shapeNats (S : Shape) : parseShape (shapeNats S) = sdata S := by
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
      = S.n from rfl, hd, E3_parseScopes]
  simp

/-- (copied from `Unif/SParse.lean`) The bit decoder inverts the description. -/
private theorem E3_decodeShape_enc (S : Shape) : decodeShape (encNats (shapeNats S)) = sdata S := by
  rw [decodeShape, E3_decNats_encNats, E3_parseShape_shapeNats]

/-- The fields of the prepared data (copied from `Cont/ERuns.lean`). -/
private theorem E3_fields (ev : List ℕ → ℕ → List ℕ → Option ℕ) (b : BCsp) (p : EPrep)
    (h : eSel ev b = .inr p) :
    p.sd = redSD b ∧ p.K = KV (redSD b) ∧ p.N = KV (redSD b) * (b.D - p.a0 + 1) ∧
      p.D = b.D ∧ p.F = freeF b ∧ p.a0 ≤ b.D := by
  obtain ⟨-, hDa, -, hpeq⟩ := eSel_inr_data ev b p h
  generalize hA : p.a0 = a at hDa hpeq ⊢
  subst hpeq
  refine ⟨rfl, min_self _, ?_, rfl, rfl, ?_⟩
  · refine min_eq_left (Nat.mul_le_mul_left _ ?_)
    show b.D - a + 1 ≤ b.D + 1
    omega
  · rw [← hA] at hDa
    exact hDa

/-- The extraction gives the generating polynomial (copied from `Cont/ERuns.lean`). -/
private theorem E3_post (ev : List ℕ → ℕ → List ℕ → Option ℕ) (b : BCsp) (hb : b.WF)
    (p : EPrep) (h : eSel ev b = .inr p) (E : ℕ) (hE : ∀ e, E ≤ e → redCoef ev p e = 0)
    (Z : ℕ) (hZ : Z % 2 ^ p.N = (∑ e ∈ Finset.range E, redCoef ev p e * 2 ^ (p.K * e)) % 2 ^ p.N) :
    ePost (p, Z) = gf ev b := by
  obtain ⟨hsd, hK, hN, hD, hF, hDa⟩ := E3_fields ev b p h
  have hv := eSel_valid ev b hb p h
  have hKv : p.K = KV p.sd := by rw [hsd]; exact hK
  have hNv : p.N = p.K * (b.D - p.a0 + 1) := by rw [hN, hK]
  have hZ' : Z % 2 ^ (p.K * (b.D - p.a0 + 1)) =
      (∑ e ∈ Finset.range E, redCoef ev p e * 2 ^ (p.K * e)) % 2 ^ (p.K * (b.D - p.a0 + 1)) := by
    rw [← hNv]; exact hZ
  have hdig := digitsK_eq p.K (b.D - p.a0) E (redCoef ev p)
    (fun e _ => redCoef_lt ev p hv hKv e) hE Z hZ'
  unfold ePost
  rw [hD, hdig]
  unfold gf
  apply List.map_congr_left
  intro e he
  rw [List.mem_range] at he
  rw [gfCoef_red ev b hb p h e]
  dsimp only
  split_ifs with hle
  · rw [hF]
    congr 1
    have hlt : e - p.a0 < b.D - p.a0 + 1 := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hlt]
    simp
  · rfl

/-- The shape word of the prepared data decodes to the reduced shape. -/
theorem eWord_decode (ev : List ℕ → ℕ → List ℕ → Option ℕ) (b : BCsp) (hb : b.WF) (p : EPrep)
    (hp : eSel ev b = .inr p) : decodeShape (eWord p) = sdata (redShape p) := by
  obtain ⟨-, hsdata⟩ := redShape_reduced ev b hb p hp
  have hw : eWord p = encNats (shapeNats (redShape p)) := by
    rw [shapeNats_sdNats, hsdata]
    rfl
  rw [hw, E3_decodeShape_enc]

/-- **E3.** The value of the segment tree, read off by `ePost`, is the generating polynomial. -/
theorem engSegCore_value (c1 : ℕ) (hc1 : C1OK c1) (cp x0 : ℕ)
    (ev : List ℕ → ℕ → List ℕ → Option ℕ) (b : BCsp) (hb : b.WF) (p : EPrep)
    (hp : eSel ev b = .inr p) :
    ePost (p, (((toTS (uTreeS c1 cp) (eLf ev)).valF
        ((toTS (uTreeS c1 cp) (eLf ev)).height (p, segRoot x0 cp (eWord p)))
        (p, segRoot x0 cp (eWord p)) : ZMod (eMod p)).val)) = gf ev b := by
  obtain ⟨hred, -⟩ := redShape_reduced ev b hb p hp
  have hroot : segRoot x0 cp (eWord p) = topS x0 cp (sdata (redShape p)) := by
    unfold segRoot
    rw [eWord_decode ev b hb p hp]
  rw [hroot]
  set n0 := topS x0 cp (sdata (redShape p)) with hn0
  set U := uTreeS c1 cp with hU
  have hh : (toTS U (eLf ev)).height (p, n0) = U.height n0 := rfl
  rw [hh]
  have hv := toTS_valF (R := ZMod (eMod p)) U (eLf ev) p n0
    (fun n _ => uTreeS_heightOK c1 cp n) (U.height n0) n0 .refl le_rfl
  rw [hv]
  have henv : (fun o => (((eLf ev p o : ℤ)) : ZMod (eMod p))) = eEnv ev p := by
    funext o
    exact Int.cast_natCast (R := ZMod (eMod p)) _
  rw [henv]
  have hcong := valU_congr_reach U (eEnv ev p)
    (envS (redShape p) (fun c y => optPow (R := ZMod (2 ^ p.N)) p.K (redF ev p c y))) n0
    (fun n hn hk => eEnv_envS ev p _ (queryOKS_of_reach c1 cp x0 (redShape p) hred n hn hk))
    (fun n _ => uTreeS_heightOK c1 cp n)
    (U.height n0) n0 .refl
  obtain ⟨E, hE, hsum⟩ := redCoef_sum ev p
  have htop := valS_top (R := ZMod (2 ^ p.N)) c1 cp x0 hc1 (redShape p) hred
    (fun c y => optPow (R := ZMod (2 ^ p.N)) p.K (redF ev p c y))
  rw [hsum (ZMod (2 ^ p.N)) p.K] at htop
  have hval : (U.valU (eEnv ev p) (U.height n0) n0).val =
      (∑ e ∈ Finset.range E, redCoef ev p e * 2 ^ (p.K * e)) % 2 ^ p.N := by
    rw [hcong, htop, ZMod.val_natCast]
  apply E3_post ev b hb p hp E hE
  change (U.valU (eEnv ev p) (U.height n0) n0).val % 2 ^ p.N = _
  rw [hval, Nat.mod_mod]

end RingCSP.ContSp
