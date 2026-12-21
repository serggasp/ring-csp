module

public import RingCSP.UnifSeg.SPSegPolyT

@[expose] public section

namespace RingCSP.UnifSeg

open RingCSPSpec RingCSP.Rcsp RingCSP.Alg RingCSP.Unif RingCSPSpecUniform Groundwork Groundwork.PolyT

namespace SPAmpPolyT

variable {α : Type} [Enc α]

private theorem SPAmpPolyT_srep : PolyT fun t : STab => t.rep :=
  PolyT.of_wd (id' (α := STabRep)) (fun t : STab => t.rep) (fun _ => rfl) (fun _ => rfl)

private theorem SPAmpPolyT_rects {g : α → ℕ} (hg : Unary g) : PolyT fun x => rects (g x) := by
  unfold rects
  have hp : PolyT fun q : α × (ℕ × ℕ) => pairs (g q.1) :=
    PolyTProto.pairs_polyT (hg.comp (by fun_prop))
  exact flatMap (f := fun x p => (pairs (g x)).map fun p' => (p, p'))
    (map (f := fun (q : α × (ℕ × ℕ)) p' => (q.2, p')) (by fun_prop) hp) (PolyTProto.pairs_polyT hg)

private theorem SPAmpPolyT_nRect {g : α → ℕ} (hg : Unary g) : Unary fun x => nRect (g x) :=
  Unary.of_length (SPAmpPolyT_rects hg)

private theorem SPAmpPolyT_tbl {T : α → List (List ℕ)} {a b : α → ℕ} (hT : PolyT T) (ha : PolyT a)
    (hb : PolyT b) : PolyT fun x => tbl (T x) (a x) (b x) := by
  unfold tbl; fun_prop

private theorem SPAmpPolyT_dcN {T : α → List (List ℕ)} {a b : α → ℕ} (hT : PolyT T) (ha : PolyT a)
    (hb : PolyT b) : PolyT fun x => dcN (tbl (T x)) (a x) (b x) :=
  SPAmpPolyT_tbl hT (min' ha hb) (max' ha hb)

private theorem SPAmpPolyT_rectAt {g q : α → ℕ} (hg : Unary g) (hq : PolyT q) :
    PolyT fun x => rectAt (g x) (q x) :=
  getD (SPAmpPolyT_rects hg) hq (const _)

private theorem SPAmpPolyT_cornerN_eq (g q k : ℕ) : cornerN g q k =
    if k = 0 then cellN g (rectAt g q).1.1 (rectAt g q).2.1
    else if k = 1 then cellN g (rectAt g q).1.1 (rectAt g q).2.2
    else if k = 2 then cellN g (rectAt g q).1.2 (rectAt g q).2.1
    else cellN g (rectAt g q).1.2 (rectAt g q).2.2 := by
  rcases k with _ | _ | _ | k <;> rfl

private theorem SPAmpPolyT_cornerN {g q k : α → ℕ} (hg : Unary g) (hq : PolyT q) (hk : PolyT k) :
    PolyT fun x => cornerN (g x) (q x) (k x) := by
  have hr := SPAmpPolyT_rectAt hg hq
  have hg' := hg.poly
  have c11 : PolyT fun x => cellN (g x) (rectAt (g x) (q x)).1.1 (rectAt (g x) (q x)).2.1 :=
    add (fst (snd hr)) (mul hg' (fst (fst hr)))
  have c12 : PolyT fun x => cellN (g x) (rectAt (g x) (q x)).1.1 (rectAt (g x) (q x)).2.2 :=
    add (snd (snd hr)) (mul hg' (fst (fst hr)))
  have c21 : PolyT fun x => cellN (g x) (rectAt (g x) (q x)).1.2 (rectAt (g x) (q x)).2.1 :=
    add (fst (snd hr)) (mul hg' (snd (fst hr)))
  have c22 : PolyT fun x => cellN (g x) (rectAt (g x) (q x)).1.2 (rectAt (g x) (q x)).2.2 :=
    add (snd (snd hr)) (mul hg' (snd (fst hr)))
  have h : PolyT fun x => if k x = 0 then cellN (g x) (rectAt (g x) (q x)).1.1 (rectAt (g x) (q x)).2.1
      else if k x = 1 then cellN (g x) (rectAt (g x) (q x)).1.1 (rectAt (g x) (q x)).2.2
      else if k x = 2 then cellN (g x) (rectAt (g x) (q x)).1.2 (rectAt (g x) (q x)).2.1
      else cellN (g x) (rectAt (g x) (q x)).1.2 (rectAt (g x) (q x)).2.2 :=
    ite' (decide_eq hk (const 0)) c11 (ite' (decide_eq hk (const 1)) c12
      (ite' (decide_eq hk (const 2)) c21 c22))
  exact h.congr fun x => (SPAmpPolyT_cornerN_eq _ _ _).symm

private theorem SPAmpPolyT_d1N {g q : α → ℕ} {T : α → List (List ℕ)} (hg : Unary g) (hT : PolyT T)
    (hq : PolyT q) : PolyT fun x => d1N (g x) (tbl (T x)) (q x) :=
  SPAmpPolyT_dcN hT (SPAmpPolyT_cornerN hg hq (const 0)) (SPAmpPolyT_cornerN hg hq (const 3))

private theorem SPAmpPolyT_d2N {g q : α → ℕ} {T : α → List (List ℕ)} (hg : Unary g) (hT : PolyT T)
    (hq : PolyT q) : PolyT fun x => d2N (g x) (tbl (T x)) (q x) :=
  SPAmpPolyT_dcN hT (SPAmpPolyT_cornerN hg hq (const 1)) (SPAmpPolyT_cornerN hg hq (const 2))

variable {st : α → STab}

private theorem SPAmpPolyT_lam (hs : PolyT st) : Unary fun x => (st x).lam :=
  (Unary.of_length (fst (SPAmpPolyT_srep.comp hs))).congr fun x => by simp [STab.rep, unaryU]

private theorem SPAmpPolyT_iota {g s q : α → ℕ} (hst : PolyT st) (hg : Unary g) (hs : PolyT s)
    (hq : PolyT q) : PolyT fun x => iotaS (st x) (g x) (s x) (q x) := by
  have hr : PolyT fun x => List.replicate (nRect (g x)) (st x).NC := by
    have h : PolyT fun x => (List.replicate (nRect (g x)) ()).map fun _ => (st x).NC :=
      map (f := fun x (_ : Unit) => (st x).NC) ((polyT_NC.comp hst).comp (by fun_prop))
        (SPAmpPolyT_nRect hg)
    exact h.congr fun x => by simp
  exact (PolyTProto.mrDigit_polyT.comp (g := fun x => (List.replicate (nRect (g x)) (st x).NC, s x, q x))
    (prodMk hr (prodMk hs hq))).congr fun _ => rfl

private theorem SPAmpPolyT_crS {g s q : α → ℕ} (hst : PolyT st) (hg : Unary g) (hs : PolyT s)
    (hq : PolyT q) : PolyT fun x => crS (st x) (g x) (s x) (q x) :=
  polyT_crC.comp (g := fun x => (st x, iotaS (st x) (g x) (s x) (q x)))
    (prodMk hst (SPAmpPolyT_iota hst hg hs hq))

private theorem SPAmpPolyT_ccS {g s q : α → ℕ} (hst : PolyT st) (hg : Unary g) (hs : PolyT s)
    (hq : PolyT q) : PolyT fun x => ccS (st x) (g x) (s x) (q x) :=
  polyT_ccC.comp (g := fun x => (st x, iotaS (st x) (g x) (s x) (q x)))
    (prodMk hst (SPAmpPolyT_iota hst hg hs hq))

private theorem SPAmpPolyT_oS {g s : α → ℕ} (hst : PolyT st) (hg : Unary g) (hs : PolyT s) :
    PolyT fun x => oS' (st x) (g x) (s x) := by
  have hst' : PolyT fun p : α × ℕ => st p.1 := hst.comp (by fun_prop)
  have hg' : Unary fun p : α × ℕ => g p.1 := hg.comp (by fun_prop)
  have hs' : PolyT fun p : α × ℕ => s p.1 := hs.comp (by fun_prop)
  unfold oS'
  exact decide_le (sum (map (SPAmpPolyT_crS hst' hg' hs' (by fun_prop)) (range (SPAmpPolyT_nRect hg))))
    (sum (map (SPAmpPolyT_ccS hst' hg' hs' (by fun_prop)) (range (SPAmpPolyT_nRect hg))))

private theorem SPAmpPolyT_cS {g s q : α → ℕ} (hst : PolyT st) (hg : Unary g) (hs : PolyT s)
    (hq : PolyT q) : PolyT fun x => cS' (st x) (g x) (s x) (q x) := by
  unfold cS'
  exact ite' (decide_eq_true (SPAmpPolyT_oS hst hg hs)) (SPAmpPolyT_crS hst hg hs hq)
    (SPAmpPolyT_ccS hst hg hs hq)

private theorem SPAmpPolyT_rS {T : α → List (List ℕ)} {g s q : α → ℕ} (hT : PolyT T)
    (hst : PolyT st) (hg : Unary g) (hs : PolyT s) (hq : PolyT q) :
    PolyT fun x => rS' (T x) (st x) (g x) (s x) (q x) := by
  have hc := SPAmpPolyT_cS hst hg hs hq
  have hl := SPAmpPolyT_lam hst
  have hu : Unary fun x => min (cS' (st x) (g x) (s x) (q x)) (2 * (st x).lam) :=
    Unary.of_le ((hl.add hl).congr fun x => by ring_nf) (min' hc (mul (const 2) hl.poly))
      fun x => min_le_right _ _
  have h : PolyT fun x => if cS' (st x) (g x) (s x) (q x) ≤ 2 * (st x).lam then
      2 ^ min (cS' (st x) (g x) (s x) (q x)) (2 * (st x).lam)
      else d1N (g x) (tbl (T x)) (q x) * d2N (g x) (tbl (T x)) (q x) :=
    ite' (decide_le hc (mul (const 2) hl.poly)) (two_pow hu)
      (mul (SPAmpPolyT_d1N hg hT hq) (SPAmpPolyT_d2N hg hT hq))
  refine h.congr fun x => ?_
  unfold rS'
  split_ifs with h1
  · rw [min_eq_left h1]
  · rfl

end SPAmpPolyT

open SPAmpPolyT

/-- **P02.** -/
theorem polyT_iotaS : PolyT fun p : STab × List Unit × ℕ × ℕ => iotaS p.1 p.2.1.length p.2.2.1 p.2.2.2 :=
  SPAmpPolyT_iota (by fun_prop) (Unary.of_length (by fun_prop)) (by fun_prop) (by fun_prop)

theorem polyT_oS' : PolyT fun p : STab × List Unit × ℕ => oS' p.1 p.2.1.length p.2.2 :=
  SPAmpPolyT_oS (by fun_prop) (Unary.of_length (by fun_prop)) (by fun_prop)

theorem polyT_rS' : PolyT fun p : List (List ℕ) × STab × List Unit × ℕ × ℕ =>
    rS' p.1 p.2.1 p.2.2.1.length p.2.2.2.1 p.2.2.2.2 :=
  SPAmpPolyT_rS (by fun_prop) (by fun_prop) (Unary.of_length (by fun_prop)) (by fun_prop)
    (by fun_prop)

theorem polyT_LfS' : PolyT fun p : (List (List ℕ) × STab × List Unit × ℕ) × ℕ × ℕ × ℕ × ℕ =>
    LfS' p.1.1 p.1.2.1 p.1.2.2.1.length p.1.2.2.2 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
  have hT : PolyT fun p : (List (List ℕ) × STab × List Unit × ℕ) × ℕ × ℕ × ℕ × ℕ => p.1.1 := by
    fun_prop
  have ht : PolyT fun p : (List (List ℕ) × STab × List Unit × ℕ) × ℕ × ℕ × ℕ × ℕ => p.1.2.1 := by
    fun_prop
  have hg : Unary fun p : (List (List ℕ) × STab × List Unit × ℕ) × ℕ × ℕ × ℕ × ℕ =>
      p.1.2.2.1.length := Unary.of_length (by fun_prop)
  have hs : PolyT fun p : (List (List ℕ) × STab × List Unit × ℕ) × ℕ × ℕ × ℕ × ℕ => p.1.2.2.2 := by
    fun_prop
  have hq : PolyT fun p : (List (List ℕ) × STab × List Unit × ℕ) × ℕ × ℕ × ℕ × ℕ => p.2.1 := by
    fun_prop
  have ha : PolyT fun p : (List (List ℕ) × STab × List Unit × ℕ) × ℕ × ℕ × ℕ × ℕ => p.2.2.1 := by
    fun_prop
  have hb : PolyT fun p : (List (List ℕ) × STab × List Unit × ℕ) × ℕ × ℕ × ℕ × ℕ => p.2.2.2.1 := by
    fun_prop
  have hℓ : PolyT fun p : (List (List ℕ) × STab × List Unit × ℕ) × ℕ × ℕ × ℕ × ℕ => p.2.2.2.2 := by
    fun_prop
  have hc := SPAmpPolyT_cS ht hg hs hq
  have hl := (SPAmpPolyT_lam ht).poly
  have hi := SPAmpPolyT_iota ht hg hs hq
  have hFr : PolyT fun p : (List (List ℕ) × STab × List Unit × ℕ) × ℕ × ℕ × ℕ × ℕ =>
      p.1.2.1.FrC (iotaS p.1.2.1 p.1.2.2.1.length p.1.2.2.2 p.2.1) p.2.2.1 p.2.2.2.1 p.2.2.2.2 :=
    polyT_FrC.comp (g := fun p : (List (List ℕ) × STab × List Unit × ℕ) × ℕ × ℕ × ℕ × ℕ =>
      (p.1.2.1, iotaS p.1.2.1 p.1.2.2.1.length p.1.2.2.2 p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2))
      (prodMk ht (prodMk hi (prodMk ha (prodMk hb hℓ))))
  have hFc : PolyT fun p : (List (List ℕ) × STab × List Unit × ℕ) × ℕ × ℕ × ℕ × ℕ =>
      p.1.2.1.FcC (iotaS p.1.2.1 p.1.2.2.1.length p.1.2.2.2 p.2.1) p.2.2.1 p.2.2.2.1 p.2.2.2.2 :=
    polyT_FcC.comp (g := fun p : (List (List ℕ) × STab × List Unit × ℕ) × ℕ × ℕ × ℕ × ℕ =>
      (p.1.2.1, iotaS p.1.2.1 p.1.2.2.1.length p.1.2.2.2 p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2))
      (prodMk ht (prodMk hi (prodMk ha (prodMk hb hℓ))))
  have h : PolyT fun p : (List (List ℕ) × STab × List Unit × ℕ) × ℕ × ℕ × ℕ × ℕ =>
      if cS' p.1.2.1 p.1.2.2.1.length p.1.2.2.2 p.2.1 ≤ 2 * p.1.2.1.lam then
        (if oS' p.1.2.1 p.1.2.2.1.length p.1.2.2.2 then
          p.1.2.1.FrC (iotaS p.1.2.1 p.1.2.2.1.length p.1.2.2.2 p.2.1) p.2.2.1 p.2.2.2.1 p.2.2.2.2
        else
          p.1.2.1.FcC (iotaS p.1.2.1 p.1.2.2.1.length p.1.2.2.2 p.2.1) p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      else (if p.2.2.2.2 = p.2.2.1 * d2N p.1.2.2.1.length (tbl p.1.1) p.2.1 + p.2.2.2.1 then
        (1 : ℤ) else 0) :=
    ite' (decide_le hc (mul (const 2) hl))
      (ite' (decide_eq_true (SPAmpPolyT_oS ht hg hs)) hFr hFc)
      (ite' (decide_eq hℓ (add (mul ha (SPAmpPolyT_d2N hg hT hq)) hb)) (const 1) (const 0))
  refine h.congr fun p => ?_
  simp only [LfS']

theorem polyT_RfS' : PolyT fun p : (List (List ℕ) × STab × List Unit × ℕ) × ℕ × ℕ × ℕ × ℕ =>
    RfS' p.1.1 p.1.2.1 p.1.2.2.1.length p.1.2.2.2 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
  have hT : PolyT fun p : (List (List ℕ) × STab × List Unit × ℕ) × ℕ × ℕ × ℕ × ℕ => p.1.1 := by
    fun_prop
  have ht : PolyT fun p : (List (List ℕ) × STab × List Unit × ℕ) × ℕ × ℕ × ℕ × ℕ => p.1.2.1 := by
    fun_prop
  have hg : Unary fun p : (List (List ℕ) × STab × List Unit × ℕ) × ℕ × ℕ × ℕ × ℕ =>
      p.1.2.2.1.length := Unary.of_length (by fun_prop)
  have hs : PolyT fun p : (List (List ℕ) × STab × List Unit × ℕ) × ℕ × ℕ × ℕ × ℕ => p.1.2.2.2 := by
    fun_prop
  have hq : PolyT fun p : (List (List ℕ) × STab × List Unit × ℕ) × ℕ × ℕ × ℕ × ℕ => p.2.1 := by
    fun_prop
  have ha : PolyT fun p : (List (List ℕ) × STab × List Unit × ℕ) × ℕ × ℕ × ℕ × ℕ => p.2.2.1 := by
    fun_prop
  have hb : PolyT fun p : (List (List ℕ) × STab × List Unit × ℕ) × ℕ × ℕ × ℕ × ℕ => p.2.2.2.1 := by
    fun_prop
  have hℓ : PolyT fun p : (List (List ℕ) × STab × List Unit × ℕ) × ℕ × ℕ × ℕ × ℕ => p.2.2.2.2 := by
    fun_prop
  have hi := SPAmpPolyT_iota ht hg hs hq
  have hc := SPAmpPolyT_cS ht hg hs hq
  have hl := (SPAmpPolyT_lam ht).poly
  have h1 := SPAmpPolyT_d1N hg hT hq
  have h2 := SPAmpPolyT_d2N hg hT hq
  have hdv := div hℓ h2
  have hmd := mod hℓ h2
  have ho := SPAmpPolyT_oS ht hg hs
  have hHr : PolyT fun p : (List (List ℕ) × STab × List Unit × ℕ) × ℕ × ℕ × ℕ × ℕ =>
      p.1.2.1.HrC (iotaS p.1.2.1 p.1.2.2.1.length p.1.2.2.2 p.2.1) p.2.2.1 p.2.2.2.1 p.2.2.2.2 :=
    polyT_HrC.comp (g := fun p : (List (List ℕ) × STab × List Unit × ℕ) × ℕ × ℕ × ℕ × ℕ =>
      (p.1.2.1, iotaS p.1.2.1 p.1.2.2.1.length p.1.2.2.2 p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2))
      (prodMk ht (prodMk hi (prodMk ha (prodMk hb hℓ))))
  have hHc : PolyT fun p : (List (List ℕ) × STab × List Unit × ℕ) × ℕ × ℕ × ℕ × ℕ =>
      p.1.2.1.HcC (iotaS p.1.2.1 p.1.2.2.1.length p.1.2.2.2 p.2.1) p.2.2.1 p.2.2.2.1 p.2.2.2.2 :=
    polyT_HcC.comp (g := fun p : (List (List ℕ) × STab × List Unit × ℕ) × ℕ × ℕ × ℕ × ℕ =>
      (p.1.2.1, iotaS p.1.2.1 p.1.2.2.1.length p.1.2.2.2 p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2))
      (prodMk ht (prodMk hi (prodMk ha (prodMk hb hℓ))))
  have hA1 : PolyT fun p : (List (List ℕ) × STab × List Unit × ℕ) × ℕ × ℕ × ℕ × ℕ =>
      p.1.2.1.AC (iotaS p.1.2.1 p.1.2.2.1.length p.1.2.2.2 p.2.1) (p.2.2.2.2 / d2N p.1.2.2.1.length (tbl p.1.1) p.2.1) (p.2.2.2.2 % d2N p.1.2.2.1.length (tbl p.1.1) p.2.1) p.2.2.1 p.2.2.2.1 :=
    polyT_AC.comp (g := fun p : (List (List ℕ) × STab × List Unit × ℕ) × ℕ × ℕ × ℕ × ℕ =>
      (p.1.2.1, iotaS p.1.2.1 p.1.2.2.1.length p.1.2.2.2 p.2.1, p.2.2.2.2 / d2N p.1.2.2.1.length (tbl p.1.1) p.2.1, p.2.2.2.2 % d2N p.1.2.2.1.length (tbl p.1.1) p.2.1, p.2.2.1, p.2.2.2.1))
      (prodMk ht (prodMk hi (prodMk hdv (prodMk hmd (prodMk ha hb)))))
  have hA2 : PolyT fun p : (List (List ℕ) × STab × List Unit × ℕ) × ℕ × ℕ × ℕ × ℕ =>
      p.1.2.1.AC (iotaS p.1.2.1 p.1.2.2.1.length p.1.2.2.2 p.2.1) (p.2.2.2.2 / d2N p.1.2.2.1.length (tbl p.1.1) p.2.1) p.2.2.1 (p.2.2.2.2 % d2N p.1.2.2.1.length (tbl p.1.1) p.2.1) p.2.2.2.1 :=
    polyT_AC.comp (g := fun p : (List (List ℕ) × STab × List Unit × ℕ) × ℕ × ℕ × ℕ × ℕ =>
      (p.1.2.1, iotaS p.1.2.1 p.1.2.2.1.length p.1.2.2.2 p.2.1, p.2.2.2.2 / d2N p.1.2.2.1.length (tbl p.1.1) p.2.1, p.2.2.1, p.2.2.2.2 % d2N p.1.2.2.1.length (tbl p.1.1) p.2.1, p.2.2.2.1))
      (prodMk ht (prodMk hi (prodMk hdv (prodMk ha (prodMk hmd hb)))))
  have h : PolyT fun p : (List (List ℕ) × STab × List Unit × ℕ) × ℕ × ℕ × ℕ × ℕ =>
      if cS' p.1.2.1 p.1.2.2.1.length p.1.2.2.2 p.2.1 ≤ 2 * p.1.2.1.lam then
        (if oS' p.1.2.1 p.1.2.2.1.length p.1.2.2.2 then
          p.1.2.1.HrC (iotaS p.1.2.1 p.1.2.2.1.length p.1.2.2.2 p.2.1) p.2.2.1 p.2.2.2.1 p.2.2.2.2
        else p.1.2.1.HcC (iotaS p.1.2.1 p.1.2.2.1.length p.1.2.2.2 p.2.1) p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      else if p.2.2.2.2 < d1N p.1.2.2.1.length (tbl p.1.1) p.2.1 * d2N p.1.2.2.1.length (tbl p.1.1) p.2.1 then
        (if oS' p.1.2.1 p.1.2.2.1.length p.1.2.2.2 then
          p.1.2.1.AC (iotaS p.1.2.1 p.1.2.2.1.length p.1.2.2.2 p.2.1) (p.2.2.2.2 / d2N p.1.2.2.1.length (tbl p.1.1) p.2.1) (p.2.2.2.2 % d2N p.1.2.2.1.length (tbl p.1.1) p.2.1) p.2.2.1 p.2.2.2.1
        else p.1.2.1.AC (iotaS p.1.2.1 p.1.2.2.1.length p.1.2.2.2 p.2.1) (p.2.2.2.2 / d2N p.1.2.2.1.length (tbl p.1.1) p.2.1) p.2.2.1 (p.2.2.2.2 % d2N p.1.2.2.1.length (tbl p.1.1) p.2.1) p.2.2.2.1)
      else 0 :=
    ite' (decide_le hc (mul (const 2) hl))
      (ite' (decide_eq_true ho) hHr hHc)
      (ite' (decide_lt hℓ (mul h1 h2)) (ite' (decide_eq_true ho) hA1 hA2) (const 0))
  refine h.congr fun p => ?_
  simp only [RfS']

end RingCSP.UnifSeg
