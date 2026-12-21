module

public import RingCSP.Unif.UPDefs
public import RingCSP.Alg.PolyTProto
public import RingCSP.Alg.PolyTFrame
public import ToTuring.Lib.Unary
public import ToTuring.Lib.Int

@[expose] public section

namespace RingCSP.Unif

open RingCSPSpec RingCSPSpecUniform RingCSP.Rcsp RingCSP.Alg Groundwork

namespace UPAmpPolyT

open Groundwork.PolyT

private theorem UPAmpPolyT_rep : PolyT fun t : PTab => t.rep :=
  PolyT.of_wd (id' (α := PTabRep)) (fun t : PTab => t.rep) (fun _ => rfl) (fun _ => rfl)

variable {α : Type} [Enc α]

private theorem UPAmpPolyT_rects {g : α → ℕ} (hg : Unary g) : PolyT fun x => rects (g x) := by
  unfold rects
  have hp : PolyT fun q : α × (ℕ × ℕ) => pairs (g q.1) :=
    PolyTProto.pairs_polyT (hg.comp (by fun_prop))
  exact flatMap (f := fun x p => (pairs (g x)).map fun p' => (p, p'))
    (map (f := fun (q : α × (ℕ × ℕ)) p' => (q.2, p')) (by fun_prop) hp) (PolyTProto.pairs_polyT hg)

private theorem UPAmpPolyT_nRect {g : α → ℕ} (hg : Unary g) : Unary fun x => nRect (g x) :=
  Unary.of_length (UPAmpPolyT_rects hg)

private theorem UPAmpPolyT_tbl {T : α → List (List ℕ)} {a b : α → ℕ} (hT : PolyT T) (ha : PolyT a)
    (hb : PolyT b) : PolyT fun x => tbl (T x) (a x) (b x) := by
  unfold tbl; fun_prop

private theorem UPAmpPolyT_dcN {T : α → List (List ℕ)} {a b : α → ℕ} (hT : PolyT T) (ha : PolyT a)
    (hb : PolyT b) : PolyT fun x => dcN (tbl (T x)) (a x) (b x) :=
  UPAmpPolyT_tbl hT (min' ha hb) (max' ha hb)

private theorem UPAmpPolyT_rectAt {g q : α → ℕ} (hg : Unary g) (hq : PolyT q) :
    PolyT fun x => rectAt (g x) (q x) :=
  getD (UPAmpPolyT_rects hg) hq (const _)

private theorem UPAmpPolyT_cornerN_eq (g q k : ℕ) : cornerN g q k =
    if k = 0 then cellN g (rectAt g q).1.1 (rectAt g q).2.1
    else if k = 1 then cellN g (rectAt g q).1.1 (rectAt g q).2.2
    else if k = 2 then cellN g (rectAt g q).1.2 (rectAt g q).2.1
    else cellN g (rectAt g q).1.2 (rectAt g q).2.2 := by
  rcases k with _ | _ | _ | k <;> rfl

private theorem UPAmpPolyT_cornerN {g q k : α → ℕ} (hg : Unary g) (hq : PolyT q) (hk : PolyT k) :
    PolyT fun x => cornerN (g x) (q x) (k x) := by
  have hr := UPAmpPolyT_rectAt hg hq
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
  exact h.congr fun x => (UPAmpPolyT_cornerN_eq _ _ _).symm

private theorem UPAmpPolyT_d1N {g q : α → ℕ} {T : α → List (List ℕ)} (hg : Unary g) (hT : PolyT T)
    (hq : PolyT q) : PolyT fun x => d1N (g x) (tbl (T x)) (q x) :=
  UPAmpPolyT_dcN hT (UPAmpPolyT_cornerN hg hq (const 0)) (UPAmpPolyT_cornerN hg hq (const 3))

private theorem UPAmpPolyT_d2N {g q : α → ℕ} {T : α → List (List ℕ)} (hg : Unary g) (hT : PolyT T)
    (hq : PolyT q) : PolyT fun x => d2N (g x) (tbl (T x)) (q x) :=
  UPAmpPolyT_dcN hT (UPAmpPolyT_cornerN hg hq (const 1)) (UPAmpPolyT_cornerN hg hq (const 2))

/-! #### Table readers -/

variable {tab : α → PTab}

private theorem UPAmpPolyT_trep (ht : PolyT tab) : PolyT fun x => (tab x).rep :=
  UPAmpPolyT_rep.comp ht

private theorem UPAmpPolyT_lam (ht : PolyT tab) : Unary fun x => (tab x).lam :=
  (Unary.of_length (fst (UPAmpPolyT_trep ht))).congr fun x => by simp [PTab.rep, unaryU]

private theorem UPAmpPolyT_N (ht : PolyT tab) : PolyT fun x => (tab x).N :=
  fst (snd (UPAmpPolyT_trep ht))

private theorem UPAmpPolyT_cr (ht : PolyT tab) : PolyT fun x => (tab x).cr :=
  fst (snd (snd (UPAmpPolyT_trep ht)))

private theorem UPAmpPolyT_cc (ht : PolyT tab) : PolyT fun x => (tab x).cc :=
  fst (snd (snd (snd (UPAmpPolyT_trep ht))))

private theorem UPAmpPolyT_A (ht : PolyT tab) : PolyT fun x => (tab x).A :=
  fst (snd (snd (snd (snd (UPAmpPolyT_trep ht)))))

private theorem UPAmpPolyT_fr (ht : PolyT tab) : PolyT fun x => (tab x).fr :=
  fst (snd (snd (snd (snd (snd (UPAmpPolyT_trep ht))))))

private theorem UPAmpPolyT_hr (ht : PolyT tab) : PolyT fun x => (tab x).hr :=
  fst (snd (snd (snd (snd (snd (snd (UPAmpPolyT_trep ht)))))))

private theorem UPAmpPolyT_fc (ht : PolyT tab) : PolyT fun x => (tab x).fc :=
  fst (snd (snd (snd (snd (snd (snd (snd (UPAmpPolyT_trep ht))))))))

private theorem UPAmpPolyT_hc (ht : PolyT tab) : PolyT fun x => (tab x).hc :=
  snd (snd (snd (snd (snd (snd (snd (snd (UPAmpPolyT_trep ht))))))))

private theorem UPAmpPolyT_crf {θ : α → ℕ} (ht : PolyT tab) (hθ : PolyT θ) :
    PolyT fun x => (tab x).crf (θ x) :=
  getD (UPAmpPolyT_cr ht) hθ (const 0)

private theorem UPAmpPolyT_ccf {θ : α → ℕ} (ht : PolyT tab) (hθ : PolyT θ) :
    PolyT fun x => (tab x).ccf (θ x) :=
  getD (UPAmpPolyT_cc ht) hθ (const 0)

private theorem UPAmpPolyT_pow2 (ht : PolyT tab) : PolyT fun x => 2 ^ (tab x).lam :=
  two_pow (UPAmpPolyT_lam ht)

/-- Reading `l` at `m · 2^c + ℓ`: the exponent may be cut at `Nat.size l.length`. -/
private theorem UPAmpPolyT_getD_min {β : Type} (l : List β) (d : β) (m c ℓ : ℕ) :
    l.getD (m * 2 ^ c + ℓ) d = l.getD (m * 2 ^ min c (Nat.size l.length) + ℓ) d := by
  rcases le_total c (Nat.size l.length) with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h]
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm; simp
    · have h1 : l.length < 2 ^ Nat.size l.length := Nat.lt_size_self _
      have h2 : 2 ^ Nat.size l.length ≤ 2 ^ c := Nat.pow_le_pow_right (by omega) h
      have h3 : 2 ^ Nat.size l.length ≤ m * 2 ^ Nat.size l.length := Nat.le_mul_of_pos_left _ hm
      have h4 : 2 ^ c ≤ m * 2 ^ c := Nat.le_mul_of_pos_left _ hm
      rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]

private theorem UPAmpPolyT_facf {l : α → List (List ℤ)} {c : α → ℕ → ℕ} {θ a b ℓ : α → ℕ}
    (ht : PolyT tab) (hl : PolyT l) (hc : PolyT fun x => c x (θ x)) (hθ : PolyT θ)
    (ha : PolyT a) (hb : PolyT b) (hℓ : PolyT ℓ) :
    PolyT fun x => (tab x).facf (l x) (c x) (θ x) (a x) (b x) (ℓ x) := by
  have hp := UPAmpPolyT_pow2 ht
  have hL : PolyT fun x => (l x).getD (θ x) [] := getD hl hθ (const _)
  have hu : Unary fun x => min (c x (θ x)) (Nat.size ((l x).getD (θ x) []).length) := by
    refine Unary.of_le (Unary.of_length hL) (min' hc (size' (length hL))) fun x => ?_
    exact (min_le_right _ _).trans (Nat.size_le.2 Nat.lt_two_pow_self)
  have hidx : PolyT fun x => (a x * 2 ^ (tab x).lam + b x) *
      2 ^ min (c x (θ x)) (Nat.size ((l x).getD (θ x) []).length) + ℓ x :=
    add (mul (add (mul ha hp) hb) (two_pow hu)) hℓ
  have h : PolyT fun x =>
      if a x < 2 ^ (tab x).lam ∧ b x < 2 ^ (tab x).lam ∧ Nat.size (ℓ x) ≤ c x (θ x) then
        ((l x).getD (θ x) []).getD ((a x * 2 ^ (tab x).lam + b x) *
          2 ^ min (c x (θ x)) (Nat.size ((l x).getD (θ x) []).length) + ℓ x) 0
      else 0 :=
    ite' (decide_and (decide_lt ha hp) (decide_and (decide_lt hb hp) (decide_le (size' hℓ) hc)))
      (getD hL hidx (const 0)) (const 0)
  refine h.congr fun x => ?_
  unfold PTab.facf
  rw [← UPAmpPolyT_getD_min]
  simp only [Nat.size_le]

private theorem UPAmpPolyT_Af {θ x' y u v : α → ℕ} (ht : PolyT tab) (hθ : PolyT θ) (hx : PolyT x')
    (hy : PolyT y) (hu : PolyT u) (hv : PolyT v) :
    PolyT fun x => (tab x).Af (θ x) (x' x) (y x) (u x) (v x) := by
  have hp := UPAmpPolyT_pow2 ht
  unfold PTab.Af
  exact ite' (decide_and (decide_lt hx hp) (decide_and (decide_lt hy hp)
      (decide_and (decide_lt hu hp) (decide_lt hv hp))))
    (getD (getD (UPAmpPolyT_A ht) hθ (const _))
      (add (mul (add (mul (add (mul hx hp) hy) hp) hu) hp) hv) (const 0)) (const 0)

/-! #### The amplification functions -/

private theorem UPAmpPolyT_rep_N {g : α → ℕ} (ht : PolyT tab) (hg : Unary g) :
    PolyT fun x => List.replicate (nRect (g x)) (tab x).N := by
  have h : PolyT fun x => (List.replicate (nRect (g x)) ()).map fun _ => (tab x).N :=
    map (f := fun x (_ : Unit) => (tab x).N) ((UPAmpPolyT_N ht).comp (by fun_prop))
      (UPAmpPolyT_nRect hg)
  exact h.congr fun x => by simp

private theorem UPAmpPolyT_iota {g s q : α → ℕ} (ht : PolyT tab) (hg : Unary g) (hs : PolyT s)
    (hq : PolyT q) : PolyT fun x => iotaU (tab x) (g x) (s x) (q x) :=
  (PolyTProto.mrDigit_polyT.comp (g := fun x => (List.replicate (nRect (g x)) (tab x).N, s x, q x))
    (prodMk (UPAmpPolyT_rep_N ht hg) (prodMk hs hq))).congr fun _ => rfl

private theorem UPAmpPolyT_oU {g s : α → ℕ} (ht : PolyT tab) (hg : Unary g) (hs : PolyT s) :
    PolyT fun x => oU (tab x) (g x) (s x) := by
  have ht' : PolyT fun p : α × ℕ => tab p.1 := ht.comp (by fun_prop)
  have hi : PolyT fun p : α × ℕ => iotaU (tab p.1) (g p.1) (s p.1) p.2 :=
    UPAmpPolyT_iota ht' (hg.comp (by fun_prop)) (hs.comp (by fun_prop)) (by fun_prop)
  unfold oU
  exact decide_le (sum (map (UPAmpPolyT_crf ht' hi) (range (UPAmpPolyT_nRect hg))))
    (sum (map (UPAmpPolyT_ccf ht' hi) (range (UPAmpPolyT_nRect hg))))

private theorem UPAmpPolyT_cU {g s q : α → ℕ} (ht : PolyT tab) (hg : Unary g) (hs : PolyT s)
    (hq : PolyT q) : PolyT fun x => cU (tab x) (g x) (s x) (q x) := by
  unfold cU
  exact ite' (decide_eq_true (UPAmpPolyT_oU ht hg hs))
    (UPAmpPolyT_crf ht (UPAmpPolyT_iota ht hg hs hq)) (UPAmpPolyT_ccf ht (UPAmpPolyT_iota ht hg hs hq))

end UPAmpPolyT

open UPAmpPolyT Groundwork.PolyT

theorem polyT_iotaU :
    PolyT fun p : PTab × List Unit × ℕ × ℕ => iotaU p.1 p.2.1.length p.2.2.1 p.2.2.2 := by
  exact UPAmpPolyT_iota (by fun_prop) (Unary.of_length (by fun_prop)) (by fun_prop) (by fun_prop)

theorem polyT_oU : PolyT fun p : PTab × List Unit × ℕ => oU p.1 p.2.1.length p.2.2 := by
  exact UPAmpPolyT_oU (by fun_prop) (Unary.of_length (by fun_prop)) (by fun_prop)

private theorem UPAmpPolyT_rU' {α : Type} [Enc α] {T : α → List (List ℕ)} {tab : α → PTab}
    {g s q : α → ℕ} (hT : PolyT T) (ht : PolyT tab) (hg : Unary g) (hs : PolyT s) (hq : PolyT q) :
    PolyT fun x => rU (T x) (tab x) (g x) (s x) (q x) := by
  have hc := UPAmpPolyT_cU ht hg hs hq
  have hl := UPAmpPolyT_lam ht
  have hu : Unary fun x => min (cU (tab x) (g x) (s x) (q x)) (2 * (tab x).lam) :=
    Unary.of_le ((hl.add hl).congr fun x => by ring_nf) (min' hc (mul (const 2) hl.poly))
      fun x => min_le_right _ _
  have h : PolyT fun x => if cU (tab x) (g x) (s x) (q x) ≤ 2 * (tab x).lam then
      2 ^ min (cU (tab x) (g x) (s x) (q x)) (2 * (tab x).lam)
      else d1N (g x) (tbl (T x)) (q x) * d2N (g x) (tbl (T x)) (q x) :=
    ite' (decide_le hc (mul (const 2) hl.poly)) (two_pow hu)
      (mul (UPAmpPolyT_d1N hg hT hq) (UPAmpPolyT_d2N hg hT hq))
  refine h.congr fun x => ?_
  unfold rU
  split_ifs with h1
  · rw [min_eq_left h1]
  · rfl

theorem polyT_rU :
    PolyT fun p : List (List ℕ) × PTab × List Unit × ℕ × ℕ =>
      rU p.1 p.2.1 p.2.2.1.length p.2.2.2.1 p.2.2.2.2 := by
  exact UPAmpPolyT_rU' (by fun_prop) (by fun_prop) (Unary.of_length (by fun_prop)) (by fun_prop)
    (by fun_prop)

theorem polyT_LfU :
    PolyT fun p : (List (List ℕ) × PTab × List Unit × ℕ) × ℕ × ℕ × ℕ × ℕ =>
      LfU p.1.1 p.1.2.1 p.1.2.2.1.length p.1.2.2.2 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
  have hT : PolyT fun p : (List (List ℕ) × PTab × List Unit × ℕ) × ℕ × ℕ × ℕ × ℕ => p.1.1 := by
    fun_prop
  have ht : PolyT fun p : (List (List ℕ) × PTab × List Unit × ℕ) × ℕ × ℕ × ℕ × ℕ => p.1.2.1 := by
    fun_prop
  have hg : Unary fun p : (List (List ℕ) × PTab × List Unit × ℕ) × ℕ × ℕ × ℕ × ℕ =>
      p.1.2.2.1.length := Unary.of_length (by fun_prop)
  have hs : PolyT fun p : (List (List ℕ) × PTab × List Unit × ℕ) × ℕ × ℕ × ℕ × ℕ => p.1.2.2.2 := by
    fun_prop
  have hq : PolyT fun p : (List (List ℕ) × PTab × List Unit × ℕ) × ℕ × ℕ × ℕ × ℕ => p.2.1 := by
    fun_prop
  have ha : PolyT fun p : (List (List ℕ) × PTab × List Unit × ℕ) × ℕ × ℕ × ℕ × ℕ => p.2.2.1 := by
    fun_prop
  have hb : PolyT fun p : (List (List ℕ) × PTab × List Unit × ℕ) × ℕ × ℕ × ℕ × ℕ => p.2.2.2.1 := by
    fun_prop
  have hℓ : PolyT fun p : (List (List ℕ) × PTab × List Unit × ℕ) × ℕ × ℕ × ℕ × ℕ => p.2.2.2.2 := by
    fun_prop
  have hi := UPAmpPolyT_iota ht hg hs hq
  have hc := UPAmpPolyT_cU ht hg hs hq
  have hl := (UPAmpPolyT_lam ht).poly
  unfold LfU PTab.frf PTab.fcf
  exact ite' (decide_le hc (mul (const 2) hl))
    (ite' (decide_eq_true (UPAmpPolyT_oU ht hg hs))
      (UPAmpPolyT_facf ht (UPAmpPolyT_fr ht) (UPAmpPolyT_crf ht hi) hi ha hb hℓ)
      (UPAmpPolyT_facf ht (UPAmpPolyT_fc ht) (UPAmpPolyT_ccf ht hi) hi ha hb hℓ))
    (ite' (decide_eq hℓ (add (mul ha (UPAmpPolyT_d2N hg hT hq)) hb)) (const 1) (const 0))

theorem polyT_RfU :
    PolyT fun p : (List (List ℕ) × PTab × List Unit × ℕ) × ℕ × ℕ × ℕ × ℕ =>
      RfU p.1.1 p.1.2.1 p.1.2.2.1.length p.1.2.2.2 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
  have hT : PolyT fun p : (List (List ℕ) × PTab × List Unit × ℕ) × ℕ × ℕ × ℕ × ℕ => p.1.1 := by
    fun_prop
  have ht : PolyT fun p : (List (List ℕ) × PTab × List Unit × ℕ) × ℕ × ℕ × ℕ × ℕ => p.1.2.1 := by
    fun_prop
  have hg : Unary fun p : (List (List ℕ) × PTab × List Unit × ℕ) × ℕ × ℕ × ℕ × ℕ =>
      p.1.2.2.1.length := Unary.of_length (by fun_prop)
  have hs : PolyT fun p : (List (List ℕ) × PTab × List Unit × ℕ) × ℕ × ℕ × ℕ × ℕ => p.1.2.2.2 := by
    fun_prop
  have hq : PolyT fun p : (List (List ℕ) × PTab × List Unit × ℕ) × ℕ × ℕ × ℕ × ℕ => p.2.1 := by
    fun_prop
  have ha : PolyT fun p : (List (List ℕ) × PTab × List Unit × ℕ) × ℕ × ℕ × ℕ × ℕ => p.2.2.1 := by
    fun_prop
  have hb : PolyT fun p : (List (List ℕ) × PTab × List Unit × ℕ) × ℕ × ℕ × ℕ × ℕ => p.2.2.2.1 := by
    fun_prop
  have hℓ : PolyT fun p : (List (List ℕ) × PTab × List Unit × ℕ) × ℕ × ℕ × ℕ × ℕ => p.2.2.2.2 := by
    fun_prop
  have hi := UPAmpPolyT_iota ht hg hs hq
  have hc := UPAmpPolyT_cU ht hg hs hq
  have hl := (UPAmpPolyT_lam ht).poly
  have h1 := UPAmpPolyT_d1N hg hT hq
  have h2 := UPAmpPolyT_d2N hg hT hq
  have hdv := div hℓ h2
  have hmd := mod hℓ h2
  have ho := UPAmpPolyT_oU ht hg hs
  unfold RfU PTab.hrf PTab.hcf
  exact ite' (decide_le hc (mul (const 2) hl))
    (ite' (decide_eq_true ho)
      (UPAmpPolyT_facf ht (UPAmpPolyT_hr ht) (UPAmpPolyT_crf ht hi) hi ha hb hℓ)
      (UPAmpPolyT_facf ht (UPAmpPolyT_hc ht) (UPAmpPolyT_ccf ht hi) hi ha hb hℓ))
    (ite' (decide_lt hℓ (mul h1 h2))
      (ite' (decide_eq_true ho) (UPAmpPolyT_Af ht hi hdv hmd ha hb)
        (UPAmpPolyT_Af ht hi hdv ha hmd hb))
      (const 0))

end RingCSP.Unif
