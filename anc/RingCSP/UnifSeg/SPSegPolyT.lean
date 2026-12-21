module

public import RingCSP.UnifSeg.SPDefs
public import RingCSP.Unif.UPAmpPolyT

@[expose] public section

namespace RingCSP.UnifSeg

open RingCSPSpec RingCSP.Rcsp RingCSP.Alg RingCSP.Unif RingCSPSpecUniform Groundwork Groundwork.PolyT

namespace SPSegPolyT

variable {α : Type} [Enc α]

/-! #### Table readers (local copies of `UPAmpPolyT`) -/

private theorem SPSegPolyT_prep : PolyT fun t : PTab => t.rep :=
  PolyT.of_wd (id' (α := PTabRep)) (fun t : PTab => t.rep) (fun _ => rfl) (fun _ => rfl)

private theorem SPSegPolyT_srep : PolyT fun t : STab => t.rep :=
  PolyT.of_wd (id' (α := STabRep)) (fun t : STab => t.rep) (fun _ => rfl) (fun _ => rfl)

variable {tab : α → PTab}

private theorem SPSegPolyT_trep (ht : PolyT tab) : PolyT fun x => (tab x).rep :=
  SPSegPolyT_prep.comp ht

private theorem SPSegPolyT_plam (ht : PolyT tab) : Unary fun x => (tab x).lam :=
  (Unary.of_length (fst (SPSegPolyT_trep ht))).congr fun x => by simp [PTab.rep, unaryU]

private theorem SPSegPolyT_pN (ht : PolyT tab) : PolyT fun x => (tab x).N :=
  fst (snd (SPSegPolyT_trep ht))

private theorem SPSegPolyT_cr (ht : PolyT tab) : PolyT fun x => (tab x).cr :=
  fst (snd (snd (SPSegPolyT_trep ht)))

private theorem SPSegPolyT_cc (ht : PolyT tab) : PolyT fun x => (tab x).cc :=
  fst (snd (snd (snd (SPSegPolyT_trep ht))))

private theorem SPSegPolyT_A (ht : PolyT tab) : PolyT fun x => (tab x).A :=
  fst (snd (snd (snd (snd (SPSegPolyT_trep ht)))))

private theorem SPSegPolyT_fr (ht : PolyT tab) : PolyT fun x => (tab x).fr :=
  fst (snd (snd (snd (snd (snd (SPSegPolyT_trep ht))))))

private theorem SPSegPolyT_hr (ht : PolyT tab) : PolyT fun x => (tab x).hr :=
  fst (snd (snd (snd (snd (snd (snd (SPSegPolyT_trep ht)))))))

private theorem SPSegPolyT_fc (ht : PolyT tab) : PolyT fun x => (tab x).fc :=
  fst (snd (snd (snd (snd (snd (snd (snd (SPSegPolyT_trep ht))))))))

private theorem SPSegPolyT_hc (ht : PolyT tab) : PolyT fun x => (tab x).hc :=
  snd (snd (snd (snd (snd (snd (snd (snd (SPSegPolyT_trep ht))))))))

private theorem SPSegPolyT_crf {θ : α → ℕ} (ht : PolyT tab) (hθ : PolyT θ) :
    PolyT fun x => (tab x).crf (θ x) :=
  getD (SPSegPolyT_cr ht) hθ (const 0)

private theorem SPSegPolyT_ccf {θ : α → ℕ} (ht : PolyT tab) (hθ : PolyT θ) :
    PolyT fun x => (tab x).ccf (θ x) :=
  getD (SPSegPolyT_cc ht) hθ (const 0)

private theorem SPSegPolyT_pow2 (ht : PolyT tab) : PolyT fun x => 2 ^ (tab x).lam :=
  two_pow (SPSegPolyT_plam ht)

private theorem SPSegPolyT_getD_min {β : Type} (l : List β) (d : β) (m c ℓ : ℕ) :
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

private theorem SPSegPolyT_facf {l : α → List (List ℤ)} {c : α → ℕ → ℕ} {θ a b ℓ : α → ℕ}
    (ht : PolyT tab) (hl : PolyT l) (hc : PolyT fun x => c x (θ x)) (hθ : PolyT θ)
    (ha : PolyT a) (hb : PolyT b) (hℓ : PolyT ℓ) :
    PolyT fun x => (tab x).facf (l x) (c x) (θ x) (a x) (b x) (ℓ x) := by
  have hp := SPSegPolyT_pow2 ht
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
  rw [← SPSegPolyT_getD_min]
  simp only [Nat.size_le]

private theorem SPSegPolyT_Af {θ x' y u v : α → ℕ} (ht : PolyT tab) (hθ : PolyT θ) (hx : PolyT x')
    (hy : PolyT y) (hu : PolyT u) (hv : PolyT v) :
    PolyT fun x => (tab x).Af (θ x) (x' x) (y x) (u x) (v x) := by
  have hp := SPSegPolyT_pow2 ht
  unfold PTab.Af
  exact ite' (decide_and (decide_lt hx hp) (decide_and (decide_lt hy hp)
      (decide_and (decide_lt hu hp) (decide_lt hv hp))))
    (getD (getD (SPSegPolyT_A ht) hθ (const _))
      (add (mul (add (mul (add (mul hx hp) hy) hp) hu) hp) hv) (const 0)) (const 0)

/-! #### Guarded readers, as functions of tuples -/

private theorem SPSegPolyT_gA :
    PolyT fun p : PTab × ℕ × ℕ × ℕ × ℕ × ℕ =>
      gA p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 := by
  have ht : PolyT fun p : PTab × ℕ × ℕ × ℕ × ℕ × ℕ => p.1 := by fun_prop
  unfold gA
  exact ite' (decide_lt (by fun_prop) (SPSegPolyT_pN ht))
    (SPSegPolyT_Af ht (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop))
    (const 0)

private theorem SPSegPolyT_gCr : PolyT fun p : PTab × ℕ => gCr p.1 p.2 := by
  have ht : PolyT fun p : PTab × ℕ => p.1 := by fun_prop
  unfold gCr
  exact ite' (decide_lt (by fun_prop) (SPSegPolyT_pN ht)) (SPSegPolyT_crf ht (by fun_prop))
    (const 0)

private theorem SPSegPolyT_gCc : PolyT fun p : PTab × ℕ => gCc p.1 p.2 := by
  have ht : PolyT fun p : PTab × ℕ => p.1 := by fun_prop
  unfold gCc
  exact ite' (decide_lt (by fun_prop) (SPSegPolyT_pN ht)) (SPSegPolyT_ccf ht (by fun_prop))
    (const 0)

private theorem SPSegPolyT_gFr : PolyT fun p : PTab × ℕ × ℕ × ℕ × ℕ =>
    gFr p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
  have ht : PolyT fun p : PTab × ℕ × ℕ × ℕ × ℕ => p.1 := by fun_prop
  unfold gFr PTab.frf
  exact ite' (decide_lt (by fun_prop) (SPSegPolyT_pN ht))
    (SPSegPolyT_facf ht (SPSegPolyT_fr ht) (SPSegPolyT_crf ht (by fun_prop)) (by fun_prop)
      (by fun_prop) (by fun_prop) (by fun_prop)) (const 0)

private theorem SPSegPolyT_gHr : PolyT fun p : PTab × ℕ × ℕ × ℕ × ℕ =>
    gHr p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
  have ht : PolyT fun p : PTab × ℕ × ℕ × ℕ × ℕ => p.1 := by fun_prop
  unfold gHr PTab.hrf
  exact ite' (decide_lt (by fun_prop) (SPSegPolyT_pN ht))
    (SPSegPolyT_facf ht (SPSegPolyT_hr ht) (SPSegPolyT_crf ht (by fun_prop)) (by fun_prop)
      (by fun_prop) (by fun_prop) (by fun_prop)) (const 0)

private theorem SPSegPolyT_gFc : PolyT fun p : PTab × ℕ × ℕ × ℕ × ℕ =>
    gFc p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
  have ht : PolyT fun p : PTab × ℕ × ℕ × ℕ × ℕ => p.1 := by fun_prop
  unfold gFc PTab.fcf
  exact ite' (decide_lt (by fun_prop) (SPSegPolyT_pN ht))
    (SPSegPolyT_facf ht (SPSegPolyT_fc ht) (SPSegPolyT_ccf ht (by fun_prop)) (by fun_prop)
      (by fun_prop) (by fun_prop) (by fun_prop)) (const 0)

private theorem SPSegPolyT_gHc : PolyT fun p : PTab × ℕ × ℕ × ℕ × ℕ =>
    gHc p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
  have ht : PolyT fun p : PTab × ℕ × ℕ × ℕ × ℕ => p.1 := by fun_prop
  unfold gHc PTab.hcf
  exact ite' (decide_lt (by fun_prop) (SPSegPolyT_pN ht))
    (SPSegPolyT_facf ht (SPSegPolyT_hc ht) (SPSegPolyT_ccf ht (by fun_prop)) (by fun_prop)
      (by fun_prop) (by fun_prop) (by fun_prop)) (const 0)

/-! #### Segment arithmetic -/

private theorem SPSegPolyT_nSeg_le (lam mu : ℕ) : nSeg lam mu ≤ lam + mu + 1 := by
  unfold nSeg
  have := Nat.div_le_self (lam + mu - 1) mu
  omega

private theorem SPSegPolyT_nSeg {lam mu : α → ℕ} (hl : Unary lam) (hm : Unary mu) :
    Unary fun x => nSeg (lam x) (mu x) := by
  refine Unary.of_le ((hl.add hm).add (Unary.const 1)) ?_ fun x => SPSegPolyT_nSeg_le _ _
  unfold nSeg
  exact max' (const 1) (div (sub (add hl.poly hm.poly) (const 1)) hm.poly)

private theorem SPSegPolyT_segW {lam mu t : α → ℕ} (hl : Unary lam) (hm : Unary mu) (ht : PolyT t) :
    Unary fun x => segW (lam x) (mu x) (t x) := by
  have hn := (SPSegPolyT_nSeg hl hm).poly
  refine Unary.of_le (hl.add hm) ?_ fun x => ?_
  · unfold segW
    exact ite' (decide_lt (add ht (const 1)) hn) hm.poly
      (sub hl.poly (mul (sub hn (const 1)) hm.poly))
  · unfold segW; split_ifs <;> omega

/-- `x % 2^c = x % 2^{min c |x|}`. -/
private theorem SPSegPolyT_mod_pow_min (a c : ℕ) :
    a % 2 ^ c = a % 2 ^ min c (Nat.bits a).length := by
  rcases le_total c (Nat.bits a).length with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, Nat.size_eq_bits_len]
    rw [Nat.size_eq_bits_len] at h
    have h1 : a < 2 ^ Nat.size a := Nat.lt_size_self a
    have h2 : 2 ^ Nat.size a ≤ 2 ^ c := Nat.pow_le_pow_right (by omega) h
    rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt (by omega)]

private theorem SPSegPolyT_modPow {a c : α → ℕ} (ha : PolyT a) (hc : PolyT c) :
    PolyT fun x => a x % 2 ^ c x := by
  have hu : Unary fun x => min (c x) (Nat.bits (a x)).length := unary_min_length hc (by fun_prop)
  exact (mod ha (two_pow hu)).congr fun x => (SPSegPolyT_mod_pow_min _ _).symm

private theorem SPSegPolyT_bitsAt' {ℓ off c : α → ℕ} (hℓ : PolyT ℓ) (ho : PolyT off) (hc : PolyT c) :
    PolyT fun x => bitsAt (ℓ x) (off x) (c x) := by
  unfold bitsAt
  exact SPSegPolyT_modPow (div_pow hℓ (const 2) ho) hc

private theorem SPSegPolyT_segBits' {lam mu a t : α → ℕ} (hl : Unary lam) (hm : Unary mu)
    (ha : PolyT a) (ht : PolyT t) : PolyT fun x => segBits (lam x) (mu x) (a x) (t x) := by
  have hn := SPSegPolyT_nSeg hl hm
  have hmt : Unary fun x => min (t x) (nSeg (lam x) (mu x)) * mu x :=
    (Unary.of_le hn (min' ht hn.poly) fun x => min_le_right _ _).mul hm
  have h : PolyT fun x => if t x < nSeg (lam x) (mu x) then
      a x / 2 ^ (min (t x) (nSeg (lam x) (mu x)) * mu x) % 2 ^ segW (lam x) (mu x) (t x) else 0 :=
    ite' (decide_lt ht hn.poly) (mod (div ha (two_pow hmt)) (two_pow (SPSegPolyT_segW hl hm ht)))
      (const 0)
  refine h.congr fun x => ?_
  unfold segBits
  split_ifs with h1
  · rw [min_eq_left h1.le]
  · rfl

/-! #### Segment tables -/

variable {st : α → STab}

private theorem SPSegPolyT_lam (hs : PolyT st) : Unary fun x => (st x).lam :=
  (Unary.of_length (fst (SPSegPolyT_srep.comp hs))).congr fun x => by simp [STab.rep, unaryU]

private theorem SPSegPolyT_mu (hs : PolyT st) : Unary fun x => (st x).mu :=
  (Unary.of_length (fst (snd (SPSegPolyT_srep.comp hs)))).congr fun x => by simp [STab.rep, unaryU]

private theorem SPSegPolyT_tM (hs : PolyT st) : PolyT fun x => (st x).tM := by
  have h : PolyT fun x => (st x).tM.rep := fst (snd (snd (SPSegPolyT_srep.comp hs)))
  exact PolyT.of_wd h (fun x => x) (fun _ => rfl) (fun _ => rfl)

private theorem SPSegPolyT_tL (hs : PolyT st) : PolyT fun x => (st x).tL := by
  have h : PolyT fun x => (st x).tL.rep := snd (snd (snd (SPSegPolyT_srep.comp hs)))
  exact PolyT.of_wd h (fun x => x) (fun _ => rfl) (fun _ => rfl)

private theorem SPSegPolyT_ns (hs : PolyT st) : Unary fun x => (st x).ns :=
  SPSegPolyT_nSeg (SPSegPolyT_lam hs) (SPSegPolyT_mu hs)

private theorem SPSegPolyT_NB (hs : PolyT st) : PolyT fun x => (st x).NB :=
  max' (SPSegPolyT_pN (SPSegPolyT_tM hs)) (SPSegPolyT_pN (SPSegPolyT_tL hs))

private theorem SPSegPolyT_tabAt {t : α → ℕ} (hs : PolyT st) (ht : PolyT t) :
    PolyT fun x => (st x).tabAt (t x) := by
  unfold STab.tabAt
  exact ite' (decide_lt (add ht (const 1)) (SPSegPolyT_ns hs).poly) (SPSegPolyT_tM hs)
    (SPSegPolyT_tL hs)

private theorem SPSegPolyT_dig {θ t : α → ℕ} (hs : PolyT st) (hθ : PolyT θ) (ht : PolyT t) :
    PolyT fun x => (st x).dig (θ x) (t x) := by
  have hr : PolyT fun x => List.replicate (st x).ns (st x).NB := by
    have h : PolyT fun x => (List.replicate (st x).ns ()).map fun _ => (st x).NB :=
      map (f := fun x (_ : Unit) => (st x).NB) ((SPSegPolyT_NB hs).comp (by fun_prop))
        (SPSegPolyT_ns hs)
    exact h.congr fun x => by simp
  exact (PolyTProto.mrDigit_polyT.comp (g := fun x => (List.replicate (st x).ns (st x).NB, θ x, t x))
    (prodMk hr (prodMk hθ ht))).congr fun _ => rfl

private theorem SPSegPolyT_sb {a t : α → ℕ} (hs : PolyT st) (ha : PolyT a) (ht : PolyT t) :
    PolyT fun x => (st x).sb (a x) (t x) :=
  SPSegPolyT_segBits' (SPSegPolyT_lam hs) (SPSegPolyT_mu hs) ha ht

private theorem SPSegPolyT_offC {cf : PTab → ℕ → ℕ} (hcf : PolyT fun p : PTab × ℕ => cf p.1 p.2)
    {θ t : α → ℕ} (hs : PolyT st) (hθ : PolyT θ) (ht : Unary t) :
    PolyT fun x => (st x).offC cf (θ x) (t x) := by
  have hs' : PolyT fun p : α × ℕ => st p.1 := hs.comp (by fun_prop)
  have hf : PolyT fun p : α × ℕ => cf ((st p.1).tabAt p.2) ((st p.1).dig (θ p.1) p.2) :=
    hcf.comp (g := fun p : α × ℕ => ((st p.1).tabAt p.2, (st p.1).dig (θ p.1) p.2))
      (prodMk (SPSegPolyT_tabAt hs' (by fun_prop))
        (SPSegPolyT_dig hs' (hθ.comp (by fun_prop)) (by fun_prop)))
  exact (sum (map (f := fun x t' => cf ((st x).tabAt t') ((st x).dig (θ x) t')) hf
    (range ht))).congr fun x => rfl

/-- `labAt` at `t < ns`, with the offset index cut at `ns` (so that it is unary). -/
private theorem SPSegPolyT_labAt {cf : PTab → ℕ → ℕ} (hcf : PolyT fun p : PTab × ℕ => cf p.1 p.2)
    {θ ℓ t : α → ℕ} (hs : PolyT st) (hθ : PolyT θ) (hℓ : PolyT ℓ) (ht : PolyT t) :
    PolyT fun x => bitsAt (ℓ x) ((st x).offC cf (θ x) (min (t x) (st x).ns))
      (cf ((st x).tabAt (t x)) ((st x).dig (θ x) (t x))) := by
  have hn := SPSegPolyT_ns hs
  have hu : Unary fun x => min (t x) (st x).ns :=
    Unary.of_le hn (min' ht hn.poly) fun x => min_le_right _ _
  have hc : PolyT fun x => cf ((st x).tabAt (t x)) ((st x).dig (θ x) (t x)) :=
    hcf.comp (g := fun x => ((st x).tabAt (t x), (st x).dig (θ x) (t x)))
      (prodMk (SPSegPolyT_tabAt hs ht) (SPSegPolyT_dig hs hθ ht))
  have ho : PolyT fun x => (st x).offC cf (θ x) (min (t x) (st x).ns) :=
    SPSegPolyT_offC (t := fun x => min (t x) (st x).ns) hcf hs hθ hu
  exact SPSegPolyT_bitsAt' (ℓ := ℓ) (off := fun x => (st x).offC cf (θ x) (min (t x) (st x).ns))
    (c := fun x => cf ((st x).tabAt (t x)) ((st x).dig (θ x) (t x))) hℓ ho hc

private theorem SPSegPolyT_prodZ {l : α → List ℤ} (hl : PolyT l) :
    PolyT fun x => (l x).prod := by
  obtain ⟨b, hb, hfb⟩ := len_bound_mem (f := fun _ (e : ℤ) => e) (by fun_prop) hl
  have hmul : ∀ a c : ℤ, len (a * c) ≤ len a + len c := fun a c => by
    rw [len_int, len_int, len_int, Int.natAbs_mul]
    have := PolyTProto.size_mul_le a.natAbs c.natAbs
    omega
  have h : PolyT fun x => (l x).foldr (fun e c => e * c) 1 :=
    foldr_add (g := fun _ e c => e * c) hl (by fun_prop) (mulZ (by fun_prop) (by fun_prop))
      ⟨b, hb, fun x c e he => (hmul e c).trans (by have := hfb x e he; omega)⟩
  exact h.congr fun x => by rw [List.prod_eq_foldr]

private theorem SPSegPolyT_facC {rd : PTab → ℕ → ℕ → ℕ → ℕ → ℤ} {cf : PTab → ℕ → ℕ}
    (hrd : PolyT fun p : PTab × ℕ × ℕ × ℕ × ℕ => rd p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (hcf : PolyT fun p : PTab × ℕ => cf p.1 p.2) :
    PolyT fun p : STab × ℕ × ℕ × ℕ × ℕ => p.1.facC rd cf p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
  have hs : PolyT fun q : (STab × ℕ × ℕ × ℕ × ℕ) × ℕ => q.1.1 := by fun_prop
  have hθ : PolyT fun q : (STab × ℕ × ℕ × ℕ × ℕ) × ℕ => q.1.2.1 := by fun_prop
  have ht : PolyT fun q : (STab × ℕ × ℕ × ℕ × ℕ) × ℕ => q.2 := by fun_prop
  have hf : PolyT fun q : (STab × ℕ × ℕ × ℕ × ℕ) × ℕ =>
      rd (q.1.1.tabAt q.2) (q.1.1.dig q.1.2.1 q.2) (q.1.1.sb q.1.2.2.1 q.2)
        (q.1.1.sb q.1.2.2.2.1 q.2)
        (bitsAt q.1.2.2.2.2 (q.1.1.offC cf q.1.2.1 (min q.2 q.1.1.ns))
          (cf (q.1.1.tabAt q.2) (q.1.1.dig q.1.2.1 q.2))) :=
    hrd.comp (g := fun q : (STab × ℕ × ℕ × ℕ × ℕ) × ℕ => (q.1.1.tabAt q.2,
        q.1.1.dig q.1.2.1 q.2, q.1.1.sb q.1.2.2.1 q.2, q.1.1.sb q.1.2.2.2.1 q.2,
        bitsAt q.1.2.2.2.2 (q.1.1.offC cf q.1.2.1 (min q.2 q.1.1.ns))
          (cf (q.1.1.tabAt q.2) (q.1.1.dig q.1.2.1 q.2))))
      (prodMk (SPSegPolyT_tabAt hs ht) (prodMk (SPSegPolyT_dig hs hθ ht)
        (prodMk (SPSegPolyT_sb hs (by fun_prop) ht) (prodMk (SPSegPolyT_sb hs (by fun_prop) ht)
          (SPSegPolyT_labAt hcf hs hθ (by fun_prop) ht)))))
  have hl := map (f := fun (p : STab × ℕ × ℕ × ℕ × ℕ) (t : ℕ) =>
      rd (p.1.tabAt t) (p.1.dig p.2.1 t) (p.1.sb p.2.2.1 t)
        (p.1.sb p.2.2.2.1 t)
        (bitsAt p.2.2.2.2 (p.1.offC cf p.2.1 (min t p.1.ns))
          (cf (p.1.tabAt t) (p.1.dig p.2.1 t)))) hf (range (SPSegPolyT_ns (st := fun p : STab × ℕ × ℕ × ℕ × ℕ => p.1)
    (by fun_prop)))
  refine (SPSegPolyT_prodZ hl).congr fun p => ?_
  unfold STab.facC STab.labAt
  congr 1
  refine List.map_congr_left fun t ht => ?_
  rw [List.mem_range] at ht
  rw [min_eq_left ht.le]

end SPSegPolyT

open SPSegPolyT

/-- **P01.** -/
theorem polyT_segBits : PolyT fun p : List Unit × List Unit × ℕ × ℕ =>
    segBits p.1.length p.2.1.length p.2.2.1 p.2.2.2 :=
  SPSegPolyT_segBits' (Unary.of_length (by fun_prop)) (Unary.of_length (by fun_prop)) (by fun_prop)
    (by fun_prop)

theorem polyT_bitsAt : PolyT fun p : ℕ × ℕ × ℕ => bitsAt p.1 p.2.1 p.2.2 :=
  SPSegPolyT_bitsAt' (by fun_prop) (by fun_prop) (by fun_prop)

theorem polyT_NC : PolyT STab.NC := by
  have hs : PolyT fun st : STab => st := by fun_prop
  unfold STab.NC
  exact pow_unary (SPSegPolyT_NB hs) (SPSegPolyT_ns hs)

theorem polyT_crC : PolyT fun p : STab × ℕ => p.1.crC p.2 := by
  unfold STab.crC
  exact SPSegPolyT_offC SPSegPolyT_gCr (by fun_prop) (by fun_prop) (SPSegPolyT_ns (by fun_prop))

theorem polyT_ccC : PolyT fun p : STab × ℕ => p.1.ccC p.2 := by
  unfold STab.ccC
  exact SPSegPolyT_offC SPSegPolyT_gCc (by fun_prop) (by fun_prop) (SPSegPolyT_ns (by fun_prop))

theorem polyT_AC : PolyT fun p : STab × ℕ × ℕ × ℕ × ℕ × ℕ =>
    p.1.AC p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 := by
  have hs : PolyT fun q : (STab × ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ => q.1.1 := by fun_prop
  have ht : PolyT fun q : (STab × ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ => q.2 := by fun_prop
  have hf : PolyT fun q : (STab × ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ =>
      gA (q.1.1.tabAt q.2) (q.1.1.dig q.1.2.1 q.2) (q.1.1.sb q.1.2.2.1 q.2)
        (q.1.1.sb q.1.2.2.2.1 q.2) (q.1.1.sb q.1.2.2.2.2.1 q.2) (q.1.1.sb q.1.2.2.2.2.2 q.2) :=
    SPSegPolyT_gA.comp (g := fun q : (STab × ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ => (q.1.1.tabAt q.2,
      q.1.1.dig q.1.2.1 q.2, q.1.1.sb q.1.2.2.1 q.2, q.1.1.sb q.1.2.2.2.1 q.2,
      q.1.1.sb q.1.2.2.2.2.1 q.2, q.1.1.sb q.1.2.2.2.2.2 q.2)) (prodMk (SPSegPolyT_tabAt hs ht) (prodMk
      (SPSegPolyT_dig hs (by fun_prop) ht) (prodMk (SPSegPolyT_sb hs (by fun_prop) ht)
        (prodMk (SPSegPolyT_sb hs (by fun_prop) ht) (prodMk (SPSegPolyT_sb hs (by fun_prop) ht)
          (SPSegPolyT_sb hs (by fun_prop) ht))))))
  exact (SPSegPolyT_prodZ (map (f := fun (p : STab × ℕ × ℕ × ℕ × ℕ × ℕ) (t : ℕ) =>
      gA (p.1.tabAt t) (p.1.dig p.2.1 t) (p.1.sb p.2.2.1 t)
        (p.1.sb p.2.2.2.1 t) (p.1.sb p.2.2.2.2.1 t) (p.1.sb p.2.2.2.2.2 t)) hf
    (range (SPSegPolyT_ns (st := fun p : STab × ℕ × ℕ × ℕ × ℕ × ℕ => p.1) (by fun_prop))))).congr
    fun p => rfl

theorem polyT_FrC : PolyT fun p : STab × ℕ × ℕ × ℕ × ℕ => p.1.FrC p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 :=
  SPSegPolyT_facC SPSegPolyT_gFr SPSegPolyT_gCr

theorem polyT_HrC : PolyT fun p : STab × ℕ × ℕ × ℕ × ℕ => p.1.HrC p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 :=
  SPSegPolyT_facC SPSegPolyT_gHr SPSegPolyT_gCr

theorem polyT_FcC : PolyT fun p : STab × ℕ × ℕ × ℕ × ℕ => p.1.FcC p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 :=
  SPSegPolyT_facC SPSegPolyT_gFc SPSegPolyT_gCc

theorem polyT_HcC : PolyT fun p : STab × ℕ × ℕ × ℕ × ℕ => p.1.HcC p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 :=
  SPSegPolyT_facC SPSegPolyT_gHc SPSegPolyT_gCc

end RingCSP.UnifSeg
