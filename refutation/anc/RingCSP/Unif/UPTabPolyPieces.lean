module

public import RingCSP.Unif.UPDefs
public import RingCSP.Unif.UPTabDefs
public import ToTuring.Lib.Nat2
public import ToTuring.Lib.List2
public import ToTuring.Lib.List3
public import ToTuring.Lib.Unary
public import ToTuring.Lib.Int
public import RingCSP.Unif.UPTabPolyBase
public import RingCSP.Unif.UPTabPolyComb
public import RingCSP.Unif.UPTabPolyVec
public import RingCSP.Unif.UPTabPolyGraded
public import RingCSP.Unif.UPTabPolySym
public import RingCSP.Unif.UPTabPolyPT
public import RingCSP.Unif.UPTabPolyGram

@[expose] public section

namespace RingCSP.Unif

open RingCSP.Rcsp RingCSP.Rcsp.Pc Groundwork Groundwork.PolyT

variable {β : Type} [Enc β]

variable {M D Di : β → ℕ} {PT : β → PartT}

/-- **P10n.** -/
@[fun_prop] theorem polyT_rowLQ {PT : β → PartT} {h : β → ℕ} {s : β → ℤ} (hPT : PolyT PT)
    (hh : PolyT h) (hs : PolyT s) : PolyT fun x => rowLQ (PT x) (h x) (s x) := by
  unfold rowLQ
  fun_prop

/-- **P10n.** -/
@[fun_prop] theorem polyT_colLQ {PT : β → PartT} {h : β → ℕ} {s : β → ℤ} (hPT : PolyT PT)
    (hh : PolyT h) (hs : PolyT s) : PolyT fun x => colLQ (PT x) (h x) (s x) := by
  unfold colLQ
  fun_prop

/-- **P10n.** -/
theorem polyT_hchQ {PT : β → PartT} {lam : β → ℕ} (hPT : PolyT PT) (hlam : Unary lam) :
    PolyT fun x => hchQ (PT x) (lam x) := by
  have h2 : PolyT fun x => 2 ^ lam x := two_pow hlam
  have hr : PolyT fun x => List.range (PT x).length := range (Unary.of_length hPT)
  have hp : PolyT fun p : β × ℕ => decide (2 ≤ p.2 ∧ 2 ^ lam p.1 ≤ ((PT p.1).getD p.2 []).length) :=
    decide_and (by fun_prop) (decide_le (h2.comp (fst id')) (by fun_prop))
  unfold hchQ findNat
  exact optionGetD (find? hp hr) (by fun_prop)

@[fun_prop] private theorem UPTabPolyPieces_muIdxQ {PT : β → PartT} {h y : β → ℕ} (hPT : PolyT PT)
    (hh : PolyT h) (hy : PolyT y) : PolyT fun x => muIdxQ (PT x) (h x) (y x) := by
  unfold muIdxQ
  fun_prop

@[fun_prop] private theorem UPTabPolyPieces_axCQ {h y : β → ℕ} {ht et : β → List (List ℕ)} (hM : PolyT M)
    (hD : PolyT D) (hDi : PolyT Di) (hPT : PolyT PT) (hh : PolyT h) (hht : PolyT ht) (het : PolyT et)
    (hy : PolyT y) :
    PolyT fun x => axCQ (opsMD (M x) (D x) (Di x)) (PT x) (h x) (ht x) (et x) (y x) := by
  unfold axCQ
  fun_prop

@[fun_prop] private theorem UPTabPolyPieces_bvCQ {h y : β → ℕ} {et : β → List (List ℕ)} (hM : PolyT M)
    (hD : PolyT D) (hDi : PolyT Di) (hPT : PolyT PT) (hh : PolyT h) (het : PolyT et)
    (hy : PolyT y) :
    PolyT fun x => bvCQ (opsMD (M x) (D x) (Di x)) (PT x) (h x) (et x) (y x) := by
  unfold bvCQ
  fun_prop

/-- **P10n.** -/
@[fun_prop] theorem polyT_ACQ {h θ X Y U V : β → ℕ} {ht et : β → List (List ℕ)} (hM : PolyT M) (hD : PolyT D) (hDi : PolyT Di) (hPT : PolyT PT)
    (hh : PolyT h) (hht : PolyT ht) (het : PolyT et) (hθ : PolyT θ) (hX : PolyT X) (hY : PolyT Y)
    (hU : PolyT U) (hV : PolyT V) :
    PolyT fun x => ACQ (opsMD (M x) (D x) (Di x)) (PT x) (h x) (ht x) (et x) (θ x) (X x) (Y x) (U x)
      (V x) := by
  unfold ACQ
  fun_prop

/-- **P10n.** -/
@[fun_prop] theorem polyT_frCQ {h θ a b ℓ : β → ℕ} {ht et : β → List (List ℕ)} (hM : PolyT M) (hD : PolyT D) (hDi : PolyT Di) (hPT : PolyT PT)
    (hh : PolyT h) (hht : PolyT ht) (het : PolyT et) (hθ : PolyT θ) (ha : PolyT a) (hb : PolyT b)
    (hℓ : PolyT ℓ) :
    PolyT fun x => frCQ (opsMD (M x) (D x) (Di x)) (PT x) (h x) (ht x) (et x) (θ x) (a x) (b x) (ℓ x) := by
  unfold frCQ
  fun_prop

/-- **P10n.** -/
@[fun_prop] theorem polyT_hrCQ {h θ a b ℓ : β → ℕ} {ht et : β → List (List ℕ)} (hM : PolyT M) (hD : PolyT D) (hDi : PolyT Di) (hPT : PolyT PT)
    (hh : PolyT h) (hht : PolyT ht) (het : PolyT et) (hθ : PolyT θ) (ha : PolyT a) (hb : PolyT b)
    (hℓ : PolyT ℓ) :
    PolyT fun x => hrCQ (opsMD (M x) (D x) (Di x)) (PT x) (h x) (ht x) (et x) (θ x) (a x) (b x) (ℓ x) := by
  unfold hrCQ
  fun_prop

/-- **P10n.** -/
@[fun_prop] theorem polyT_fcCQ {h θ a b ℓ : β → ℕ} {ht et : β → List (List ℕ)} (hM : PolyT M) (hD : PolyT D) (hDi : PolyT Di) (hPT : PolyT PT)
    (hh : PolyT h) (hht : PolyT ht) (het : PolyT et) (hθ : PolyT θ) (ha : PolyT a) (hb : PolyT b)
    (hℓ : PolyT ℓ) :
    PolyT fun x => fcCQ (opsMD (M x) (D x) (Di x)) (PT x) (h x) (ht x) (et x) (θ x) (a x) (b x) (ℓ x) := by
  unfold fcCQ
  fun_prop

/-- **P10n.** -/
@[fun_prop] theorem polyT_hcCQ {h θ a b ℓ : β → ℕ} {ht et : β → List (List ℕ)} (hM : PolyT M) (hD : PolyT D) (hDi : PolyT Di) (hPT : PolyT PT)
    (hh : PolyT h) (hht : PolyT ht) (het : PolyT et) (hθ : PolyT θ) (ha : PolyT a) (hb : PolyT b)
    (hℓ : PolyT ℓ) :
    PolyT fun x => hcCQ (opsMD (M x) (D x) (Di x)) (PT x) (h x) (ht x) (et x) (θ x) (a x) (b x) (ℓ x) := by
  unfold hcCQ
  fun_prop

private theorem UPTabPolyPieces_pow_clog_le (n : ℕ) : 2 ^ Nat.clog 2 n ≤ 2 * n + 1 := by
  rcases Nat.lt_or_ge 1 n with hn | hn
  · have h1 := Nat.pow_pred_clog_lt_self 2 hn
    have h2 : 0 < Nat.clog 2 n := Nat.clog_pos (by norm_num) hn
    have h3 : 2 ^ Nat.clog 2 n = 2 * 2 ^ (Nat.clog 2 n).pred := by
      rw [← pow_succ']; exact congrArg _ (Nat.succ_pred_eq_of_pos h2).symm
    omega
  · rw [Nat.clog_of_right_le_one hn]
    omega

private theorem UPTabPolyPieces_hchQ_le (PT : PartT) (lam : ℕ) : hchQ PT lam ≤ PT.length := by
  unfold hchQ findNat
  cases hf : List.find? (fun n => decide (2 ≤ n ∧ 2 ^ lam ≤ (PT.getD n []).length))
      (List.range PT.length) with
  | none => simp
  | some n =>
    have := List.mem_of_find?_eq_some hf
    simp only [List.mem_range] at this
    simp only [Option.getD_some]
    omega

private theorem UPTabPolyPieces_nest4 {RN RB : β → List ℕ} {R : β → ℕ → List ℕ}
    {F : β → ℕ → ℕ → ℕ → ℕ → ℤ} (hRN : PolyT RN) (hRB : PolyT RB)
    (hR : PolyT fun p : β × ℕ => R p.1 p.2)
    (hF : PolyT fun p : (((β × ℕ) × ℕ) × ℕ) × ℕ => F p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2) :
    PolyT fun x => (RN x).map fun θ => (RB x).flatMap fun a => (RB x).flatMap fun b =>
      (R x θ).map fun ℓ => F x θ a b ℓ := by
  refine map (f := fun x θ => (RB x).flatMap fun a => (RB x).flatMap fun b =>
      (R x θ).map fun ℓ => F x θ a b ℓ) ?_ hRN
  refine flatMap (f := fun (p : β × ℕ) a => (RB p.1).flatMap fun b =>
      (R p.1 p.2).map fun ℓ => F p.1 p.2 a b ℓ) ?_ (hRB.comp (fst id'))
  refine flatMap (f := fun (p : (β × ℕ) × ℕ) b =>
      (R p.1.1 p.1.2).map fun ℓ => F p.1.1 p.1.2 p.2 b ℓ) ?_ (hRB.comp (fst (fst id')))
  exact map (f := fun (p : ((β × ℕ) × ℕ) × ℕ) ℓ => F p.1.1.1 p.1.1.2 p.1.2 p.2 ℓ) hF
    (hR.comp (prodMk (fst (fst (fst id'))) (snd (fst (fst id')))))

private theorem UPTabPolyPieces_nestA {RN RB : β → List ℕ}
    {F : β → ℕ → ℕ → ℕ → ℕ → ℕ → ℤ} (hRN : PolyT RN) (hRB : PolyT RB)
    (hF : PolyT fun p : ((((β × ℕ) × ℕ) × ℕ) × ℕ) × ℕ =>
      F p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 p.1.2 p.2) :
    PolyT fun x => (RN x).map fun θ => (RB x).flatMap fun a => (RB x).flatMap fun b =>
      (RB x).flatMap fun u => (RB x).map fun v => F x θ a b u v := by
  refine map (f := fun x θ => (RB x).flatMap fun a => (RB x).flatMap fun b =>
      (RB x).flatMap fun u => (RB x).map fun v => F x θ a b u v) ?_ hRN
  refine flatMap (f := fun (p : β × ℕ) a => (RB p.1).flatMap fun b =>
      (RB p.1).flatMap fun u => (RB p.1).map fun v => F p.1 p.2 a b u v) ?_ (hRB.comp (fst id'))
  refine flatMap (f := fun (p : (β × ℕ) × ℕ) b =>
      (RB p.1.1).flatMap fun u => (RB p.1.1).map fun v => F p.1.1 p.1.2 p.2 b u v) ?_
    (hRB.comp (fst (fst id')))
  refine flatMap (f := fun (p : ((β × ℕ) × ℕ) × ℕ) u =>
      (RB p.1.1.1).map fun v => F p.1.1.1 p.1.1.2 p.1.2 p.2 u v) ?_
    (hRB.comp (fst (fst (fst id'))))
  exact map (f := fun (p : (((β × ℕ) × ℕ) × ℕ) × ℕ) v => F p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2 v) hF
    (hRB.comp (fst (fst (fst (fst id')))))

/-- A uniform recipe for the record. -/
private theorem UPTabPolyPieces_build {lam N : β → ℕ} {RN RB : β → List ℕ} {cr cc : β → ℕ → ℕ}
    {Rr Rc : β → ℕ → List ℕ} {Av : β → ℕ → ℕ → ℕ → ℕ → ℕ → ℤ} {Fr Hr Fc Hc : β → ℕ → ℕ → ℕ → ℕ → ℤ}
    (hlam : Unary lam) (hN : PolyT N) (hRN : PolyT RN) (hRB : PolyT RB)
    (hcr : PolyT fun p : β × ℕ => cr p.1 p.2) (hcc : PolyT fun p : β × ℕ => cc p.1 p.2)
    (hRr : PolyT fun p : β × ℕ => Rr p.1 p.2) (hRc : PolyT fun p : β × ℕ => Rc p.1 p.2)
    (hAv : PolyT fun p : ((((β × ℕ) × ℕ) × ℕ) × ℕ) × ℕ =>
      Av p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
    (hFr : PolyT fun p : (((β × ℕ) × ℕ) × ℕ) × ℕ => Fr p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
    (hHr : PolyT fun p : (((β × ℕ) × ℕ) × ℕ) × ℕ => Hr p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
    (hFc : PolyT fun p : (((β × ℕ) × ℕ) × ℕ) × ℕ => Fc p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
    (hHc : PolyT fun p : (((β × ℕ) × ℕ) × ℕ) × ℕ => Hc p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2) :
    PolyT fun x => (PTab.mk (lam x) (N x) ((RN x).map (cr x)) ((RN x).map (cc x))
      ((RN x).map fun θ => (RB x).flatMap fun a => (RB x).flatMap fun b =>
        (RB x).flatMap fun u => (RB x).map fun v => Av x θ a b u v)
      ((RN x).map fun θ => (RB x).flatMap fun a => (RB x).flatMap fun b =>
        (Rr x θ).map fun ℓ => Fr x θ a b ℓ)
      ((RN x).map fun θ => (RB x).flatMap fun a => (RB x).flatMap fun b =>
        (Rr x θ).map fun ℓ => Hr x θ a b ℓ)
      ((RN x).map fun θ => (RB x).flatMap fun a => (RB x).flatMap fun b =>
        (Rc x θ).map fun ℓ => Fc x θ a b ℓ)
      ((RN x).map fun θ => (RB x).flatMap fun a => (RB x).flatMap fun b =>
        (Rc x θ).map fun ℓ => Hc x θ a b ℓ)) := by
  have hl : PolyT fun x => List.replicate (lam x) () := hlam
  have h : PolyT fun x => ((PTab.mk (lam x) (N x) ((RN x).map (cr x)) ((RN x).map (cc x))
      ((RN x).map fun θ => (RB x).flatMap fun a => (RB x).flatMap fun b =>
        (RB x).flatMap fun u => (RB x).map fun v => Av x θ a b u v)
      ((RN x).map fun θ => (RB x).flatMap fun a => (RB x).flatMap fun b =>
        (Rr x θ).map fun ℓ => Fr x θ a b ℓ)
      ((RN x).map fun θ => (RB x).flatMap fun a => (RB x).flatMap fun b =>
        (Rr x θ).map fun ℓ => Hr x θ a b ℓ)
      ((RN x).map fun θ => (RB x).flatMap fun a => (RB x).flatMap fun b =>
        (Rc x θ).map fun ℓ => Fc x θ a b ℓ)
      ((RN x).map fun θ => (RB x).flatMap fun a => (RB x).flatMap fun b =>
        (Rc x θ).map fun ℓ => Hc x θ a b ℓ)).rep) := by
    simp only [PTab.rep, unaryU]
    exact prodMk hl (prodMk hN (prodMk (map hcr hRN) (prodMk (map hcc hRN)
      (prodMk (UPTabPolyPieces_nestA hRN hRB hAv) (prodMk (UPTabPolyPieces_nest4 hRN hRB hRr hFr)
      (prodMk (UPTabPolyPieces_nest4 hRN hRB hRr hHr) (prodMk (UPTabPolyPieces_nest4 hRN hRB hRc hFc)
      (UPTabPolyPieces_nest4 hRN hRB hRc hHc))))))))
  exact PolyT.of_wd h id (fun _ => rfl) (fun _ => rfl)

@[fun_prop] private theorem UPTabPolyPieces_signedOf {M v : β → ℕ} (hM : PolyT M) (hv : PolyT v) :
    PolyT fun x => signedOf (M x) (v x) := by
  unfold signedOf
  fun_prop

private theorem UPTabPolyPieces_clog {α' : Type} [Enc α'] {L : α' → ℕ} (hL : Unary L) :
    Unary fun p => 2 ^ Nat.clog 2 (L p) := by
  have hc : Unary fun p => Nat.clog 2 (L p) :=
    Unary.of_le hL (polyT_clog hL) fun p => Nat.clog_le_of_le_pow (Nat.lt_two_pow_self).le
  exact Unary.of_le (Unary.add (Unary.mul (Unary.const 2) hL) (Unary.const 1)) (two_pow hc)
    fun p => UPTabPolyPieces_pow_clog_le _

set_option maxHeartbeats 2000000 in
/-- **P10n.** -/
theorem polyT_tabOfOpsQ {lam : β → ℕ} (hM : PolyT M) (hD : PolyT D) (hDi : PolyT Di) (hPT : PolyT PT) (hlam : Unary lam) :
    PolyT fun x => tabOfOpsQ (opsMD (M x) (D x) (Di x)) (PT x) (signedOf (M x)) (lam x) := by
  obtain ⟨h, hh⟩ : ∃ h : β → ℕ, h = fun x => hchQ (PT x) (lam x) := ⟨_, rfl⟩
  have hHp : PolyT h := hh ▸ polyT_hchQ hPT hlam
  have hHu : Unary h := Unary.of_le (Unary.of_length hPT) hHp fun x => by
    subst hh; exact UPTabPolyPieces_hchQ_le _ _
  have hNu : Unary fun x => 4 * h x + 1 := Unary.add (Unary.mul (Unary.const 4) hHu) (Unary.const 1)
  have hBu : Unary fun x => min (2 ^ lam x) ((PT x).getD (h x) []).length :=
    unary_min_length (two_pow hlam) (by fun_prop)
  have hRu : Unary fun p : β × ℕ => (rowLQ (PT p.1) (h p.1) ((p.2 : ℤ) - 2 * (h p.1 : ℤ))).length :=
    Unary.of_length (by fun_prop)
  have hCu : Unary fun p : β × ℕ => (colLQ (PT p.1) (h p.1) ((p.2 : ℤ) - 2 * (h p.1 : ℤ))).length :=
    Unary.of_length (by fun_prop)
  refine (UPTabPolyPieces_build (lam := lam) (N := fun x => 4 * h x + 1)
    (RN := fun x => List.range (4 * h x + 1))
    (RB := fun x => List.range (min (2 ^ lam x) ((PT x).getD (h x) []).length))
    (cr := fun x θ => Nat.clog 2 (rowLQ (PT x) (h x) ((θ : ℤ) - 2 * (h x : ℤ))).length)
    (cc := fun x θ => Nat.clog 2 (colLQ (PT x) (h x) ((θ : ℤ) - 2 * (h x : ℤ))).length)
    (Rr := fun x θ => List.range (2 ^ Nat.clog 2 (rowLQ (PT x) (h x) ((θ : ℤ) - 2 * (h x : ℤ))).length))
    (Rc := fun x θ => List.range (2 ^ Nat.clog 2 (colLQ (PT x) (h x) ((θ : ℤ) - 2 * (h x : ℤ))).length))
    (Av := fun x θ a b u v => signedOf (M x) (ACQ (opsMD (M x) (D x) (Di x)) (PT x) (h x)
      (hTabQ (opsMD (M x) (D x) (Di x)) (PT x) (4 * h x))
      (eTabQ (opsMD (M x) (D x) (Di x)) (PT x) (4 * h x)) θ a b u v))
    (Fr := fun x θ a b ℓ => if ℓ < (rowLQ (PT x) (h x) ((θ : ℤ) - 2 * (h x : ℤ))).length then
      signedOf (M x) (frCQ (opsMD (M x) (D x) (Di x)) (PT x) (h x)
      (hTabQ (opsMD (M x) (D x) (Di x)) (PT x) (4 * h x))
      (eTabQ (opsMD (M x) (D x) (Di x)) (PT x) (4 * h x)) θ a b ℓ) else 0)
    (Hr := fun x θ a b ℓ => if ℓ < (rowLQ (PT x) (h x) ((θ : ℤ) - 2 * (h x : ℤ))).length then
      signedOf (M x) (hrCQ (opsMD (M x) (D x) (Di x)) (PT x) (h x)
      (hTabQ (opsMD (M x) (D x) (Di x)) (PT x) (4 * h x))
      (eTabQ (opsMD (M x) (D x) (Di x)) (PT x) (4 * h x)) θ a b ℓ) else 0)
    (Fc := fun x θ a b ℓ => if ℓ < (colLQ (PT x) (h x) ((θ : ℤ) - 2 * (h x : ℤ))).length then
      signedOf (M x) (fcCQ (opsMD (M x) (D x) (Di x)) (PT x) (h x)
      (hTabQ (opsMD (M x) (D x) (Di x)) (PT x) (4 * h x))
      (eTabQ (opsMD (M x) (D x) (Di x)) (PT x) (4 * h x)) θ a b ℓ) else 0)
    (Hc := fun x θ a b ℓ => if ℓ < (colLQ (PT x) (h x) ((θ : ℤ) - 2 * (h x : ℤ))).length then
      signedOf (M x) (hcCQ (opsMD (M x) (D x) (Di x)) (PT x) (h x)
      (hTabQ (opsMD (M x) (D x) (Di x)) (PT x) (4 * h x))
      (eTabQ (opsMD (M x) (D x) (Di x)) (PT x) (4 * h x)) θ a b ℓ) else 0)
    hlam hNu.poly (range hNu) (range hBu) (polyT_clog hRu) (polyT_clog hCu)
    (range (UPTabPolyPieces_clog hRu)) (range (UPTabPolyPieces_clog hCu))
    ?_ ?_ ?_ ?_ ?_).congr fun x => ?_
  · fun_prop
  · fun_prop
  · fun_prop
  · fun_prop
  · fun_prop
  · subst hh
    rfl

/-- **P10n.** -/
theorem polyT_piecesTabQ (c1 cQ : ℕ) : PolyT fun p : List Unit × ℕ => piecesTabQ c1 cQ p.1 p.2 := by
  have hl : Unary fun p : List Unit × ℕ => min p.2 p.1.length :=
    unary_min_length (by fun_prop) (by fun_prop)
  obtain ⟨PT, hPTe⟩ : ∃ PT : List Unit × ℕ → PartT,
      PT = fun p => ptab (QQ cQ p.1 (min p.2 p.1.length)) := ⟨_, rfl⟩
  have hPT : PolyT PT := hPTe ▸ polyT_ptab_QQ cQ
  have hH : Unary fun p => hchQ (PT p) (min p.2 p.1.length) :=
    Unary.of_le (Unary.of_length hPT) (polyT_hchQ hPT hl) fun p => UPTabPolyPieces_hchQ_le _ _
  obtain ⟨D, hDe⟩ : ∃ D : List Unit × ℕ → ℕ,
      D = fun p => (4 * hchQ (PT p) (min p.2 p.1.length) + 1).factorial := ⟨_, rfl⟩
  have hD : PolyT D :=
    hDe ▸ polyT_factorial (Unary.add (Unary.mul (Unary.const 4) hH) (Unary.const 1))
  have hlog : PolyT fun p : List Unit × ℕ => Nat.log 2 p.1.length :=
    (log2' (f := fun p : List Unit × ℕ => p.1.length) (by fun_prop)).congr fun _ => Nat.log2_eq_log_two
  have hE : Unary fun p : List Unit × ℕ => min (c1 * min p.2 p.1.length) (Nat.log 2 p.1.length) :=
    Unary.of_le (Unary.mul (Unary.const c1) hl) (by fun_prop) fun _ => min_le_left _ _
  obtain ⟨N, hNe⟩ : ∃ N : List Unit × ℕ → ℕ, N = fun p => NQ c1 p.1 (min p.2 p.1.length) := ⟨_, rfl⟩
  have hN : Unary N := by
    have hpad : Unary fun p : List Unit × ℕ => p.1.length + 3 :=
      Unary.add (Unary.of_length (by fun_prop)) (Unary.const 3)
    refine Unary.of_le hpad (hNe ▸ (by unfold NQ; exact PolyT.add (two_pow hE) (by fun_prop))) ?_
    intro p
    subst hNe
    simp only [NQ]
    have h1 : 2 ^ min (c1 * min p.2 p.1.length) (Nat.log 2 p.1.length) ≤ 2 ^ Nat.log 2 p.1.length :=
      Nat.pow_le_pow_right (by norm_num) (min_le_right _ _)
    rcases Nat.eq_zero_or_pos p.1.length with h0 | h0
    · rw [h0] at h1 ⊢; simp only [Nat.log_zero_right, pow_zero] at h1 ⊢; omega
    · have h2 := Nat.pow_log_le_self 2 (Nat.pos_iff_ne_zero.1 h0)
      omega
  have hN1 : Unary fun p => N p - 1 := Unary.of_le hN (pred hN.poly) fun _ => Nat.sub_le _ _
  have hDN : PolyT fun p => D p ^ N p := pow_unary hD hN
  have hDN1 : PolyT fun p => D p ^ (N p - 1) := pow_unary hD hN1
  refine (polyT_tabOfOpsQ (M := fun p => D p ^ N p + 1) (D := D)
    (Di := fun p => (D p ^ N p + 1) - D p ^ (N p - 1)) (PT := PT) (by fun_prop) hD (by fun_prop)
    hPT hl).congr fun p => ?_
  subst hPTe hDe hNe
  rfl

end RingCSP.Unif
