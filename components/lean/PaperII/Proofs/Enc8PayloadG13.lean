/-
Paper II, Appendix A, Part G, `enc:payload`, part (c), receiving, apart from *assembly* links: the
potential links into a cell of each kind other than *edge* (from a hosted port) and *assembly*.
-/
import PaperII.Proofs.Enc8PayloadG12

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.style.multiGoal false
set_option linter.deprecated false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

namespace PaperII.Batch8

namespace G

namespace Enc8PayloadG

open Finset PaperII.Batch5.Enc PaperII.Batch6

open Classical

variable {B C : ℕ} {x : RedInput} {b : ExtBranch (keyData x C)} {m : ℕ}

/-- The *assembly* kinds. -/
def isAsm : RL x C b m → Bool
  | .asmT .. | .asmP .. => true
  | _ => false

/-- The *edge* kind from a hosted port. -/
def isEdgeH : RL x C b m → Bool
  | .edgeH .. => true
  | _ => false

variable (b m) in
/-- The record, array and junction links received by the task cell `v`. -/
noncomputable def recRecv (v : Fin (keyData x C).n) : Finset (RL x C b m) :=
  (((univ : Finset (Fin (params x).h)).sigma fun i => ball (params x) b (4 ^ (i : ℕ)) v).image
      fun p => RL.notice p.1 p.2 v) ∪
  (((univ : Finset (Fin (params x).h)).sigma fun i => ball (params x) b (4 ^ (i : ℕ)) v).image
      fun p => RL.copyL p.1 p.2 v) ∪
  (((univ : Finset (Fin (params x).h)).sigma fun i => ball (params x) b (4 ^ (i : ℕ)) v).image
      fun p => RL.copyW p.1 p.2 v) ∪
  (((univ : Finset (Fin (params x).h)).sigma fun i =>
      kdSet (b := b) (4 * 4 ^ (i : ℕ)) v ×ˢ ((univ : Finset (Fin (params x).h)) ×ˢ ((univ : Finset Bool) ×ˢ
        ball (params x) b (3 * 4 ^ (i : ℕ)) v))).image
      fun p => RL.cert p.1 p.2.1 p.2.2.2.2 p.2.2.1 p.2.2.2.1 v) ∪
  (((univ : Finset (Side × Fin (params x).hbar)).sigma fun sj =>
      ball (params x) b (4 ^ ((sj.2 : ℕ) + 1)) v).image fun p => RL.arrF p.1.1 p.1.2 p.2 v) ∪
  (((univ : Finset (Side × Fin ((params x).h - (params x).hbar))).sigma fun sj =>
      ball (params x) b (4 ^ ((params x).hbar + 1 + sj.2)) v).image fun p => RL.arrS p.1.1 p.1.2 p.2 v) ∪
  (((univ : Finset Side).sigma fun _ => ball (params x) b (4 ^ (params x).hbar) v).image
      fun p => RL.junc p.1 p.2 v)

lemma card_recRecv (hb : b ∈ extBranches (keyData x C) (params x)) (v : Fin (keyData x C).n) :
    (recRecv b m v).card ≤ 7 * Q B C x ^ 5 := by
  have hh := h_le_Q B C x
  have hhb : (params x).hbar ≤ Q B C x := (Nat.div_le_self _ _).trans hh
  have hhs : (params x).h - (params x).hbar ≤ Q B C x := (Nat.sub_le _ _).trans hh
  have h4h : ∀ i : Fin (params x).h, 4 ^ (i : ℕ) ≤ 64 * 4 ^ (params x).h := fun i =>
    (four_pow_le_h' i.2.le).trans (by omega)
  obtain ⟨q1, q2, q3, q4⟩ := Q_facts5 (B := B) (C := C) (x := x)
  have a1 := card_sigma_ball (B := B) hb v (fun i => 4 ^ (i : ℕ)) h4h
  have a2 : ((univ : Finset (Fin (params x).h)).sigma fun i =>
      kdSet (b := b) (4 * 4 ^ (i : ℕ)) v ×ˢ ((univ : Finset (Fin (params x).h)) ×ˢ ((univ : Finset Bool) ×ˢ
        ball (params x) b (3 * 4 ^ (i : ℕ)) v))).card ≤
      Q B C x * ((Q B C x + 2) * (Q B C x * (2 * Q B C x))) := by
    refine (card_sigma_le' _ _ ((Q B C x + 2) * (Q B C x * (2 * Q B C x))) fun i _ => ?_).trans ?_
    · simp only [card_product, card_univ, Fintype.card_fin, Fintype.card_bool]
      exact Nat.mul_le_mul (card_kdSet hb ((Nat.mul_le_mul_left 4 (four_pow_le_h' i.2.le)).trans (by omega)) v)
        (Nat.mul_le_mul hh (Nat.mul_le_mul_left _
        (ball_le_Q' hb ((Nat.mul_le_mul_left 3 (four_pow_le_h' i.2.le)).trans (by omega)) v)))
    · simp only [card_univ, Fintype.card_fin]; exact Nat.mul_le_mul_right _ hh
  have a3 : ((univ : Finset (Side × Fin (params x).hbar)).sigma fun sj =>
      ball (params x) b (4 ^ ((sj.2 : ℕ) + 1)) v).card ≤ 2 * Q B C x * Q B C x := by
    refine (card_sigma_le' _ _ (Q B C x) fun sj _ => ball_le_Q' hb ?_ v).trans ?_
    · have : (sj.2 : ℕ) + 1 ≤ (params x).h := by
        have := sj.2.2; have : (params x).hbar ≤ (params x).h := Nat.div_le_self _ _; omega
      exact (four_pow_le_h' this).trans (by omega)
    · simp only [card_univ, Fintype.card_prod, Fintype.card_fin, card_side]
      exact Nat.mul_le_mul_right _ (by omega)
  have a4 : ((univ : Finset (Side × Fin ((params x).h - (params x).hbar))).sigma fun sj =>
      ball (params x) b (4 ^ ((params x).hbar + 1 + sj.2)) v).card ≤ 2 * Q B C x * Q B C x := by
    refine (card_sigma_le' _ _ (Q B C x) fun sj _ => ball_le_Q' hb ?_ v).trans ?_
    · have : (params x).hbar + 1 + sj.2 ≤ (params x).h := by have := sj.2.2; omega
      exact (four_pow_le_h' this).trans (by omega)
    · simp only [card_univ, Fintype.card_prod, Fintype.card_fin, card_side]
      exact Nat.mul_le_mul_right _ (by omega)
  have a5 : ((univ : Finset Side).sigma fun _ => ball (params x) b (4 ^ (params x).hbar) v).card ≤
      2 * Q B C x := by
    refine (card_sigma_le' _ _ (Q B C x) fun _ _ => ball_le_Q' hb ?_ v).trans ?_
    · exact (four_pow_le_h' (Nat.div_le_self _ _)).trans (by omega)
    · simp [card_side]
  unfold recRecv
  refine (card_union_le _ _).trans ?_
  refine Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
      card_image_le)) card_image_le)) card_image_le)) card_image_le)) card_image_le |>.trans ?_
  have := a1.trans q1
  omega

variable (b m) in
/-- The *dummy* links received by `v`. -/
noncomputable def dummyRecv (v : Fin (keyData x C).n) : Finset (RL x C b m) :=
  (univ.filter fun w : Fin (keyData x C).n => (w : ℕ) + 1 = v).image RL.dummy

lemma card_dummyRecv (v : Fin (keyData x C).n) : (dummyRecv b m v).card ≤ 1 :=
  card_image_le.trans (card_le_one.2 fun a ha a' ha' => by
    simp only [mem_filter, mem_univ, true_and] at ha ha'
    exact Fin.ext (by omega))

variable (b m) in
/-- The *base* links received by `v`. -/
noncomputable def baseRecv (v : Fin (keyData x C).n) : Finset (RL x C b m) :=
  ((univ : Finset (Side × Fin (M0 (params x) b))).filter fun sq => baseTask (posOf b sq.2) sq.1 = v).image
    fun sq => RL.base sq.1 sq.2

lemma card_baseRecv (hb : b ∈ extBranches (keyData x C) (params x)) (v : Fin (keyData x C).n) :
    (baseRecv b m v).card ≤ 2 * Q B C x := by
  obtain ⟨st, h1, h2⟩ := Enc8Locality.G0_of_ext hb
  have hdeg := Enc8Locality.final_deg h1 v
  have hΔ := Δs_le_Q (B := B) (C := C) (x := x)
  refine card_image_le.trans ?_
  have e : ((univ : Finset (Side × Fin (M0 (params x) b))).filter fun sq =>
      baseTask (posOf b sq.2) sq.1 = v) =
      ((univ.filter fun q : Fin (M0 (params x) b) => (posOf b q).1 = v).image fun q => (Side.tl, q)) ∪
      ((univ.filter fun q : Fin (M0 (params x) b) => (posOf b q).2 = v).image fun q => (Side.hd, q)) := by
    ext ⟨s, q⟩
    rw [mem_filter, mem_union, mem_image, mem_image]
    cases s <;> simp [baseTask]
  have hmem : ∀ q : Fin (M0 (params x) b), posOf b q ∈ st.E := fun q => by
    rw [← h2, posOf_eq]; exact Enc8Rows.pos_mem q
  have c1 : (univ.filter fun q : Fin (M0 (params x) b) => (posOf b q).1 = v).card ≤ (st.outN v).card := by
    refine card_le_card_of_injOn (fun q => (posOf b q).2) (fun q hq => ?_) (fun q hq q' hq' e => ?_)
    · simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hq
      rw [mem_coe, Enc8Strip.mem_outN, ← hq]; exact hmem q
    · simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hq hq'
      exact posOf_inj (Prod.ext (hq.trans hq'.symm) e)
  have c2 : (univ.filter fun q : Fin (M0 (params x) b) => (posOf b q).2 = v).card ≤ (st.inN v).card := by
    refine card_le_card_of_injOn (fun q => (posOf b q).1) (fun q hq => ?_) (fun q hq q' hq' e => ?_)
    · simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hq
      rw [mem_coe, Enc8Strip.mem_inN, ← hq]; exact hmem q
    · simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hq hq'
      exact posOf_inj (Prod.ext e (hq.trans hq'.symm))
  rw [e]
  refine (card_union_le _ _).trans ?_
  have := (card_image_le (s := univ.filter fun q : Fin (M0 (params x) b) => (posOf b q).1 = v)
    (f := fun q => (Side.tl, q))).trans c1
  have := (card_image_le (s := univ.filter fun q : Fin (M0 (params x) b) => (posOf b q).2 = v)
    (f := fun q => (Side.hd, q))).trans c2
  omega

lemma recv_task_mem {S : List (Row (keyData x C))} (v : Fin (keyData x C).n) (l : RL x C b S.length)
    (hl : OKm S l) (hr : rcvR l = .inl v) (ha : isAsm l = false) (he : isEdgeH l = false) :
    l ∈ recRecv b S.length v ∪ dummyRecv b S.length v ∪ baseRecv b S.length v := by
  have hk := hl.1
  simp only [mem_union]
  cases l
  case notice i w v' =>
    obtain rfl : v' = v := Sum.inl.inj hr
    left; left
    unfold recRecv; simp only [mem_union]
    left; left; left; left; left; left
    exact mem_image.2 ⟨⟨i, w⟩, mem_sigma.2 ⟨mem_univ _, Enc8CheckProg.mem_ball_symm hk⟩, rfl⟩
  case copyL i u v' =>
    obtain rfl : v' = v := Sum.inl.inj hr
    left; left
    unfold recRecv; simp only [mem_union]
    left; left; left; left; left; right
    exact mem_image.2 ⟨⟨i, u⟩, mem_sigma.2 ⟨mem_univ _, Enc8CheckProg.mem_ball_symm hk⟩, rfl⟩
  case copyW i u v' =>
    obtain rfl : v' = v := Sum.inl.inj hr
    left; left
    unfold recRecv; simp only [mem_union]
    left; left; left; left; right
    exact mem_image.2 ⟨⟨i, u⟩, mem_sigma.2 ⟨mem_univ _, Enc8CheckProg.mem_ball_symm hk⟩, rfl⟩
  case cert i kd u j role v' =>
    obtain rfl : v' = v := Sum.inl.inj hr
    left; left
    unfold recRecv; simp only [mem_union]
    left; left; left; right
    have hu := Enc8CheckProg.mem_ball_symm hk.2.1
    refine mem_image.2 ⟨⟨i, kd, j, role, u⟩, mem_sigma.2 ⟨mem_univ _, ?_⟩, rfl⟩
    simp only [mem_product, mem_univ, true_and]
    refine ⟨?_, hu⟩
    unfold kdSet
    rcases kd with _ | _ | w
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_insert_self _ _)
    · refine mem_insert_of_mem (mem_insert_of_mem (mem_image.2 ⟨w, ?_, rfl⟩))
      exact Enc8CheckProg.mem_ball_trans hu (hk.2.2 w rfl) (by omega)
  case arrF s j w v' =>
    obtain rfl : v' = v := Sum.inl.inj hr
    left; left
    unfold recRecv; simp only [mem_union]
    left; left; right
    exact mem_image.2 ⟨⟨(s, j), w⟩, mem_sigma.2 ⟨mem_univ _, Enc8CheckProg.mem_ball_symm hk⟩, rfl⟩
  case arrS s j w v' =>
    obtain rfl : v' = v := Sum.inl.inj hr
    left; left
    unfold recRecv; simp only [mem_union]
    left; right
    exact mem_image.2 ⟨⟨(s, j), w⟩, mem_sigma.2 ⟨mem_univ _, Enc8CheckProg.mem_ball_symm hk⟩, rfl⟩
  case junc s w v' =>
    obtain rfl : v' = v := Sum.inl.inj hr
    left; left
    unfold recRecv; simp only [mem_union]
    right
    exact mem_image.2 ⟨⟨s, w⟩, mem_sigma.2 ⟨mem_univ _, Enc8CheckProg.mem_ball_symm hk.2⟩, rfl⟩
  case dummy w =>
    left; right
    have hw : (w : ℕ) + 1 < (keyData x C).n := hk
    have h' : (⟨(w : ℕ) + 1, hw⟩ : Fin (keyData x C).n) = v := by
      have := Sum.inl.inj hr
      simpa [hw] using this
    exact mem_image.2 ⟨w, mem_filter.2 ⟨mem_univ _, by rw [← h']⟩, rfl⟩
  case base s q =>
    right
    exact mem_image.2 ⟨(s, q), mem_filter.2 ⟨mem_univ _, Sum.inl.inj hr⟩, rfl⟩
  case copy w =>
    exfalso
    apply hl.2
    simp only [rcvR, sndR] at hr ⊢
    split at hr
    · simp at hr
    · rfl
  case outcome t =>
    exfalso
    have hd : (testDest (x := x) t).isSome := hk
    simp only [rcvR, destCellG] at hr
    revert hr hd
    cases testDest (x := x) t with
    | none => simp
    | some d => cases d <;> simp
  all_goals (revert ha he hr; simp [isAsm, isEdgeH, rcvR])

end Enc8PayloadG

end G

end PaperII.Batch8
