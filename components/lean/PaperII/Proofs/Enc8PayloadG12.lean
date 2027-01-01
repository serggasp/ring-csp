/-
Paper II, Appendix A, Part G, `enc:payload`, part (c), sending: in every term every cell of
`ℒ_{𝔟,F,𝔛}` and of the trial system sends at most `Q⁶` links.
-/
import PaperII.Proofs.Enc8PayloadG11

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.style.multiGoal false
set_option linter.deprecated false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

namespace PaperII.Batch8

namespace G

namespace Enc8PayloadG

open Finset PaperII.Batch5.Enc PaperII.Batch6

open Classical

variable {B C : ℕ} {x : RedInput} {b : ExtBranch (keyData x C)}

/-! ### Generic counting -/

lemma card_sigma_le' {ι α : Type*} (s : Finset ι) (t : ι → Finset α) (M : ℕ)
    (h : ∀ i ∈ s, (t i).card ≤ M) : (s.sigma t).card ≤ s.card * M := by
  rw [card_sigma]
  exact (sum_le_sum h).trans (by simp)

lemma ball_le_Q' (hb : b ∈ extBranches (keyData x C) (params x)) {R : ℕ} (hR : R ≤ 64 * 4 ^ (params x).h)
    (u : Fin (keyData x C).n) : (ball (params x) b R u).card ≤ Q B C x := ball_le_Q B C x hb hR u

lemma four_pow_le_h' {i : ℕ} (hi : i ≤ (params x).h) : 4 ^ i ≤ 4 ^ (params x).h :=
  Nat.pow_le_pow_right (by norm_num) hi

/-- The card of a family of balls of levels below `h`. -/
lemma card_sigma_ball (hb : b ∈ extBranches (keyData x C) (params x)) (v : Fin (keyData x C).n)
    (R : Fin (params x).h → ℕ) (hR : ∀ i, R i ≤ 64 * 4 ^ (params x).h) :
    ((univ : Finset (Fin (params x).h)).sigma fun i => ball (params x) b (R i) v).card ≤
      Q B C x * Q B C x := by
  refine (card_sigma_le' _ _ (Q B C x) fun i _ => ball_le_Q' hb (hR i) v).trans ?_
  simp only [card_univ, Fintype.card_fin]
  exact Nat.mul_le_mul_right _ (h_le_Q B C x)

/-! ### Payload extraction -/

variable {m : ℕ}

lemma payM_edgeH_some {zz z' : PV x C b} {c : TaskCore x C × VS b (pTask zz)}
    (h : (payM b m (.edgeH zz z') c).isSome) : pKind zz ≠ 1 ∧ otherPort c.1.sl zz = some z' := by
  simp only [payM] at h
  split_ifs at h with h1 h2
  · exact ⟨h1, h2⟩
  · exfalso
    cases e : c.2 ⟨zz, rfl, h1⟩ with
    | none => rw [e] at h; simp at h
    | some val => rw [e] at h; simp at h
  · simp at h

lemma payM_asmT_some {kk : Fin (KmaxG x + 1)} {zz p : PV x C b} {c : TaskCore x C × VS b (pTask zz)}
    (h : (payM b m (.asmT kk zz p) c).isSome) :
    ∃ h1 : pKind zz ≠ 1, ∃ val, c.2 ⟨zz, rfl, h1⟩ = some val ∧ val.1.2.ptr = some (p, kk) := by
  simp only [payM] at h
  split_ifs at h with h1
  · refine ⟨h1, ?_⟩
    cases e : c.2 ⟨zz, rfl, h1⟩ with
    | none => rw [e] at h; simp at h
    | some val =>
      rw [e] at h
      simp only [Option.bind_some] at h
      split at h
      · exact ⟨val, rfl, by assumption⟩
      · simp at h
  · simp at h

lemma payM_asmP_some {kk : Fin (KmaxG x + 1)} {q : Fin (2 * (keyData x C).r')} {p : PV x C b}
    {f : PX b q} (h : (payM b m (.asmP kk q p) f).isSome) :
    ∃ zz, portV (b := b) q = some zz ∧ (f zz).1.2.ptr = some (p, kk) := by
  simp only [payM] at h
  cases e : portV (b := b) (q : ℕ) with
  | none => rw [e] at h; simp at h
  | some zz =>
    rw [e] at h
    simp only [Option.bind_some] at h
    split at h
    · exact ⟨zz, rfl, by assumption⟩
    · simp at h

/-! ### The raw links that a cell can send -/

/-- The certificate kinds at level `i` around `v`. -/
noncomputable def kdSet (R : ℕ) (v : Fin (keyData x C).n) : Finset (Option (Option (Fin (keyData x C).n))) :=
  insert none (insert (some none) ((ball (params x) b R v).image fun w => some (some w)))

lemma card_kdSet (hb : b ∈ extBranches (keyData x C) (params x)) {R : ℕ} (hR : R ≤ 64 * 4 ^ (params x).h)
    (v : Fin (keyData x C).n) : (kdSet (b := b) R v).card ≤ Q B C x + 2 := by
  unfold kdSet
  refine (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans
    (Nat.add_le_add_right (card_image_le.trans (ball_le_Q' hb hR v)) 1)) 1)

variable (b m) in
/-- The record, array and junction links sent by the task cell `v` (any term). -/
noncomputable def recSend (v : Fin (keyData x C).n) : Finset (RL x C b m) :=
  (((univ : Finset (Fin (params x).h)).sigma fun i => ball (params x) b (4 ^ (i : ℕ)) v).image
      fun p => RL.notice p.1 v p.2) ∪
  (((univ : Finset (Fin (params x).h)).sigma fun i => ball (params x) b (4 ^ (i : ℕ)) v).image
      fun p => RL.copyL p.1 v p.2) ∪
  (((univ : Finset (Fin (params x).h)).sigma fun i => ball (params x) b (4 ^ (i : ℕ)) v).image
      fun p => RL.copyW p.1 v p.2) ∪
  (((univ : Finset (Fin (params x).h)).sigma fun i =>
      kdSet (b := b) (4 ^ (i : ℕ)) v ×ˢ ((univ : Finset (Fin (params x).h)) ×ˢ ((univ : Finset Bool) ×ˢ
        ball (params x) b (3 * 4 ^ (i : ℕ)) v))).image
      fun p => RL.cert p.1 p.2.1 v p.2.2.1 p.2.2.2.1 p.2.2.2.2) ∪
  (((univ : Finset (Side × Fin (params x).hbar)).sigma fun sj =>
      ball (params x) b (4 ^ ((sj.2 : ℕ) + 1)) v).image fun p => RL.arrF p.1.1 p.1.2 v p.2) ∪
  (((univ : Finset (Side × Fin ((params x).h - (params x).hbar))).sigma fun sj =>
      ball (params x) b (4 ^ ((params x).hbar + 1 + sj.2)) v).image fun p => RL.arrS p.1.1 p.1.2 v p.2) ∪
  (((univ : Finset Side).sigma fun _ => ball (params x) b (4 ^ (params x).hbar) v).image
      fun p => RL.junc p.1 v p.2)

lemma Q_facts5 : Q B C x * Q B C x ≤ Q B C x ^ 5 ∧ 2 * Q B C x * Q B C x ≤ Q B C x ^ 5 ∧
    Q B C x * ((Q B C x + 2) * (Q B C x * (2 * Q B C x))) ≤ Q B C x ^ 5 ∧ 2 * Q B C x ≤ Q B C x ^ 5 := by
  have h4 : 4096 ≤ Q B C x := Q_ge B C x 4096 le_rfl
  set q := Q B C x
  clear_value q
  have e : q ^ 5 = q * q * q * q * q := by ring
  rw [e]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [Nat.mul_le_mul_left (q * q * q) h4, Nat.mul_le_mul_left (q * q) h4,
    Nat.mul_le_mul_left q h4, Nat.mul_le_mul_left (q * q * q * q) h4]

lemma card_recSend (hb : b ∈ extBranches (keyData x C) (params x)) (v : Fin (keyData x C).n) :
    (recSend b m v).card ≤ 7 * Q B C x ^ 5 := by
  have hh := h_le_Q B C x
  have hhb : (params x).hbar ≤ Q B C x := (Nat.div_le_self _ _).trans hh
  have hhs : (params x).h - (params x).hbar ≤ Q B C x := (Nat.sub_le _ _).trans hh
  have h4h : ∀ i : Fin (params x).h, 4 ^ (i : ℕ) ≤ 64 * 4 ^ (params x).h := fun i =>
    (four_pow_le_h' i.2.le).trans (by omega)
  obtain ⟨q1, q2, q3, q4⟩ := Q_facts5 (B := B) (C := C) (x := x)
  have a1 := card_sigma_ball (B := B) hb v (fun i => 4 ^ (i : ℕ)) h4h
  have a2 : ((univ : Finset (Fin (params x).h)).sigma fun i =>
      kdSet (b := b) (4 ^ (i : ℕ)) v ×ˢ ((univ : Finset (Fin (params x).h)) ×ˢ ((univ : Finset Bool) ×ˢ
        ball (params x) b (3 * 4 ^ (i : ℕ)) v))).card ≤
      Q B C x * ((Q B C x + 2) * (Q B C x * (2 * Q B C x))) := by
    refine (card_sigma_le' _ _ ((Q B C x + 2) * (Q B C x * (2 * Q B C x))) fun i _ => ?_).trans ?_
    · simp only [card_product, card_univ, Fintype.card_fin, Fintype.card_bool]
      exact Nat.mul_le_mul (card_kdSet hb (h4h i) v) (Nat.mul_le_mul hh (Nat.mul_le_mul_left _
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
  unfold recSend
  refine (card_union_le _ _).trans ?_
  refine Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
      card_image_le)) card_image_le)) card_image_le)) card_image_le)) card_image_le |>.trans ?_
  have := a1.trans q1
  omega

/-! ### Sending in `ℒ_{𝔟,F,𝔛}` -/

variable (b m) in
/-- The *edge* links that the task cell `v` sends in the term `t`. -/
noncomputable def edgeSend (t : (δ : GCell x C b m) → LVm b m δ) (v : Fin (keyData x C).n) :
    Finset (RL x C b m) :=
  (univ : Finset (AtTask b v)).image fun zz =>
    RL.edgeH zz.1 ((otherPort (t (.inl (pTask zz.1))).1.sl zz.1).getD zz.1)

/-- The pointer of a vertex slot. -/
noncomputable def ptrOf (t : (δ : GCell x C b m) → LVm b m δ) {v : Fin (keyData x C).n} (zz : AtTask b v) :
    PV x C b × Fin (KmaxG x + 1) :=
  (((t (.inl (pTask zz.1))).2 ⟨zz.1, rfl, zz.2.2⟩).bind fun val => val.1.2.ptr).getD (zz.1, 0)

variable (b m) in
/-- The *assembly* links that the task cell `v` sends in the term `t`. -/
noncomputable def asmSend (t : (δ : GCell x C b m) → LVm b m δ) (v : Fin (keyData x C).n) :
    Finset (RL x C b m) :=
  (univ : Finset (AtTask b v)).image fun zz => RL.asmT (ptrOf t zz).2 zz.1 (ptrOf t zz).1

lemma card_sent_le {S : List (Row (keyData x C))} {X : Expo.Cand (nPV x C b)} (t : (Lsys b S X).Term)
    (δ : GCell x C b S.length) (T : Finset (RL x C b S.length))
    (hT : ∀ l (hl : OKm S l), sndR l = δ → (payM b S.length l (t (sndR l))).isSome → l ∈ T) :
    (sentSet (Lsys b S X) t δ).card ≤ T.card := by
  refine card_le_card_of_injOn (fun ψ => ψ.1) (fun ψ hψ => ?_) (fun ψ _ ψ' _ e => Subtype.ext e)
  simp only [sentSet, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hψ
  exact hT ψ.1 ψ.2 hψ.1 hψ.2

lemma send_task_mem {S : List (Row (keyData x C))} (t : (δ : GCell x C b S.length) → LVm b S.length δ)
    (v : Fin (keyData x C).n) (l : RL x C b S.length) (hl : OKm S l) (hs : sndR l = .inl v)
    (hp : (payM b S.length l (t (sndR l))).isSome) :
    l ∈ recSend b S.length v ∪ edgeSend b S.length t v ∪ {RL.dummy v, RL.copy v} ∪ asmSend b S.length t v := by
  have hk := hl.1
  simp only [mem_union, mem_insert, mem_singleton]
  cases l
  case notice i v' w =>
    obtain rfl : v' = v := Sum.inl.inj hs
    left; left; left
    unfold recSend
    simp only [mem_union]
    left; left; left; left; left; left
    exact mem_image.2 ⟨⟨i, w⟩, mem_sigma.2 ⟨mem_univ _, hk⟩, rfl⟩
  case copyL i v' w =>
    obtain rfl : v' = v := Sum.inl.inj hs
    left; left; left
    unfold recSend
    simp only [mem_union]
    left; left; left; left; left; right
    exact mem_image.2 ⟨⟨i, w⟩, mem_sigma.2 ⟨mem_univ _, hk⟩, rfl⟩
  case copyW i v' w =>
    obtain rfl : v' = v := Sum.inl.inj hs
    left; left; left
    unfold recSend
    simp only [mem_union]
    left; left; left; left; right
    exact mem_image.2 ⟨⟨i, w⟩, mem_sigma.2 ⟨mem_univ _, hk⟩, rfl⟩
  case cert i kd v' j role y =>
    obtain rfl : v' = v := Sum.inl.inj hs
    left; left; left
    unfold recSend
    simp only [mem_union]
    left; left; left; right
    refine mem_image.2 ⟨⟨i, kd, j, role, y⟩, mem_sigma.2 ⟨mem_univ _, ?_⟩, rfl⟩
    simp only [mem_product, mem_univ, true_and]
    refine ⟨?_, hk.2.1⟩
    unfold kdSet
    rcases kd with _ | _ | w
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_insert_self _ _)
    · exact mem_insert_of_mem (mem_insert_of_mem (mem_image.2 ⟨w, hk.2.2 w rfl, rfl⟩))
  case arrF s j v' y =>
    obtain rfl : v' = v := Sum.inl.inj hs
    left; left; left
    unfold recSend
    simp only [mem_union]
    left; left; right
    exact mem_image.2 ⟨⟨(s, j), y⟩, mem_sigma.2 ⟨mem_univ _, hk⟩, rfl⟩
  case arrS s j v' y =>
    obtain rfl : v' = v := Sum.inl.inj hs
    left; left; left
    unfold recSend
    simp only [mem_union]
    left; right
    exact mem_image.2 ⟨⟨(s, j), y⟩, mem_sigma.2 ⟨mem_univ _, hk⟩, rfl⟩
  case junc s v' w =>
    obtain rfl : v' = v := Sum.inl.inj hs
    left; left; left
    unfold recSend
    simp only [mem_union]
    right
    exact mem_image.2 ⟨⟨s, w⟩, mem_sigma.2 ⟨mem_univ _, hk.2⟩, rfl⟩
  case edgeH zz z' =>
    have e : pTask zz = v := Sum.inl.inj hs
    obtain ⟨h1, h2⟩ := payM_edgeH_some hp
    left; left; right
    refine mem_image.2 ⟨⟨zz, e, h1⟩, mem_univ _, ?_⟩
    simp only
    rw [show otherPort (t (.inl (pTask zz))).1.sl zz = some z' from h2]
    rfl
  case dummy v' =>
    obtain rfl : v' = v := Sum.inl.inj hs
    left; right; left; rfl
  case copy v' =>
    obtain rfl : v' = v := Sum.inl.inj hs
    left; right; right; rfl
  case asmT kk zz p =>
    have e : pTask zz = v := Sum.inl.inj hs
    obtain ⟨h1, val, h2, h3⟩ := payM_asmT_some hp
    right
    refine mem_image.2 ⟨⟨zz, e, h1⟩, mem_univ _, ?_⟩
    have : ptrOf t ⟨zz, e, h1⟩ = (p, kk) := by
      unfold ptrOf
      simp only
      rw [show (t (.inl (pTask zz))).2 ⟨zz, rfl, h1⟩ = some val from h2]
      simp [h3]
    rw [this]
  all_goals exact absurd hs (by simp [sndR])

lemma posOf_eq (q : Fin (M0 (params x) b)) : posOf b q = Enc8Rows.pos (P := params x) b q := by
  unfold posOf
  rw [(Enc8Rows.getElem?_iff q _).2 rfl]
  rfl

lemma posOf_inj : Function.Injective (posOf (x := x) (C := C) (b := b)) := by
  intro q q' h
  rw [posOf_eq, posOf_eq] at h
  exact Enc8Rows.pos_inj h

lemma card_pos_in (R : Row (keyData x C)) :
    (univ.filter fun q : Fin (M0 (params x) b) => posOf b q ∈ R).card ≤ R.card :=
  card_le_card_of_injOn (posOf b) (fun q hq => by simpa using hq) (fun q _ q' _ e => posOf_inj e)

lemma card_double (r : ℕ) (q : ℕ) : (univ.filter fun t : Fin r => 2 * (t : ℕ) = q).card ≤ 1 :=
  card_le_one.2 fun a ha a' ha' => by
    simp only [mem_filter, mem_univ, true_and] at ha ha'
    exact Fin.ext (by omega)

variable (b m) in
/-- The links that the port cell `q` can send in the term `t`. -/
noncomputable def portSend (t : (δ : GCell x C b m) → LVm b m δ) (q : Fin (2 * (keyData x C).r')) :
    Finset (RL x C b m) :=
  (univ.filter fun t' : Fin (keyData x C).r' => 2 * (t' : ℕ) = q).image RL.edgeP ∪
  (univ.filter fun t' : Fin (keyData x C).r' => 2 * (t' : ℕ) = q).image RL.outcome ∪
  ((portV (b := b) (q : ℕ)).map fun zz =>
    RL.asmP (((t (.inr (.inl q)) : PX b q) zz).1.2.ptr.getD (zz.1, 0)).2 q
        (((t (.inr (.inl q)) : PX b q) zz).1.2.ptr.getD (zz.1, 0)).1).toFinset

lemma card_portSend (t : (δ : GCell x C b m) → LVm b m δ) (q : Fin (2 * (keyData x C).r')) :
    (portSend b m t q).card ≤ 3 := by
  unfold portSend
  refine (card_union_le _ _).trans ?_
  have h1 := (card_image_le (f := RL.edgeP (b := b) (m := m))).trans (card_double (keyData x C).r' q)
  have h2 := (card_image_le (f := RL.outcome (b := b) (m := m))).trans (card_double (keyData x C).r' q)
  have h3 : ((portV (b := b) (q : ℕ)).map fun zz =>
    RL.asmP (m := m) (((t (.inr (.inl q)) : PX b q) zz).1.2.ptr.getD (zz.1, 0)).2 q
        (((t (.inr (.inl q)) : PX b q) zz).1.2.ptr.getD (zz.1, 0)).1).toFinset.card ≤ 1 := by
    rw [Option.card_toFinset]; cases (portV (b := b) (q : ℕ)) <;> simp
  have := card_union_le ((univ.filter fun t' : Fin (keyData x C).r' => 2 * (t' : ℕ) = q).image
    (RL.edgeP (b := b) (m := m))) ((univ.filter fun t' : Fin (keyData x C).r' => 2 * (t' : ℕ) = q).image
    (RL.outcome (b := b) (m := m)))
  omega

lemma send_port_mem {S : List (Row (keyData x C))} (t : (δ : GCell x C b S.length) → LVm b S.length δ)
    (q : Fin (2 * (keyData x C).r')) (l : RL x C b S.length) (hs : sndR l = .inr (.inl q))
    (hp : (payM b S.length l (t (sndR l))).isSome) : l ∈ portSend b S.length t q := by
  unfold portSend
  simp only [mem_union]
  cases l
  case edgeP t' =>
    have e := congrArg Fin.val (Sum.inl.inj (Sum.inr.inj hs))
    left; left
    exact mem_image.2 ⟨t', mem_filter.2 ⟨mem_univ _, e⟩, rfl⟩
  case outcome t' =>
    have e := congrArg Fin.val (Sum.inl.inj (Sum.inr.inj hs))
    left; right
    exact mem_image.2 ⟨t', mem_filter.2 ⟨mem_univ _, e⟩, rfl⟩
  case asmP kk q' p =>
    obtain rfl : q' = q := Sum.inl.inj (Sum.inr.inj hs)
    right
    obtain ⟨zz, h1, h2⟩ := payM_asmP_some hp
    rw [h1]
    simp only [Option.map_some, Option.mem_toFinset, Option.mem_def, Option.some.injEq]
    rw [show ((t (.inr (.inl q')) : PX b q') zz).1.2.ptr = some (p, kk) from h2]
    rfl
  all_goals exact absurd hs (by simp [sndR])

/-- **Sending in `ℒ_{𝔟,F,𝔛}`**: at most `Q⁶` links per cell, in any term. -/
theorem sent_Lsys (hb : b ∈ extBranches (keyData x C) (params x))
    (S : List (Row (keyData x C))) (hS : ∀ ς ∈ S, ς.card ≤ dc (P := params x) b)
    (X : Expo.Cand (nPV x C b)) (t : (Lsys b S X).Term) (δ : GCell x C b S.length) :
    (sentSet (Lsys b S X) t δ).card ≤ Q B C x ^ 6 := by
  have h4 : 4096 ≤ Q B C x := Q_ge B C x 4096 le_rfl
  have p56 := le_pow_succ_of (B := B) (C := C) (x := x) (a := Q B C x ^ 5) le_rfl 16 (by norm_num)
  simp only [Nat.reduceAdd] at p56
  have p45 : Q B C x ^ 4 ≤ Q B C x ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have p15 : Q B C x ≤ Q B C x ^ 5 := Nat.le_self_pow (by norm_num) _
  rcases δ with v | q | c | u | ς | q
  · refine (card_sent_le t _ _ fun l hl hs hp => send_task_mem t v l hl hs hp).trans ?_
    have a1 := card_recSend (m := S.length) (B := B) hb v
    have a2 : (edgeSend b S.length t v).card ≤ Q B C x ^ 4 :=
      card_image_le.trans (by simpa using card_atTask hb v (B := B))
    have a3 : (asmSend b S.length t v).card ≤ Q B C x ^ 4 :=
      card_image_le.trans (by simpa using card_atTask hb v (B := B))
    have a4 : ({RL.dummy v, RL.copy v} : Finset (RL x C b S.length)).card ≤ 2 := card_le_two
    refine (card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add
      (card_union_le _ _) a4)) a3) |>.trans ?_
    omega
  · refine (card_sent_le t _ _ fun l hl hs hp => send_port_mem t q l hs hp).trans ?_
    exact (card_portSend t q).trans (by omega)
  · refine (card_sent_le t _ ∅ fun l hl hs hp => ?_).trans (by simp)
    cases l <;> exact absurd hs (by simp [sndR])
  · refine (card_sent_le t _ ∅ fun l hl hs hp => ?_).trans (by simp)
    cases l <;> exact absurd hs (by simp [sndR])
  · refine (card_sent_le t _ ((univ.filter fun q => posOf b q ∈ S.get ς).image (RL.request ς))
      fun l hl hs hp => ?_).trans ?_
    · cases l
      case request ς' q =>
        simp only [sndR, Sum.inr.injEq, Sum.inl.injEq] at hs
        subst hs
        exact mem_image.2 ⟨q, mem_filter.2 ⟨mem_univ _, hl.1⟩, rfl⟩
      all_goals exact absurd hs (by simp [sndR])
    · refine card_image_le.trans ((card_pos_in _).trans ?_)
      have := hS _ (List.get_mem S ς)
      have := dc_le_Q (B := B) hb
      omega
  · refine (card_sent_le t _ {RL.base .tl q, RL.base .hd q} fun l hl hs hp => ?_).trans
      (card_le_two.trans (by omega))
    cases l
    case base s q' =>
      simp only [sndR, Sum.inr.injEq] at hs
      subst hs
      cases s <;> simp
    all_goals exact absurd hs (by simp [sndR])

/-! ### Sending in the trial system -/

lemma card_sentT_le {S : List (Row (keyData x C))} (t : (Ltr b S).Term)
    (δ : GCell x C b S.length) (T : Finset (RL x C b S.length))
    (hT : ∀ l, OKt S l → sndR l = δ → l ∈ T) :
    (sentSet (Ltr b S) t δ).card ≤ T.card := by
  refine card_le_card_of_injOn (fun ψ => ψ.1) (fun ψ hψ => ?_) (fun ψ _ ψ' _ e => Subtype.ext e)
  simp only [sentSet, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hψ
  exact hT ψ.1 ψ.2 hψ.1

lemma sendT_task_mem {S : List (Row (keyData x C))} (v : Fin (keyData x C).n) (l : RL x C b S.length)
    (hl : OKt S l) (hs : sndR l = .inl v) : l ∈ recSend b S.length v := by
  have hk := hl.1.1
  have htk := hl.2
  unfold recSend
  simp only [mem_union]
  cases l
  case notice i v' w =>
    obtain rfl : v' = v := Sum.inl.inj hs
    left; left; left; left; left; left
    exact mem_image.2 ⟨⟨i, w⟩, mem_sigma.2 ⟨mem_univ _, hk⟩, rfl⟩
  case copyL i v' w =>
    obtain rfl : v' = v := Sum.inl.inj hs
    left; left; left; left; left; right
    exact mem_image.2 ⟨⟨i, w⟩, mem_sigma.2 ⟨mem_univ _, hk⟩, rfl⟩
  case copyW i v' w =>
    obtain rfl : v' = v := Sum.inl.inj hs
    left; left; left; left; right
    exact mem_image.2 ⟨⟨i, w⟩, mem_sigma.2 ⟨mem_univ _, hk⟩, rfl⟩
  case cert i kd v' j role y =>
    obtain rfl : v' = v := Sum.inl.inj hs
    left; left; left; right
    refine mem_image.2 ⟨⟨i, kd, j, role, y⟩, mem_sigma.2 ⟨mem_univ _, ?_⟩, rfl⟩
    simp only [mem_product, mem_univ, true_and]
    refine ⟨?_, hk.2.1⟩
    unfold kdSet
    rcases kd with _ | _ | w
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_insert_self _ _)
    · exact mem_insert_of_mem (mem_insert_of_mem (mem_image.2 ⟨w, hk.2.2 w rfl, rfl⟩))
  case arrF s j v' y =>
    obtain rfl : v' = v := Sum.inl.inj hs
    left; left; right
    exact mem_image.2 ⟨⟨(s, j), y⟩, mem_sigma.2 ⟨mem_univ _, hk⟩, rfl⟩
  case arrS s j v' y =>
    obtain rfl : v' = v := Sum.inl.inj hs
    left; right
    exact mem_image.2 ⟨⟨(s, j), y⟩, mem_sigma.2 ⟨mem_univ _, hk⟩, rfl⟩
  case junc s v' w =>
    obtain rfl : v' = v := Sum.inl.inj hs
    right
    exact mem_image.2 ⟨⟨s, w⟩, mem_sigma.2 ⟨mem_univ _, hk.2⟩, rfl⟩
  all_goals (revert htk hs; simp [TrialKind, sndR])

/-- **Sending in the trial system.** -/
theorem sent_Ltr (hb : b ∈ extBranches (keyData x C) (params x))
    (S : List (Row (keyData x C))) (hS : ∀ ς ∈ S, ς.card ≤ dc (P := params x) b)
    (t : (Ltr b S).Term) (δ : GCell x C b S.length) :
    (sentSet (Ltr b S) t δ).card ≤ Q B C x ^ 6 := by
  have h4 : 4096 ≤ Q B C x := Q_ge B C x 4096 le_rfl
  have p56 := le_pow_succ_of (B := B) (C := C) (x := x) (a := Q B C x ^ 5) le_rfl 16 (by norm_num)
  simp only [Nat.reduceAdd] at p56
  have p15 : Q B C x ≤ Q B C x ^ 5 := Nat.le_self_pow (by norm_num) _
  rcases δ with v | q | c | u | ς | q
  · refine (card_sentT_le t _ _ fun l hl hs => sendT_task_mem v l hl hs).trans ?_
    have := card_recSend (m := S.length) (B := B) hb v
    omega
  · refine (card_sentT_le t _ ∅ fun l hl hs => ?_).trans (by simp)
    have htk := hl.2
    cases l <;> (revert htk hs; simp [TrialKind, sndR])
  · refine (card_sentT_le t _ ∅ fun l hl hs => ?_).trans (by simp)
    cases l <;> exact absurd hs (by simp [sndR])
  · refine (card_sentT_le t _ ∅ fun l hl hs => ?_).trans (by simp)
    cases l <;> exact absurd hs (by simp [sndR])
  · refine (card_sentT_le t _ ((univ.filter fun q => posOf b q ∈ S.get ς).image (RL.request ς))
      fun l hl hs => ?_).trans ?_
    · cases l
      case request ς' q =>
        simp only [sndR, Sum.inr.injEq, Sum.inl.injEq] at hs
        subst hs
        exact mem_image.2 ⟨q, mem_filter.2 ⟨mem_univ _, hl.1.1⟩, rfl⟩
      all_goals exact absurd hs (by simp [sndR])
    · refine card_image_le.trans ((card_pos_in _).trans ?_)
      have := hS _ (List.get_mem S ς)
      have := dc_le_Q (B := B) hb
      omega
  · refine (card_sentT_le t _ {RL.base .tl q, RL.base .hd q} fun l hl hs => ?_).trans
      (card_le_two.trans (by omega))
    cases l
    case base s q' =>
      simp only [sndR, Sum.inr.injEq] at hs
      subst hs
      cases s <;> simp
    all_goals exact absurd hs (by simp [sndR])

end Enc8PayloadG

end G

end PaperII.Batch8
