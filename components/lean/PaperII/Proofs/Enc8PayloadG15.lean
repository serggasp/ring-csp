/-
Paper II, Appendix A, Part G, `enc:payload`, part (c), receiving *assembly* links in a locally valid
term: a vertex receives them only if present and active, from distinct senders of its stored set.
-/
import PaperII.Proofs.Enc8PayloadG14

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

lemma decNodeG_mem {w : PV x C b} {p : List Bool} {r} (h : decNodeG w p = some r) : w ∈ r.1 := by
  unfold decNodeG at h
  split at h
  · rename_i hh
    cases h
    exact hh.choose_spec.choose_spec.1
  · cases h

lemma pA_lt_of_kind1 {z : PV x C b} (h : pKind z = 1) : pA z < 2 * (keyData x C).r' := by
  rw [pKind_eq] at h
  rw [pA_eq]
  rcases mem_Vpot_cases (pcode_spec z).1 with ⟨w, -, e⟩ | ⟨q, hq, e⟩ | ⟨i, -, ρ, -, y, w, k, -, -, -, e⟩
  · rw [e] at h; simp at h
  · rw [e]; exact hq
  · rw [e] at h; simp at h

lemma vcell_task {p : PV x C b} {v : Fin (keyData x C).n} (h : (vcell p : GCell x C b m) = .inl v) :
    pKind p ≠ 1 ∧ pTask p = v := by
  unfold vcell at h
  by_cases h1 : pKind p = 1 ∧ pA p < 2 * (keyData x C).r'
  · rw [dif_pos h1] at h; exact (Sum.inr_ne_inl h).elim
  · rw [dif_neg h1] at h
    exact ⟨fun hk => h1 ⟨hk, pA_lt_of_kind1 hk⟩, Sum.inl.inj h⟩

lemma vcell_port {p : PV x C b} {q : Fin (2 * (keyData x C).r')} (h : (vcell p : GCell x C b m) = .inr (.inl q)) :
    pKind p = 1 ∧ pA p = q := by
  unfold vcell at h
  by_cases h1 : pKind p = 1 ∧ pA p < 2 * (keyData x C).r'
  · rw [dif_pos h1] at h
    simp only [Sum.inr.injEq, Sum.inl.injEq] at h
    subst h
    exact ⟨h1.1, (Fin.val_mk h1.2).symm⟩
  · rw [dif_neg h1] at h; simp only [reduceCtorEq] at h

/-- The receiver and the sender of an *assembly* link. -/
noncomputable def asmKey : RL x C b m → Option (PV x C b × PV x C b)
  | .asmT _ z p => some (p, z)
  | .asmP _ q p => (portV (b := b) (q : ℕ)).map fun zz => (p, zz.1)
  | _ => none

/-- The received payloads seen by the checks of the cell `δ` in the term `t`. -/
noncomputable def rdOf {S : List (Row (keyData x C))} (t : (δ : GCell x C b S.length) → LVm b S.length δ)
    (δ : GCell x C b S.length) (l : RL x C b S.length) : Option (List Bool) :=
  if h : OKm S l ∧ rcvR l = δ then payM b S.length l (t (sndR l)) else none

lemma valid_task {S : List (Row (keyData x C))} {X : Expo.Cand (nPV x C b)} {t : (Lsys b S X).Term}
    (ht : (Lsys b S X).Valid t) (v : Fin (keyData x C).n) :
    VertChk b S.length X v (t (.inl v)).1 (t (.inl v)).2 (rdOf t (.inl v)) :=
  (of_decide_eq_true (ht (.inl v))).2

lemma rdOf_eq {S : List (Row (keyData x C))} (t : (δ : GCell x C b S.length) → LVm b S.length δ)
    {δ : GCell x C b S.length} {l : RL x C b S.length} (hl : OKm S l) (hr : rcvR l = δ) :
    rdOf t δ l = payM b S.length l (t (sndR l)) := dif_pos ⟨hl, hr⟩

/-- The receiver–sender pairs of a task cell allowed by the stored sets. -/
noncomputable def asmTargetT {S : List (Row (keyData x C))} (t : (δ : GCell x C b S.length) → LVm b S.length δ)
    (v : Fin (keyData x C).n) : Finset (Option (PV x C b × PV x C b)) :=
  (univ : Finset (AtTask b v)).biUnion fun P =>
    (match (t (.inl v)).2 P with
      | some val => val.1.2.S
      | none => ∅).image fun s => some (P.1, s)

lemma card_asmTargetT (hb : b ∈ extBranches (keyData x C) (params x)) {S : List (Row (keyData x C))}
    (t : (δ : GCell x C b S.length) → LVm b S.length δ) (v : Fin (keyData x C).n) :
    (asmTargetT t v).card ≤ Q B C x ^ 4 * Q B C x := by
  unfold asmTargetT
  have h1 : ∀ P : AtTask b v, ((match (t (.inl v)).2 P with
      | some val => val.1.2.S
      | none => ∅).image fun s => some (P.1, s)).card ≤ Q B C x := by
    intro P
    refine card_image_le.trans ?_
    split
    · rename_i val _
      exact (card_le_massG _).trans (val.2.2.2.2.1.trans Be_le_Q)
    · simp
  calc _ ≤ ∑ P : AtTask b v, Q B C x := card_biUnion_le.trans (sum_le_sum fun P _ => h1 P)
    _ ≤ Q B C x ^ 4 * Q B C x := by
      simp only [sum_const, card_univ, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (card_atTask hb v (B := B))

lemma mem_S_of_rcA {X : Expo.Cand (nPV x C b)} {z : PV x C b} {p : PrimG x C} {c : CompG b}
    {nb : ESlot → Option (PV x C b)} {rcE : Option (List Bool)} {rcA : Finset (PV x C b × ℕ × List Bool)}
    (vc : VChecks567G b X z p c nb rcE rcA) {q : PV x C b × ℕ × List Bool} (hq : q ∈ rcA) : q.1 ∈ c.S := by
  by_cases hact : c.act = true
  · obtain ⟨dec, hdec, -, -, -, -, hS, -⟩ := vc.c6 hact
    rw [hS]
    exact mem_insert_of_mem (mem_biUnion.2 ⟨q, hq, decNodeG_mem (hdec q hq)⟩)
  · have h0 := (vc.a2 (by simpa using hact)).2
    rw [h0] at hq
    exact absurd hq (notMem_empty _)

lemma vert_rcAext {X : Expo.Cand (nPV x C b)} {v : Fin (keyData x C).n} {core : TaskCore x C} {vs : VS b v}
    {rd : RL x C b m → Option (List Bool)} (h : VertChk b m X v core vs rd) (z : AtTask b v)
    {q : PV x C b × ℕ × List Bool} (hq : q ∈ rcAext b rd z.1) : ∃ val, vs z = some val ∧ q.1 ∈ val.1.2.S := by
  obtain ⟨-, -, -, g4, -, -, g7⟩ := h
  cases hvs : vs z with
  | none =>
    have h0 := g4 z hvs
    rw [Finset.eq_empty_iff_forall_notMem] at h0
    exact absurd (mem_union_left _ hq) (h0 q)
  | some val =>
    exact ⟨val, rfl, mem_S_of_rcA (g7 z val hvs).2 (mem_union_left _ hq)⟩

lemma asm_task_mem {S : List (Row (keyData x C))} {X : Expo.Cand (nPV x C b)} {t : (Lsys b S X).Term}
    (ht : (Lsys b S X).Valid t) (v : Fin (keyData x C).n) (l : RL x C b S.length) (hl : OKm S l)
    (hr : rcvR l = .inl v) (hp : (payM b S.length l (t (sndR l))).isSome) (ha : isAsm l = true) :
    asmKey l ∈ asmTargetT t v := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hp
  have hrd := rdOf_eq t hl hr
  have key : ∀ (p z0 : PV x C b) (kk : ℕ), rcvR l = vcell p → asmKey l = some (p, z0) →
      (z0, kk, w) ∈ rcAext b (rdOf t (.inl v)) p → asmKey l ∈ asmTargetT t v := by
    intro p z0 kk hrp hkey hel
    rw [hrp] at hr
    obtain ⟨hk, hpt⟩ := vcell_task hr
    let P : AtTask b v := ⟨p, hpt, hk⟩
    obtain ⟨val, hvs, hz⟩ := vert_rcAext (valid_task ht v) P hel
    rw [hkey]
    unfold asmTargetT
    refine mem_biUnion.2 ⟨P, mem_univ _, ?_⟩
    rw [hvs]
    exact mem_image.2 ⟨z0, hz, rfl⟩
  cases l
  case asmT kk z p =>
    refine key p z kk rfl rfl ?_
    unfold rcAext
    refine mem_union_left _ (mem_image.2 ⟨(kk, z), mem_filter.2 ⟨mem_univ _, ?_⟩, ?_⟩)
    · show (rdOf t (.inl v) (.asmT kk z p)).isSome
      rw [hrd, hw]; rfl
    · show (z, (kk : ℕ), (rdOf t (.inl v) (.asmT kk z p)).getD []) = (z, (kk : ℕ), w)
      rw [hrd, hw]; rfl
  case asmP kk q p =>
    obtain ⟨zz, hzz, -⟩ := payM_asmP_some hp
    refine key p zz.1 kk rfl (by simp only [asmKey, hzz, Option.map_some]) ?_
    unfold rcAext
    refine mem_union_right _ (mem_image.2 ⟨(kk, q), mem_filter.2 ⟨mem_univ _, ?_, by rw [hzz]; rfl⟩, ?_⟩)
    · show (rdOf t (.inl v) (.asmP kk q p)).isSome
      rw [hrd, hw]; rfl
    · show ((((portV (b := b) (q : ℕ)).map Subtype.val)).getD p, (kk : ℕ),
        (rdOf t (.inl v) (.asmP kk q p)).getD []) = (zz.1, (kk : ℕ), w)
      rw [hrd, hw, hzz]; rfl
  all_goals exact absurd ha (by simp [isAsm])

end Enc8PayloadG

end G

end PaperII.Batch8
