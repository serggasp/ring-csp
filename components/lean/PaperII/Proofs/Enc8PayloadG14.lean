/-
Paper II, Appendix A, Part G, `enc:payload`, part (c), receiving: *edge* links from hosted ports
(the issuer's port is determined by the receiving port), links into port, constraint, test and
position cells (apart from *assembly* links).
-/
import PaperII.Proofs.Enc8PayloadG13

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

/-! ### The issuer's port -/

lemma issuer_unique {z1 z2 : PV x C b} (h1 : IsIssuerPort z1) (h2 : IsIssuerPort z2)
    (e : (pkey z1).take 5 = (pkey z2).take 5) : z1 = z2 := by
  apply pkey_inj
  unfold IsIssuerPort pKind at h1 h2
  rw [← (pcode_spec z1).2] at h1 e ⊢
  rw [← (pcode_spec z2).2] at h2 e ⊢
  rcases mem_Vpot_cases (pcode_spec z1).1 with ⟨w, -, c1⟩ | ⟨q, -, c1⟩ | ⟨i, -, ρ, -, y, w, k, -, -, -, c1⟩ <;>
    rw [c1] at h1 e ⊢ <;> simp [potKey] at h1
  rcases mem_Vpot_cases (pcode_spec z2).1 with ⟨w', -, c2⟩ | ⟨q', -, c2⟩ |
      ⟨i', -, ρ', -, y', w', k', -, -, -, c2⟩ <;>
    rw [c2] at h2 e ⊢ <;> simp [potKey] at h2
  simp [potKey] at e ⊢
  obtain ⟨e1, e2, e3, e4⟩ := e
  have hw : (w : ℕ) = w' := by rw [← h1, ← h2]; exact e3
  simp_all

/-- The receiving port of an *edge* link from a hosted port. -/
def tgtE : RL x C b m → Option (PV x C b)
  | .edgeH _ z' => some z'
  | _ => none

lemma isEdgeH_spec {l : RL x C b m} (h : isEdgeH l = true) : ∃ z z', l = .edgeH z z' := by
  cases l <;> simp [isEdgeH] at h
  exact ⟨_, _, rfl⟩

lemma card_recv_edgeH {S : List (Row (keyData x C))} {X : Expo.Cand (nPV x C b)}
    (hb : b ∈ extBranches (keyData x C) (params x)) (t : (Lsys b S X).Term) (v : Fin (keyData x C).n) :
    ((recvSet (Lsys b S X) t (.inl v)).filter fun ψ => isEdgeH ψ.1 = true).card ≤ Q B C x ^ 4 := by
  refine (card_le_card_of_injOn (fun ψ => tgtE ψ.1)
    (t := (univ : Finset (AtTask b v)).image fun z => some z.1) ?_ ?_).trans
    (card_image_le.trans (by simpa using card_atTask hb v (B := B)))
  · rintro ⟨l, hl⟩ hψ
    simp only [recvSet, coe_filter, mem_filter, mem_univ, true_and, Set.mem_setOf_eq] at hψ
    obtain ⟨⟨hr, -⟩, he⟩ := hψ
    cases l
    case edgeH z z' =>
      have hr' : pTask z' = v := Sum.inl.inj hr
      have hk := hl.1
      refine mem_coe.2 (mem_image.2 ⟨⟨z', hr', by rw [hk.2.1]; omega⟩, mem_univ _, rfl⟩)
    all_goals exact absurd he (by simp [isEdgeH])
  · rintro ⟨l, hl⟩ hψ ⟨l', hl'⟩ hψ' e
    simp only [recvSet, coe_filter, mem_filter, mem_univ, true_and, Set.mem_setOf_eq] at hψ hψ'
    obtain ⟨z1, z1', rfl⟩ := isEdgeH_spec hψ.2
    obtain ⟨z2, z2', rfl⟩ := isEdgeH_spec hψ'.2
    simp only [tgtE, Option.some.injEq] at e
    subst e
    have k1 := hl.1
    have k2 := hl'.1
    have : z1 = z2 := issuer_unique k1.1 k2.1 (k1.2.2.1.trans k2.2.2.1.symm)
    subst this
    rfl

/-! ### Port cells -/

lemma lastPerm_inl {v : Fin (keyData x C).n} {q : Fin (2 * (keyData x C).r')}
    (h : lastPerm b v = .inl q) : ∃ z : PV x C b, pKind z = 1 ∧ pTask z = v ∧ pA z = q := by
  unfold lastPerm at h
  split at h
  · rename_i z hz
    split_ifs at h with h'
    have hm : z ∈ permOf b v := List.mem_of_getLast? hz
    unfold permOf at hm
    rw [mem_sort, mem_filter] at hm
    refine ⟨z, hm.2.1, hm.2.2, ?_⟩
    cases h; rfl
  · cases h

lemma lastPerm_inj {v v' : Fin (keyData x C).n} {q : Fin (2 * (keyData x C).r')}
    (h : lastPerm b v = .inl q) (h' : lastPerm b v' = .inl q) : v = v' := by
  obtain ⟨z, a1, a2, a3⟩ := lastPerm_inl h
  obtain ⟨z', b1, b2, b3⟩ := lastPerm_inl h'
  have := Fintype.card_le_one_iff.1 (card_atPort (b := b) q) ⟨z, a1, a3⟩ ⟨z', b1, b3⟩
  have e : z = z' := congrArg Subtype.val this
  rw [← a2, ← b2, e]

variable (b m) in
/-- The links into the port cell `q` other than *assembly* links. -/
noncomputable def portRecv (q : Fin (2 * (keyData x C).r')) : Finset (RL x C b m) :=
  (univ.filter fun t : Fin (keyData x C).r' => 2 * (t : ℕ) + 1 = q).image RL.edgeP ∪
  (univ.filter fun v : Fin (keyData x C).n => lastPerm b v = .inl q).image RL.copy

lemma card_portRecv (q : Fin (2 * (keyData x C).r')) : (portRecv b m q).card ≤ 2 := by
  unfold portRecv
  refine (card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans (card_le_one.2 ?_))
    (card_image_le.trans (card_le_one.2 ?_)))
  · intro a ha a' ha'
    simp only [mem_filter, mem_univ, true_and] at ha ha'
    exact Fin.ext (by omega)
  · intro a ha a' ha'
    simp only [mem_filter, mem_univ, true_and] at ha ha'
    exact lastPerm_inj ha ha'

lemma recv_port_mem {S : List (Row (keyData x C))} (q : Fin (2 * (keyData x C).r')) (l : RL x C b S.length)
    (hl : OKm S l) (hr : rcvR l = .inr (.inl q)) (ha : isAsm l = false) : l ∈ portRecv b S.length q := by
  unfold portRecv
  simp only [mem_union]
  cases l
  case edgeP t =>
    left
    have e := congrArg Fin.val (Sum.inl.inj (Sum.inr.inj hr))
    exact mem_image.2 ⟨t, mem_filter.2 ⟨mem_univ _, e⟩, rfl⟩
  case copy v =>
    right
    refine mem_image.2 ⟨v, mem_filter.2 ⟨mem_univ _, ?_⟩, rfl⟩
    simp only [rcvR] at hr
    split at hr
    · rename_i q' hq; rw [hq]; cases hr; rfl
    · cases hr
  case outcome t =>
    exfalso
    have hd : (testDest (x := x) t).isSome := hl.1
    simp only [rcvR, destCellG] at hr
    revert hr hd
    cases testDest (x := x) t with
    | none => simp
    | some d => cases d <;> simp
  case dummy v =>
    exfalso; simp only [rcvR] at hr; split_ifs at hr <;> cases hr
  all_goals (revert ha hr; simp [isAsm, rcvR])

/-! ### Constraint and test cells -/

lemma testsD_lt (t : Fin (keyData x C).r') : (t : ℕ) < (testsD x).length := by
  have h1 := t.2
  have h2 : (keyData x C).r' = (testsD x).length := r'_eqG x C
  omega

lemma testDest_eq (t : Fin (keyData x C).r') :
    testDest (x := x) (t : ℕ) = some ((testsD x)[(t : ℕ)]'(testsD_lt t)).2.2 := by
  unfold testDest
  rw [List.getElem?_eq_getElem (testsD_lt t)]
  rfl

lemma card_tests_dest (d : DestG x) :
    (univ.filter fun t : Fin (keyData x C).r' => testDest (x := x) (t : ℕ) = some d).card ≤
      (testsD x).countP fun q => decide (q.2.2 = d) := by
  rw [← Batch7.Proofs.card_idx]
  refine card_le_card_of_injOn (Fin.cast (r'_eqG x C)) (fun t ht => ?_) (fun t _ t' _ e => ?_)
  · simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at ht ⊢
    rw [testDest_eq] at ht
    have := Option.some.inj ht
    simp only [decide_eq_true_eq]
    exact this
  · exact Fin.cast_injective _ e

lemma recv_outcome_mem {S : List (Row (keyData x C))} {d : DestG x} (l : RL x C b S.length)
    (hl : OKm S l) (hr : rcvR l = (match d with | .inl c => .inr (.inr (.inl c)) | .inr u => .inr (.inr (.inr (.inl u))))) :
    l ∈ (univ.filter fun t : Fin (keyData x C).r' => testDest (x := x) (t : ℕ) = some d).image RL.outcome := by
  cases l
  case outcome t =>
    refine mem_image.2 ⟨t, mem_filter.2 ⟨mem_univ _, ?_⟩, rfl⟩
    have hd : (testDest (x := x) t).isSome := hl.1
    simp only [rcvR, destCellG] at hr
    revert hr hd
    cases testDest (x := x) t with
    | none => simp
    | some d' =>
      intro hr _
      cases d <;> cases d' <;> simp_all
  all_goals (exfalso; revert hr; cases d <;> simp only [rcvR, vcell] <;> (try split) <;>
    (try split_ifs) <;> simp)

/-! ### Position cells -/

lemma card_rows_with (S : List (Row (keyData x C))) (p : Fin (keyData x C).n × Fin (keyData x C).n) :
    (univ.filter fun ς : Fin S.length => p ∈ S.get ς).card = load S p := by
  have := Batch7.Proofs.card_idx S (fun ς => decide (p ∈ ς))
  simpa [load] using this

end Enc8PayloadG

end G

end PaperII.Batch8
