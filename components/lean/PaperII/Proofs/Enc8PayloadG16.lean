/-
Paper II, Appendix A, Part G, `enc:payload`, part (c): counting the *assembly* links received by a
task cell or a port cell of a locally valid term.
-/
import PaperII.Proofs.Enc8PayloadG15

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

/-- The receiver, the sender, the type and the kind of an assembly link. -/
noncomputable def asmTag : RL x C b m → Option (PV x C b × PV x C b) × Fin (KmaxG x + 1) × Bool
  | .asmT kk z p => (some (p, z), kk, false)
  | .asmP kk q p => ((portV (b := b) (q : ℕ)).map fun zz => (p, zz.1), kk, true)
  | _ => (none, 0, false)

lemma asmTag_inj {l l' : RL x C b m} (ha : isAsm l = true) (ha' : isAsm l' = true)
    (hp : ∀ kk q p, l = .asmP kk q p → (portV (b := b) (q : ℕ)).isSome)
    (hp' : ∀ kk q p, l' = .asmP kk q p → (portV (b := b) (q : ℕ)).isSome)
    (e : asmTag l = asmTag l') : l = l' := by
  cases l <;> cases l' <;> simp only [isAsm, Bool.false_eq_true] at ha ha' <;>
    simp only [asmTag, Prod.mk.injEq, Option.some.injEq, Bool.false_eq_true, and_false,
      false_and, reduceCtorEq] at e
  · obtain ⟨⟨rfl, rfl⟩, rfl, -⟩ := e
    rfl
  · rename_i kk q p kk' q' p'
    obtain ⟨e1, rfl, -⟩ := e
    obtain ⟨zz, hzz⟩ := Option.isSome_iff_exists.1 (hp kk q p rfl)
    obtain ⟨zz', hzz'⟩ := Option.isSome_iff_exists.1 (hp' kk q' p' rfl)
    rw [hzz, hzz'] at e1
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at e1
    obtain ⟨rfl, e2⟩ := e1
    have hq : q = q' := Fin.ext (zz.2.2.symm.trans ((congrArg pA e2).trans zz'.2.2))
    subst hq
    rfl

lemma asmP_portV {S : List (Row (keyData x C))} {X : Expo.Cand (nPV x C b)} {t : (Lsys b S X).Term}
    {ψ : (Lsys b S X).Link} (hψ : ((Lsys b S X).pay ψ (t ((Lsys b S X).snd ψ))).isSome) :
    ∀ kk q p, ψ.1 = .asmP kk q p → (portV (b := b) (q : ℕ)).isSome := by
  obtain ⟨l, hl⟩ := ψ
  intro kk q p e
  simp only at e
  subst e
  obtain ⟨zz, hzz, -⟩ := payM_asmP_some (m := S.length) hψ
  rw [hzz]; rfl

lemma card_recv_asm_task {S : List (Row (keyData x C))} {X : Expo.Cand (nPV x C b)}
    (hb : b ∈ extBranches (keyData x C) (params x)) {t : (Lsys b S X).Term} (ht : (Lsys b S X).Valid t)
    (v : Fin (keyData x C).n) :
    ((recvSet (Lsys b S X) t (.inl v)).filter fun ψ => isAsm ψ.1 = true).card ≤
      Q B C x ^ 4 * Q B C x * ((Q B C x + 1) * 2) := by
  refine (card_le_card_of_injOn (fun ψ => asmTag ψ.1)
    (t := asmTargetT t v ×ˢ (univ ×ˢ univ)) ?_ ?_).trans ?_
  · rintro ⟨l, hl⟩ hψ
    simp only [recvSet, coe_filter, mem_filter, mem_univ, true_and, Set.mem_setOf_eq] at hψ
    obtain ⟨⟨hr, hp⟩, ha⟩ := hψ
    have hm := asm_task_mem ht v l hl hr hp ha
    refine mem_coe.2 (mem_product.2 ⟨?_, mem_product.2 ⟨mem_univ _, mem_univ _⟩⟩)
    cases l
    case asmT kk z p => exact hm
    case asmP kk q p => exact hm
    all_goals exact absurd ha (by simp [isAsm])
  · rintro ψ hψ ψ' hψ' e
    simp only [recvSet, coe_filter, mem_filter, mem_univ, true_and, Set.mem_setOf_eq] at hψ hψ'
    exact Subtype.ext (asmTag_inj hψ.2 hψ'.2 (asmP_portV hψ.1.2) (asmP_portV hψ'.1.2) e)
  · rw [card_product, card_product, card_univ, card_univ, Fintype.card_fin, Fintype.card_bool]
    exact Nat.mul_le_mul (card_asmTargetT hb t v) (Nat.mul_le_mul_right _ (Nat.succ_le_succ Kmax_le))

lemma valid_port {S : List (Row (keyData x C))} {X : Expo.Cand (nPV x C b)} {t : (Lsys b S X).Term}
    (ht : (Lsys b S X).Valid t) (q : Fin (2 * (keyData x C).r')) (zz : AtPort b (q : ℕ))
    (hzz : portV (b := b) (q : ℕ) = some zz) :
    ∃ nb rcE, VChecks567G b X zz.1 ((t (.inr (.inl q)) : PX b q) zz).1.1 ((t (.inr (.inl q)) : PX b q) zz).1.2
      nb rcE (rcAext b (rdOf t (.inr (.inl q))) zz.1) := by
  have h := of_decide_eq_true (ht (.inr (.inl q)))
  revert h
  generalize hrd : (fun l => if h : OKm S l ∧ rcvR l = (.inr (.inl q) : GCell x C b S.length) then
    payM b S.length l (t (sndR l)) else none) = rd
  have hrd' : rd = rdOf t (.inr (.inl q)) := hrd.symm
  subst hrd'
  intro h
  simp only [ChkM] at h
  split at h
  · rename_i zz' hzz'
    rw [hzz] at hzz'
    cases hzz'
    exact ⟨_, _, h.2⟩
  · rename_i hn
    rw [hzz] at hn
    cases hn

/-- The receiver–sender pairs allowed at a port cell. -/
noncomputable def asmTargetP {S : List (Row (keyData x C))} (t : (δ : GCell x C b S.length) → LVm b S.length δ)
    (q : Fin (2 * (keyData x C).r')) : Finset (Option (PV x C b × PV x C b)) :=
  match portV (b := b) (q : ℕ) with
  | some zz => (((t (.inr (.inl q)) : PX b q) zz).1.2.S).image fun s => some (zz.1, s)
  | none => ∅

lemma card_asmTargetP {S : List (Row (keyData x C))} (t : (δ : GCell x C b S.length) → LVm b S.length δ)
    (q : Fin (2 * (keyData x C).r')) : (asmTargetP t q).card ≤ Q B C x := by
  unfold asmTargetP
  split
  · rename_i zz _
    exact card_image_le.trans ((card_le_massG _).trans
      (((t (.inr (.inl q)) : PX b q) zz).2.2.2.2.1.trans Be_le_Q))
  · simp

lemma atPort_eq {q : ℕ} (z z' : AtPort b q) : z = z' :=
  Fintype.card_le_one_iff.1 (card_atPort q) z z'

lemma asm_port_mem {S : List (Row (keyData x C))} {X : Expo.Cand (nPV x C b)} {t : (Lsys b S X).Term}
    (ht : (Lsys b S X).Valid t) (q : Fin (2 * (keyData x C).r')) (l : RL x C b S.length) (hl : OKm S l)
    (hr : rcvR l = .inr (.inl q)) (hp : (payM b S.length l (t (sndR l))).isSome) (ha : isAsm l = true) :
    asmKey l ∈ asmTargetP t q := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hp
  have hrd := rdOf_eq t hl hr
  have key : ∀ (p z0 : PV x C b) (kk : ℕ), rcvR l = vcell p → asmKey l = some (p, z0) →
      (z0, kk, w) ∈ rcAext b (rdOf t (.inr (.inl q))) p → asmKey l ∈ asmTargetP t q := by
    intro p z0 kk hrp hkey hel
    rw [hrp] at hr
    obtain ⟨hk, hpq⟩ := vcell_port hr
    let P : AtPort b (q : ℕ) := ⟨p, hk, hpq⟩
    have hex : ∃ z : PV x C b, pKind z = 1 ∧ pA z = (q : ℕ) := ⟨p, hk, hpq⟩
    obtain ⟨zz, hzz⟩ : ∃ zz, portV (b := b) (q : ℕ) = some zz := ⟨_, dif_pos hex⟩
    have hP : zz = P := atPort_eq _ _
    obtain ⟨nb, rcE, vc⟩ := valid_port ht q zz hzz
    rw [hP] at vc
    have hz := mem_S_of_rcA vc hel
    rw [hkey]
    unfold asmTargetP
    split
    · rename_i zz' hzz'
      have : zz' = P := atPort_eq _ _
      subst this
      exact mem_image.2 ⟨z0, hz, rfl⟩
    · rename_i hn
      rw [hzz] at hn; cases hn
  cases l
  case asmT kk z p =>
    refine key p z kk rfl rfl ?_
    unfold rcAext
    refine mem_union_left _ (mem_image.2 ⟨(kk, z), mem_filter.2 ⟨mem_univ _, ?_⟩, ?_⟩)
    · show (rdOf t (.inr (.inl q)) (.asmT kk z p)).isSome
      rw [hrd, hw]; rfl
    · show (z, (kk : ℕ), (rdOf t (.inr (.inl q)) (.asmT kk z p)).getD []) = (z, (kk : ℕ), w)
      rw [hrd, hw]; rfl
  case asmP kk q' p =>
    obtain ⟨zz, hzz, -⟩ := payM_asmP_some hp
    refine key p zz.1 kk rfl (by simp only [asmKey, hzz, Option.map_some]) ?_
    unfold rcAext
    refine mem_union_right _ (mem_image.2 ⟨(kk, q'), mem_filter.2 ⟨mem_univ _, ?_, by rw [hzz]; rfl⟩, ?_⟩)
    · show (rdOf t (.inr (.inl q)) (.asmP kk q' p)).isSome
      rw [hrd, hw]; rfl
    · show ((((portV (b := b) (q' : ℕ)).map Subtype.val)).getD p, (kk : ℕ),
        (rdOf t (.inr (.inl q)) (.asmP kk q' p)).getD []) = (zz.1, (kk : ℕ), w)
      rw [hrd, hw, hzz]; rfl
  all_goals exact absurd ha (by simp [isAsm])

lemma card_recv_asm_port {S : List (Row (keyData x C))} {X : Expo.Cand (nPV x C b)}
    {t : (Lsys b S X).Term} (ht : (Lsys b S X).Valid t) (q : Fin (2 * (keyData x C).r')) :
    ((recvSet (Lsys b S X) t (.inr (.inl q))).filter fun ψ => isAsm ψ.1 = true).card ≤
      Q B C x * ((Q B C x + 1) * 2) := by
  refine (card_le_card_of_injOn (fun ψ => asmTag ψ.1)
    (t := asmTargetP t q ×ˢ (univ ×ˢ univ)) ?_ ?_).trans ?_
  · rintro ⟨l, hl⟩ hψ
    simp only [recvSet, coe_filter, mem_filter, mem_univ, true_and, Set.mem_setOf_eq] at hψ
    obtain ⟨⟨hr, hp⟩, ha⟩ := hψ
    have hm := asm_port_mem ht q l hl hr hp ha
    refine mem_coe.2 (mem_product.2 ⟨?_, mem_product.2 ⟨mem_univ _, mem_univ _⟩⟩)
    cases l
    case asmT kk z p => exact hm
    case asmP kk q p => exact hm
    all_goals exact absurd ha (by simp [isAsm])
  · rintro ψ hψ ψ' hψ' e
    simp only [recvSet, coe_filter, mem_filter, mem_univ, true_and, Set.mem_setOf_eq] at hψ hψ'
    exact Subtype.ext (asmTag_inj hψ.2 hψ'.2 (asmP_portV hψ.1.2) (asmP_portV hψ'.1.2) e)
  · rw [card_product, card_product, card_univ, card_univ, Fintype.card_fin, Fintype.card_bool]
    exact Nat.mul_le_mul (card_asmTargetP t q) (Nat.mul_le_mul_right _ (Nat.succ_le_succ Kmax_le))

end Enc8PayloadG

end G

end PaperII.Batch8
