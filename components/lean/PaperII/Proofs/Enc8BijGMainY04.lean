import PaperII.Proofs.Enc8BijGMainY03

/-! `enc:bijection` (Part G), vertex part: **the received assembly payloads.** In every term of
`ℒ_{𝔟,F,𝔛}`, the assembly payloads that a vertex `z` receives (on links from other cells, and from
the vertices of its own task cell) are exactly the triples `(z', k, E_{z'}(out_{z'}, ·))` of the
vertices `z'` with a local value whose pointer is `(z, k)` (`inA`): a pointer is always a potential
link, as `CompShapeG` asks `(z', z)` to be a pair of `pot_k` with `1 ≤ k` and `z ≠ z'`. -/

set_option linter.unusedSimpArgs false

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch5.Enc PaperII.Batch6 Enc8PotEmbed Enc8CopyGraph

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)}

/-- The assembly payload sent by `z'` in a vertex part: target, type and node word. -/
def asmOut (vp : VP b) (z' : PV x C b) : Option (PV x C b × ℕ × List Bool) :=
  match vAt vp z' with
  | some val => val.1.2.ptr.map fun q => (q.1, (q.2 : ℕ), nodeWordG b z' (val.1.2.out z') val.1.2.recs)
  | none => none

/-- The payload received by `z` from `z'`, if any. -/
def asmTo (vp : VP b) (z z' : PV x C b) : Option (PV x C b × ℕ × List Bool) :=
  match asmOut vp z' with
  | some m => if m.1 = z then some (z', m.2.1, m.2.2) else none
  | none => none

/-- **The assembly payloads received by `z`.** -/
def inA (vp : VP b) (z : PV x C b) : Finset (PV x C b × ℕ × List Bool) :=
  ((univ : Finset (PV x C b)).image (asmTo vp z)).filterMap id (fun _ _ _ h h' => by
    simp only [id, Option.mem_def] at h h'; rw [h, h'])

lemma mem_inA {vp : VP b} {z : PV x C b} {m : PV x C b × ℕ × List Bool} :
    m ∈ inA vp z ↔ ∃ z' val, vAt vp z' = some val ∧ ∃ kk : Fin (KmaxG x + 1),
      val.1.2.ptr = some (z, kk) ∧ m = (z', (kk : ℕ), nodeWordG b z' (val.1.2.out z') val.1.2.recs) := by
  unfold inA
  simp only [mem_filterMap, mem_image, mem_univ, true_and, id]
  constructor
  · rintro ⟨_, ⟨z', rfl⟩, h⟩
    unfold asmTo asmOut at h
    cases hv : vAt vp z' with
    | none => rw [hv] at h; cases h
    | some val =>
      rw [hv] at h
      cases hp : val.1.2.ptr with
      | none => simp [hp] at h
      | some q =>
        obtain ⟨p, kk⟩ := q
        simp only [hp, Option.map_some] at h
        split_ifs at h with hq
        obtain rfl := Option.some.inj h
        subst hq
        exact ⟨z', val, hv, kk, hp, rfl⟩
  · rintro ⟨z', val, hv, kk, hp, rfl⟩
    refine ⟨asmTo vp z z', ⟨z', rfl⟩, ?_⟩
    unfold asmTo asmOut
    rw [hv]; simp [hp]

/-! ### Potential vertices of kind `1` -/

lemma pkey_kind1 {z : PV x C b} (hk : pKind z = 1) : pkey z = [1, pA z, 0, 0, 0, 0, 0] := by
  rw [pkey_eq_potKey]
  unfold potKey pcode keyCode
  have : (pkey z).getD 0 0 = 1 := hk
  simp only [this]
  rfl

lemma port_unique {z z' : PV x C b} (hk : pKind z = 1) (hk' : pKind z' = 1) (h : pA z = pA z') : z = z' :=
  Enc8PayloadG.pkey_inj (by rw [pkey_kind1 hk, pkey_kind1 hk', h])

lemma portV_eq {z : PV x C b} (hk : pKind z = 1) {q : ℕ} (hq : pA z = q) :
    ∃ zz : AtPort b q, portV (b := b) q = some zz ∧ zz.1 = z := by
  unfold portV
  have h : ∃ z' : PV x C b, pKind z' = 1 ∧ pA z' = q := ⟨z, hk, hq⟩
  rw [dif_pos h]
  exact ⟨_, rfl, port_unique h.choose_spec.1 hk (h.choose_spec.2.trans hq.symm)⟩

lemma vcell_port {m : ℕ} {z : PV x C b} (hk : pKind z = 1) (h : pA z < 2 * (keyData x C).r') :
    (vcell z : GCell x C b m) = .inr (.inl ⟨pA z, h⟩) := by
  unfold vcell; rw [dif_pos ⟨hk, h⟩]

lemma vcell_task {m : ℕ} {z : PV x C b} (hk : pKind z ≠ 1) : (vcell z : GCell x C b m) = .inl (pTask z) := by
  unfold vcell; rw [dif_neg (fun h => hk h.1)]

/-! ### Received payloads -/

variable {S : List (Row (keyData x C))} {X : Expo.Cand (nPV x C b)}

lemma rcvM_eq (t : (Lsys b S X).Term) (δ : GCell x C b S.length) (l : RL x C b S.length) :
    rcvM t δ l = if OKm S l ∧ rcvR l = δ then payM b S.length l (t (sndR l)) else none := by
  unfold rcvM; split_ifs <;> rfl

/-- The local value of the sender of an assembly link of type `asmT` is read at its task cell. -/
lemma vAt_vpOf_task (t : (Lsys b S X).Term) {z : PV x C b} (h1 : pKind z ≠ 1) :
    vAt (vpOf t) z = (t (.inl (pTask z))).2 ⟨z, rfl, h1⟩ := by
  unfold vAt; rw [dif_pos h1]; rfl

/-- The assembly payloads of potential links into a vertex are those of `inA`, besides the vertices of
the receiving cell. -/
lemma okm_asmT {kk : Fin (KmaxG x + 1)} {z' z : PV x C b} (h1 : pKind z' ≠ 1) {val : VValG b z'}
    (hp : val.1.2.ptr = some (z, kk)) (hne : (vcell z : GCell x C b S.length) ≠ .inl (pTask z')) :
    OKm S (.asmT kk z' z) := by
  obtain ⟨-, -, -, -, -, -, hpt⟩ := val.2.2
  obtain ⟨-, hk1, hpp, -⟩ := hpt z kk hp
  refine ⟨?_, hne⟩
  show pKind z' ≠ 1 ∧ 1 ≤ (kk : ℕ) ∧ (pcode z', pcode z) ∈ potPairs x C b kk
  exact ⟨h1, hk1, hpp⟩

lemma okm_asmP {kk : Fin (KmaxG x + 1)} {z' z : PV x C b} (h1 : pKind z' = 1)
    {q : Fin (2 * (keyData x C).r')} (hq : pA z' = q) {val : VValG b z'}
    (hp : val.1.2.ptr = some (z, kk)) (hne : (vcell z : GCell x C b S.length) ≠ .inr (.inl q)) :
    OKm S (.asmP kk q z) := by
  obtain ⟨-, -, -, -, -, -, hpt⟩ := val.2.2
  obtain ⟨-, hk1, hpp, -⟩ := hpt z kk hp
  refine ⟨?_, hne⟩
  show 1 ≤ (kk : ℕ) ∧ ∃ z : PV x C b, pKind z = 1 ∧ pA z = q ∧ (pcode z, pcode _) ∈ potPairs x C b kk
  exact ⟨hk1, z', h1, hq, hpp⟩

/-- **The assembly payloads received at a vertex of a task cell.** -/
theorem rcA_task (t : (Lsys b S X).Term) (v : Fin (keyData x C).n) (z : AtTask b v) :
    rcAext b (rcvM t (.inl v)) z.1 ∪ ((univ : Finset (Fin (KmaxG x + 1) × AtTask b v)).filter fun q =>
      ∃ val, (t (.inl v)).2 q.2 = some val ∧ val.1.2.ptr = some (z.1, q.1)).image (fun q =>
        (q.2.1, (q.1 : ℕ), match (t (.inl v)).2 q.2 with
          | some val => nodeWordG b q.2.1 (val.1.2.out q.2.1) val.1.2.recs
          | none => [])) = inA (vpOf t) z.1 := by
  obtain ⟨z, hzv, hzk⟩ := z
  have hvc : (vcell z : GCell x C b S.length) = .inl v := by rw [vcell_task hzk, hzv]
  ext m
  rw [mem_inA]
  simp only [rcAext, mem_union, mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ((⟨⟨kk, z'⟩, hs, rfl⟩ | ⟨⟨kk, q⟩, ⟨hs, hpv⟩, rfl⟩) | ⟨⟨kk, ⟨z', hz'v, hz'k⟩⟩, ⟨val, hval, hp⟩, rfl⟩)
    · rw [rcvM_eq] at hs ⊢
      split_ifs at hs ⊢ with hc
      swap
      · simp at hs
      obtain ⟨h1, val, hval, hp⟩ := Enc8PayloadG.payM_asmT_some hs
      refine ⟨z', val, ?_, kk, hp, ?_⟩
      · rw [vAt_vpOf_task t h1]; exact hval
      · simp only [payM_asmT_eq h1 hval hp, Option.getD_some]
    · rw [rcvM_eq] at hs ⊢
      split_ifs at hs ⊢ with hc
      swap
      · simp at hs
      obtain ⟨zz, hzz, hp⟩ := Enc8PayloadG.payM_asmP_some hs
      refine ⟨zz.1, _, vAt_port (vpOf t) zz, kk, hp, ?_⟩
      simp only [hzz, Option.map_some, Option.getD_some, payM_asmP_eq hzz hp]
      rfl
    · refine ⟨z', val, ?_, kk, hp, ?_⟩
      · subst hz'v; rw [vAt_vpOf_task t hz'k]; exact hval
      · simp only [hval]
  · rintro ⟨z', val, hval, kk, hp, rfl⟩
    by_cases hk : pKind z' = 1
    · -- a permanent port: an `asmP` link
      have h2 : pA z' < 2 * (keyData x C).r' := by
        unfold vAt at hval; rw [dif_neg (by simp [hk])] at hval
        split_ifs at hval with h2
        · exact h2
      obtain ⟨q, hq⟩ : ∃ q : Fin (2 * (keyData x C).r'), pA z' = (q : ℕ) := ⟨⟨pA z', h2⟩, (Fin.val_mk h2).symm⟩
      obtain ⟨zz, hzz, hzz1⟩ := portV_eq hk hq
      subst hzz1
      have e1 := hval.symm.trans (vAt_port (vpOf t) zz)
      obtain rfl := Option.some.inj e1
      have hne : (vcell z : GCell x C b S.length) ≠ .inr (.inl q) := by rw [hvc]; simp
      have hok := okm_asmP (S := S) hk hq hp hne
      have hpay := payM_asmP_eq (m := S.length) (f := (t (.inr (.inl q)) : PX b q)) hzz hp
      have hrc : rcvR (RL.asmP (b := b) (m := S.length) kk q z) = .inl v := hvc
      have hsnd : sndR (RL.asmP (b := b) (m := S.length) kk q z) = .inr (.inl q) := rfl
      left; right
      refine ⟨(kk, q), ⟨?_, by rw [hzz]; rfl⟩, ?_⟩
      · rw [rcvM_eq, if_pos ⟨hok, hrc⟩]
        change (payM b S.length (.asmP kk q z) (t (.inr (.inl q)) : PX b q)).isSome = true
        rw [hpay]; rfl
      · rw [rcvM_eq, if_pos ⟨hok, hrc⟩]
        change (((portV (b := b) (q : ℕ)).map Subtype.val).getD z, (kk : ℕ),
          (payM b S.length (.asmP kk q z) (t (.inr (.inl q)) : PX b q)).getD []) = _
        rw [hpay, hzz]; rfl
    · rw [vAt_vpOf_task t hk] at hval
      by_cases hv : pTask z' = v
      · -- the same task cell
        right
        subst hv
        refine ⟨(kk, ⟨z', rfl, hk⟩), ⟨val, hval, hp⟩, ?_⟩
        simp only [hval]
      · -- another task cell: an `asmT` link
        have hne : (vcell z : GCell x C b S.length) ≠ .inl (pTask z') := by
          rw [hvc]; intro h; exact hv (Sum.inl.inj h).symm
        have hok := okm_asmT (S := S) hk hp hne
        have hpay := payM_asmT_eq (m := S.length) (c := t (.inl (pTask z'))) hk hval hp
        left; left
        have hrc : rcvR (RL.asmT (b := b) (m := S.length) kk z' z) = .inl v := by
          rw [show rcvR (RL.asmT (b := b) (m := S.length) kk z' z) = vcell z from rfl, hvc]
        refine ⟨(kk, z'), ?_, ?_⟩
        · rw [rcvM_eq, if_pos ⟨hok, hrc⟩]
          exact Option.isSome_iff_exists.2 ⟨_, hpay⟩
        · rw [rcvM_eq, if_pos ⟨hok, hrc⟩]
          change (z', (kk : ℕ), (payM b S.length (.asmT kk z' z) (t (.inl (pTask z')))).getD []) = _
          rw [hpay]; rfl

/-- **The assembly payloads received at the vertex of a port cell.** -/
theorem rcA_port (t : (Lsys b S X).Term) (q : Fin (2 * (keyData x C).r')) (zz : AtPort b q) :
    rcAext b (rcvM t (.inr (.inl q))) zz.1 = inA (vpOf t) zz.1 := by
  obtain ⟨z, hzk, hzq⟩ := zz
  have hvc : (vcell z : GCell x C b S.length) = .inr (.inl q) := by
    have h2 : pA z < 2 * (keyData x C).r' := by rw [hzq]; exact q.2
    rw [vcell_port hzk h2]; congr 2; exact Fin.ext ((Fin.val_mk h2).trans hzq)
  ext m
  rw [mem_inA]
  simp only [rcAext, mem_union, mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro (⟨⟨kk, z'⟩, hs, rfl⟩ | ⟨⟨kk, q'⟩, ⟨hs, hpv⟩, rfl⟩)
    · rw [rcvM_eq] at hs ⊢
      split_ifs at hs ⊢ with hc
      swap
      · simp at hs
      obtain ⟨h1, val, hval, hp⟩ := Enc8PayloadG.payM_asmT_some hs
      refine ⟨z', val, ?_, kk, hp, ?_⟩
      · rw [vAt_vpOf_task t h1]; exact hval
      · simp only [payM_asmT_eq h1 hval hp, Option.getD_some]
    · rw [rcvM_eq] at hs ⊢
      split_ifs at hs ⊢ with hc
      swap
      · simp at hs
      obtain ⟨zz, hzz, hp⟩ := Enc8PayloadG.payM_asmP_some hs
      refine ⟨zz.1, _, vAt_port (vpOf t) zz, kk, hp, ?_⟩
      simp only [hzz, Option.map_some, Option.getD_some, payM_asmP_eq hzz hp]
      rfl
  · rintro ⟨z', val, hval, kk, hp, rfl⟩
    have hz'z : z' ≠ z := by
      obtain ⟨-, -, -, -, -, -, hpt⟩ := val.2.2
      exact fun h => (hpt z kk hp).1 h.symm
    by_cases hk : pKind z' = 1
    · have h2 : pA z' < 2 * (keyData x C).r' := by
        unfold vAt at hval; rw [dif_neg (by simp [hk])] at hval
        split_ifs at hval with h2
        · exact h2
      obtain ⟨q', hq⟩ : ∃ q' : Fin (2 * (keyData x C).r'), pA z' = (q' : ℕ) := ⟨⟨pA z', h2⟩, (Fin.val_mk h2).symm⟩
      obtain ⟨zz, hzz, hzz1⟩ := portV_eq hk hq
      subst hzz1
      have e1 := hval.symm.trans (vAt_port (vpOf t) zz)
      obtain rfl := Option.some.inj e1
      have hne : (vcell z : GCell x C b S.length) ≠ .inr (.inl q') := by
        rw [hvc]; intro h
        have : (q : ℕ) = q' := congrArg Fin.val (Sum.inl.inj (Sum.inr.inj h))
        exact hz'z (port_unique hk hzk (by rw [hq, ← this, hzq]))
      have hok := okm_asmP (S := S) hk hq hp hne
      have hpay := payM_asmP_eq (m := S.length) (f := (t (.inr (.inl q')) : PX b q')) hzz hp
      have hrc : rcvR (RL.asmP (b := b) (m := S.length) kk q' z) = .inr (.inl q) := hvc
      have hsnd : sndR (RL.asmP (b := b) (m := S.length) kk q' z) = .inr (.inl q') := rfl
      right
      refine ⟨(kk, q'), ⟨?_, by rw [hzz]; rfl⟩, ?_⟩
      · rw [rcvM_eq, if_pos ⟨hok, hrc⟩]
        change (payM b S.length (.asmP kk q' z) (t (.inr (.inl q')) : PX b q')).isSome = true
        rw [hpay]; rfl
      · rw [rcvM_eq, if_pos ⟨hok, hrc⟩]
        change (((portV (b := b) (q' : ℕ)).map Subtype.val).getD z, (kk : ℕ),
          (payM b S.length (.asmP kk q' z) (t (.inr (.inl q')) : PX b q')).getD []) = _
        rw [hpay, hzz]; rfl
    · rw [vAt_vpOf_task t hk] at hval
      have hne : (vcell z : GCell x C b S.length) ≠ .inl (pTask z') := by rw [hvc]; simp
      have hok := okm_asmT (S := S) hk hp hne
      have hpay := payM_asmT_eq (m := S.length) (c := t (.inl (pTask z'))) hk hval hp
      have hrc : rcvR (RL.asmT (b := b) (m := S.length) kk z' z) = .inr (.inl q) := by
        rw [show rcvR (RL.asmT (b := b) (m := S.length) kk z' z) = vcell z from rfl, hvc]
      left
      refine ⟨(kk, z'), ?_, ?_⟩
      · rw [rcvM_eq, if_pos ⟨hok, hrc⟩]
        exact Option.isSome_iff_exists.2 ⟨_, hpay⟩
      · rw [rcvM_eq, if_pos ⟨hok, hrc⟩]
        change (z', (kk : ℕ), (payM b S.length (.asmT kk z' z) (t (.inl (pTask z')))).getD []) = _
        rw [hpay]; rfl

end

end PaperII.Batch8.G.BijG

#print axioms PaperII.Batch8.G.BijG.rcA_task
#print axioms PaperII.Batch8.G.BijG.rcA_port
