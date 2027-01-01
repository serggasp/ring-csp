import PaperII.Proofs.Enc8BijGMainEncC

/-! `enc:bijection` (Part G): **the assembly kind of a term of `ℒ_{𝔟,F,𝔛}` read on its vertex
part.** Every *assembly* link is sent by one vertex `z` (of a task cell, or the vertex of a port
cell) whose pointer is `ptr_z = (p, k)`, with the node word `E_z(out_z, ·)` as payload, and every
vertex sends at most one. So the assembly weight `Σ_k 2^k cnt_k` of the outer data is at most
`asmWt` (the sum of `2^k` over the vertices with `ptr_z = (·, k)`) and the length of the assembly
kind is at most `asmLen` (the sum of the lengths of the node words of the vertices with a pointer);
both read only the vertex part. -/

set_option linter.unusedSimpArgs false

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)}

/-- A permanent port as the vertex of its port cell. -/
def atP (z : PV x C b) (h : pKind z = 1) (h' : pA z < 2 * (keyData x C).r') :
    AtPort b ((⟨pA z, h'⟩ : Fin (2 * (keyData x C).r')) : ℕ) := ⟨z, h, (Fin.val_mk h').symm⟩

/-- The local value of a potential vertex in a vertex part: its slot at its task cell, or the value
of the port cell of a permanent port. -/
def vAt (vp : VP b) (z : PV x C b) : Option (VValG b z) :=
  if h : pKind z ≠ 1 then vp.1 (pTask z) ⟨z, rfl, h⟩
  else if h' : pA z < 2 * (keyData x C).r' then
    some (vp.2.1 ⟨pA z, h'⟩ (atP z (Decidable.of_not_not h) h'))
  else none

/-- The assembly weight of a vertex: `2^k` if `ptr_z = (·, k)`. -/
def wAt (vp : VP b) (z : PV x C b) : ℕ :=
  match vAt vp z with
  | some val => match val.1.2.ptr with
    | some q => 2 ^ (q.2 : ℕ)
    | none => 0
  | none => 0

/-- The assembly length of a vertex: the length of its node word `E_z(out_z, ·)` if it has a
pointer. -/
def lAt (vp : VP b) (z : PV x C b) : ℕ :=
  match vAt vp z with
  | some val => if val.1.2.ptr.isSome then (nodeWordG b z (val.1.2.out z) val.1.2.recs).length else 0
  | none => 0

variable (b) in
/-- **The assembly weight of a vertex part**: `Σ_z 2^{k_z}` over the vertices with `ptr_z = (·, k_z)`. -/
def asmWt (vp : VP b) : ℕ := ∑ z, wAt vp z

variable (b) in
/-- **The assembly length of a vertex part**: the total length of the node words of the vertices with
a pointer. -/
def asmLen (vp : VP b) : ℕ := ∑ z, lAt vp z

lemma vAt_task (vp : VP b) {v : Fin (keyData x C).n} (z : AtTask b v) : vAt vp z.1 = vp.1 v z := by
  obtain ⟨z, rfl, h⟩ := z
  unfold vAt
  rw [dif_pos h]

lemma px_congr (vp : VP b) {q q' : Fin (2 * (keyData x C).r')} (e : q = q') (z : PV x C b)
    (h1 : pKind z = 1) (h2 : pA z = q) (h2' : pA z = q') :
    (vp.2.1 q ⟨z, h1, h2⟩ : VValG b z) = (vp.2.1 q' ⟨z, h1, h2'⟩ : VValG b z) := by
  subst e
  rfl

lemma vAt_port (vp : VP b) {q : Fin (2 * (keyData x C).r')} (z : AtPort b q) :
    vAt vp z.1 = some (vp.2.1 q z) := by
  obtain ⟨z, h1, h2⟩ := z
  have h' : pA z < 2 * (keyData x C).r' := h2 ▸ q.2
  unfold vAt
  rw [dif_neg (by simp [h1]), dif_pos h']
  exact congrArg some (px_congr vp (Fin.ext ((Fin.val_mk h').trans h2)) z h1 (Fin.val_mk h').symm h2)

/-- The sending vertex of an assembly link. -/
def sndV {m : ℕ} : RL x C b m → Option (PV x C b)
  | .asmT _ z _ => some z
  | .asmP _ q _ => (portV (b := b) (q : ℕ)).map Subtype.val
  | _ => none

lemma awG_asm (kk : Fin (KmaxG x + 1)) : awG x (tyMk 8 kk) = 2 ^ (kk : ℕ) := by
  unfold awG tyMk
  have h1 : (kk : ℕ) < tyB x := by unfold tyB; omega
  simp [Nat.mod_eq_of_lt h1]

lemma payM_asmT_eq {m : ℕ} {kk : Fin (KmaxG x + 1)} {zz p : PV x C b}
    {c : TaskCore x C × VS b (pTask zz)} (h1 : pKind zz ≠ 1) {val : VValG b zz}
    (hv : c.2 ⟨zz, rfl, h1⟩ = some val) (hp : val.1.2.ptr = some (p, kk)) :
    payM b m (.asmT kk zz p) c = some (nodeWordG b zz (val.1.2.out zz) val.1.2.recs) := by
  simp only [payM]
  rw [dif_pos h1, hv]
  simp [hp]

lemma payM_asmP_eq {m : ℕ} {kk : Fin (KmaxG x + 1)} {q : Fin (2 * (keyData x C).r')} {p : PV x C b}
    {f : PX b q} {zz : AtPort b q} (hz : portV (b := b) (q : ℕ) = some zz)
    (hp : (f zz).1.2.ptr = some (p, kk)) :
    payM b m (.asmP kk q p) f = some (nodeWordG b zz.1 ((f zz).1.2.out zz.1) (f zz).1.2.recs) := by
  simp only [payM]
  rw [hz]
  simp [hp]

/-- **A paid assembly link is sent by a vertex with a pointer**, its weight and payload length are
those of the vertex. -/
lemma paid_asm {S : List (Row (keyData x C))} {X : Expo.Cand (nPV x C b)} (t : (Lsys b S X).Term)
    {ψ : (Lsys b S X).Link} (hψ : ψ ∈ paidP (Lsys b S X) t (fun ϑ => kindT ϑ = 4)) :
    ∃ z, sndV ψ.1 = some z ∧ ∃ val, vAt (vpOf t) z = some val ∧ val.1.2.ptr.isSome ∧
      awG x (tyR ψ.1) = wAt (vpOf t) z ∧ plen (Lsys b S X) t ψ = lAt (vpOf t) z := by
  simp only [paidP, mem_filter, mem_univ, true_and] at hψ
  obtain ⟨hk, hp⟩ := hψ
  obtain ⟨l, hl⟩ := ψ
  change kindT (tyR l) = 4 at hk
  change (payM b S.length l (t (sndR l))).isSome at hp
  have hpl : plen (Lsys b S X) t ⟨l, hl⟩ = ((payM b S.length l (t (sndR l))).map List.length).getD 0 := rfl
  rw [hpl]
  change ∃ z, sndV l = some z ∧ ∃ val, vAt (vpOf t) z = some val ∧ val.1.2.ptr.isSome ∧
      awG x (tyR l) = wAt (vpOf t) z ∧ ((payM b S.length l (t (sndR l))).map List.length).getD 0 = lAt (vpOf t) z
  clear hpl
  rcases kind4_cases l hk with ⟨kk, z, p, rfl⟩ | ⟨kk, q, p, rfl⟩
  · obtain ⟨h1, val, hval, hptr⟩ := Enc8PayloadG.payM_asmT_some hp
    have hv : vAt (vpOf t) z = some val := by
      unfold vAt; rw [dif_pos h1]; exact hval
    have he := payM_asmT_eq (m := S.length) (c := t (sndR (RL.asmT kk z p))) h1 hval hptr
    rw [he]
    refine ⟨z, rfl, val, hv, by rw [hptr]; rfl, ?_, ?_⟩
    · rw [show tyR (RL.asmT (b := b) (m := S.length) kk z p) = tyMk 8 kk from rfl, awG_asm]
      unfold wAt; rw [hv]; simp only [hptr]
    · unfold lAt; rw [hv]
      simp only [hptr, Option.isSome_some, if_true, Option.getD_some, Option.map_some]
  · obtain ⟨zz, hzz, hptr⟩ := Enc8PayloadG.payM_asmP_some hp
    have he := payM_asmP_eq (m := S.length) (f := t (sndR (RL.asmP kk q p))) hzz hptr
    rw [he]
    replace hptr : ((t (.inr (.inl q)) : PX b q) zz).1.2.ptr = some (p, kk) := hptr
    have hv : vAt (vpOf t) zz.1 = some ((t (.inr (.inl q)) : PX b q) zz) := vAt_port (vpOf t) zz
    refine ⟨zz.1, by simp [sndV, hzz], _, hv, by rw [hptr]; rfl, ?_, ?_⟩
    · rw [show tyR (RL.asmP (b := b) (m := S.length) kk q p) = tyMk 8 kk from rfl, awG_asm]
      unfold wAt; rw [hv]; simp only [hptr]
    · unfold lAt; rw [hv]
      simp only [hptr, Option.isSome_some, if_true, Option.getD_some, Option.map_some]
      rfl

/-- **The sending vertex is injective on the paid assembly links.** -/
lemma sndV_inj {S : List (Row (keyData x C))} {X : Expo.Cand (nPV x C b)} (t : (Lsys b S X).Term) :
    Set.InjOn (fun ψ : (Lsys b S X).Link => sndV ψ.1)
      ↑(paidP (Lsys b S X) t (fun ϑ => kindT ϑ = 4)) := by
  intro ψ hψ ψ' hψ' e
  simp only [paidP, coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hψ hψ'
  obtain ⟨hk, hp⟩ := hψ
  obtain ⟨hk', hp'⟩ := hψ'
  obtain ⟨l, hl⟩ := ψ
  obtain ⟨l', hl'⟩ := ψ'
  change kindT (tyR l) = 4 at hk
  change kindT (tyR l') = 4 at hk'
  change (payM b S.length l (t (sndR l))).isSome at hp
  change (payM b S.length l' (t (sndR l'))).isSome at hp'
  change sndV l = sndV l' at e
  apply Subtype.ext
  change l = l'
  rcases kind4_cases l hk with ⟨kk, z, p, rfl⟩ | ⟨kk, q, p, rfl⟩ <;>
  rcases kind4_cases l' hk' with ⟨kk', z', p', rfl⟩ | ⟨kk', q', p', rfl⟩
  · simp only [sndV, Option.some.injEq] at e
    subst e
    obtain ⟨h1, val, hval, hptr⟩ := Enc8PayloadG.payM_asmT_some hp
    obtain ⟨h1', val', hval', hptr'⟩ := Enc8PayloadG.payM_asmT_some hp'
    have e1 : (t (.inl (pTask z))).2 ⟨z, rfl, h1⟩ = some val := hval
    have e2 : (t (.inl (pTask z))).2 ⟨z, rfl, h1⟩ = some val' := hval'
    have e3 : val = val' := Option.some.inj (e1.symm.trans e2)
    subst e3
    rw [hptr] at hptr'
    simp only [Option.some.injEq, Prod.mk.injEq] at hptr'
    obtain ⟨rfl, rfl⟩ := hptr'
    rfl
  · obtain ⟨h1, -⟩ := Enc8PayloadG.payM_asmT_some hp
    obtain ⟨zz', hzz', -⟩ := Enc8PayloadG.payM_asmP_some hp'
    simp only [sndV, hzz', Option.map_some, Option.some.injEq] at e
    exact absurd (e ▸ zz'.2.1) h1
  · obtain ⟨zz, hzz, -⟩ := Enc8PayloadG.payM_asmP_some hp
    obtain ⟨h1', -⟩ := Enc8PayloadG.payM_asmT_some hp'
    simp only [sndV, hzz, Option.map_some, Option.some.injEq] at e
    exact absurd (e ▸ zz.2.1) h1'
  · obtain ⟨zz, hzz, hptr⟩ := Enc8PayloadG.payM_asmP_some hp
    obtain ⟨zz', hzz', hptr'⟩ := Enc8PayloadG.payM_asmP_some hp'
    simp only [sndV, hzz, hzz', Option.map_some, Option.some.injEq] at e
    have hq : q = q' := Fin.ext (zz.2.2.symm.trans ((congrArg pA e).trans zz'.2.2))
    subst hq
    rw [hzz] at hzz'
    cases hzz'
    have e1 : ((t (.inr (.inl q)) : PX b q) zz).1.2.ptr = some (p, kk) := hptr
    have e2 : ((t (.inr (.inl q)) : PX b q) zz).1.2.ptr = some (p', kk') := hptr'
    rw [e1] at e2
    simp only [Option.some.injEq, Prod.mk.injEq] at e2
    obtain ⟨rfl, rfl⟩ := e2
    rfl

lemma elim_of_eq {α : Type*} {o : Option α} {z : α} (h : o = some z) (g : α → ℕ) : o.elim 0 g = g z := by
  subst h; rfl

/-- A sum over a set through a map into `Option α` injective where it is not `none`, of a function
vanishing at `none`, is at most the sum over all of `α`. -/
lemma sum_opt_le {β α : Type*} [Fintype α] [DecidableEq α] (P : Finset β) (f : β → Option α)
    (g : α → ℕ) (hf : Set.InjOn f ↑P) :
    ∑ ψ ∈ P, (f ψ).elim 0 g ≤ ∑ a, g a := by
  rw [← sum_image (f := fun o : Option α => o.elim 0 g) (fun a ha a' ha' e => hf ha ha' e)]
  calc ∑ o ∈ P.image f, o.elim 0 g ≤ ∑ o : Option α, o.elim 0 g :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
    _ = ∑ a, g a := by rw [Fintype.sum_option]; simp

/-- **The assembly weight of the outer data is at most `asmWt` of the vertex part.** -/
theorem asm_wt_le {S : List (Row (keyData x C))} {X : Expo.Cand (nPV x C b)} (t : (Lsys b S X).Term) :
    ∑ γ : (Lsys b S X).Chan, awG x γ.1.2.2 * ((Lsys b S X).outer t).cnt γ ≤ asmWt b (vpOf t) := by
  have h0 : ∀ γ : (Lsys b S X).Chan, awG x γ.1.2.2 * ((Lsys b S X).outer t).cnt γ =
      if kindT γ.1.2.2 = 4 then ∑ ψ ∈ paidOn (Lsys b S X) t γ, awG x ((Lsys b S X).ty ψ) else 0 := by
    intro γ
    split_ifs with h
    · rw [cnt_eq, mul_comm, ← smul_eq_mul, ← sum_const]
      refine sum_congr rfl fun ψ hψ => ?_
      rw [(mem_paidOn (Lsys b S X)).1 hψ |>.1]
    · have : awG x γ.1.2.2 = 0 := by
        unfold awG; rw [if_neg]; intro h8; apply h; unfold kindT; rw [h8]; rfl
      rw [this, zero_mul]
  have h1 : ∀ ψ ∈ paidP (Lsys b S X) t (fun ϑ => kindT ϑ = 4), awG x ((Lsys b S X).ty ψ) =
      (sndV ψ.1).elim 0 (wAt (vpOf t)) := by
    intro ψ hψ
    obtain ⟨z, hz, -, -, -, hw, -⟩ := paid_asm t hψ
    have e1 : (sndV ψ.1).elim 0 (wAt (vpOf t)) = wAt (vpOf t) z := elim_of_eq hz _
    have e0 : (Lsys b S X).ty ψ = tyR ψ.1 := rfl
    rw [e1, e0, hw]
  calc ∑ γ : (Lsys b S X).Chan, awG x γ.1.2.2 * ((Lsys b S X).outer t).cnt γ
      = ∑ γ : (Lsys b S X).Chan, (if kindT γ.1.2.2 = 4 then
          ∑ ψ ∈ paidOn (Lsys b S X) t γ, awG x ((Lsys b S X).ty ψ) else 0) := sum_congr rfl fun γ _ => h0 γ
    _ = ∑ γ ∈ univ.filter (fun γ : (Lsys b S X).Chan => kindT γ.1.2.2 = 4),
          ∑ ψ ∈ paidOn (Lsys b S X) t γ, awG x ((Lsys b S X).ty ψ) := (sum_filter _ _).symm
    _ = ∑ ψ ∈ (univ.filter (fun γ : (Lsys b S X).Chan => kindT γ.1.2.2 = 4)).biUnion
          (paidOn (Lsys b S X) t), awG x ((Lsys b S X).ty ψ) :=
        (sum_biUnion fun γ _ γ' _ h => paidOn_disj (Lsys b S X) t h).symm
    _ ≤ ∑ ψ ∈ paidP (Lsys b S X) t (fun ϑ => kindT ϑ = 4), awG x ((Lsys b S X).ty ψ) := by
        refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => Nat.zero_le _
        convert biUnion_paidOn_sub (Lsys b S X) t (fun ϑ => kindT ϑ = 4) using 2
        ext γ; simp
    _ = ∑ ψ ∈ paidP (Lsys b S X) t (fun ϑ => kindT ϑ = 4), (sndV ψ.1).elim 0 (wAt (vpOf t)) :=
        sum_congr rfl h1
    _ ≤ asmWt b (vpOf t) := sum_opt_le _ (fun ψ : (Lsys b S X).Link => sndV ψ.1) _ (sndV_inj t)

/-- **The length of the assembly kind of the outer data is at most `asmLen` of the vertex part.** -/
theorem asm_len_le {S : List (Row (keyData x C))} {X : Expo.Cand (nPV x C b)} (t : (Lsys b S X).Term) :
    ∑ γ ∈ univ.filter (fun γ : (Lsys b S X).Chan => kindT γ.1.2.2 = 4), ((Lsys b S X).outer t).len γ ≤
      asmLen b (vpOf t) := by
  have h1 : ∀ ψ ∈ paidP (Lsys b S X) t (fun ϑ => kindT ϑ = 4), plen (Lsys b S X) t ψ =
      (sndV ψ.1).elim 0 (lAt (vpOf t)) := by
    intro ψ hψ
    obtain ⟨z, hz, -, -, -, -, hl⟩ := paid_asm t hψ
    have e1 : (sndV ψ.1).elim 0 (lAt (vpOf t)) = lAt (vpOf t) z := elim_of_eq hz _
    rw [e1, hl]
  have h := sum_len_le (Lsys b S X) t (fun ϑ => kindT ϑ = 4)
  calc ∑ γ ∈ univ.filter (fun γ : (Lsys b S X).Chan => kindT γ.1.2.2 = 4), ((Lsys b S X).outer t).len γ
      ≤ ∑ ψ ∈ paidP (Lsys b S X) t (fun ϑ => kindT ϑ = 4), plen (Lsys b S X) t ψ := by
        convert h using 2
        ext γ; simp
    _ = ∑ ψ ∈ paidP (Lsys b S X) t (fun ϑ => kindT ϑ = 4), (sndV ψ.1).elim 0 (lAt (vpOf t)) :=
        sum_congr rfl h1
    _ ≤ asmLen b (vpOf t) := sum_opt_le _ (fun ψ : (Lsys b S X).Link => sndV ψ.1) _ (sndV_inj t)

end

end PaperII.Batch8.G.BijG

#print axioms PaperII.Batch8.G.BijG.asm_wt_le
#print axioms PaperII.Batch8.G.BijG.asm_len_le
