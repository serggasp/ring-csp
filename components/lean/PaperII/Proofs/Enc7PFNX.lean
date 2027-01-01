import PaperII.Proofs.Enc7PFVars
import PaperII.Proofs.Enc7PFBall
import PaperII.Proofs.Enc7Payload

/-! `enc:parameters-fixed`, the counts for `ℒ_{F,𝔛}`: the number of variables and the scope
sizes of `𝒬_o` for admissible outer data, in closed form (natural numbers). -/

namespace PaperII.Batch7.Proofs

open PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6 PaperII.Batch7 PaperII.Batch7.PF
open Loc Loc.LocalSystem

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ}

section Adm

variable {B : ℕ} {X : Expo.Cand (nV x)} {o : (Lsys x C X).OuterData}

lemma mem_potLinks (γ : (Lsys x C X).Chan) (ψ : (Lsys x C X).Link) :
    ψ ∈ (Lsys x C X).potLinks γ ↔
      ty x ψ = γ.1.2.2 ∧ blk x (snd x ψ) = γ.1.1 ∧ blk x (rcv x ψ) = γ.1.2.1 := by
  unfold Loc.LocalSystem.potLinks
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and]
  rfl

omit X in
lemma potCells_le' (g g' : Fin (J x)) (θ : PF.Ty x) (P : Finset (Link x))
    (hP : ∀ ψ, ψ ∈ P ↔ ty x ψ = θ ∧ blk x (snd x ψ) = g ∧ blk x (rcv x ψ) = g') :
    potCells x g g' θ ≤ P.card := by
  unfold potCells
  refine le_trans (Finset.card_le_card ?_) (Finset.card_image_le (s := P) (f := snd x))
  intro δ hδ
  have h := (Finset.mem_filter.1 hδ).2
  cases h.2 with
  | intro ψ hψ =>
    exact Finset.mem_image.2 ⟨ψ, (hP ψ).2 ⟨hψ.2.1,
      (congrArg (blk x) hψ.1).trans h.1, hψ.2.2⟩, hψ.1⟩

lemma potCells_le (γ : (Lsys x C X).Chan) :
    potCells x γ.1.1 γ.1.2.1 γ.1.2.2 ≤ ((Lsys x C X).potLinks γ).card :=
  potCells_le' _ _ _ _ (mem_potLinks γ)

lemma adm_cnt_le (h : Admissible x C B X o) (γ : (Lsys x C X).Chan) :
    o.cnt γ ≤ ((Lsys x C X).potLinks γ).card := (h.2.1 γ).1.trans (potCells_le γ)

lemma adm_len_zero (h : Admissible x C B X o) (γ : (Lsys x C X).Chan) :
    o.cnt γ = 0 → o.len γ = 0 := fun h0 => by
  have := (h.2.1 γ).2; rw [h0, zero_mul] at this; omega

lemma adm_nonempty (h : Admissible x C B X o) (γ : (Lsys x C X).Chan) :
    ((Lsys x C X).domain o γ).Nonempty :=
  domain_nonempty _ o γ (adm_len_zero h γ) (adm_cnt_le h γ)

end Adm

/-! ### Links by type -/

lemma edge_links_card (P : Finset (Link x)) (hP : ∀ ψ ∈ P, ty x ψ = none) :
    P.card ≤ M1 x := by
  rcases Nat.eq_zero_or_pos (M1 x) with h0 | hpos
  · refine (Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem ?_)).le.trans (Nat.zero_le _)
    rintro ⟨l, hl⟩ hm
    have := hP _ hm
    rcases l with e | t | q <;> simp [PF.ty] at this
    exact absurd e.2 (by omega)
  refine (Finset.card_le_card_of_injOn (t := (Finset.univ : Finset (Fin (M1 x))))
    (fun ψ => match ψ.1 with | .inl e => e | _ => ⟨0, hpos⟩)
    (fun _ _ => by simp) ?_).trans (by simp)
  intro ψ hψ ψ' hψ' h
  have hψ := hP ψ hψ
  have hψ' := hP ψ' hψ'
  obtain ⟨l, hl⟩ := ψ
  obtain ⟨l', hl'⟩ := ψ'
  rcases l with e | t | q <;> simp [PF.ty] at hψ
  rcases l' with e' | t' | q' <;> simp [PF.ty] at hψ'
  simp only at h
  subst h; rfl

lemma outcome_links_card (P : Finset (Link x)) (hP : ∀ ψ ∈ P, ty x ψ = some none) :
    P.card ≤ r' x := by
  rcases Nat.eq_zero_or_pos (r' x) with h0 | hpos
  · refine (Finset.card_eq_zero.2 (Finset.eq_empty_of_forall_notMem ?_)).le.trans (Nat.zero_le _)
    rintro ⟨l, hl⟩ hm
    have := hP _ hm
    rcases l with e | t | q <;> simp [PF.ty] at this
    exact absurd t.2 (by omega)
  refine (Finset.card_le_card_of_injOn (t := (Finset.univ : Finset (Fin (r' x))))
    (fun ψ => match ψ.1 with | .inr (.inl t) => t | _ => ⟨0, hpos⟩)
    (fun _ _ => by simp) ?_).trans (by simp)
  intro ψ hψ ψ' hψ' h
  have hψ := hP ψ hψ
  have hψ' := hP ψ' hψ'
  obtain ⟨l, hl⟩ := ψ
  obtain ⟨l', hl'⟩ := ψ'
  rcases l with e | t | q <;> simp [PF.ty] at hψ
  rcases l' with e' | t' | q' <;> simp [PF.ty] at hψ'
  simp only at h
  subst h; rfl

/-- The constant `a_θ` and exponent `m_θ` of the potential links of type `θ`. -/
def aTy : PF.Ty x → ℕ
  | none => M1 x
  | some none => r' x
  | some (some _) => 3 * nV x

/-- The weight of a type in the last condition of admissibility. -/
def wTy : PF.Ty x → ℕ
  | some (some kk) => 2 ^ (kk : ℕ)
  | _ => 0

lemma links_ty_le (θ : PF.Ty x) (P : Finset (Link x)) (hP : ∀ ψ ∈ P, ty x ψ = θ) :
    P.card ≤ aTy θ * 2 ^ (2 * wTy θ) := by
  rcases θ with _ | _ | kk
  · simpa [aTy, wTy] using edge_links_card P hP
  · simpa [aTy, wTy] using outcome_links_card P hP
  · have := (Finset.card_le_card (t := Finset.univ.filter fun ψ : Link x =>
      ty x ψ = some (some kk)) (fun ψ hψ => Finset.mem_filter.2 ⟨Finset.mem_univ _, hP ψ hψ⟩)).trans
      (asm_links_card x kk)
    simp only [aTy, wTy]
    have e : 2 ^ (2 * 2 ^ (kk : ℕ)) = 2 ^ (2 ^ ((kk : ℕ) + 1)) := by rw [pow_succ, mul_comm]
    rw [e]; linarith

/-! ### The number of variables -/

/-- The closed-form bound on the number of variables (without the terms `J(J - 1)`). -/
def NB (C : ℕ) (x : RedInput) : ℕ :=
  k x + 2 * (M1 x + r' x + (Kmax x + 1) * (3 * nV x)) + 2 * (4 ^ ℓ0 x * dd x * nV x) +
    3 * (lenMax x C 0 + lenMax x C 1 + lenMax x C 2) +
    2 * (cntMax x 0 + cntMax x 1 + cntMax x 2)

lemma sum_aTy : ∑ θ : PF.Ty x, aTy θ = M1 x + r' x + (Kmax x + 1) * (3 * nV x) := by
  simp [Fintype.sum_option, aTy, Finset.sum_const, add_assoc]

lemma card_Ty : Fintype.card (PF.Ty x) = Kmax x + 3 := by simp [PF.Ty]

lemma sum_by_kind {X : Expo.Cand (nV x)}
    (f : (Lsys x C X).Chan → ℕ) (bd : Fin 3 → ℕ)
    (hb : ∀ κ : Fin 3, ∑ γ ∈ Finset.univ.filter (fun γ : (Lsys x C X).Chan =>
      kindOf γ.1.2.2 = κ), f γ ≤ bd κ) :
    ∑ γ, f γ ≤ bd 0 + bd 1 + bd 2 := by
  rw [← Finset.sum_fiberwise Finset.univ (fun γ : (Lsys x C X).Chan => kindOf γ.1.2.2) f,
    Fin.sum_univ_three]
  have := hb 0; have := hb 1; have := hb 2
  omega

theorem nX_le {B : ℕ} {X : Expo.Cand (nV x)} {o : (Lsys x C X).OuterData}
    (h : Admissible x C B X o) :
    (((Lsys x C X).inst o).nX : ℝ) ≤ NB C x + (Kmax x + 3) * ((J x : ℝ) * ((J x : ℝ) - 1)) := by
  rw [nX_eq]
  have hfib := Finset.sum_fiberwise Finset.univ (fun γ : (Lsys x C X).Chan => γ.1.2.2) ((Lsys x C X).nVar o)
  rw [← hfib]
  have hθ : ∀ θ : (Lsys x C X).Ty, ((∑ γ ∈ Finset.univ.filter (fun γ : (Lsys x C X).Chan => γ.1.2.2 = θ),
      (Lsys x C X).nVar o γ : ℕ) : ℝ) ≤
      2 * aTy θ + (∑ γ ∈ Finset.univ.filter (fun γ : (Lsys x C X).Chan => γ.1.2.2 = θ), o.cnt γ : ℕ) *
        (2 * wTy θ : ℕ) +
      3 * (∑ γ ∈ Finset.univ.filter (fun γ : (Lsys x C X).Chan => γ.1.2.2 = θ), o.len γ : ℕ) +
      2 * (∑ γ ∈ Finset.univ.filter (fun γ : (Lsys x C X).Chan => γ.1.2.2 = θ), o.cnt γ : ℕ) +
      (J x : ℝ) * ((J x : ℝ) - 1) := fun θ =>
    nvar_type (Lsys x C X) o θ (aTy θ) (2 * wTy θ)
      (links_ty_le θ _ (fun ψ hψ => (Finset.mem_filter.1 hψ).2.1)) (fun γ _ => adm_nonempty h γ)
  -- the sums over types
  have hcm : ∑ θ : (Lsys x C X).Ty, (∑ γ ∈ Finset.univ.filter (fun γ : (Lsys x C X).Chan => γ.1.2.2 = θ), o.cnt γ) *
      (2 * wTy θ) = 2 * ∑ γ : (Lsys x C X).Chan, wTy γ.1.2.2 * o.cnt γ := by
    calc _ = ∑ θ : (Lsys x C X).Ty, ∑ γ ∈ Finset.univ.filter
          (fun γ : (Lsys x C X).Chan => γ.1.2.2 = θ), o.cnt γ * (2 * wTy θ) := by
          simp only [Finset.sum_mul]
      _ = ∑ θ : (Lsys x C X).Ty, ∑ γ ∈ Finset.univ.filter
          (fun γ : (Lsys x C X).Chan => γ.1.2.2 = θ), o.cnt γ * (2 * wTy γ.1.2.2) := by
          refine Finset.sum_congr rfl fun θ _ => Finset.sum_congr rfl fun γ hγ => ?_
          rw [(Finset.mem_filter.1 hγ).2]
      _ = ∑ γ : (Lsys x C X).Chan, o.cnt γ * (2 * wTy γ.1.2.2) :=
          Finset.sum_fiberwise Finset.univ (fun γ : (Lsys x C X).Chan => γ.1.2.2)
            (fun γ => o.cnt γ * (2 * wTy γ.1.2.2))
      _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun γ _ => by ring
  have hc := Finset.sum_fiberwise Finset.univ (fun γ : (Lsys x C X).Chan => γ.1.2.2) o.cnt
  have hl := Finset.sum_fiberwise Finset.univ (fun γ : (Lsys x C X).Chan => γ.1.2.2) o.len
  have hw : ∑ γ : (Lsys x C X).Chan, wTy γ.1.2.2 * o.cnt γ ≤ 4 ^ ℓ0 x * dd x * nV x := by
    refine le_trans (le_of_eq ?_) h.2.2.2.2.2
    refine Finset.sum_congr rfl fun γ _ => ?_
    rcases γ with ⟨⟨g, g', θ⟩, hg⟩
    rcases θ with _ | _ | kk <;> rfl
  have hcnt : ∑ γ : (Lsys x C X).Chan, o.cnt γ ≤ cntMax x 0 + cntMax x 1 + cntMax x 2 :=
    sum_by_kind o.cnt (cntMax x) fun κ => (h.2.2.2.2.1 κ).1
  have hlen : ∑ γ : (Lsys x C X).Chan, o.len γ ≤ lenMax x C 0 + lenMax x C 1 + lenMax x C 2 :=
    sum_by_kind o.len (lenMax x C) fun κ => (h.2.2.2.2.1 κ).2
  have hsum := Finset.sum_le_sum fun θ (_ : θ ∈ Finset.univ) => hθ θ
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at hsum
  have e1 : ∑ θ : (Lsys x C X).Ty, ((∑ γ ∈ Finset.univ.filter (fun γ : (Lsys x C X).Chan => γ.1.2.2 = θ), o.cnt γ : ℕ) : ℝ) *
      ((2 * wTy θ : ℕ) : ℝ) = ((2 * ∑ γ : (Lsys x C X).Chan, wTy γ.1.2.2 * o.cnt γ : ℕ) : ℝ) := by
    rw [← hcm]; push_cast; rfl
  have e2 : ∑ θ : (Lsys x C X).Ty, ((∑ γ ∈ Finset.univ.filter (fun γ : (Lsys x C X).Chan => γ.1.2.2 = θ), o.len γ : ℕ) : ℝ)
      = ((∑ γ : (Lsys x C X).Chan, o.len γ : ℕ) : ℝ) := by rw [← hl]; push_cast; rfl
  have e3 : ∑ θ : (Lsys x C X).Ty, ((∑ γ ∈ Finset.univ.filter (fun γ : (Lsys x C X).Chan => γ.1.2.2 = θ), o.cnt γ : ℕ) : ℝ)
      = ((∑ γ : (Lsys x C X).Chan, o.cnt γ : ℕ) : ℝ) := by rw [← hc]; push_cast; rfl
  have e4 : ∑ θ : (Lsys x C X).Ty, ((aTy θ : ℕ) : ℝ) = ((M1 x + r' x + (Kmax x + 1) * (3 * nV x) : ℕ) : ℝ) := by
    rw [← sum_aTy]; push_cast; rfl
  rw [e1, e2, e3, e4] at hsum
  have hTy : (Fintype.card (Lsys x C X).Ty : ℝ) = Kmax x + 3 := by
    have := card_Ty (x := x); exact_mod_cast this
  rw [hTy] at hsum
  have hw' : ((∑ γ : (Lsys x C X).Chan, wTy γ.1.2.2 * o.cnt γ : ℕ) : ℝ) ≤ (4 ^ ℓ0 x * dd x * nV x : ℕ) := by
    exact_mod_cast hw
  have hcnt' : ((∑ γ : (Lsys x C X).Chan, o.cnt γ : ℕ) : ℝ) ≤ (cntMax x 0 + cntMax x 1 + cntMax x 2 : ℕ) := by
    exact_mod_cast hcnt
  have hlen' : ((∑ γ : (Lsys x C X).Chan, o.len γ : ℕ) : ℝ) ≤ (lenMax x C 0 + lenMax x C 1 + lenMax x C 2 : ℕ) := by
    exact_mod_cast hlen
  unfold NB
  push_cast at hsum hw' hcnt' hlen' ⊢
  linarith

/-! ### Scope sizes -/

/-- A uniform bound on the largest payloads. -/
lemma maxPay_le {B : ℕ} (hC : 1 ≤ C) (hx : x.Hyp B C) (θ : PF.Ty x) :
    maxPay x C θ ≤ 200 * (SW B C * LL x ^ 3) + LL x ^ 2 * (rmax x C + 3) := by
  rcases θ with _ | _ | kk
  · refine le_trans (Finset.sup_le fun q _ => ?_) (Nat.le_add_right _ _)
    split_ifs
    · exact pay_len_le hC hx q.1 q.2
    · exact Nat.zero_le _
  · refine le_trans (Finset.sup_le fun q _ => ?_) (Nat.le_add_right _ _)
    split_ifs
    · exact pay_len_le hC hx q.1 q.2
    · exact Nat.zero_le _
  · show 2 ^ (kk : ℕ) * (rmax x C + 3) ≤ _
    have hBe : Be x ≠ 0 := by unfold Be; have := LL_pos x; rw [ellR_eq]; positivity
    have h1 : 2 ^ (kk : ℕ) ≤ 2 ^ Kmax x := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 2 ^ Kmax x ≤ Be x := Nat.pow_log_le_self 2 hBe
    have h3 : Be x = LL x ^ 2 := by unfold Be; rw [ellR_eq]
    have := Nat.mul_le_mul_right (rmax x C + 3) (h1.trans (h2.trans h3.le))
    omega

lemma sum_filter_or_le {α : Type} [Fintype α] [DecidableEq α] (f : α → ℕ) (p q : α → Prop)
    [DecidablePred p] [DecidablePred q] :
    ∑ a ∈ Finset.univ.filter (fun a => p a ∨ q a), f a ≤
      ∑ a ∈ Finset.univ.filter p, f a + ∑ a ∈ Finset.univ.filter q, f a := by
  rw [Finset.filter_or]
  have := Finset.sum_union_inter (s₁ := Finset.univ.filter p) (s₂ := Finset.univ.filter q) (f := f)
  omega

lemma cellU_card (g : Fin (J x)) (P : Finset (Fin (k x)))
    (hP : ∀ u ∈ P, blk x (.inr (.inr u)) = g) : P.card ≤ blkSize x g := by
  unfold blkSize
  refine Finset.card_le_card_of_injOn (fun u => (.inr (.inr u) : Cell x)) ?_ ?_
  · intro u hu
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hP u hu⟩
  · intro a _ b _ h; simpa using h

section GenScope

variable {nU : ℕ} (L : LocalSystem nU) (o : L.OuterData)

lemma scope_bound (g : Fin L.J) (K Δ b : ℕ) (hch : ∀ γ, L.nVar o γ ≤ o.cnt γ * K + 1)
    (hfrom' : ∀ F : Finset L.Chan, (∀ γ, γ ∈ F ↔ γ.1.1 = g) → ∑ γ ∈ F, o.cnt γ ≤ Δ)
    (hinto' : ∀ F : Finset L.Chan, (∀ γ, γ ∈ F ↔ γ.1.2.1 = g) → ∑ γ ∈ F, o.cnt γ ≤ Δ)
    (hu : ∀ P : Finset (Fin nU), (∀ u ∈ P, L.blk (L.cellU u) = g) → P.card ≤ b) :
    (L.scope o g).card ≤ K * (2 * Δ) + Fintype.card L.Chan + b := by
  have hfrom := hfrom' (Finset.univ.filter (fun γ : L.Chan => γ.1.1 = g)) (fun γ => by simp)
  have hinto := hinto' (Finset.univ.filter (fun γ : L.Chan => γ.1.2.1 = g)) (fun γ => by simp)
  refine (scope_card L o g).trans ?_
  have hsum := Finset.sum_le_sum fun γ (_ : γ ∈ Finset.univ.filter
    (fun γ : L.Chan => γ.1.1 = g ∨ γ.1.2.1 = g)) => hch γ
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, smul_eq_mul, mul_one] at hsum
  have hcnt := sum_filter_or_le o.cnt (fun γ : L.Chan => γ.1.1 = g) (fun γ => γ.1.2.1 = g)
  have hcard : (Finset.univ.filter (fun γ : L.Chan => γ.1.1 = g ∨ γ.1.2.1 = g)).card ≤
      Fintype.card L.Chan := Finset.card_le_univ _
  have hu' := hu (Finset.univ.filter fun u => L.blk (L.cellU u) = g)
    (fun u hu => (Finset.mem_filter.1 hu).2)
  have hc2 : ∑ γ ∈ Finset.univ.filter (fun γ : L.Chan => γ.1.1 = g ∨ γ.1.2.1 = g),
      o.cnt γ ≤ 2 * Δ := by omega
  have := Nat.mul_le_mul_left K hc2
  rw [mul_comm _ K] at hsum
  omega

end GenScope

theorem scopeF_le {B : ℕ} {X : Expo.Cand (nV x)} {o : (Lsys x C X).OuterData}
    (h : Admissible x C B X o) (MP : ℕ) (hMP : ∀ θ, maxPay x C θ ≤ MP) (g : Fin (J x)) :
    ((Lsys x C X).scope o g).card ≤
      (4 + Nat.clog 2 (Fintype.card (Link x)) + 3 * MP) * (2 * (ΔF x B * blkSize x g)) +
        Fintype.card (Lsys x C X).Chan + blkSize x g := by
  refine scope_bound (Lsys x C X) o g _ _ _ (fun γ => ?_) (fun F hF => ?_) (fun F hF => ?_)
    (fun P hP => cellU_card g P hP)
  rotate_left
  · refine le_trans (le_of_eq ?_) (h.2.2.1 g)
    congr 1; ext γ; rw [hF, Finset.mem_filter]; simp
  · refine le_trans (le_of_eq ?_) (h.2.2.2.1 g)
    congr 1; ext γ; rw [hF, Finset.mem_filter]; simp
  have h1 := nvar_chan (Lsys x C X) o γ (adm_cnt_le h γ)
  have h2 : o.len γ ≤ o.cnt γ * MP :=
    (h.2.1 γ).2.trans (Nat.mul_le_mul_left _ (hMP _))
  have e : Fintype.card (Lsys x C X).Link = Fintype.card (Link x) := rfl
  rw [e] at h1
  nlinarith

end

end PaperII.Batch7.Proofs

#print axioms PaperII.Batch7.Proofs.nX_le
#print axioms PaperII.Batch7.Proofs.scopeF_le
