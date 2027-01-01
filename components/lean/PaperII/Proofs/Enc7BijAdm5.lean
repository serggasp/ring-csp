import PaperII.Proofs.Enc7BijAdm4

/-! `enc:bijection-fixed`, admissibility: the counts of each kind (any term), the lengths of the
*outcome* kind, and the weighted count `Σ_k 2^k cnt_k` of the assembly kinds by pointers. -/

namespace PaperII.Batch7.Proofs.Bij

open PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6 PaperII.Batch7 PaperII.Batch7.PF
open PaperII.Batch7.Proofs

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ}

/-- `Finset.mem_filter` with the decidability instance taken from the hypothesis. -/
lemma memF {α : Type*} {p : α → Prop} {inst : DecidablePred p} {s : Finset α} {a : α}
    (h : a ∈ @Finset.filter α p inst s) : a ∈ s ∧ p a := Finset.mem_filter.1 h

/-- A number indexing a link within its kind. -/
def lidx (ψ : Link x) : ℕ :=
  match ψ.1 with
  | .inl e => (e : ℕ) - 2 * nI x
  | .inr (.inl t) => t
  | .inr (.inr (_, v, _)) => v

/-- The sent links of kind `κ` number at most `m`, if `lidx` maps them injectively below `m`. -/
lemma kind_card_le (A : Finset (Link x)) (m : ℕ)
    (hlt : ∀ ψ ∈ A, lidx ψ < m) (hinj : ∀ ψ ∈ A, ∀ ψ' ∈ A, lidx ψ = lidx ψ' → ψ = ψ') :
    A.card ≤ m := by
  have h1 : Set.MapsTo lidx (A : Set (Link x)) (Finset.range m : Set ℕ) := by
    intro ψ hψ
    exact Finset.mem_coe.2 (Finset.mem_range.2 (hlt ψ (Finset.mem_coe.1 hψ)))
  have h2 : (A : Set (Link x)).InjOn lidx := by
    intro a ha b hb h
    exact hinj a (Finset.mem_coe.1 ha) b (Finset.mem_coe.1 hb) h
  exact (Finset.card_le_card_of_injOn lidx h1 h2).trans (Finset.card_range m).le

lemma kind_of_mem {t : (δ : Cell x) → LV x C δ} {κ : Fin 3} {ψ : Link x}
    (h : ψ ∈ (SLx t).filter (fun ψ => kindOf (ty x ψ) = κ)) : kindOf (ty x ψ) = κ :=
  (Finset.mem_filter.1 h).2

lemma sent_of_mem {t : (δ : Cell x) → LV x C δ} {κ : Fin 3} {ψ : Link x}
    (h : ψ ∈ (SLx t).filter (fun ψ => kindOf (ty x ψ) = κ)) : ψ ∈ SLx t :=
  (Finset.mem_filter.1 h).1

lemma kind0_card (t : (δ : Cell x) → LV x C δ) (A : Finset (Link x))
    (hA : ∀ ψ ∈ A, ψ ∈ SLx t ∧ kindOf (ty x ψ) = 0) : A.card ≤ cntMax x 0 := by
  apply kind_card_le
  · intro ψ hψ
    have hk := (hA ψ hψ).2
    obtain ⟨l, hl⟩ := ψ
    rcases l with e | t' | ⟨kk, v, p⟩
    · show (e : ℕ) - 2 * nI x < nI x + (n x - 1)
      have := e.2; have := M1_eq x; omega
    · exact absurd hk (by simp [ty, kindOf])
    · exact absurd hk (by simp [ty, kindOf])
  · intro ψ hψ ψ' hψ' h
    have hk := (hA ψ hψ).2
    have hk' := (hA ψ' hψ').2
    obtain ⟨l, hl⟩ := ψ
    obtain ⟨l', hl'⟩ := ψ'
    rcases l with e | t' | ⟨kk, v, p⟩ <;> try (simp only [ty, kindOf] at hk; exact absurd hk (by decide))
    rcases l' with e' | t'' | ⟨kk', v', p'⟩ <;> try (simp only [ty, kindOf] at hk'; exact absurd hk' (by decide))
    have h1 : ¬ (e : ℕ) < 2 * nI x := hl
    have h2 : ¬ (e' : ℕ) < 2 * nI x := hl'
    have h3 : (e : ℕ) - 2 * nI x = (e' : ℕ) - 2 * nI x := h
    apply Subtype.ext
    simp only [Sum.inl.injEq]
    exact Fin.ext (by omega)

lemma kind1_card (t : (δ : Cell x) → LV x C δ) (A : Finset (Link x))
    (hA : ∀ ψ ∈ A, ψ ∈ SLx t ∧ kindOf (ty x ψ) = 1) : A.card ≤ cntMax x 1 := by
  apply kind_card_le
  · intro ψ hψ
    have hk := (hA ψ hψ).2
    obtain ⟨l, hl⟩ := ψ
    rcases l with e | t' | ⟨kk, v, p⟩
    · exact absurd hk (by simp [ty, kindOf])
    · exact t'.2
    · exact absurd hk (by simp [ty, kindOf])
  · intro ψ hψ ψ' hψ' h
    have hk := (hA ψ hψ).2
    have hk' := (hA ψ' hψ').2
    obtain ⟨l, hl⟩ := ψ
    obtain ⟨l', hl'⟩ := ψ'
    rcases l with e | t' | ⟨kk, v, p⟩ <;> try (simp only [ty, kindOf] at hk; exact absurd hk (by decide))
    rcases l' with e' | t'' | ⟨kk', v', p'⟩ <;> try (simp only [ty, kindOf] at hk'; exact absurd hk' (by decide))
    have h3 : (t' : ℕ) = t'' := h
    apply Subtype.ext
    simp only [Sum.inr.injEq, Sum.inl.injEq]
    exact Fin.ext h3

lemma snd_eq_of_lidx {ψ ψ' : Link x} (hk : kindOf (ty x ψ) = 2) (hk' : kindOf (ty x ψ') = 2)
    (h : lidx ψ = lidx ψ') : snd x ψ = snd x ψ' := by
  obtain ⟨l, hl⟩ := ψ
  obtain ⟨l', hl'⟩ := ψ'
  rcases l with e | t' | ⟨kk, v, p⟩ <;> try (simp only [ty, kindOf] at hk; exact absurd hk (by decide))
  rcases l' with e' | t'' | ⟨kk', v', p'⟩ <;> try (simp only [ty, kindOf] at hk'; exact absurd hk' (by decide))
  have h3 : (v : ℕ) = v' := h
  show Sum.inl v = Sum.inl v'
  rw [Fin.ext h3]

lemma lidx_lt2 {ψ : Link x} (hk : kindOf (ty x ψ) = 2) : lidx ψ < nV x := by
  obtain ⟨l, hl⟩ := ψ
  rcases l with e | t' | ⟨kk, v, p⟩ <;> try (simp only [ty, kindOf] at hk; exact absurd hk (by decide))
  exact v.2

lemma kind2_card (t : (δ : Cell x) → LV x C δ) (A : Finset (Link x))
    (hA : ∀ ψ ∈ A, ψ ∈ SLx t ∧ kindOf (ty x ψ) = 2) : A.card ≤ cntMax x 2 := by
  apply kind_card_le
  · intro ψ hψ
    exact lidx_lt2 (hA ψ hψ).2
  · intro ψ hψ ψ' hψ' h
    have hsnd := snd_eq_of_lidx (hA ψ hψ).2 (hA ψ' hψ').2 h
    have h1 := send_le_one t (snd x ψ) 2 (A.filter fun φ => snd x φ = snd x ψ) fun φ hφ =>
      ⟨(hA φ (Finset.mem_filter.1 hφ).1).1, (hA φ (Finset.mem_filter.1 hφ).1).2,
        (Finset.mem_filter.1 hφ).2⟩
    exact Finset.card_le_one.1 h1 _ (Finset.mem_filter.2 ⟨hψ, rfl⟩) _
      (Finset.mem_filter.2 ⟨hψ', hsnd.symm⟩)

lemma kind_card (κ : Fin 3) (t : (δ : Cell x) → LV x C δ) (A : Finset (Link x))
    (hA : ∀ ψ ∈ A, ψ ∈ SLx t ∧ kindOf (ty x ψ) = κ) : A.card ≤ cntMax x κ := by
  fin_cases κ
  · exact kind0_card t A hA
  · exact kind1_card t A hA
  · exact kind2_card t A hA

/-- The kind of a link of `ℒ_{F,𝔛}`. -/
def kd (X : Expo.Cand (nV x)) (ψ : (Lsys x C X).Link) : Fin 3 := kindOf (ty x ψ)

lemma kd_pot {X : Expo.Cand (nV x)} {γ : (Lsys x C X).Chan} {ψ : (Lsys x C X).Link}
    (hψ : ψ ∈ (Lsys x C X).potLinks γ) : kd X ψ = kindOf γ.1.2.2 := by
  rw [LS.mem_potLinks] at hψ
  exact congrArg kindOf hψ.1

/-- **The counts of each kind** are at most `cnt^max`. -/
theorem cnt_kind_le {X : Expo.Cand (nV x)} (t : (Lsys x C X).Term) (κ : Fin 3) :
    ∑ γ ∈ Finset.univ.filter (fun γ : (Lsys x C X).Chan => kindOf γ.1.2.2 = κ),
      ((Lsys x C X).outer t).cnt γ ≤ cntMax x κ := by
  refine (LS.sum_cnt_le (Lsys x C X) t _ (fun ψ => kd X ψ = κ)
    fun γ hγ ψ hψ => (kd_pot hψ).trans (Finset.mem_filter.1 hγ).2).trans
    (kind_card κ (C := C) t _ fun ψ hψ => ?_)
  obtain ⟨h1, h2⟩ := memF hψ
  exact ⟨h1, h2⟩

lemma plen_kind1 {X : Expo.Cand (nV x)} (t : (Lsys x C X).Term) (ψ : (Lsys x C X).Link)
    (hk : kd X ψ = 1) : LS.plen (Lsys x C X) t ψ = 2 := by
  obtain ⟨l, hl⟩ := ψ
  rcases l with e | t' | ⟨kk, v, p⟩ <;> try (simp only [kd, ty, kindOf] at hk; exact absurd hk (by decide))
  show ((pay x C ⟨.inr (.inl t'), hl⟩ (t (snd x ⟨.inr (.inl t'), hl⟩))).getD []).length = 2
  simp only [pay, Option.getD_some]
  generalize ocOf _ = r
  cases r <;> rfl

set_option maxHeartbeats 1000000 in
/-- **The lengths of the *outcome* kind** are at most `len^max`. -/
theorem len_kind1_le {X : Expo.Cand (nV x)} (t : (Lsys x C X).Term) :
    ∑ γ ∈ Finset.univ.filter (fun γ : (Lsys x C X).Chan => kindOf γ.1.2.2 = 1),
      ((Lsys x C X).outer t).len γ ≤ lenMax x C 1 := by
  refine (LS.sum_len_le (Lsys x C X) t _ (fun ψ => kd X ψ = 1)
    fun γ hγ ψ hψ => (kd_pot hψ).trans (Finset.mem_filter.1 hγ).2).trans ?_
  refine (Finset.sum_le_sum (g := fun _ => 2) ?_).trans ?_
  · intro ψ hψ
    exact (plen_kind1 t ψ (memF hψ).2).le
  rw [Finset.sum_const, smul_eq_mul, mul_comm]
  show _ ≤ 2 * r' x
  refine Nat.mul_le_mul_left _ (kind1_card (C := C) t _ fun ψ hψ => ?_)
  obtain ⟨h1, h2⟩ := memF hψ
  exact ⟨h1, h2⟩

/-- The vertices whose pointer has type `k`. -/
def ptrSet (t : (δ : Cell x) → LV x C δ) (kk : Fin (Kmax x + 1)) : Finset (Fin (nV x)) :=
  Finset.univ.filter fun v => ∃ p, ((t (.inl v) : LV x C (.inl v)) : VVal (C := C) v).1.2.ptr =
    some (p, kk)

/-- The sending vertex of an assembly link. -/
def sv (ψ : Link x) : Fin (nV x) :=
  match ψ.1 with
  | .inr (.inr (_, v, _)) => v
  | _ => ⟨0, nV_pos x⟩

lemma snd_sv {ψ : Link x} (hk : kindOf (ty x ψ) = 2) : snd x ψ = .inl (sv ψ) := by
  obtain ⟨l, hl⟩ := ψ
  rcases l with e | t' | ⟨kk, v, p⟩ <;> try (simp only [ty, kindOf] at hk; exact absurd hk (by decide))
  rfl

lemma sv_ptr (t : (δ : Cell x) → LV x C δ) {kk : Fin (Kmax x + 1)} {ψ : Link x}
    (hs : ψ ∈ SLx t) (hk : ty x ψ = some (some kk)) : sv ψ ∈ ptrSet t kk := by
  obtain ⟨l, hl⟩ := ψ
  rcases l with e | t' | ⟨kk', v, p⟩
  · simp [ty] at hk
  · simp [ty] at hk
  simp only [ty, Option.some.injEq] at hk
  subst hk
  have := asm_pay_spec t kk' v p hl (mem_SLx.1 hs)
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, p, this⟩

lemma sent_asm_card (t : (δ : Cell x) → LV x C δ) (kk : Fin (Kmax x + 1)) (A : Finset (Link x))
    (hA : ∀ ψ ∈ A, ψ ∈ SLx t ∧ ty x ψ = some (some kk)) : A.card ≤ (ptrSet t kk).card := by
  have hk2 : ∀ ψ ∈ A, kindOf (ty x ψ) = 2 := fun ψ hψ => by rw [(hA ψ hψ).2]; rfl
  have h1 : Set.MapsTo sv (A : Set (Link x)) (ptrSet t kk : Set (Fin (nV x))) := fun ψ hψ =>
    Finset.mem_coe.2 (sv_ptr t (hA ψ (Finset.mem_coe.1 hψ)).1 (hA ψ (Finset.mem_coe.1 hψ)).2)
  have h2 : (A : Set (Link x)).InjOn sv := by
    intro ψ hψ ψ' hψ' h
    have hψ1 := Finset.mem_coe.1 hψ
    have hψ1' := Finset.mem_coe.1 hψ'
    have hsnd : snd x ψ' = snd x ψ := by rw [snd_sv (hk2 ψ hψ1), snd_sv (hk2 ψ' hψ1'), h]
    have h1 := send_le_one t (snd x ψ) 2 (A.filter fun φ => snd x φ = snd x ψ) fun φ hφ =>
      ⟨(hA φ (Finset.mem_filter.1 hφ).1).1, hk2 φ (Finset.mem_filter.1 hφ).1,
        (Finset.mem_filter.1 hφ).2⟩
    exact Finset.card_le_one.1 h1 _ (Finset.mem_filter.2 ⟨hψ1, rfl⟩) _
      (Finset.mem_filter.2 ⟨hψ1', hsnd⟩)
  exact Finset.card_le_card_of_injOn sv h1 h2

/-- The weight `2^k` of a type. -/
def wt (ϑ : Ty x) : ℕ := match ϑ with | some (some kk) => 2 ^ (kk : ℕ) | _ => 0

lemma wt_mul (ϑ : Ty x) (c : ℕ) :
    wt ϑ * c = ∑ kk : Fin (Kmax x + 1), if ϑ = some (some kk) then 2 ^ (kk : ℕ) * c else 0 := by
  rcases ϑ with _ | _ | k0
  · simp [wt]
  · simp [wt]
  · rw [Finset.sum_eq_single k0]
    · simp [wt]
    · intro b _ hb; simp [Ne.symm hb]
    · simp

lemma sum_cnt_ty_le {X : Expo.Cand (nV x)} (t : (Lsys x C X).Term) (kk : Fin (Kmax x + 1)) :
    ∑ γ ∈ Finset.univ.filter (fun γ : (Lsys x C X).Chan => γ.1.2.2 = some (some kk)),
      ((Lsys x C X).outer t).cnt γ ≤ (ptrSet (C := C) t kk).card := by
  refine (LS.sum_cnt_le (Lsys x C X) t _ (fun ψ => ty x ψ = some (some kk))
    fun γ hγ ψ hψ => ?_).trans (sent_asm_card (C := C) t kk _ fun ψ hψ => ?_)
  · rw [LS.mem_potLinks] at hψ
    exact hψ.1.trans (memF hγ).2
  · obtain ⟨h1, h2⟩ := memF hψ
    exact ⟨h1, h2⟩

set_option maxHeartbeats 1000000 in
/-- The weighted count of the assembly channels is at most the weighted count of pointers. -/
theorem wsum_le {X : Expo.Cand (nV x)} (t : (Lsys x C X).Term) :
    ∑ γ : (Lsys x C X).Chan, (match γ.1.2.2 with | some (some kk) => 2 ^ (kk : ℕ) | _ => 0) *
      ((Lsys x C X).outer t).cnt γ ≤
    ∑ kk : Fin (Kmax x + 1), 2 ^ (kk : ℕ) * (ptrSet (C := C) t kk).card := by
  have h1 : ∀ γ : (Lsys x C X).Chan,
      (match γ.1.2.2 with | some (some kk) => 2 ^ (kk : ℕ) | _ => 0) * ((Lsys x C X).outer t).cnt γ =
      ∑ kk : Fin (Kmax x + 1), if γ.1.2.2 = some (some kk) then
        2 ^ (kk : ℕ) * ((Lsys x C X).outer t).cnt γ else 0 := by
    intro γ
    generalize ((Lsys x C X).outer t).cnt γ = c
    generalize γ.1.2.2 = ϑ
    rcases ϑ with _ | _ | k0
    · rw [Finset.sum_eq_zero fun kk _ => if_neg (by intro h; cases h)]; exact Nat.zero_mul c
    · rw [Finset.sum_eq_zero fun kk _ => if_neg (by intro h; cases h)]; exact Nat.zero_mul c
    · rw [Finset.sum_eq_single k0]
      · exact (if_pos rfl).symm
      · intro b _ hb; exact if_neg (by intro h; cases h; exact hb rfl)
      · simp
  rw [Finset.sum_congr rfl fun γ _ => h1 γ, Finset.sum_comm]
  refine Finset.sum_le_sum fun kk _ => ?_
  rw [← Finset.sum_filter, ← Finset.mul_sum]
  exact Nat.mul_le_mul_left _ (sum_cnt_ty_le t kk)

end

end PaperII.Batch7.Proofs.Bij

#print axioms PaperII.Batch7.Proofs.Bij.cnt_kind_le
#print axioms PaperII.Batch7.Proofs.Bij.len_kind1_le
#print axioms PaperII.Batch7.Proofs.Bij.wsum_le
