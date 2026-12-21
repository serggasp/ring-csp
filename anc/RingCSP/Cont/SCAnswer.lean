module

public import RingCSP.Cont.SCSparsify
public import RingCSP.Cont.SCSemi
public import RingCSP.Cont.SCSmall
public import RingCSP.Cont.SCSub
public import RingCSP.Cont.SCSparseOK

@[expose] public section

namespace RingCSP.Cont.SC

open Finset RingCSPSpecCont RingCSP.Cont

private lemma optMin_isOptMin {α : Type} (f : α → ℕ) {o1 o2 : Option ℕ} {P1 P2 : α → Prop}
    (h1 : IsOptMin o1 P1 f) (h2 : IsOptMin o2 P2 f) :
    IsOptMin (optMin o1 o2) (fun x => P1 x ∨ P2 x) f := by
  unfold IsOptMin at *
  obtain ⟨h1a, h1b⟩ := h1
  obtain ⟨h2a, h2b⟩ := h2
  rcases o1 with _ | a <;> rcases o2 with _ | b
  · refine ⟨⟨fun _ x h => h.elim (fun hp => h1a.mp rfl x hp) (fun hp => h2a.mp rfl x hp),
      fun _ => rfl⟩, fun w hw => by simp [optMin] at hw⟩
  · have hex : ∃ x, P2 x := by
      by_contra hc
      push_neg at hc
      exact absurd (h2a.mpr hc) (by simp)
    obtain ⟨x, hx⟩ := hex
    refine ⟨Iff.intro (fun h => by cases h) (fun h => (h x (Or.inr hx)).elim), ?_⟩
    intro w hw
    cases hw
    obtain ⟨⟨y, hy, hf⟩, hmin⟩ := h2b b rfl
    refine ⟨⟨y, Or.inr hy, hf⟩, fun z hz => ?_⟩
    rcases hz with hz | hz
    · exact (h1a.mp rfl z hz).elim
    · exact hmin z hz
  · have hex : ∃ x, P1 x := by
      by_contra hc
      push_neg at hc
      exact absurd (h1a.mpr hc) (by simp)
    obtain ⟨x, hx⟩ := hex
    refine ⟨Iff.intro (fun h => by cases h) (fun h => (h x (Or.inl hx)).elim), ?_⟩
    intro w hw
    cases hw
    obtain ⟨⟨y, hy, hf⟩, hmin⟩ := h1b a rfl
    refine ⟨⟨y, Or.inl hy, hf⟩, fun z hz => ?_⟩
    rcases hz with hz | hz
    · exact hmin z hz
    · exact (h2a.mp rfl z hz).elim
  · obtain ⟨⟨x, hx, _⟩, _⟩ := h1b a rfl
    refine ⟨Iff.intro (fun h => by cases h) (fun h => (h x (Or.inl hx)).elim), ?_⟩
    intro w hw
    cases hw
    rcases le_total a b with hab | hab
    · rw [min_eq_left hab]
      obtain ⟨⟨y, hy, hf⟩, hmin⟩ := h1b a rfl
      refine ⟨⟨y, Or.inl hy, hf⟩, fun z hz => ?_⟩
      rcases hz with hz | hz
      · exact hmin z hz
      · exact le_trans hab ((h2b b rfl).2 z hz)
    · rw [min_eq_right hab]
      obtain ⟨⟨y, hy, hf⟩, hmin⟩ := h2b b rfl
      refine ⟨⟨y, Or.inr hy, hf⟩, fun z hz => ?_⟩
      rcases hz with hz | hz
      · exact le_trans hab ((h1b a rfl).2 z hz)
      · exact hmin z hz

private lemma isOptMin_congr {α : Type} {f : α → ℕ} {o : Option ℕ} {P P' : α → Prop}
    (h : ∀ x, P x ↔ P' x) : IsOptMin o P f → IsOptMin o P' f := by
  have hP : P = P' := funext fun x => propext (h x)
  subst hP
  exact id

private lemma foldl_optMin_isOptMin {α β : Type} (f : α → ℕ) (g : β → Option ℕ)
    (Q : β → α → Prop) (L : List β) :
    ∀ (acc : Option ℕ) (Q0 : α → Prop), IsOptMin acc Q0 f →
      (∀ b ∈ L, IsOptMin (g b) (Q b) f) →
      IsOptMin (L.foldl (fun acc b => optMin acc (g b)) acc) (fun x => Q0 x ∨ ∃ b ∈ L, Q b x) f := by
  induction L with
  | nil => intro acc Q0 h0 _; simpa using h0
  | cons b L ih =>
    intro acc Q0 h0 hL
    simp only [List.foldl_cons]
    have h1 := optMin_isOptMin f h0 (hL b (by simp))
    have ih' := ih (optMin acc (g b)) (fun x => Q0 x ∨ Q b x) h1
      (fun b' hb' => hL b' (by simp [hb']))
    refine isOptMin_congr ?_ ih'
    intro x
    simp only [List.mem_cons, exists_eq_or_imp]
    tauto

private lemma le_foldl_max_acc' (g : ℕ → ℕ) (l : List ℕ) (a : ℕ) :
    a ≤ l.foldl (fun acc j => max acc (g j)) a := by
  induction l generalizing a with
  | nil => exact le_rfl
  | cons x l ih => exact le_trans (le_max_left _ _) (ih _)

private lemma le_foldl_max_mem' (g : ℕ → ℕ) (l : List ℕ) (a i : ℕ) (hi : i ∈ l) :
    g i ≤ l.foldl (fun acc j => max acc (g j)) a := by
  induction l generalizing a with
  | nil => simp at hi
  | cons x l ih =>
    rcases List.mem_cons.1 hi with rfl | hi
    · exact le_trans (le_max_right _ _) (le_foldl_max_acc' g l _)
    · exact ih _ hi

private lemma card_le_scK (I : SCInst) (i : ℕ) (hi : i < I.m) : (I.setOf i).card ≤ scK I := by
  unfold scK
  refine le_trans ?_ (le_max_right _ _)
  exact le_foldl_max_mem' (fun j => (I.setOf j).card) (List.range I.m) 0 i (List.mem_range.2 hi)

private lemma isOptMin_of_dom {α : Type} {f : α → ℕ} {o : Option ℕ} {Pa P : α → Prop}
    (hsub : ∀ x, Pa x → P x) (hdom : ∀ y, P y → ∃ x, Pa x ∧ f x ≤ f y) :
    IsOptMin o Pa f → IsOptMin o P f := by
  unfold IsOptMin
  rintro ⟨ha, hb⟩
  refine ⟨⟨fun ho y hy => ?_, fun h => ha.mpr (fun x hx => h x (hsub x hx))⟩, ?_⟩
  · obtain ⟨x, hx, _⟩ := hdom y hy
    exact ha.mp ho x hx
  · intro w hw
    obtain ⟨⟨x, hx, hfx⟩, hmin⟩ := hb w hw
    refine ⟨⟨x, hsub x hx, hfx⟩, fun y hy => ?_⟩
    obtain ⟨x', hx', hle⟩ := hdom y hy
    exact le_trans (hmin x' hx') hle

theorem scAnswer_correct (I : SCInst) (n0 : ℕ) (hwf : I.WellFormed)
    (hpar : n0 ≤ I.n → 1 ≤ scL I.n ∧ 2 * scK I * scL I.n ≤ I.n) :
    IsOptMin (scAnswer I n0) I.IsCover I.weight := by
  classical
  unfold scAnswer
  split_ifs with hn
  · exact scDP_correct I hwf
  · obtain ⟨hℓ, h2⟩ := hpar (not_lt.mp hn)
    have hkbd : ∀ i < I.m, (I.setOf i).card ≤ scK I := fun i hi => card_le_scK I i hi
    have hcont : ∀ C ∈ scConts I, IsOptMin (scSparse (subInst I C))
        (fun S => S ⊆ C ∧ I.IsCover S) I.weight := by
      intro C hC
      have hCr : C ⊆ range I.m := (scConts_bounds I hwf hℓ h2).2 C hC |>.2
      have hJ := (subInst_wf I hwf C hCr (scK I) hkbd).1
      have h18 := scSparse_correct (subInst I C) hJ
      have h06 := (semi_opt_iff (subInst I C) hJ (scSparse (subInst I C))).2 h18
      exact (subInst_opt_iff I C hCr _).1 h06
    have hfold := foldl_optMin_isOptMin I.weight (fun C => scSparse (subInst I C))
      (fun C S => S ⊆ C ∧ I.IsCover S) (scConts I) none (fun _ => False)
      (by
        unfold IsOptMin
        exact ⟨Iff.intro (fun _ x h => h) (fun _ => rfl), fun w hw => by cases hw⟩)
      hcont
    refine isOptMin_of_dom (f := I.weight) ?_ ?_ hfold
    · intro x hx
      rcases hx with hx | ⟨C, _, _, hcov⟩
      · exact hx.elim
      · exact hcov
    · intro y hy
      obtain ⟨C, hC, S', hS'C, hS'cov, hw⟩ := scConts_cover I hwf hℓ h2 y hy
      exact ⟨S', Or.inr ⟨C, hC, hS'C, hS'cov⟩, hw⟩

end RingCSP.Cont.SC
