module

public import RingCSP.ContSp.KSChoose
public import RingCSP.Cont.KRunInv
public import RingCSP.Cont.KSameRun

@[expose] public section

namespace RingCSP.ContSp

open Groundwork RingCSP.Cont

private theorem K5_chooseV_mem {u ℓ : ℕ} {mem : Finset ℕ → Bool} {st : FGState} {v : ℕ}
    (h : chooseV u ℓ mem st = some v) : v ∈ active u mem st := by
  unfold chooseV at h
  have := List.find?_some h
  simp only [decide_eq_true_eq] at this
  exact this.1

private theorem K5_chooseV_some {u ℓ : ℕ} {mem : Finset ℕ → Bool} {st : FGState}
    (hne : (active u mem st).Nonempty) : ∃ v, chooseV u ℓ mem st = some v := by
  obtain ⟨v, hv, hmin⟩ := Finset.exists_min_image (active u mem st) (degFR u ℓ mem st) hne
  unfold chooseV
  cases hf : (List.range u).find? (fun v => decide (v ∈ active u mem st ∧
      ∀ x ∈ active u mem st, degFR u ℓ mem st v ≤ degFR u ℓ mem st x)) with
  | some w => exact ⟨w, rfl⟩
  | none =>
    exfalso
    rw [List.find?_eq_none] at hf
    have hvu : v ∈ List.range u := by
      have := (Finset.mem_filter.1 hv).1
      simpa using this
    have := hf v hvu
    simp only [decide_eq_true_eq, not_and, not_forall, not_le] at this
    obtain ⟨x, hx, hlt⟩ := this hv
    exact absurd (hmin x hx) (not_le.2 hlt)

private theorem K5_active_sub {u : ℕ} {mem : Finset ℕ → Bool} {st : FGState} {v : ℕ}
    (h : v ∈ active u mem st) : v < u ∧ v ∉ st.F ∧ v ∉ st.R := by
  simp only [active, Finset.mem_filter, Finset.mem_range] at h
  exact ⟨h.1, h.2.1, h.2.2.1⟩

private theorem K5_len_le {u : ℕ} {l : List ℕ} (hnd : l.Nodup) (hl : ∀ y ∈ l, y < u) :
    l.length ≤ u := by
  rw [← List.toFinset_card_of_nodup hnd]
  calc l.toFinset.card ≤ (Finset.range u).card :=
        Finset.card_le_card (fun y hy => by simpa using hl y (List.mem_toFinset.1 hy))
    _ = u := Finset.card_range u

private theorem K5_size_le (u : ℕ) (l : List ℕ) (hl : ∀ y ∈ l, y < u) :
    size l ≤ l.length * (size u + 1) + 1 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha : size a ≤ size u := by
      simp only [size_nat]; have := Nat.size_le_size (le_of_lt (hl a (by simp))); omega
    have := ih (fun y hy => hl y (by simp [hy]))
    simp only [size_list, List.map_cons, List.sum_cons, List.length_cons] at this ⊢
    nlinarith

private theorem K5_size_W (u ℓ : ℕ) (l : List ℕ) (hl : ∀ y ∈ l, y < u) (hlen : l.length ≤ u + ℓ) :
    size l ≤ (u + ℓ + 2) * (u + ℓ + 2) * (size u + size ℓ + 2) := by
  have h1 := K5_size_le u l hl
  have h2 : l.length * (size u + 1) ≤ (u + ℓ) * (size u + 1) := Nat.mul_le_mul_right _ hlen
  nlinarith

/-- The loop invariant on the lists `F`, `R`. -/
private def K5_Inv (u : ℕ) (X : Finset ℕ) (F R : List ℕ) : Prop :=
  F.Nodup ∧ R.Nodup ∧ (∀ y ∈ F, y ∉ R) ∧ (∀ y ∈ F, y < u) ∧ (∀ y ∈ R, y < u) ∧ (∀ y ∈ F, y ∈ X)

private theorem K5_step_lists (u : ℕ) (X : Finset ℕ) (mem : Finset ℕ → Bool) (F R : List ℕ)
    (hI : K5_Inv u X F R) (v : ℕ) (hv : v ∈ active u mem ⟨F.toFinset, R.toFinset⟩) :
    (v ∈ X → K5_Inv u X (F.orderedInsert (· ≤ ·) v) R ∧
        (F.orderedInsert (· ≤ ·) v).toFinset = insert v F.toFinset ∧
        (F.orderedInsert (· ≤ ·) v).length = F.length + 1) ∧
    (v ∉ X → K5_Inv u X F (v :: R) ∧ (v :: R).toFinset = insert v R.toFinset) := by
  obtain ⟨hFn, hRn, hFR, hFu, hRu, hFX⟩ := hI
  obtain ⟨hvu, hvF, hvR⟩ := K5_active_sub hv
  simp only [List.mem_toFinset] at hvF hvR
  have hp := List.perm_orderedInsert (· ≤ ·) v F
  refine ⟨fun hvX => ⟨⟨?_, hRn, ?_, ?_, hRu, ?_⟩, ?_, List.orderedInsert_length _ _ _⟩,
    fun hvX => ⟨⟨hFn, ?_, ?_, hFu, ?_, hFX⟩, ?_⟩⟩
  · exact hp.nodup_iff.2 (List.nodup_cons.2 ⟨hvF, hFn⟩)
  · intro y hy; rcases List.mem_cons.1 (hp.mem_iff.1 hy) with rfl | hy
    · exact hvR
    · exact hFR y hy
  · intro y hy; rcases List.mem_cons.1 (hp.mem_iff.1 hy) with rfl | hy
    · exact hvu
    · exact hFu y hy
  · intro y hy; rcases List.mem_cons.1 (hp.mem_iff.1 hy) with rfl | hy
    · exact hvX
    · exact hFX y hy
  · rw [List.toFinset_eq_of_perm _ _ hp]; simp
  · exact List.nodup_cons.2 ⟨hvR, hRn⟩
  · intro y hy hy'; rcases List.mem_cons.1 hy' with rfl | hy'
    · exact hvX (hFX y hy)
    · exact hFR y hy hy'
  · intro y hy; rcases List.mem_cons.1 hy with rfl | hy
    · exact hvu
    · exact hRu y hy
  · simp

private theorem K5_round {C : Type} [HasSize C] (O : Stepped (C × List ℕ) Bool) (x : C)
    (u ℓ d : ℕ) (mem : Finset ℕ → Bool) (X : Finset ℕ) (tO SO cA cC : ℕ)
    (hA : ∀ F R : List ℕ, F.length + 1 ≤ ℓ → (∀ y ∈ F, y < u) →
      ∃ T S : ℕ, (actM O).Runs (x, ((u, ℓ), F, R)) T S
          (sortL (active u mem ⟨F.toFinset, R.toFinset⟩)) ∧
        T ≤ cA * (u + 2) * (tO + 2) ∧
        S ≤ cA * (size x + SO + size F + size R + size ℓ + (u + 2) * (size u + 2)))
    (hC : ∀ F R : List ℕ, ∃ T S : ℕ,
      (chooseM O).Runs (x, (((u, ℓ), F, R), sortL (active u mem ⟨F.toFinset, R.toFinset⟩)))
        T S (chooseV u ℓ mem ⟨F.toFinset, R.toFinset⟩) ∧
      T ≤ cC * (u + 2) * ((dfsList u ℓ mem).length + 1) * (u + 2) * (tO + 2) ∧
      S ≤ cC * (size x + SO + size F + size R + size (dfsList u ℓ mem).length +
        (u + ℓ + 2) * (u + ℓ + 2) * (size u + size ℓ + 2)))
    (hXu : ∀ y ∈ X, y < u) (hXc : X.card ≤ ℓ - 1) (hℓ : 1 ≤ ℓ)
    (F R : List ℕ) (hI : K5_Inv u X F R) :
    ∃ (T S : ℕ) (res : RS C ⊕ List ℕ), (roundBody O).Runs (x, ((u, ℓ, d), sortL X, F, R)) T S res ∧
      T ≤ cA * (u + 2) * (tO + 2) +
        cC * (u + 2) * ((dfsList u ℓ mem).length + 1) * (u + 2) * (tO + 2) + 3 ∧
      S ≤ (5 * cA + 3 * cC + 40) * (size x + SO + size d + size (dfsList u ℓ mem).length +
        (u + ℓ + 2) * (u + ℓ + 2) * (size u + size ℓ + 2)) ∧
      ((ℓ * d < (active u mem ⟨F.toFinset, R.toFinset⟩).card ∧ ∃ F' R' : List ℕ,
          res = .inl (x, ((u, ℓ, d), sortL X, F', R')) ∧ K5_Inv u X F' R' ∧
          F'.length + R'.length = F.length + R.length + 1 ∧
          fgStep u ℓ d mem X ⟨F.toFinset, R.toFinset⟩ = ⟨F'.toFinset, R'.toFinset⟩) ∨
       (¬ ℓ * d < (active u mem ⟨F.toFinset, R.toFinset⟩).card ∧
          res = .inr (F ++ sortL (active u mem ⟨F.toFinset, R.toFinset⟩)))) := by
  have hI0 := hI
  obtain ⟨hFn, hRn, hFR, hFu, hRu, hFX⟩ := hI
  set st : FGState := ⟨F.toFinset, R.toFinset⟩ with hst
  set A := sortL (active u mem st) with hAdef
  set D := (dfsList u ℓ mem).length
  set W := (u + ℓ + 2) * (u + ℓ + 2) * (size u + size ℓ + 2) with hW
  set E := size x + SO + size d + size D + W with hE
  have hFl : F.length + 1 ≤ ℓ := by
    have : F.toFinset.card ≤ X.card :=
      Finset.card_le_card (fun y hy => hFX y (List.mem_toFinset.1 hy))
    rw [List.toFinset_card_of_nodup hFn] at this
    omega
  obtain ⟨Ta, Sa, hra, hTa, hSa⟩ := hA F R hFl hFu
  obtain ⟨Tc, Sc, hrc, hTc, hSc⟩ := hC F R
  -- sizes
  have hAu : ∀ y ∈ A, y < u := fun y hy =>
    (K5_active_sub ((Finset.mem_sort _).1 hy)).1
  have hAn : A.Nodup := Finset.sort_nodup _ _
  have hAlen : A.length = (active u mem st).card := Finset.length_sort _
  have hsF : size F ≤ W := K5_size_W u ℓ F hFu (by have := K5_len_le hFn hFu; omega)
  have hsR : size R ≤ W := K5_size_W u ℓ R hRu (by have := K5_len_le hRn hRu; omega)
  have hsA : size A ≤ W := K5_size_W u ℓ A hAu (by have := K5_len_le hAn hAu; omega)
  have hsX : size (sortL X) ≤ W := by
    have h1 : ∀ y ∈ sortL X, y < u := fun y hy => hXu y ((Finset.mem_sort _).1 hy)
    apply K5_size_W u ℓ _ h1
    have : (sortL X).length = X.card := Finset.length_sort _
    omega
  have hW1 : (u + 2) * (size u + 2) + size u + size ℓ + 4 ≤ W := by
    have h1 : (u + 2) * (size u + 2) ≤ (u + 2) * (size u + size ℓ + 2) :=
      Nat.mul_le_mul_left _ (by omega)
    have h2 : (u + 2) * 2 ≤ (u + ℓ + 2) * (u + ℓ + 2) := Nat.mul_le_mul (by omega) (by omega)
    have h3 : (u + 2) * 2 * (size u + size ℓ + 2) ≤ W := Nat.mul_le_mul_right _ h2
    have h4 : 2 * (size u + size ℓ + 2) ≤ (u + 2) * (size u + size ℓ + 2) :=
      Nat.mul_le_mul_right _ (by omega)
    have h5 : (u + 2) * 2 * (size u + size ℓ + 2) =
      (u + 2) * (size u + size ℓ + 2) + (u + 2) * (size u + size ℓ + 2) := by ring
    omega
  have hSa' : Sa ≤ cA * (5 * E) := le_trans hSa (Nat.mul_le_mul_left _ (by omega))
  have hSc' : Sc ≤ cC * (3 * E) := le_trans hSc (Nat.mul_le_mul_left _ (by omega))
  have hEexp : (5 * cA + 3 * cC + 40) * E = cA * (5 * E) + cC * (3 * E) + 40 * E := by ring
  have hs0 : size (x, ((u, ℓ, d), sortL X, F, R)) ≤ 6 * E := by
    simp only [size_prod]; omega
  have hact := Stepped.mapIn_runs (f := fun s : RS C => (s.1, rsFRD s))
    (a := (x, ((u, ℓ, d), sortL X, F, R))) hra
  have hE4 : 4 ≤ E := by omega
  by_cases hc : ℓ * d < (active u mem st).card
  · obtain ⟨v, hv⟩ := K5_chooseV_some (u := u) (mem := mem) (ℓ := ℓ) (st := st) (Finset.card_pos.1 (by omega))
    have hvA := K5_chooseV_mem hv
    have hsv : size v ≤ size u := by
      simp only [size_nat]
      have := Nat.size_le_size (le_of_lt (K5_active_sub hvA).1); omega
    rw [hv] at hrc
    have hsel : rSel ((x, ((u, ℓ, d), sortL X, F, R)), A) =
        .inl ((x, ((u, ℓ, d), sortL X, F, R)), A) := by
      have h' : ℓ * d < A.length := by omega
      simp only [rSel, h', ↓reduceIte]
    have hch := Stepped.mapIn_runs (f := fun p : RS C × List ℕ => (p.1.1, (rsFRD p.1, p.2)))
      (a := ((x, ((u, ℓ, d), sortL X, F, R)), A)) hrc
    have hof := Stepped.ofFun_runs rUpd (((x, ((u, ℓ, d), sortL X, F, R)), A), some v)
    have hb := Stepped.bind_runs hch hof
    have hfin : (roundBody O).Runs (x, ((u, ℓ, d), sortL X, F, R)) _ _ _ :=
      Stepped.bind_runs hact (Stepped.branch_runs_inl hsel hb)
    have hL := K5_step_lists u X mem F R hI0 v hvA
    by_cases hvX : v ∈ X
    · have hres : rUpd (((x, ((u, ℓ, d), sortL X, F, R)), A), some v) =
          .inl (x, ((u, ℓ, d), sortL X, F.orderedInsert (· ≤ ·) v, R)) := by
        simp [rUpd, sortL, hvX]
      obtain ⟨hI', hF', hlen'⟩ := hL.1 hvX
      have hsF' : size (F.orderedInsert (· ≤ ·) v) ≤ W :=
        K5_size_W u ℓ _ hI'.2.2.2.1 (by have := K5_len_le hI'.1 hI'.2.2.2.1; omega)
      rw [hres] at hfin
      refine ⟨_, _, _, hfin, by omega, ?_, Or.inl ⟨hc, _, _, rfl, hI', by omega, ?_⟩⟩
      · simp only [size_prod, size_inl, size_some] at hs0 ⊢
        omega
      · simp only [fgStep, hc, hv, hvX, ↓reduceIte, hF']
        rfl
    · have hres : rUpd (((x, ((u, ℓ, d), sortL X, F, R)), A), some v) =
          .inl (x, ((u, ℓ, d), sortL X, F, v :: R)) := by
        simp [rUpd, sortL, hvX]
      obtain ⟨hI', hR'⟩ := hL.2 hvX
      have hsR' : size (v :: R) ≤ W :=
        K5_size_W u ℓ _ hI'.2.2.2.2.1 (by have := K5_len_le hI'.2.1 hI'.2.2.2.2.1; omega)
      rw [hres] at hfin
      refine ⟨_, _, _, hfin, by omega, ?_, Or.inl ⟨hc, _, _, rfl, hI', by simp; omega, ?_⟩⟩
      · simp only [size_prod, size_inl, size_some] at hs0 hsR' ⊢
        omega
      · simp only [fgStep, hc, hv, hvX, ↓reduceIte, hR']
        rfl
  · have hsel : rSel ((x, ((u, ℓ, d), sortL X, F, R)), A) =
        .inr ((x, ((u, ℓ, d), sortL X, F, R)), A) := by
      have h' : ¬ ℓ * d < A.length := by omega
      simp only [rSel, h', ↓reduceIte]
    have hof := Stepped.ofFun_runs
      (fun p : RS C × List ℕ => (Sum.inr (p.1.2.2.2.1 ++ p.2) : RS C ⊕ List ℕ))
      ((x, ((u, ℓ, d), sortL X, F, R)), A)
    have hfin : (roundBody O).Runs (x, ((u, ℓ, d), sortL X, F, R)) _ _ _ :=
      Stepped.bind_runs hact (Stepped.branch_runs_inr hsel hof)
    have hFAu : ∀ y ∈ F ++ A, y < u := by
      intro y hy; rcases List.mem_append.1 hy with hy | hy
      · exact hFu y hy
      · exact hAu y hy
    have hsFA : size (F ++ A) ≤ W := by
      apply K5_size_W u ℓ _ hFAu
      have := K5_len_le hAn hAu
      simp only [List.length_append]; omega
    refine ⟨_, _, _, hfin, by omega, ?_, Or.inr ⟨hc, rfl⟩⟩
    simp only [size_prod, size_inr] at hs0 hsFA ⊢
    omega

private theorem K5_inv_len {u : ℕ} {X : Finset ℕ} {F R : List ℕ} (hI : K5_Inv u X F R) :
    F.length + R.length ≤ u := by
  obtain ⟨hFn, hRn, hFR, hFu, hRu, -⟩ := hI
  have hnd : (F ++ R).Nodup :=
    List.nodup_append.2 ⟨hFn, hRn, fun a ha b hb hab => hFR a ha (hab ▸ hb)⟩
  have := K5_len_le hnd (fun y hy => by
    rcases List.mem_append.1 hy with hy | hy
    · exact hFu y hy
    · exact hRu y hy)
  simpa using this

private theorem K5_Fl {u ℓ : ℕ} {X : Finset ℕ} {F R : List ℕ} (hI : K5_Inv u X F R)
    (hXc : X.card ≤ ℓ - 1) : F.length ≤ ℓ := by
  have : F.toFinset.card ≤ X.card :=
    Finset.card_le_card (fun y hy => hI.2.2.2.2.2 y (List.mem_toFinset.1 hy))
  rw [List.toFinset_card_of_nodup hI.1] at this
  omega

private theorem K5_finish (u ℓ d : ℕ) (mem : Finset ℕ → Bool) (X : Finset ℕ) (k : ℕ)
    (F R : List ℕ) (hI : K5_Inv u X F R) (hk : F.length + R.length + k = u)
    (hit : (fgStep u ℓ d mem X)^[F.length + R.length] ⟨∅, ∅⟩ = ⟨F.toFinset, R.toFinset⟩)
    (hc : ¬ ℓ * d < (active u mem ⟨F.toFinset, R.toFinset⟩).card) (hFl : F.length ≤ ℓ) :
    (F ++ sortL (active u mem ⟨F.toFinset, R.toFinset⟩)).toFinset = contOf u ℓ d mem X ∧
    (F ++ sortL (active u mem ⟨F.toFinset, R.toFinset⟩)).Nodup ∧
    (∀ y ∈ F ++ sortL (active u mem ⟨F.toFinset, R.toFinset⟩), y < u) ∧
    size (F ++ sortL (active u mem ⟨F.toFinset, R.toFinset⟩)) ≤
      (u + ℓ + 2) * (u + ℓ + 2) * (size u + size ℓ + 2) := by
  obtain ⟨hFn, hRn, hFR, hFu, hRu, hFX⟩ := hI
  set st : FGState := ⟨F.toFinset, R.toFinset⟩ with hst
  have hfix : fgStep u ℓ d mem X st = st := by simp [fgStep, hc]
  have hrun : fgRun u ℓ d mem X = st := by
    have : fgRun u ℓ d mem X = (fgStep u ℓ d mem X)^[k + (F.length + R.length)] ⟨∅, ∅⟩ := by
      unfold fgRun; rw [← hk, Nat.add_comm]
    rw [this, Function.iterate_add_apply, hit]
    exact Function.iterate_fixed hfix k
  have hAu : ∀ y ∈ sortL (active u mem st), y < u := fun y hy =>
    (K5_active_sub ((Finset.mem_sort _).1 hy)).1
  have hAn : (sortL (active u mem st)).Nodup := Finset.sort_nodup _ _
  have hFAu : ∀ y ∈ F ++ sortL (active u mem st), y < u := by
    intro y hy; rcases List.mem_append.1 hy with hy | hy
    · exact hFu y hy
    · exact hAu y hy
  refine ⟨?_, ?_, hFAu, ?_⟩
  · rw [contOf, hrun, List.toFinset_append, sortL, Finset.sort_toFinset]
  · refine List.nodup_append.2 ⟨hFn, hAn, fun a ha b hb hab => ?_⟩
    subst hab
    exact (K5_active_sub ((Finset.mem_sort _).1 hb)).2.1 (List.mem_toFinset.2 ha)
  · apply K5_size_W u ℓ _ hFAu
    have := K5_len_le hAn hAu
    simp only [List.length_append]; omega

private theorem K5_loop {C : Type} [HasSize C] (O : Stepped (C × List ℕ) Bool) (x : C)
    (u ℓ d : ℕ) (mem : Finset ℕ → Bool) (X : Finset ℕ) (tO SO cA cC : ℕ)
    (hA : ∀ F R : List ℕ, F.length + 1 ≤ ℓ → (∀ y ∈ F, y < u) →
      ∃ T S : ℕ, (actM O).Runs (x, ((u, ℓ), F, R)) T S
          (sortL (active u mem ⟨F.toFinset, R.toFinset⟩)) ∧
        T ≤ cA * (u + 2) * (tO + 2) ∧
        S ≤ cA * (size x + SO + size F + size R + size ℓ + (u + 2) * (size u + 2)))
    (hC : ∀ F R : List ℕ, ∃ T S : ℕ,
      (chooseM O).Runs (x, (((u, ℓ), F, R), sortL (active u mem ⟨F.toFinset, R.toFinset⟩)))
        T S (chooseV u ℓ mem ⟨F.toFinset, R.toFinset⟩) ∧
      T ≤ cC * (u + 2) * ((dfsList u ℓ mem).length + 1) * (u + 2) * (tO + 2) ∧
      S ≤ cC * (size x + SO + size F + size R + size (dfsList u ℓ mem).length +
        (u + ℓ + 2) * (u + ℓ + 2) * (size u + size ℓ + 2)))
    (hXu : ∀ y ∈ X, y < u) (hXc : X.card ≤ ℓ - 1) (hℓ : 1 ≤ ℓ) :
    ∀ (k : ℕ) (F R : List ℕ), K5_Inv u X F R → F.length + R.length + k = u →
      (fgStep u ℓ d mem X)^[F.length + R.length] ⟨∅, ∅⟩ = ⟨F.toFinset, R.toFinset⟩ →
      ∃ (T S : ℕ) (L : List ℕ),
        (whileM (roundBody O)).Runs (x, ((u, ℓ, d), sortL X, F, R)) T S L ∧
        L.toFinset = contOf u ℓ d mem X ∧ L.Nodup ∧ (∀ y ∈ L, y < u) ∧
        T ≤ (k + 1) * (cA * (u + 2) * (tO + 2) +
          cC * (u + 2) * ((dfsList u ℓ mem).length + 1) * (u + 2) * (tO + 2) + 4) ∧
        S ≤ (5 * cA + 3 * cC + 40) * (size x + SO + size d + size (dfsList u ℓ mem).length +
          (u + ℓ + 2) * (u + ℓ + 2) * (size u + size ℓ + 2)) + 1 := by
  set K := cA * (u + 2) * (tO + 2) +
    cC * (u + 2) * ((dfsList u ℓ mem).length + 1) * (u + 2) * (tO + 2) + 4 with hK
  intro k
  induction k with
  | zero =>
    intro F R hI hk hit
    obtain ⟨T, S, res, hr, hT, hS, hcase⟩ := K5_round O x u ℓ d mem X tO SO cA cC hA hC hXu hXc hℓ
      F R hI
    rcases hcase with ⟨-, F', R', -, hI', hlen, -⟩ | ⟨hc, rfl⟩
    · have := K5_inv_len hI'; omega
    · obtain ⟨h1, h2, h3, h4⟩ := K5_finish u ℓ d mem X _ F R hI hk hit hc (K5_Fl hI hXc)
      refine ⟨_, _, _, whileM_stop _ hr, h1, h2, h3, ?_, ?_⟩
      · have : K ≤ (0 + 1) * K := Nat.le_mul_of_pos_left _ (by omega)
        omega
      · have : size x + SO + size d + size (dfsList u ℓ mem).length +
            (u + ℓ + 2) * (u + ℓ + 2) * (size u + size ℓ + 2) ≤
            (5 * cA + 3 * cC + 40) * (size x + SO + size d + size (dfsList u ℓ mem).length +
            (u + ℓ + 2) * (u + ℓ + 2) * (size u + size ℓ + 2)) :=
          Nat.le_mul_of_pos_left _ (by omega)
        omega
  | succ k ih =>
    intro F R hI hk hit
    obtain ⟨T, S, res, hr, hT, hS, hcase⟩ := K5_round O x u ℓ d mem X tO SO cA cC hA hC hXu hXc hℓ
      F R hI
    rcases hcase with ⟨-, F', R', rfl, hI', hlen, hstep⟩ | ⟨hc, rfl⟩
    · have hit' : (fgStep u ℓ d mem X)^[F'.length + R'.length] ⟨∅, ∅⟩ =
          ⟨F'.toFinset, R'.toFinset⟩ := by
        rw [hlen, Function.iterate_succ_apply', hit, hstep]
      obtain ⟨T', S', L, hr', h1, h2, h3, hT', hS'⟩ := ih F' R' hI' (by omega) hit'
      refine ⟨_, _, _, whileM_cont _ hr hr', h1, h2, h3, ?_, ?_⟩
      · have : (k + 1 + 1) * K = K + (k + 1) * K := by ring
        omega
      · omega
    · obtain ⟨h1, h2, h3, h4⟩ := K5_finish u ℓ d mem X _ F R hI hk hit hc (K5_Fl hI hXc)
      refine ⟨_, _, _, whileM_stop _ hr, h1, h2, h3, ?_, ?_⟩
      · have : K ≤ (k + 1 + 1) * K := Nat.le_mul_of_pos_left _ (by omega)
        omega
      · have : size x + SO + size d + size (dfsList u ℓ mem).length +
            (u + ℓ + 2) * (u + ℓ + 2) * (size u + size ℓ + 2) ≤
            (5 * cA + 3 * cC + 40) * (size x + SO + size d + size (dfsList u ℓ mem).length +
            (u + ℓ + 2) * (u + ℓ + 2) * (size u + size ℓ + 2)) :=
          Nat.le_mul_of_pos_left _ (by omega)
        omega

set_option maxHeartbeats 800000 in
/-- **K5.** Algorithm 1 on a member `X` with `|X| ≤ ℓ − 1`: the container `contOf u ℓ d mem X`, as a
list without repetition of elements `< u`. -/
theorem algM_runs : ∃ c : ℕ, ∀ {C : Type} [HasSize C] (O : Stepped (C × List ℕ) Bool) (x : C)
    (u ℓ d : ℕ) (mem : Finset ℕ → Bool) (X : Finset ℕ) (tO SO : ℕ), 1 ≤ ℓ → DownClosed u mem →
    X ∈ dfsList u ℓ mem → X.card ≤ ℓ - 1 →
    (∀ q : List ℕ, q.length ≤ ℓ → (∀ y ∈ q, y < u) → O.Runs (x, q) tO SO (mem q.toFinset)) →
    ∃ (T S : ℕ) (L : List ℕ), (algM O).Runs (x, ((u, ℓ, d), sortL X)) T S L ∧
      L.toFinset = contOf u ℓ d mem X ∧ L.Nodup ∧ (∀ y ∈ L, y < u) ∧
      T ≤ c * (u + 2) ^ 3 * ((dfsList u ℓ mem).length + 1) * (tO + 2) ∧
      S ≤ c * (size x + SO + size d + size (dfsList u ℓ mem).length +
        (u + ℓ + 2) * (u + ℓ + 2) * (size u + size ℓ + 2)) := by
  obtain ⟨cA, hA⟩ := actM_runs
  obtain ⟨cC, hC⟩ := chooseM_runs
  refine ⟨6 * cA + 4 * cC + 45, ?_⟩
  intro C _ O x u ℓ d mem X tO SO hℓ hdc hX hXc hO
  have hXu : ∀ y ∈ X, y < u := by
    have := (dfsList_toFinset u ℓ mem hdc) ▸ List.mem_toFinset.2 hX
    simp only [famLe, Finset.mem_filter, Finset.mem_powerset] at this
    intro y hy; simpa using this.1 hy
  obtain ⟨T, S, L, hr, h1, h2, h3, hT, hS⟩ :=
    K5_loop O x u ℓ d mem X tO SO cA cC
      (fun F R hF hFu => hA O x u ℓ mem F R tO SO hF hFu hO)
      (fun F R => hC O x u ℓ mem F R tO SO hdc hO) hXu hXc hℓ u [] [] ⟨List.nodup_nil,
        List.nodup_nil, by simp, by simp, by simp, by simp⟩ (by simp) rfl
  refine ⟨T, S, L, Stepped.mapIn_runs hr, h1, h2, h3, ?_, ?_⟩
  · set D := (dfsList u ℓ mem).length
    set P := (u + 2) ^ 3 * (D + 1) * (tO + 2) with hP
    have e1 : cA * (u + 2) * (tO + 2) * (u + 1) ≤ cA * P := by
      rw [hP]
      have : (u + 2) * (tO + 2) * (u + 1) ≤ (u + 2) ^ 3 * (D + 1) * (tO + 2) := by
        have h : (u + 1) * 1 ≤ (u + 2) ^ 2 * (D + 1) :=
          Nat.mul_le_mul (by nlinarith) (by omega)
        calc (u + 2) * (tO + 2) * (u + 1) = (u + 2) * ((u + 1) * 1) * (tO + 2) := by ring
          _ ≤ (u + 2) * ((u + 2) ^ 2 * (D + 1)) * (tO + 2) := by gcongr
          _ = _ := by ring
      calc cA * (u + 2) * (tO + 2) * (u + 1) = cA * ((u + 2) * (tO + 2) * (u + 1)) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ this
    have e2 : cC * (u + 2) * (D + 1) * (u + 2) * (tO + 2) * (u + 1) ≤ cC * P := by
      rw [hP]
      calc cC * (u + 2) * (D + 1) * (u + 2) * (tO + 2) * (u + 1)
          = cC * ((u + 2) * (u + 2) * (u + 1) * (D + 1) * (tO + 2)) := by ring
        _ ≤ cC * ((u + 2) * (u + 2) * (u + 2) * (D + 1) * (tO + 2)) := by gcongr; omega
        _ = _ := by ring
    have e3 : 4 * (u + 1) ≤ 4 * P := by
      rw [hP]
      have : u + 1 ≤ (u + 2) ^ 3 * (D + 1) * (tO + 2) := by
        have h1 : u + 2 ≤ (u + 2) ^ 3 := by
          calc u + 2 = (u + 2) ^ 1 := by ring
            _ ≤ (u + 2) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
        have h2 : 1 ≤ (D + 1) * (tO + 2) := by nlinarith
        nlinarith
      omega
    have hexp : (6 * cA + 4 * cC + 45) * (u + 2) ^ 3 * (D + 1) * (tO + 2) =
        cA * P + cC * P + 4 * P + (5 * cA + 3 * cC + 41) * P := by rw [hP]; ring
    have hT' : T ≤ cA * (u + 2) * (tO + 2) * (u + 1) +
        cC * (u + 2) * (D + 1) * (u + 2) * (tO + 2) * (u + 1) + 4 * (u + 1) := by
      have : (u + 1) * (cA * (u + 2) * (tO + 2) + cC * (u + 2) * (D + 1) * (u + 2) * (tO + 2) + 4)
          = cA * (u + 2) * (tO + 2) * (u + 1) +
            cC * (u + 2) * (D + 1) * (u + 2) * (tO + 2) * (u + 1) + 4 * (u + 1) := by ring
      omega
    rw [hexp]; omega
  · have hE : 1 ≤ size x + SO + size d + size (dfsList u ℓ mem).length +
        (u + ℓ + 2) * (u + ℓ + 2) * (size u + size ℓ + 2) := by
      have : 1 ≤ (u + ℓ + 2) * (u + ℓ + 2) * (size u + size ℓ + 2) :=
        Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
      omega
    have hexp : (6 * cA + 4 * cC + 45) * (size x + SO + size d + size (dfsList u ℓ mem).length +
        (u + ℓ + 2) * (u + ℓ + 2) * (size u + size ℓ + 2)) =
        (5 * cA + 3 * cC + 40) * (size x + SO + size d + size (dfsList u ℓ mem).length +
        (u + ℓ + 2) * (u + ℓ + 2) * (size u + size ℓ + 2)) + (cA + cC + 5) *
        (size x + SO + size d + size (dfsList u ℓ mem).length +
        (u + ℓ + 2) * (u + ℓ + 2) * (size u + size ℓ + 2)) := by ring
    have : 1 ≤ (cA + cC + 5) * (size x + SO + size d + size (dfsList u ℓ mem).length +
        (u + ℓ + 2) * (u + ℓ + 2) * (size u + size ℓ + 2)) :=
      le_trans (by norm_num) (Nat.mul_le_mul (show 1 ≤ cA + cC + 5 by omega) hE)
    omega

end RingCSP.ContSp
