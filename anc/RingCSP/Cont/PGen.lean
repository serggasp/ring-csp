module

public import RingCSP.Cont.PDefs

@[expose] public section

namespace RingCSP.Cont.Pack

open Finset

/-- Generic value of a list of constraints. -/
private def cv (φ : ℕ → ℕ) (cs : List (List ℕ × PKind)) : Option ℕ :=
  cs.foldr (fun c acc => Option.map₂ (· + ·) (kindEv c.2 (c.1.map φ)) acc) (some 0)

private theorem cv_eq_some (φ : ℕ → ℕ) (cs : List (List ℕ × PKind)) (e : ℕ) :
    cv φ cs = some e ↔ (∀ c ∈ cs, (kindEv c.2 (c.1.map φ)).isSome) ∧
      (cs.map fun c => (kindEv c.2 (c.1.map φ)).getD 0).sum = e := by
  induction cs generalizing e with
  | nil =>
    show some 0 = some e ↔ _
    simp only [Option.some.injEq, List.not_mem_nil, false_imp_iff, imp_true_iff, true_and,
      List.map_nil, List.sum_nil]
  | cons c cs ih =>
    have h1 : cv φ (c :: cs) = Option.map₂ (· + ·) (kindEv c.2 (c.1.map φ)) (cv φ cs) := rfl
    rw [h1]
    rcases hk : kindEv c.2 (c.1.map φ) with _ | x
    · simp [hk]
    · rcases hr : cv φ cs with _ | y
      · have := (ih ((cs.map fun c => (kindEv c.2 (c.1.map φ)).getD 0).sum)).not.mp
          (by rw [hr]; simp)
        simp only [Option.map₂_none_right, reduceCtorEq, false_iff, List.mem_cons,
          forall_eq_or_imp, hk, Option.isSome_some, true_and, List.map_cons, List.sum_cons,
          Option.getD_some, not_and]
        intro h; exact absurd ⟨h, rfl⟩ this
      · have := (ih y).mp hr
        simp only [Option.map₂_some_some, Option.some.injEq, List.mem_cons, forall_eq_or_imp, hk,
          Option.isSome_some, true_and, List.map_cons, List.sum_cons, Option.getD_some, this.2]
        exact ⟨fun h => ⟨this.1, h⟩, fun h => h.2⟩

private theorem chainCons_forall (P : List ℕ × PKind → Prop) (base o : ℕ) (os : List ℕ) :
    (∀ c ∈ chainCons base (o :: os), P c) ↔ P ([o, base], .first) ∧
      ∀ t (h : t < os.length), P ([base + t, os[t], base + t + 1], .chain) := by
  simp only [chainCons, List.forall_mem_cons, List.forall_mem_map, List.forall_mem_iff_getElem,
    List.length_zipIdx, List.getElem_zipIdx]
  apply and_congr_right; intro _
  apply forall_congr'; intro t; apply forall_congr'; intro ht
  simp [Nat.add_assoc, Nat.add_comm 1 t]

/-- at most one member with value 1 -/
private def AMO (φ : ℕ → ℕ) (L : List ℕ) : Prop := ∀ i ∈ L, ∀ i' ∈ L, φ i = 1 → φ i' = 1 → i = i'

private def Good (φ : ℕ → ℕ) (base : ℕ) (L : List ℕ) : Prop :=
  ∀ t (h : t < L.length), (φ (base + t) = 1 ↔ ∃ s, ∃ hs : s < L.length, s ≤ t ∧ φ L[s] = 1)

private theorem isSome_ite1 (p : Prop) [Decidable p] :
    ((if p then some 0 else none : Option ℕ).isSome = true) ↔ p := by
  split <;> simp_all

private theorem isSome_ite2 (p q : Prop) [Decidable p] [Decidable q] :
    ((if p then none else if q then some 0 else none : Option ℕ).isSome = true) ↔ ¬p ∧ q := by
  split <;> [simp_all; (split <;> simp_all)]

private theorem exPref_succ (φ : ℕ → ℕ) (L : List ℕ) (t : ℕ) (ht : t + 1 < L.length) :
    (∃ s, ∃ hs : s < L.length, s ≤ t + 1 ∧ φ L[s] = 1) ↔
      (∃ s, ∃ hs : s < L.length, s ≤ t ∧ φ L[s] = 1) ∨ φ L[t + 1] = 1 := by
  constructor
  · rintro ⟨s, hs, hst, h⟩
    rcases Nat.lt_or_ge s (t + 1) with h' | h'
    · exact Or.inl ⟨s, hs, by omega, h⟩
    · right; obtain rfl : s = t + 1 := by omega
      exact h
  · rintro (⟨s, hs, hst, h⟩ | h)
    · exact ⟨s, hs, by omega, h⟩
    · exact ⟨t + 1, ht, le_rfl, h⟩

private theorem chain_iff (φ : ℕ → ℕ) (hφ : ∀ p, φ p ≤ 1) (base : ℕ) (L : List ℕ) (hL : L.Nodup) :
    (∀ c ∈ chainCons base L, (kindEv c.2 (c.1.map φ)).isSome) ↔ AMO φ L ∧ Good φ base L := by
  rcases L with _ | ⟨o, os⟩
  · simp [chainCons, AMO, Good]
  rw [chainCons_forall]
  simp only [List.map_cons, List.map_nil, kindEv, isSome_ite1, isSome_ite2]
  constructor
  · rintro ⟨hf, hc⟩
    have hG : Good φ base (o :: os) := by
      intro t
      induction t with
      | zero =>
        intro _
        simp only [Nat.add_zero, hf]
        constructor
        · intro h; exact ⟨0, by simp, le_rfl, by simpa using h⟩
        · rintro ⟨s, hs, hs0, h⟩
          obtain rfl : s = 0 := by omega
          simpa using h
      | succ t ih =>
        intro ht
        have ht' : t < os.length := by simp at ht; omega
        rw [exPref_succ φ _ t ht, ← ih (by omega), ← Nat.add_assoc, (hc t ht').2]
        have h1 := hφ (base + t); have h2 := hφ os[t]
        simp only [List.getElem_cons_succ]
        omega
    refine ⟨?_, hG⟩
    have key : ∀ s1 s2 (h1 : s1 < (o :: os).length) (h2 : s2 < (o :: os).length), s1 < s2 →
        φ (o :: os)[s1] = 1 → φ (o :: os)[s2] = 1 → False := by
      intro s1 s2 h1 h2 hlt e1 e2
      obtain ⟨t, rfl⟩ : ∃ t, s2 = t + 1 := ⟨s2 - 1, by omega⟩
      have ht' : t < os.length := by simp at h2; omega
      have := (hG t (by omega)).mpr ⟨s1, h1, by omega, e1⟩
      exact (hc t ht').1 ⟨this, by simpa using e2⟩
    intro i hi i' hi' e1 e2
    obtain ⟨s1, h1, rfl⟩ := List.getElem_of_mem hi
    obtain ⟨s2, h2, rfl⟩ := List.getElem_of_mem hi'
    rcases lt_trichotomy s1 s2 with h | h | h
    · exact (key _ _ h1 h2 h e1 e2).elim
    · subst h; rfl
    · exact (key _ _ h2 h1 h e2 e1).elim
  · rintro ⟨hA, hG⟩
    refine ⟨?_, fun t ht => ⟨?_, ?_⟩⟩
    · have := hG 0 (by simp)
      simp only [Nat.add_zero] at this
      have e : (∃ s, ∃ hs : s < (o :: os).length, s ≤ 0 ∧ φ (o :: os)[s] = 1) ↔ φ o = 1 := by
        constructor
        · rintro ⟨s, hs, hs0, h⟩; obtain rfl : s = 0 := by omega
          simpa using h
        · intro h; exact ⟨0, by simp, le_rfl, by simpa using h⟩
      rw [e] at this
      have := hφ base; have := hφ o; clear e hG hA; omega
    · rintro ⟨e1, e2⟩
      obtain ⟨s, hs, hst, h⟩ := (hG t (by simp; omega)).mp e1
      have := hA _ (List.getElem_mem hs) _ (List.getElem_mem (show t + 1 < (o :: os).length by
        simp; omega)) h (by simpa using e2)
      rw [hL.getElem_inj_iff] at this
      omega
    · have g1 := hG (t + 1) (by simp; omega)
      have g0 := hG t (by simp; omega)
      rw [exPref_succ φ _ t (by simp; omega), ← g0, ← Nat.add_assoc] at g1
      simp only [List.getElem_cons_succ] at g1
      have := hφ (base + t); have := hφ os[t]; have := hφ (base + t + 1)
      clear g0 hG hA; omega

private theorem mem_occOf (A : ℕ → Finset ℕ) (F : List ℕ) (v i : ℕ) :
    i ∈ occOf A F v ↔ i < F.length ∧ v ∈ A (F.getD i 0) := by
  simp [occOf]

private theorem occOf_nodup (A : ℕ → Finset ℕ) (F : List ℕ) (v : ℕ) : (occOf A F v).Nodup :=
  (List.nodup_range).filter _

private theorem elem_forall (A : ℕ → Finset ℕ) (F : List ℕ) (P : List ℕ × PKind → Prop)
    (base v : ℕ) (vs : List ℕ) :
    (∀ c ∈ elemCons A F base (v :: vs), P c) ↔ (∀ c ∈ chainCons base (occOf A F v), P c) ∧
      ∀ c ∈ elemCons A F (base + (occOf A F v).length) vs, P c := by
  simp only [elemCons, List.forall_mem_append]

private abbrev Sat (φ : ℕ → ℕ) (cs : List (List ℕ × PKind)) : Prop :=
  ∀ c ∈ cs, (kindEv c.2 (c.1.map φ)).isSome

private theorem elem_amo (A : ℕ → Finset ℕ) (F : List ℕ) (φ : ℕ → ℕ) (hφ : ∀ p, φ p ≤ 1) :
    ∀ (vs : List ℕ) (base : ℕ), Sat φ (elemCons A F base vs) → ∀ v ∈ vs, AMO φ (occOf A F v)
  | [], _, _ => by simp
  | v :: vs, base, h => by
    rw [Sat, elem_forall] at h
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact ((chain_iff φ hφ base _ (occOf_nodup A F u)).mp h.1).1
    · exact elem_amo A F φ hφ vs _ h.2 u hu

private theorem elem_unique (A : ℕ → Finset ℕ) (F : List ℕ) (φ₁ φ₂ : ℕ → ℕ)
    (h₁ : ∀ p, φ₁ p ≤ 1) (h₂ : ∀ p, φ₂ p ≤ 1) (hx : ∀ p < F.length, φ₁ p = φ₂ p) :
    ∀ (vs : List ℕ) (base : ℕ), Sat φ₁ (elemCons A F base vs) → Sat φ₂ (elemCons A F base vs) →
      ∀ p, base ≤ p → p < base + (vs.map fun v => (occOf A F v).length).sum → φ₁ p = φ₂ p
  | [], _, _, _ => by intro p _ _; simp at *; omega
  | v :: vs, base, s₁, s₂ => by
    rw [Sat, elem_forall] at s₁ s₂
    intro p hp1 hp2
    simp only [List.map_cons, List.sum_cons] at hp2
    rcases Nat.lt_or_ge p (base + (occOf A F v).length) with hp | hp
    · have g₁ := ((chain_iff φ₁ h₁ base _ (occOf_nodup A F v)).mp s₁.1).2 (p - base) (by omega)
      have g₂ := ((chain_iff φ₂ h₂ base _ (occOf_nodup A F v)).mp s₂.1).2 (p - base) (by omega)
      rw [show base + (p - base) = p by omega] at g₁ g₂
      have e : ∀ s (hs : s < (occOf A F v).length), φ₁ (occOf A F v)[s] = φ₂ (occOf A F v)[s] :=
        fun s hs => hx _ ((mem_occOf A F v _).mp (List.getElem_mem hs)).1
      have : φ₁ p = 1 ↔ φ₂ p = 1 := by
        rw [g₁, g₂]
        exact exists_congr fun s => exists_congr fun hs => by rw [e s hs]
      have := h₁ p; have := h₂ p; clear g₁ g₂ e; omega
    · exact elem_unique A F φ₁ φ₂ h₁ h₂ hx vs _ s₁.2 s₂.2 p hp (by omega)

private theorem elem_exists (A : ℕ → Finset ℕ) (F : List ℕ) :
    ∀ (vs : List ℕ) (base : ℕ) (g : ℕ → ℕ), (∀ p, g p ≤ 1) → F.length ≤ base →
      (∀ v ∈ vs, AMO g (occOf A F v)) →
      ∃ φ : ℕ → ℕ, (∀ p < base, φ p = g p) ∧
        (∀ p, base + (vs.map fun v => (occOf A F v).length).sum ≤ p → φ p = 0) ∧
        (∀ p, φ p ≤ 1) ∧ Sat φ (elemCons A F base vs)
  | [], base, g, hg, _, _ => by
    refine ⟨fun p => if p < base then g p else 0, fun p hp => by simp [hp],
      fun p hp => by simp at hp; simp; omega, fun p => ?_, by simp [Sat, elemCons]⟩
    dsimp only; split <;> simp [hg]
  | v :: vs, base, g, hg, hb, hA => by
    set L := occOf A F v with hLdef
    have hLl : (occOf A F v).length = L.length := rfl
    have hLn : ∀ s (hs : s < L.length), L[s] < F.length :=
      fun s hs => ((mem_occOf A F v _).mp (List.getElem_mem hs)).1
    let g' : ℕ → ℕ := fun p => if base ≤ p ∧ p < base + L.length then
      (if ∃ s, ∃ hs : s < L.length, s ≤ p - base ∧ g L[s] = 1 then 1 else 0) else g p
    have hg' : ∀ p, g' p ≤ 1 := fun p => by
      simp only [g']; split
      · split <;> simp
      · exact hg p
    have hgg : ∀ p < F.length, g' p = g p := fun p hp => by
      simp only [g']; rw [ite_eq_right (by omega)]
    have hA' : ∀ u ∈ vs, AMO g' (occOf A F u) := by
      intro u hu i hi i' hi' e1 e2
      rw [hgg i ((mem_occOf A F u i).mp hi).1] at e1
      rw [hgg i' ((mem_occOf A F u i').mp hi').1] at e2
      exact hA u (List.mem_cons_of_mem _ hu) i hi i' hi' e1 e2
    obtain ⟨φ, h1, h2, h3, h4⟩ := elem_exists A F vs (base + L.length) g' hg' (by omega) hA'
    have hφL : ∀ s (hs : s < L.length), φ L[s] = g L[s] := fun s hs => by
      rw [h1 _ (by have := hLn s hs; omega), hgg _ (hLn s hs)]
    refine ⟨φ, fun p hp => ?_, fun p hp => h2 p (by simp at hp; omega), h3, ?_⟩
    · rw [h1 p (by omega)]; simp only [g']; rw [ite_eq_right (by omega)]
    · rw [Sat, elem_forall]
      refine ⟨(chain_iff φ h3 base _ (occOf_nodup A F v)).mpr ⟨?_, ?_⟩, h4⟩
      · intro i hi i' hi' e1 e2
        obtain ⟨s1, hs1, rfl⟩ := List.getElem_of_mem hi
        obtain ⟨s2, hs2, rfl⟩ := List.getElem_of_mem hi'
        rw [hφL] at e1 e2
        exact hA v List.mem_cons_self _ (List.getElem_mem hs1) _ (List.getElem_mem hs2) e1 e2
      · intro t ht
        rw [h1 _ (by omega)]
        simp only [g']
        rw [ite_eq_left (by omega), show base + t - base = t by omega]
        constructor
        · intro h
          split at h
          · obtain ⟨s, hs, hst, e⟩ := ‹∃ s, ∃ hs : s < L.length, s ≤ t ∧ g L[s] = 1›
            exact ⟨s, hs, hst, by rw [hφL]; exact e⟩
          · simp at h
        · rintro ⟨s, hs, hst, e⟩
          rw [ite_eq_left ⟨s, hs, hst, by rw [← hφL]; exact e⟩]

private theorem getD_first (l : List ℕ) : (kindEv .first l).getD 0 = 0 := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> simp only [kindEv, Option.getD_none]
  split_ifs <;> rfl

private theorem getD_chain (l : List ℕ) : (kindEv .chain l).getD 0 = 0 := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, l⟩⟩⟩⟩ <;> simp only [kindEv, Option.getD_none]
  split_ifs <;> rfl

private theorem elem_kinds (A : ℕ → Finset ℕ) (F : List ℕ) :
    ∀ (vs : List ℕ) (base : ℕ), ∀ c ∈ elemCons A F base vs, c.2 = .first ∨ c.2 = .chain
  | [], _ => by simp [elemCons]
  | v :: vs, base => by
    rw [elem_forall]
    refine ⟨?_, elem_kinds A F vs _⟩
    rcases occOf A F v with _ | ⟨o, os⟩
    · simp [chainCons]
    · rw [chainCons_forall]; simp

private theorem val_iff (A : ℕ → Finset ℕ) (w : ℕ → ℕ) (B : ℕ) (F : List ℕ) (φ : ℕ → ℕ) (e : ℕ) :
    (pkCsp A w B F).val φ = some e ↔ Sat φ (elemCons A F F.length (elemsOf A F)) ∧
      ∑ i ∈ range F.length, φ i * (w (F.getD i 0) + B) = e := by
  change cv φ _ = some e ↔ _
  rw [cv_eq_some]
  simp only [pkCsp, List.forall_mem_append, List.map_append, List.sum_append]
  have hW : ∀ c ∈ (List.range F.length).map (fun i => ([i], PKind.wt (w (F.getD i 0) + B))),
      (kindEv c.2 (c.1.map φ)).isSome := by
    simp [kindEv]
  have hE : ((elemCons A F F.length (elemsOf A F)).map
      fun c => (kindEv c.2 (c.1.map φ)).getD 0).sum = 0 := by
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
    rcases c with ⟨l, k⟩
    rcases elem_kinds A F _ _ _ hc with h | h <;> simp only at h <;> subst h
    · exact getD_first _
    · exact getD_chain _
  rw [hE, Nat.add_zero]
  simp only [List.map_map, Function.comp_def, List.map_cons, List.map_nil, kindEv,
    Option.getD_some]
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨hW, h.1⟩, h.2⟩⟩

/-- The packing of an assignment. -/
private def Qof (F : List ℕ) (ψ : ℕ → ℕ) : Finset ℕ :=
  ((range F.length).filter fun i => ψ i = 1).image (F.getD · 0)

private theorem getD_inj (F : List ℕ) (hF : F.Nodup) {i i' : ℕ} (hi : i < F.length)
    (hi' : i' < F.length) (h : F.getD i 0 = F.getD i' 0) : i = i' := by
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hi'] at h
  exact (hF.getElem_inj_iff).mp h

private theorem mem_Qof (F : List ℕ) (hF : F.Nodup) (ψ : ℕ → ℕ) (i : ℕ) (hi : i < F.length) :
    F.getD i 0 ∈ Qof F ψ ↔ ψ i = 1 := by
  simp only [Qof, mem_image, mem_filter, mem_range]
  constructor
  · rintro ⟨i', ⟨hi', h⟩, e⟩
    rwa [← getD_inj F hF hi' hi e]
  · intro h; exact ⟨i, ⟨hi, h⟩, rfl⟩

private theorem Qof_sub (F : List ℕ) (ψ : ℕ → ℕ) : Qof F ψ ⊆ F.toFinset := by
  intro q hq
  simp only [Qof, mem_image, mem_filter, mem_range] at hq
  obtain ⟨i, ⟨hi, _⟩, rfl⟩ := hq
  rw [List.getD_eq_getElem _ _ hi, List.mem_toFinset]
  exact List.getElem_mem hi

private theorem Qof_congr (F : List ℕ) (ψ ψ' : ℕ → ℕ) (h : ∀ p < F.length, ψ p = ψ' p) :
    Qof F ψ = Qof F ψ' := by
  unfold Qof
  congr 1
  exact Finset.filter_congr fun i hi => by rw [h i (mem_range.mp hi)]

private theorem sum_Qof (w : ℕ → ℕ) (B : ℕ) (F : List ℕ) (hF : F.Nodup) (ψ : ℕ → ℕ)
    (hψ : ∀ p, ψ p ≤ 1) :
    ∑ i ∈ range F.length, ψ i * (w (F.getD i 0) + B) = setWt w (Qof F ψ) + (Qof F ψ).card * B := by
  have h1 : ∑ i ∈ range F.length, ψ i * (w (F.getD i 0) + B) =
      ∑ i ∈ (range F.length).filter (fun i => ψ i = 1), (w (F.getD i 0) + B) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := hψ i
    split_ifs with h
    · rw [h, one_mul]
    · rw [show ψ i = 0 by omega, zero_mul]
  have hinj : Set.InjOn (F.getD · 0) ((range F.length).filter (fun i => ψ i = 1) : Set ℕ) := by
    intro i hi i' hi' e
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hi hi'
    exact getD_inj F hF hi.1 hi'.1 e
  rw [h1, setWt, Qof, Finset.sum_image hinj, Finset.card_image_of_injOn hinj, Finset.sum_add_distrib,
    Finset.sum_const, smul_eq_mul]

private theorem amo_iff (A : ℕ → Finset ℕ) (F : List ℕ) (hF : F.Nodup) (ψ : ℕ → ℕ) :
    (∀ v ∈ elemsOf A F, AMO ψ (occOf A F v)) ↔ ((Qof F ψ : Set ℕ).PairwiseDisjoint A) := by
  constructor
  · intro h q hq q' hq' hne
    simp only [Qof, coe_image, coe_filter, mem_range, Set.mem_image, Set.mem_ofPred_eq] at hq hq'
    obtain ⟨i, ⟨hi, e1⟩, rfl⟩ := hq
    obtain ⟨i', ⟨hi', e2⟩, rfl⟩ := hq'
    rw [Function.onFun, Finset.disjoint_left]
    intro v hv hv'
    have hvE : v ∈ elemsOf A F := by
      rw [elemsOf, Finset.mem_sort, Finset.mem_biUnion]
      refine ⟨_, ?_, hv⟩
      rw [List.getD_eq_getElem _ _ hi, List.mem_toFinset]; exact List.getElem_mem hi
    have := h v hvE i ((mem_occOf A F v i).mpr ⟨hi, hv⟩) i' ((mem_occOf A F v i').mpr ⟨hi', hv'⟩)
      e1 e2
    exact hne (by rw [this])
  · intro h v _ i hi i' hi' e1 e2
    rw [mem_occOf] at hi hi'
    by_contra hne
    have hne' : F.getD i 0 ≠ F.getD i' 0 := fun e => hne (getD_inj F hF hi.1 hi'.1 e)
    have := h ((mem_Qof F hF ψ i hi.1).mpr e1) ((mem_Qof F hF ψ i' hi'.1).mpr e2) hne'
    rw [Function.onFun, Finset.disjoint_left] at this
    exact this hi.2 hi'.2

private theorem split_wt {s q a j B : ℕ} (hs : s < B) (ha : a < B) (h : s + q * B = a + j * B) :
    s = a ∧ q = j := by
  have hB : 0 < B := by omega
  have e1 : (s + q * B) % B = s := by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs]
  have e2 : (a + j * B) % B = a := by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]
  have hsa : s = a := by rw [← e1, ← e2, h]
  subst hsa
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_right hB (by omega)⟩

open Classical in
theorem pcCount_pkCsp (A : ℕ → Finset ℕ) (w : ℕ → ℕ) (B : ℕ) (F : List ℕ) (hF : F.Nodup)
    (hB : setWt w F.toFinset < B) (j a : ℕ) (ha : a < B) :
    pcCount (pkCsp A w B F) (a + j * B) =
      (F.toFinset.powerset.filter fun Q : Finset ℕ =>
        Q.card = j ∧ (Q : Set ℕ).PairwiseDisjoint A ∧ setWt w Q = a).card := by
  set C := pkCsp A w B F with hC
  let Iv : (Fin C.nv → Fin 2) → ℕ → ℕ := fun φ x =>
    if h : x < C.nv then ((φ ⟨x, h⟩ : Fin 2) : ℕ) else 0
  have hIv : ∀ φ p, Iv φ p ≤ 1 := fun φ p => by
    simp only [Iv]; split
    · have := (φ ⟨p, ‹_›⟩).isLt; omega
    · omega
  have hnv : C.nv = F.length + ((elemsOf A F).map fun v => (occOf A F v).length).sum := rfl
  have hwt : ∀ Q ⊆ F.toFinset, setWt w Q < B := fun Q hQ =>
    lt_of_le_of_lt (Finset.sum_le_sum_of_subset hQ) hB
  unfold pcCount
  apply Finset.card_nbij (fun φ => Qof F (Iv φ))
  · intro φ hφ
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hφ
    obtain ⟨hS, hs⟩ := (val_iff A w B F (Iv φ) _).mp hφ
    rw [sum_Qof w B F hF _ (hIv φ)] at hs
    obtain ⟨h1, h2⟩ := split_wt (hwt _ (Qof_sub F _)) ha hs
    simp only [coe_filter, mem_powerset, Set.mem_ofPred_eq]
    exact ⟨Qof_sub F _, h2, (amo_iff A F hF _).mp (elem_amo A F _ (hIv φ) _ _ hS), h1⟩
  · intro φ₁ hφ₁ φ₂ hφ₂ hQ
    simp only at hQ
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hφ₁ hφ₂
    replace hφ₁ := (val_iff A w B F (Iv φ₁) _).mp hφ₁
    replace hφ₂ := (val_iff A w B F (Iv φ₂) _).mp hφ₂
    have hx : ∀ p < F.length, Iv φ₁ p = Iv φ₂ p := fun p hp => by
      have e1 := mem_Qof F hF (Iv φ₁) p hp
      have e2 := mem_Qof F hF (Iv φ₂) p hp
      rw [hQ] at e1
      have e := e1.symm.trans e2
      have := hIv φ₁ p; have := hIv φ₂ p; clear e1 e2 hφ₁ hφ₂; omega
    have hall : ∀ p, Iv φ₁ p = Iv φ₂ p := fun p => by
      rcases Nat.lt_or_ge p F.length with hp | hp
      · exact hx p hp
      rcases Nat.lt_or_ge p C.nv with hp' | hp'
      · exact elem_unique A F _ _ (hIv φ₁) (hIv φ₂) hx _ _ hφ₁.1 hφ₂.1 p hp (by rw [← hnv]; exact hp')
      · simp only [Iv, dite_eq_right (show ¬ p < C.nv by omega)]
    funext x
    apply Fin.ext
    have := hall x.val
    simpa [Iv, x.isLt] using this
  · intro Q hQ
    simp only [coe_filter, mem_powerset, Set.mem_ofPred_eq] at hQ
    obtain ⟨hQF, hcard, hpd, hwQ⟩ := hQ
    let g : ℕ → ℕ := fun p => if p < F.length ∧ F.getD p 0 ∈ Q then 1 else 0
    have hg : ∀ p, g p ≤ 1 := fun p => by simp only [g]; split <;> omega
    have hQg : Qof F g = Q := by
      ext q
      constructor
      · intro hq
        simp only [Qof, mem_image, mem_filter, mem_range] at hq
        obtain ⟨i, ⟨hi, e⟩, rfl⟩ := hq
        simp only [g] at e
        split at e
        · exact ‹_ ∧ _›.2
        · omega
      · intro hq
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp (hQF hq))
        rw [← List.getD_eq_getElem _ 0 hi] at hq ⊢
        rw [mem_Qof F hF g i hi]
        simp only [g, ite_eq_left (And.intro hi hq)]
    have hamo := (amo_iff A F hF g).mpr (by rw [hQg]; exact hpd)
    obtain ⟨φ0, h1, h2, h3, h4⟩ := elem_exists A F (elemsOf A F) F.length g hg le_rfl hamo
    let φ : Fin C.nv → Fin 2 := fun x => ⟨φ0 x, by have := h3 x; omega⟩
    have hIφ : Iv φ = φ0 := by
      funext p
      simp only [Iv, φ]
      split
      · rfl
      · exact (h2 p (by rw [← hnv]; omega)).symm
    have hQφ : Qof F φ0 = Q := by rw [← hQg]; exact Qof_congr F _ _ h1
    refine ⟨φ, ?_, ?_⟩
    · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
      change C.val (Iv φ) = _
      rw [hIφ]
      refine (val_iff A w B F φ0 _).mpr ⟨h4, ?_⟩
      rw [sum_Qof w B F hF _ h3, hQφ, hwQ, hcard]
    · change Qof F (Iv φ) = Q
      rw [hIφ, hQφ]

private theorem chain_width (base : ℕ) (L : List ℕ) :
    ((chainCons base L).map fun c => c.1.length).sum ≤ 3 * L.length := by
  rcases L with _ | ⟨o, os⟩
  · simp [chainCons]
  · simp [chainCons, Function.comp_def]
    omega

private theorem elem_width (A : ℕ → Finset ℕ) (F : List ℕ) : ∀ (vs : List ℕ) (base : ℕ),
    ((elemCons A F base vs).map fun c => c.1.length).sum ≤
      3 * (vs.map fun v => (occOf A F v).length).sum
  | [], _ => by simp [elemCons]
  | v :: vs, base => by
    simp only [elemCons, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    have := chain_width base (occOf A F v)
    have := elem_width A F vs (base + (occOf A F v).length)
    omega

private theorem elem_scopes (A : ℕ → Finset ℕ) (F : List ℕ) : ∀ (vs : List ℕ) (base : ℕ),
    F.length ≤ base → ∀ c ∈ elemCons A F base vs, c.1.length ≤ 3 ∧ c.1.Nodup ∧
      ∀ x ∈ c.1, x < base + (vs.map fun v => (occOf A F v).length).sum
  | [], _, _ => by simp [elemCons]
  | v :: vs, base, hb => by
    rw [elem_forall]
    constructor
    · have hlt : ∀ x ∈ occOf A F v, x < F.length := fun x hx => ((mem_occOf A F v x).mp hx).1
      rcases hL : occOf A F v with _ | ⟨o, os⟩
      · simp [chainCons]
      rw [hL] at hlt
      have hlen : (occOf A F v).length = os.length + 1 := by rw [hL]; rfl
      rw [chainCons_forall]
      have ho := hlt o List.mem_cons_self
      have hos : ∀ t (h : t < os.length), os[t] < F.length :=
        fun t h => hlt _ (List.mem_cons_of_mem _ (List.getElem_mem h))
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      refine ⟨⟨by simp, by simp; omega, by simp; omega⟩, fun t ht => ⟨by simp, ?_, ?_⟩⟩
      · have := hos t ht
        simp; omega
      · have := hos t ht
        simp; omega
    · intro c hc
      obtain ⟨h1, h2, h3⟩ := elem_scopes A F vs _ (by omega) c hc
      refine ⟨h1, h2, fun x hx => ?_⟩
      have := h3 x hx
      simp only [List.map_cons, List.sum_cons]
      omega

theorem pkCsp_nv_le (A : ℕ → Finset ℕ) (w : ℕ → ℕ) (B d : ℕ) (F : List ℕ)
    (hA : ∀ i ∈ F, (A i).card ≤ d) : (pkCsp A w B F).nv ≤ (d + 1) * F.length := by
  show F.length + _ ≤ _
  have hE : (elemsOf A F).Nodup := Finset.sort_nodup _ _
  rw [← List.sum_toFinset _ hE, elemsOf, Finset.sort_toFinset]
  have hocc : ∀ v, (occOf A F v).length =
      ∑ i ∈ range F.length, if v ∈ A (F.getD i 0) then 1 else 0 := fun v => by
    rw [← Finset.card_filter, ← List.toFinset_card_of_nodup (occOf_nodup A F v)]
    congr 1; ext i; simp [mem_occOf]
  simp only [hocc]
  rw [Finset.sum_comm]
  have : ∀ i ∈ range F.length,
      (∑ v ∈ F.toFinset.biUnion A, if v ∈ A (F.getD i 0) then 1 else 0) ≤ d := fun i hi => by
    rw [← Finset.card_filter]
    refine le_trans (Finset.card_le_card fun v hv => (Finset.mem_filter.mp hv).2) (hA _ ?_)
    rw [List.getD_eq_getElem _ _ (mem_range.mp hi)]; exact List.getElem_mem _
  have := Finset.sum_le_sum this
  simp only [Finset.sum_const, card_range, smul_eq_mul] at this
  nlinarith

theorem pkCsp_scopes (A : ℕ → Finset ℕ) (w : ℕ → ℕ) (B : ℕ) (F : List ℕ) :
    ∀ c ∈ (pkCsp A w B F).cons,
      c.1.length ≤ 3 ∧ c.1.Nodup ∧ ∀ x ∈ c.1, x < (pkCsp A w B F).nv := by
  intro c hc
  simp only [pkCsp, List.mem_append, List.mem_map, List.mem_range] at hc ⊢
  rcases hc with ⟨i, hi, rfl⟩ | hc
  · simp; omega
  · obtain ⟨h1, h2, h3⟩ := elem_scopes A F _ _ le_rfl c hc
    exact ⟨h1, h2, h3⟩

theorem pkCsp_width (A : ℕ → Finset ℕ) (w : ℕ → ℕ) (B : ℕ) (F : List ℕ) :
    ((pkCsp A w B F).cons.map fun c => c.1.length).sum ≤ 3 * (pkCsp A w B F).nv := by
  simp only [pkCsp, List.map_append, List.sum_append, List.map_map, Function.comp_def,
    List.length_cons, List.length_nil]
  have := elem_width A F (elemsOf A F) F.length
  simp only [List.map_const', List.sum_replicate, List.length_range, smul_eq_mul]
  omega

end RingCSP.Cont.Pack
