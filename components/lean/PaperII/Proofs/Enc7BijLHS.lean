import PaperII.Proofs.Enc7BijPrim

/-! `enc:bijection-fixed`: the left side `N_{σ,E}(A)` as a sum over fixed data `(𝔣, T, c)` with
codes as a total function (`none` on `T`). -/

namespace PaperII.Batch7.Proofs.Bij

open PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6 PaperII.Batch7 PaperII.Batch7.PF
open PaperII.Batch7.Proofs

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ}

/-- Total grade of the codes. -/
def rhoS (cf : Fin (M1 x) → Option (CodeT x)) : ℕ := ∑ e, (cf e).elim 0 fun cd => cd.1.ρ

/-- Total exponent of the codes. -/
def expS (cf : Fin (M1 x) → Option (CodeT x)) : ℕ := ∑ e, (cf e).elim 0 fun cd => cexp (wν x) cd.1

/-- Number of negative codes. -/
def negS (cf : Fin (M1 x) → Option (CodeT x)) : ℕ :=
  (Finset.univ.filter fun e => ∃ cd, cf e = some cd ∧ cd.1.plus = false).card

/-- Valid fixed data of class `F` and case `(s, E)`. -/
def PL (F : ℕ) (s : Bool) (E : ℕ) (a : FD x C) : Prop :=
  a.1.Allowed ∧ a.1.Dir ∧ a.2.1 ∈ STC x ∧ PinCons a.1 a.2.1 ∧ Fcount a.1 a.2.1 = F ∧
    Match a.2.1 a.2.2 ∧ rhoS a.2.2 ≤ R1 x C ∧ varpi a.1 = 1 ∧
    (∀ e cd, a.2.2 e = some cd → cd.1.check (wν x) (νF x C a.1 a.2.1 e (ends x e).1) ∧
      cd.1.check (wν x) (νF x C a.1 a.2.1 e (ends x e).2)) ∧
    decide (Odd (negS a.2.2)) = s ∧ expS a.2.2 = E

/-- The fixed data of the left side. -/
def TL (C : ℕ) (x : RedInput) (F : ℕ) (s : Bool) (E : ℕ) : Finset (FD x C) :=
  Finset.univ.filter (PL F s E)

/-- The total function of the codes of a fixed term. -/
def cfOf {T : Finset (Fin (M1 x))} (cs : CodesFor x T) : Fin (M1 x) → Option (CodeT x) :=
  fun e => if h : e ∈ T then none else some (cs ⟨e, h⟩)

lemma match_cfOf {T : Finset (Fin (M1 x))} (cs : CodesFor x T) : Match T (cfOf cs) := by
  intro e; unfold cfOf; split_ifs with h <;> simp [h]

/-- The codes of a total function matching `T`. -/
def csOf {T : Finset (Fin (M1 x))} {cf : Fin (M1 x) → Option (CodeT x)} (hm : Match T cf) :
    CodesFor x T :=
  fun e => (cf e.1).get (by rw [Option.isSome_iff_ne_none]; exact fun h => e.2 ((hm e.1).2 h))

lemma cfOf_csOf {T : Finset (Fin (M1 x))} {cf : Fin (M1 x) → Option (CodeT x)} (hm : Match T cf) :
    cfOf (csOf hm) = cf := by
  funext e
  unfold cfOf csOf
  split_ifs with h
  · exact ((hm e).1 h).symm
  · simp

lemma csOf_cfOf {T : Finset (Fin (M1 x))} (cs : CodesFor x T) : csOf (match_cfOf cs) = cs := by
  funext e
  unfold csOf cfOf
  simp [e.2]

lemma sum_cfOf {T : Finset (Fin (M1 x))} (cs : CodesFor x T) (g : CodeT x → ℕ) :
    ∑ e, ((cfOf cs) e).elim 0 g = ∑ e, g (cs e) := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun e => e ∉ T))]
  · rw [Finset.sum_subtype (p := fun e => e ∉ T) _ (by simp)]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp [cfOf, e.2]
  · intro e _ he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at he
    simp [cfOf, he]

lemma negS_cfOf {T : Finset (Fin (M1 x))} (cs : CodesFor x T) :
    negS (cfOf cs) = (Finset.univ.filter fun e => (cs e).1.plus = false).card := by
  unfold negS
  refine (Finset.card_bij (fun e _ => e.1) ?_ ?_ ?_).symm
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    exact ⟨cs e, by simp [cfOf, e.2], he⟩
  · intro e _ e' _ h; exact Subtype.ext h
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    obtain ⟨cd, hcd, hp⟩ := he
    have heT : e ∉ T := fun h => by simp [cfOf, h] at hcd
    refine ⟨⟨e, heT⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simp only [cfOf, heT, dif_neg, not_false_eq_true, Option.some.injEq] at hcd
    rw [hcd]; exact hp

lemma checks_cfOf (𝔣 : Fields x C) {T : Finset (Fin (M1 x))} (cs : CodesFor x T) :
    (∀ e cd, (cfOf cs) e = some cd → cd.1.check (wν x) (νF x C 𝔣 T e (ends x e).1) ∧
      cd.1.check (wν x) (νF x C 𝔣 T e (ends x e).2)) ↔
    (∀ e (h : e ∉ T), (cs ⟨e, h⟩).1.check (wν x) (νF x C 𝔣 T e (ends x e).1) ∧
      (cs ⟨e, h⟩).1.check (wν x) (νF x C 𝔣 T e (ends x e).2)) := by
  constructor
  · intro H e h; exact H e _ (by simp [cfOf, h])
  · intro H e cd hcd
    have heT : e ∉ T := fun h => by simp [cfOf, h] at hcd
    simp only [cfOf, heT, dif_neg, not_false_eq_true, Option.some.injEq] at hcd
    rw [← hcd]; exact H e heT

lemma cond_iff (F : ℕ) (s : Bool) (E : ℕ) (𝔣 : Fields x C) {T : Finset (Fin (M1 x))} (hT : T ∈ STC x)
    (cs : CodesFor x T) :
    (IsFixedTerm 𝔣 F T cs ∧ ValidTerm 𝔣 (νF x C) T cs ∧ caseOf cs = (s, E)) ↔
      PL F s E (𝔣, T, cfOf cs) := by
  unfold IsFixedTerm ValidTerm caseOf PL
  simp only
  rw [checks_cfOf, negS_cfOf]
  unfold rhoS expS
  rw [sum_cfOf, sum_cfOf]
  simp only [Prod.mk.injEq]
  constructor
  · rintro ⟨⟨h1, h2, -, h4, h5, h6⟩, ⟨h7, h8⟩, h9, h10⟩
    exact ⟨h1, h2, hT, h4, h5, match_cfOf cs, h6, h7, h8, h9, h10⟩
  · rintro ⟨h1, h2, -, h4, h5, -, h6, h7, h8, h9, h10⟩
    exact ⟨⟨h1, h2, hT, h4, h5, h6⟩, ⟨h7, h8⟩, h9, h10⟩

/-- **The left side** as a sum over the fixed data `TL`. -/
theorem lhs_eq (F : ℕ) (s : Bool) (E : ℕ) (A : (Fin (k x) → Bool) → ℕ) :
    Ncount (C := C) x F s E (νF x C) A = ∑ a ∈ TL C x F s E, A (aU a.1) := by
  unfold Ncount TL
  rw [Finset.sum_filter]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun 𝔣 _ => ?_
  rw [Fintype.sum_prod_type]
  unfold STC
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun T _ => ?_
  split_ifs with hT
  · have hT' : T ∈ STC x := by unfold STC; simpa using hT
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_bij' (fun cs _ => cfOf cs) (fun cf hcf => csOf (by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hcf; exact hcf.2.2.2.2.2.1))
      ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    · intro cs hcs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hcs ⊢
      exact (cond_iff F s E 𝔣 hT' cs).1 hcs
    · intro cf hcf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hcf ⊢
      rw [cond_iff F s E 𝔣 hT', cfOf_csOf]
      exact hcf
    · intro cs _; exact csOf_cfOf cs
    · intro cf _; exact cfOf_csOf _
  · symm
    refine Finset.sum_eq_zero fun cf _ => ?_
    rw [if_neg]
    rintro ⟨-, -, h, -⟩
    exact hT (by simpa [STC] using h)

end

end PaperII.Batch7.Proofs.Bij
