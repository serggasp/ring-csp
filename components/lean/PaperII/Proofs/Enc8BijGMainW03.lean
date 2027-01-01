import PaperII.Proofs.Enc8BijGMainW02
import PaperII.Proofs.Enc8PayloadG6

/-! `enc:bijection` (Part G), vertex part, records: **previous and next vertices in increasing
lists.** In a strictly increasing list the previous vertex of `z` (`prevIn`) is the largest entry
below `z` (none if there is none) and the next vertex (`nextIn`) the least entry above `z`; both
commute with injective maps. Potential vertices of smaller kind come first in the fixed order of
`V^pot(𝔟)` (`lt_of_pKind_lt`). -/

set_option linter.unusedSimpArgs false

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch5.Enc PaperII.Batch6 Enc8PotEmbed

open Classical

noncomputable section

section Lists

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

lemma idxOf_map_inj {f : α → β} (hf : Function.Injective f) (l : List α) (a : α) :
    (l.map f).idxOf (f a) = l.idxOf a := by
  induction l with
  | nil => rfl
  | cons c t ih =>
    simp only [List.map_cons, List.idxOf_cons]
    by_cases h : c = a
    · subst h; simp
    · have : f c ≠ f a := fun e => h (hf e)
      simp [h, this, ih]

end Lists

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)}

section PrevNext

/-- `prevIn` commutes with injective maps. -/
lemma prevIn_map {n : ℕ} {f : Fin n → PV x C b} (hf : Function.Injective f) (l : List (Fin n)) (a : Fin n) :
    prevIn (l.map f) (f a) = ((if a ∈ l then match l.idxOf a with
      | 0 => none
      | k + 1 => l[k]?
      else none) : Option (Fin n)).map f := by
  unfold prevIn
  have hm : f a ∈ l.map f ↔ a ∈ l := List.mem_map_of_injective hf
  by_cases ha : a ∈ l
  · rw [if_pos (hm.2 ha), if_pos ha, idxOf_map_inj hf]
    cases l.idxOf a with
    | zero => rfl
    | succ k => simp
  · rw [if_neg (fun h => ha (hm.1 h)), if_neg ha]; rfl

/-- `nextIn` commutes with injective maps. -/
lemma nextIn_map {n : ℕ} {f : Fin n → PV x C b} (hf : Function.Injective f) (l : List (Fin n)) (a : Fin n) :
    nextIn (l.map f) (f a) = ((if a ∈ l then l[l.idxOf a + 1]? else none) : Option (Fin n)).map f := by
  unfold nextIn
  have hm : f a ∈ l.map f ↔ a ∈ l := List.mem_map_of_injective hf
  by_cases ha : a ∈ l
  · rw [if_pos (hm.2 ha), if_pos ha, idxOf_map_inj hf]; simp
  · rw [if_neg (fun h => ha (hm.1 h)), if_neg ha]; rfl

variable {γ : Type*} [LinearOrder γ]

/-- The previous entry in a strictly increasing list (generic form). -/
def prevL (l : List γ) (a : γ) : Option γ :=
  if a ∈ l then match l.idxOf a with
    | 0 => none
    | k + 1 => l[k]?
  else none

/-- The next entry in a list (generic form). -/
def nextL (l : List γ) (a : γ) : Option γ := if a ∈ l then l[l.idxOf a + 1]? else none

lemma prevL_some {l : List γ} (hs : l.Pairwise (· < ·)) {a p : γ} (h : prevL l a = some p) :
    p ∈ l ∧ p < a ∧ ∀ q ∈ l, q < a → q ≤ p := by
  unfold prevL at h
  split_ifs at h with ha
  have hl := List.idxOf_lt_length_iff.2 ha
  have hz : l[l.idxOf a] = a := List.getElem_idxOf hl
  revert h hl hz
  generalize l.idxOf a = k
  intro h hl hz
  cases k with
  | zero => cases h
  | succ k =>
    simp only at h
    have hk : k < l.length := by omega
    rw [List.getElem?_eq_getElem hk] at h
    cases h
    refine ⟨List.getElem_mem _, ?_, fun q hq hqa => ?_⟩
    · rw [← hz]; exact List.pairwise_iff_getElem.1 hs _ _ hk hl (by omega)
    · obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.1 hq
      by_contra hc
      simp only [not_le] at hc
      have hkm : k < m := by
        by_contra hkm
        rcases (Nat.lt_or_ge m k) with h1 | h1
        · exact absurd (List.pairwise_iff_getElem.1 hs _ _ hm hk h1) (not_lt.2 hc.le)
        · have : m = k := by omega
          subst this; exact lt_irrefl _ hc
      rcases Nat.lt_or_ge (k + 1) m with h1 | h1
      · have := List.pairwise_iff_getElem.1 hs _ _ hl hm h1
        rw [hz] at this; exact absurd hqa (not_lt.2 this.le)
      · have : m = k + 1 := by omega
        subst this; rw [hz] at hqa; exact lt_irrefl _ hqa

lemma prevL_none {l : List γ} (hs : l.Pairwise (· < ·)) {a : γ} (ha : a ∈ l) :
    prevL l a = none ↔ ∀ q ∈ l, ¬ q < a := by
  have hl := List.idxOf_lt_length_iff.2 ha
  have hz : l[l.idxOf a] = a := List.getElem_idxOf hl
  unfold prevL
  rw [if_pos ha]
  revert hl hz
  generalize l.idxOf a = k
  intro hl hz
  cases k with
  | zero =>
    simp only [true_iff]
    intro q hq hqa
    obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.1 hq
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0; rw [hz] at hqa; exact lt_irrefl _ hqa
    · have := List.pairwise_iff_getElem.1 hs _ _ hl hm h0
      rw [hz] at this; exact lt_asymm this hqa
  | succ k =>
    have hk : k < l.length := by omega
    simp only [List.getElem?_eq_getElem hk, reduceCtorEq, false_iff, not_forall, not_not]
    refine ⟨l[k], List.getElem_mem _, ?_⟩
    rw [← hz]; exact List.pairwise_iff_getElem.1 hs _ _ hk hl (by omega)

lemma nextL_some {l : List γ} (hs : l.Pairwise (· < ·)) {a p : γ} (h : nextL l a = some p) :
    p ∈ l ∧ a < p ∧ ∀ q ∈ l, a < q → p ≤ q := by
  unfold nextL at h
  split_ifs at h with ha
  have hl := List.idxOf_lt_length_iff.2 ha
  have hz : l[l.idxOf a] = a := List.getElem_idxOf hl
  revert h hl hz
  generalize l.idxOf a = k
  intro h hl hz
  have hk : k + 1 < l.length := by
    by_contra hc; rw [List.getElem?_eq_none (by omega)] at h; cases h
  rw [List.getElem?_eq_getElem hk] at h
  cases h
  refine ⟨List.getElem_mem _, ?_, fun q hq haq => ?_⟩
  · rw [← hz]; exact List.pairwise_iff_getElem.1 hs _ _ hl hk (by omega)
  · obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.1 hq
    rcases Nat.lt_or_ge k m with h1 | h1
    · rcases Nat.lt_or_ge (k + 1) m with h2 | h2
      · exact (List.pairwise_iff_getElem.1 hs _ _ hk hm h2).le
      · have : m = k + 1 := by omega
        subst this; exact le_rfl
    · rcases Nat.lt_or_ge m k with h2 | h2
      · have := List.pairwise_iff_getElem.1 hs _ _ hm hl h2
        rw [hz] at this; exact absurd haq (lt_asymm this)
      · have : m = k := by omega
        subst this; rw [hz] at haq; exact absurd haq (lt_irrefl _)

lemma nextL_none {l : List γ} (hs : l.Pairwise (· < ·)) {a : γ} (ha : a ∈ l) :
    nextL l a = none ↔ ∀ q ∈ l, ¬ a < q := by
  have hl := List.idxOf_lt_length_iff.2 ha
  have hz : l[l.idxOf a] = a := List.getElem_idxOf hl
  unfold nextL
  rw [if_pos ha]
  revert hl hz
  generalize l.idxOf a = k
  intro hl hz
  by_cases hk : k + 1 < l.length
  · simp only [List.getElem?_eq_getElem hk, reduceCtorEq, false_iff, not_forall, not_not]
    refine ⟨l[k + 1], List.getElem_mem _, ?_⟩
    rw [← hz]; exact List.pairwise_iff_getElem.1 hs _ _ hl hk (by omega)
  · simp only [List.getElem?_eq_none (show l.length ≤ k + 1 by omega), true_iff]
    intro q hq haq
    obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.1 hq
    rcases Nat.lt_or_ge m k with h2 | h2
    · have := List.pairwise_iff_getElem.1 hs _ _ hm hl h2
      rw [hz] at this; exact lt_asymm this haq
    · have : m = k := by omega
      subst this; rw [hz] at haq; exact lt_irrefl _ haq

lemma prevIn_eq (l : List (PV x C b)) (z : PV x C b) : prevIn l z = prevL l z := rfl

lemma nextIn_eq (l : List (PV x C b)) (z : PV x C b) : nextIn l z = nextL l z := rfl

lemma prevIn_map' {n : ℕ} {f : Fin n → PV x C b} (hf : Function.Injective f) (l : List (Fin n)) (a : Fin n) :
    prevIn (l.map f) (f a) = (prevL l a).map f := prevIn_map hf l a

lemma nextIn_map' {n : ℕ} {f : Fin n → PV x C b} (hf : Function.Injective f) (l : List (Fin n)) (a : Fin n) :
    nextIn (l.map f) (f a) = (nextL l a).map f := nextIn_map hf l a

end PrevNext

/-! ### The fixed order of `V^pot(𝔟)` by kinds -/

lemma lt_of_pkey_lt {z z' : PV x C b} (h : pkey z < pkey z') : z < z' := by
  by_contra hc
  simp only [not_lt] at hc
  have hs : List.Pairwise (· ≤ ·) (potList x C b) := pairwise_sort _ _
  have hz : (z : ℕ) < (potList x C b).length := by rw [← nPV_eq]; exact z.2
  have hz' : (z' : ℕ) < (potList x C b).length := by rw [← nPV_eq]; exact z'.2
  rcases hc.lt_or_eq with hc | hc
  · have := List.pairwise_iff_getElem.1 hs _ _ hz' hz (Fin.lt_def.1 hc)
    rw [← Enc8PayloadG.pkey_eq, ← Enc8PayloadG.pkey_eq] at this
    exact absurd h (not_lt.2 this)
  · rw [hc] at h; exact lt_irrefl _ h

lemma pkey_cons (z : PV x C b) : ∃ t, pkey z = pKind z :: t := by
  obtain ⟨-, hk⟩ := Enc8PayloadG.pcode_spec z
  rw [← hk]
  unfold potKey pKind
  rw [← hk]
  unfold potKey
  split_ifs <;> exact ⟨_, rfl⟩

/-- Potential vertices of smaller kind come first. -/
lemma lt_of_pKind_lt {z z' : PV x C b} (h : pKind z < pKind z') : z < z' := by
  apply lt_of_pkey_lt
  obtain ⟨t, ht⟩ := pkey_cons z
  obtain ⟨t', ht'⟩ := pkey_cons z'
  rw [ht, ht']
  exact List.cons_lt_cons_iff.2 (Or.inl h)

end

end PaperII.Batch8.G.BijG

#print axioms PaperII.Batch8.G.BijG.prevL_some
#print axioms PaperII.Batch8.G.BijG.nextL_none
#print axioms PaperII.Batch8.G.BijG.lt_of_pKind_lt
