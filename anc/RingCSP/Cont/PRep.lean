module

public import RingCSP.Cont.PExchange
public import RingCSP.Cont.PPoly
public import RingCSP.Cont.PDim
public import RingCSP.Cont.PGreedy

@[expose] public section

namespace RingCSP.Cont.Pack

open Finset

/-! ### Helpers -/

private theorem prefLt_total_all (w : ℕ → ℕ) {Q R : Finset ℕ} (hne : Q ≠ R) :
    PrefLt w Q R ∨ PrefLt w R Q := by
  by_cases hc : Q.card = R.card
  · exact prefLt_total w hc hne
  · rcases lt_trichotomy (setWt w Q) (setWt w R) with h | h | h
    · exact Or.inr (Or.inl h)
    · rcases lt_or_gt_of_ne hc with hc' | hc'
      · exact Or.inl (Or.inr ⟨h, Or.inl hc'⟩)
      · exact Or.inr (Or.inr ⟨h.symm, Or.inl hc'⟩)
    · exact Or.inl (Or.inl h)

private theorem sortPref_pairwise (w : ℕ → ℕ) (L : List (Finset ℕ)) :
    (sortPref w L).Pairwise (fun Q R => decide (PrefLt w Q R ∨ Q = R) = true) := by
  unfold sortPref
  apply List.pairwise_mergeSort
  · intro a b c hab hbc
    simp only [decide_eq_true_eq] at hab hbc ⊢
    rcases hab with hab | rfl
    · rcases hbc with hbc | rfl
      · exact Or.inl (prefLt_trans w hab hbc)
      · exact Or.inl hab
    · exact hbc
  · intro a b
    by_cases h : a = b
    · simp [h]
    · rcases prefLt_total_all w h with h' | h' <;> simp [h']

private theorem mem_sortPref {w : ℕ → ℕ} {L : List (Finset ℕ)} {Q : Finset ℕ} :
    Q ∈ sortPref w L ↔ Q ∈ L := by
  unfold sortPref; exact List.mem_mergeSort

private def fpuStep (A : ℕ → Finset ℕ) (kept : List (Finset ℕ)) (Q : Finset ℕ) :
    List (Finset ℕ) :=
  if kept.any (fun R => decide (uni A R = uni A Q)) then kept else kept ++ [Q]

private theorem fpu_eq (A : ℕ → Finset ℕ) (L : List (Finset ℕ)) :
    firstPerUnion A L = L.foldl (fpuStep A) [] := rfl

private theorem fpu_prefix (A : ℕ → Finset ℕ) :
    ∀ (L acc : List (Finset ℕ)), ∃ t, L.foldl (fpuStep A) acc = acc ++ t
  | [], acc => ⟨[], by simp⟩
  | Q :: L, acc => by
    obtain ⟨t, ht⟩ := fpu_prefix A L (fpuStep A acc Q)
    rw [List.foldl_cons, ht]
    unfold fpuStep
    split_ifs
    · exact ⟨t, rfl⟩
    · exact ⟨Q :: t, by simp⟩

private theorem fpu_mem (A : ℕ → Finset ℕ) :
    ∀ (L acc : List (Finset ℕ)) (x : Finset ℕ), x ∈ L.foldl (fpuStep A) acc → x ∈ acc ∨ x ∈ L
  | [], acc, x, h => Or.inl (by simpa using h)
  | Q :: L, acc, x, h => by
    rw [List.foldl_cons] at h
    rcases fpu_mem A L _ x h with h' | h'
    · unfold fpuStep at h'
      split_ifs at h'
      · exact Or.inl h'
      · rcases List.mem_append.1 h' with h'' | h''
        · exact Or.inl h''
        · right; simp at h''; simp [h'']
    · exact Or.inr (List.mem_cons_of_mem _ h')

private theorem mem_firstPerUnion {A : ℕ → Finset ℕ} {L : List (Finset ℕ)} {x : Finset ℕ}
    (h : x ∈ firstPerUnion A L) : x ∈ L := by
  rw [fpu_eq] at h
  rcases fpu_mem A L [] x h with h' | h'
  · simp at h'
  · exact h'

private theorem exists_first {x : Finset ℕ} :
    ∀ {L : List (Finset ℕ)}, x ∈ L → ∃ s t, L = s ++ x :: t ∧ x ∉ s
  | [], h => by simp at h
  | y :: L, h => by
    by_cases hy : y = x
    · exact ⟨[], L, by simp [hy], by simp⟩
    · have : x ∈ L := by
        rcases List.mem_cons.1 h with h | h
        · exact absurd h.symm hy
        · exact h
      obtain ⟨s, t, hst, hs⟩ := exists_first this
      exact ⟨y :: s, t, by simp [hst], by simp [hs, Ne.symm hy]⟩

private theorem extend_isPack {m : ℕ} {A : ℕ → Finset ℕ} {i : ℕ} {L : List (Finset ℕ)}
    (hL : ∀ Q ∈ L, IsPack m A i Q) : ∀ R ∈ extend m A L, IsPack m A (i + 1) R := by
  intro R hR
  simp only [extend, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
    decide_eq_true_eq] at hR
  obtain ⟨Q, hQ, a, ⟨ham, haQ, hdis⟩, rfl⟩ := hR
  obtain ⟨h1, h2, h3⟩ := hL Q hQ
  refine ⟨Finset.insert_subset (Finset.mem_range.2 ham) h1, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem haQ, h2]
  · rw [Finset.coe_insert]
    refine h3.insert fun b hb _ => ?_
    exact hdis.mono_right (Finset.subset_biUnion_of_mem A hb)

private theorem foldl_keep_mem {α : Type} (f : List α → α → List α)
    (hf : ∀ kept x, f kept x = kept ∨ f kept x = kept ++ [x]) :
    ∀ (C acc : List α) (x : α), x ∈ C.foldl f acc → x ∈ acc ∨ x ∈ C
  | [], acc, x, h => Or.inl (by simpa using h)
  | c :: C, acc, x, h => by
    rw [List.foldl_cons] at h
    rcases foldl_keep_mem f hf C _ x h with h' | h'
    · rcases hf acc c with e | e <;> rw [e] at h'
      · exact Or.inl h'
      · rcases List.mem_append.1 h' with h'' | h''
        · exact Or.inl h''
        · right; simp at h''; simp [h'']
    · exact Or.inr (List.mem_cons_of_mem _ h')

private theorem mem_of_mem_greedy {K M α : Type} [Semiring K] [AddCommMonoid M] [Module K M]
    {V : α → M} {C : List α} {x : α} (h : x ∈ greedy K V C) : x ∈ C := by
  classical
  unfold greedy at h
  rcases foldl_keep_mem _ (fun kept x => by split_ifs <;> simp) C [] x h with h' | h'
  · simp at h'
  · exact h'

private theorem levels_succ (P d k m : ℕ) (A : ℕ → Finset ℕ) (w : ℕ → ℕ) (i : ℕ) :
    levels P d k m A w (i + 1) =
      greedy (ZMod P) (fun Q => phi P (d * (k - (i + 1))) (uni A Q))
        (firstPerUnion A (sortPref w (extend m A (levels P d k m A w i)))) := rfl

private theorem mem_levels_succ {P d k m : ℕ} {A : ℕ → Finset ℕ} {w : ℕ → ℕ} {i : ℕ}
    {Q : Finset ℕ} (h : Q ∈ levels P d k m A w (i + 1)) :
    Q ∈ extend m A (levels P d k m A w i) := by
  rw [levels_succ] at h
  exact mem_sortPref.1 (mem_firstPerUnion (mem_of_mem_greedy h))

theorem levels_isPack (P d k m : ℕ) (A : ℕ → Finset ℕ) (w : ℕ → ℕ) (i : ℕ) :
    ∀ Q ∈ levels P d k m A w i, IsPack m A i Q := by
  induction i with
  | zero =>
    intro Q hQ
    simp only [levels, List.mem_singleton] at hQ
    subst hQ
    exact ⟨Finset.empty_subset _, rfl, by simp⟩
  | succ i ih =>
    intro Q hQ
    exact extend_isPack ih Q (mem_levels_succ hQ)

private theorem card_uni {m : ℕ} {A : ℕ → Finset ℕ} {d j : ℕ} (hA : ∀ i < m, (A i).card = d)
    {Q : Finset ℕ} (hQ : IsPack m A j Q) : (uni A Q).card = d * j := by
  unfold uni
  rw [Finset.card_biUnion (fun x hx y hy hxy => hQ.2.2 (Finset.mem_coe.2 hx)
    (Finset.mem_coe.2 hy) hxy)]
  rw [Finset.sum_congr rfl fun x hx => hA x (Finset.mem_range.1 (hQ.1 hx))]
  simp [hQ.2.1, mul_comm]

theorem levels_length (P d k m : ℕ) (A : ℕ → Finset ℕ) (w : ℕ → ℕ) (hP : P.Prime)
    (hA : ∀ i < m, (A i).card = d) (i : ℕ) (hi : i ≤ k) :
    (levels P d k m A w i).length ≤ (d * k).choose (d * i) := by
  have := Fact.mk hP
  cases i with
  | zero => simp [levels]
  | succ i =>
    rw [levels_succ]
    have := homog_finiteDimensional (ZMod P) (d * (k - (i + 1))) (d * (i + 1))
    refine (greedy_length_le _ _
      (MvPolynomial.homogeneousSubmodule (Fin (d * (k - (i + 1)) + 1)) (ZMod P) (d * (i + 1)))
      ?_).trans (le_of_eq ?_)
    · intro x hx
      have hp := extend_isPack (levels_isPack P d k m A w i) x
        (mem_sortPref.1 (mem_firstPerUnion hx))
      have := phi_mem_homog P (d * (k - (i + 1))) (uni A x)
      rwa [card_uni hA hp] at this
    · rw [finrank_homog]
      congr 1
      rw [← Nat.mul_add]; congr 1; omega

theorem levels_contains (P d k m : ℕ) (A : ℕ → Finset ℕ) (w : ℕ → ℕ) (hP : P.Prime) (hd : 1 ≤ d)
    (hA : ∀ i < m, (A i).card = d) (hAP : ∀ i < m, ∀ a ∈ A i, a < P) (S : Finset ℕ)
    (hS : IsPreferred m A w k S) (i : ℕ) (hi : i ≤ k) (Q : Finset ℕ) (hQ : Q ⊆ S)
    (hQc : Q.card = i) : Q ∈ levels P d k m A w i := by
  have hFact := Fact.mk hP
  have hne : ∀ i < m, (A i).Nonempty := fun i hi =>
    Finset.card_pos.1 (by rw [hA i hi]; omega)
  have hSm : ∀ b ∈ S, b < m := fun b hb => Finset.mem_range.1 (hS.1.1 hb)
  induction i generalizing Q with
  | zero =>
    rw [Finset.card_eq_zero] at hQc
    subst hQc
    simp [levels]
  | succ i ih =>
    obtain ⟨a, haQ⟩ := Finset.card_pos.1 (by omega : 0 < Q.card)
    have hQ' : Q.erase a ∈ levels P d k m A w i :=
      ih (by omega) (Q.erase a) ((Finset.erase_subset a Q).trans hQ)
        (by rw [Finset.card_erase_of_mem haQ, hQc]; rfl)
    have hQext : Q ∈ extend m A (levels P d k m A w i) := by
      simp only [extend, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
        decide_eq_true_eq]
      refine ⟨Q.erase a, hQ', a, ⟨hSm a (hQ haQ), Finset.notMem_erase a Q, ?_⟩,
        Finset.insert_erase haQ⟩
      unfold uni
      rw [Finset.disjoint_biUnion_right]
      intro b hb
      exact hS.1.2.2 (Finset.mem_coe.2 (hQ haQ))
        (Finset.mem_coe.2 (hQ (Finset.mem_of_mem_erase hb))) (Finset.ne_of_mem_erase hb).symm
    set q := d * (k - (i + 1)) with hq
    set Y := yOf A S Q with hYdef
    have hDpack : IsPack m A (k - (i + 1)) (S \ Q) := by
      refine ⟨Finset.sdiff_subset.trans hS.1.1, ?_, ?_⟩
      · rw [Finset.card_sdiff_of_subset hQ, hS.1.2.1, hQc]
      · exact hS.1.2.2.subset (by simp)
    have hYc : Y.card = q := card_uni hA hDpack
    have hQY : Disjoint (uni A Q) Y := by
      unfold uni
      rw [Finset.disjoint_biUnion_left]
      intro b hb
      rw [hYdef, yOf, uni, Finset.disjoint_biUnion_right]
      intro c hc
      have hc' := Finset.mem_sdiff.1 hc
      exact hS.1.2.2 (Finset.mem_coe.2 (hQ hb)) (Finset.mem_coe.2 hc'.1)
        (fun h => hc'.2 (h ▸ hb))
    have hextPack := extend_isPack (levels_isPack P d k m A w i)
    have key : ∀ R ∈ extend m A (levels P d k m A w i), R ≠ Q → Disjoint (uni A R) Y →
        PrefLt w Q R := by
      intro R hR hRQ hRY
      exact exchange hne hS hQ (hQc ▸ hextPack R hR) hRY hRQ
    have hQL : Q ∈ sortPref w (extend m A (levels P d k m A w i)) := mem_sortPref.2 hQext
    obtain ⟨l₁, l₂, hL, hQl₁⟩ := exists_first hQL
    have hpw := sortPref_pairwise w (extend m A (levels P d k m A w i))
    rw [hL, List.pairwise_append] at hpw
    have hl₁ : ∀ y ∈ l₁, ¬ Disjoint (uni A y) Y := by
      intro y hy hdis
      have hyQ : y ≠ Q := fun h => hQl₁ (h ▸ hy)
      have hle := hpw.2.2 y hy Q List.mem_cons_self
      simp only [decide_eq_true_eq] at hle
      have hlt : PrefLt w y Q := hle.resolve_right hyQ
      have hyE : y ∈ extend m A (levels P d k m A w i) :=
        mem_sortPref.1 (hL ▸ List.mem_append_left _ hy)
      exact prefLt_irrefl w y (prefLt_trans w hlt (key y hyE hyQ hdis))
    have hfpu : ∀ kept (x : Finset ℕ), fpuStep A kept x = kept ∨ fpuStep A kept x = kept ++ [x] :=
      fun kept x => by unfold fpuStep; split_ifs <;> simp
    set K₁ := l₁.foldl (fpuStep A) [] with hK₁
    have hK₁Q : fpuStep A K₁ Q = K₁ ++ [Q] := by
      unfold fpuStep
      split_ifs with hany
      · exfalso
        obtain ⟨R, hR, hRe⟩ := List.any_eq_true.1 hany
        simp only [decide_eq_true_eq] at hRe
        have hRl : R ∈ l₁ := by
          rcases foldl_keep_mem _ hfpu l₁ [] R hR with h | h
          · simp at h
          · exact h
        exact hl₁ R hRl (hRe ▸ hQY)
      · rfl
    obtain ⟨t, ht⟩ := fpu_prefix A l₂ (K₁ ++ [Q])
    have hF : firstPerUnion A (sortPref w (extend m A (levels P d k m A w i))) = K₁ ++ Q :: t := by
      rw [fpu_eq, hL, List.foldl_append, List.foldl_cons, ← hK₁, hK₁Q, ht]
      simp
    rw [levels_succ, hF]
    have hYP : ∀ y ∈ Y, y < P := by
      intro y hy
      obtain ⟨b, hb, hyb⟩ := Finset.mem_biUnion.1 hy
      exact hAP b (hSm b (Finset.sdiff_subset hb)) y hyb
    have hUP : ∀ R ∈ extend m A (levels P d k m A w i), ∀ a ∈ uni A R, a < P := by
      intro R hR y hy
      obtain ⟨b, hb, hyb⟩ := Finset.mem_biUnion.1 hy
      exact hAP b (Finset.mem_range.1 ((hextPack R hR).1 hb)) y hyb
    refine greedy_first (K := ZMod P) (fun Q => phi P q (uni A Q))
      (MvPolynomial.aeval (yCoeffs P q Y)).toLinearMap K₁ t Q ?_ ?_
    · intro y hy
      have hyl : y ∈ l₁ := by
        rcases foldl_keep_mem _ hfpu l₁ [] y hy with h | h
        · simp at h
        · exact h
      have hyE : y ∈ extend m A (levels P d k m A w i) :=
        mem_sortPref.1 (hL ▸ List.mem_append_left _ hyl)
      by_contra hne0
      exact hl₁ y hyl ((eval_phi_ne_zero_iff P q (uni A y) Y hYc.le (hUP y hyE) hYP).1 hne0)
    · exact (eval_phi_ne_zero_iff P q (uni A Q) Y hYc.le (hUP Q hQext) hYP).2 hQY

end RingCSP.Cont.Pack
