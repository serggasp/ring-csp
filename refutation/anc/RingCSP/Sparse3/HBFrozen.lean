module

public import RingCSP.Sparse3.HBFrozenE

@[expose] public section

namespace RingCSP.Sparse3

open Finset RingCSPSpecSparsify RingCSP.Sparse

private theorem HBFrozen_enc_sub {N : ℕ} (S : Finset (Fin N)) (X : Finset ℕ) :
    (encG (fun v : Fin N => v.val) S).toFinset ⊆ X ↔ ∀ w ∈ S, w.val ∈ X := by
  constructor
  · intro h w hw
    exact h (List.mem_toFinset.mpr ((HBEnc_mem _ S _).mpr ⟨w, hw, rfl⟩))
  · intro h n hn
    obtain ⟨w, hw, rfl⟩ := (HBEnc_mem _ S _).mp (List.mem_toFinset.mp hn)
    exact h w hw

private theorem HBFrozen_enc_mem {N : ℕ} (S : Finset (Fin N)) (w : Fin N) :
    w.val ∈ (encG (fun v : Fin N => v.val) S).toFinset ↔ w ∈ S := by
  rw [List.mem_toFinset, HBEnc_mem]
  constructor
  · rintro ⟨u, hu, h⟩
    rwa [Fin.ext h] at hu
  · intro h; exact ⟨w, h, rfl⟩

/-- `J I`: the vertices of `Fin N` in `I`. -/
private def HBFrozen_J (N : ℕ) (I : Finset ℕ) : Finset (Fin N) := univ.filter fun v => v.val ∈ I

private theorem HBFrozen_sub {N : ℕ} (S : Finset (Fin N)) (I : Finset ℕ) :
    (encG (fun v : Fin N => v.val) S).toFinset ⊆ I ↔ S ⊆ HBFrozen_J N I := by
  rw [HBFrozen_enc_sub]
  constructor
  · intro h w hw; simp [HBFrozen_J, h w hw]
  · intro h w hw; simpa [HBFrozen_J] using h hw

private theorem HBFrozen_sub2 {N : ℕ} (E S : Finset (Fin N)) (I : Finset ℕ) :
    (encG (fun v : Fin N => v.val) E).toFinset ⊆ I \ (encG (fun v : Fin N => v.val) S).toFinset ↔
      E ⊆ HBFrozen_J N I \ S := by
  rw [HBFrozen_enc_sub]
  constructor
  · intro h w hw
    have := h w hw
    rw [Finset.mem_sdiff, HBFrozen_enc_mem] at this
    simp [HBFrozen_J, this.1, this.2]
  · intro h w hw
    have := h hw
    rw [Finset.mem_sdiff] at this ⊢
    rw [HBFrozen_enc_mem]
    simpa [HBFrozen_J] using this

private theorem HBFrozen_entry {N : ℕ} (x : List ℕ × List (List ℕ)) (y : Finset (Fin N) × Hyp (Fin N))
    (h1 : x.1 = encG (fun v : Fin N => v.val) y.1) (h2 : RepG (fun v : Fin N => v.val) x.2 y.2)
    (I : Finset ℕ) :
    (x.1.toFinset ⊆ I ∧ ∀ E ∈ x.2, ¬ E.toFinset ⊆ I \ x.1.toFinset) ↔
      (y.1 ⊆ HBFrozen_J N I ∧ IsIndep y.2 (HBFrozen_J N I \ y.1)) := by
  rw [h1, HBFrozen_sub]
  apply and_congr Iff.rfl
  constructor
  · intro h E hE hsub
    exact h _ ((h2.2 _).mpr ⟨E, hE, rfl⟩) ((HBFrozen_sub2 E y.1 I).mpr hsub)
  · intro h E hE hsub
    obtain ⟨E', hE', rfl⟩ := (h2.2 E).mp hE
    exact h E' hE' ((HBFrozen_sub2 E' y.1 I).mp hsub)

private theorem HBFrozen_indep (N k : ℕ) (H : List (List ℕ)) (hH : HsWF N k H) (I : Finset ℕ) :
    (∀ E ∈ H, ¬ E.toFinset ⊆ I) ↔ IsIndep (hgOf N H) (HBFrozen_J N I) := by
  have hdec : ∀ e ∈ H, (e.toFinset ⊆ I ↔ decG (fun v : Fin N => v.val) e ⊆ HBFrozen_J N I) := by
    intro e he
    constructor
    · intro h w hw
      simp only [decG, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      simp [HBFrozen_J, h (List.mem_toFinset.mpr hw)]
    · intro h n hn
      have hn' := List.mem_toFinset.mp hn
      have hlt := (hH e he).2.2 n hn'
      have : (⟨n, hlt⟩ : Fin N) ∈ decG (fun v : Fin N => v.val) e := by
        simp [decG, hn']
      simpa [HBFrozen_J] using h this
  have hg := (HBEnc_hgOf N k H hH).2
  constructor
  · intro h E hE
    obtain ⟨e, he, rfl⟩ := (hg E).mp hE
    rw [← hdec e he]; exact h e he
  · intro h e he
    rw [hdec e he]; exact h _ ((hg _).mpr ⟨e, he, rfl⟩)

theorem HBFrozen_main (N k s : ℕ) (H : List (List ℕ)) (hk : 2 ≤ k) (hs : 1 ≤ s)
    (hH : HsWF N k H) : HsListSpec N k s H (hsListL N k s H) := by
  obtain ⟨hlen, hent⟩ := HBFrozenE_main N k s H hk hs hH
  obtain ⟨pl, hpl, hL⟩ := HBList_main N k s H hk hs hH
  have hk' := (HMono_hsK N k hk).1
  have hD : 1 ≤ hsD (hsK N k) s := HParams_D_pos _ s hk' hs
  have hR₁ : IsCSRule (hsK N k) (hsPr (hsK N k) s) (csRuleC N (hsK N k) (hsD (hsK N k) s)) :=
    HRuleCS_main N (hsK N k) (hsD (hsK N k) s) hk' hD
  have hR₂ := HRuleDeg_main N (hsDl (hsK N k) s)
  obtain ⟨-, -, hpart, huniq⟩ := HGThm_main (V := Fin N) (hsK N k) s hk' hs _ hR₁ _ hR₂
    (hgOf N H) (HBEnc_hgOf N k H hH).1 pl hpl
  have hE : ∀ z ∈ pl, ∀ I : Finset ℕ,
      ((hsEntL N (hsK N k) (hcOf N k s) (hPlusL (hcOf N k s) H) z).1.toFinset ⊆ I ∧
        ∀ E ∈ (hsEntL N (hsK N k) (hcOf N k s) (hPlusL (hcOf N k s) H) z).2,
          ¬ E.toFinset ⊆ I \ (hsEntL N (hsK N k) (hcOf N k s) (hPlusL (hcOf N k s) H) z).1.toFinset) ↔
      ((hsEntry (hsK N k) (csRuleC N (hsK N k) (hsD (hsK N k) s))
          (degRuleC N (hsDl (hsK N k) s)) (hgOf N H) z).1 ⊆ HBFrozen_J N I ∧
        IsIndep (hsEntry (hsK N k) (csRuleC N (hsK N k) (hsD (hsK N k) s))
          (degRuleC N (hsDl (hsK N k) s)) (hgOf N H) z).2
          (HBFrozen_J N I \ (hsEntry (hsK N k) (csRuleC N (hsK N k) (hsD (hsK N k) s))
          (degRuleC N (hsDl (hsK N k) s)) (hgOf N H) z).1)) := by
    intro z _ I
    obtain ⟨h1, h2⟩ := HBTransfer_entry N k s H hk hs hH z
    exact HBFrozen_entry _ _ h1 h2 I
  refine ⟨hlen, hent, ?_, ?_⟩
  · intro I _
    rw [HBFrozen_indep N k H hH I, hpart, hL]
    simp only [List.mem_map, exists_exists_and_eq_and]
    constructor
    · rintro ⟨z, hz, h⟩; exact ⟨z, hz, (hE z hz I).mpr h⟩
    · rintro ⟨z, hz, h⟩; exact ⟨z, hz, (hE z hz I).mp h⟩
  · intro I i j hi hj _ hi1 hi2 hj1 hj2
    have hi' : i < pl.length := by rw [hL, List.length_map] at hi; exact hi
    have hj' : j < pl.length := by rw [hL, List.length_map] at hj; exact hj
    have hgi : (hsListL N k s H)[i] = hsEntL N (hsK N k) (hcOf N k s) (hPlusL (hcOf N k s) H) pl[i] := by
      simp [hL]
    have hgj : (hsListL N k s H)[j] = hsEntL N (hsK N k) (hcOf N k s) (hPlusL (hcOf N k s) H) pl[j] := by
      simp [hL]
    rw [hgi] at hi1 hi2
    rw [hgj] at hj1 hj2
    have ai := (hE pl[i] (List.getElem_mem hi') I).mp ⟨hi1, hi2⟩
    have aj := (hE pl[j] (List.getElem_mem hj') I).mp ⟨hj1, hj2⟩
    refine huniq (HBFrozen_J N I) i j (by simpa using hi') (by simpa using hj') ?_ ?_ ?_ ?_
    · simpa using ai.1
    · simpa using ai.2
    · simpa using aj.1
    · simpa using aj.2

end RingCSP.Sparse3
