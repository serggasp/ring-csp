module

public import RingCSP.Sparse3.HBRun1
public import RingCSP.Sparse3.HBStage2

@[expose] public section

namespace RingCSP.Sparse3

open Finset RingCSPSpecSparsify RingCSP.Sparse

theorem HBRows_hk (N k : ℕ) (hk : 2 ≤ k) : 2 ≤ hsK N k ∧ hsK N k ≤ N + 2 ∧ hsK N k ≤ k := by
  unfold hsK
  refine ⟨?_, ?_, ?_⟩ <;> omega

theorem HBRows_dl (N k s : ℕ) (hk : 2 ≤ k) : hcDl (hcOf N k s) = hsDl (hsK N k) s := by
  obtain ⟨_, h2, _⟩ := HBRows_hk N k hk
  have hlen : hsK N k - 1 ≤ (List.replicate (hsPadLen N) ()).length := by
    simp only [List.length_replicate, hsPadLen]; omega
  show 8 * hsK N k * s * powP (List.replicate (hsPadLen N) ()) (hsD (hsK N k) s) (hsK N k - 1)
      = hsDl (hsK N k) s
  rw [HBSet_powP _ _ _ hlen]
  rfl

theorem HBRows_hcN (N k s : ℕ) : hcN (hcOf N k s) = N := rfl

theorem HBRows_hcK (N k s : ℕ) : hcK (hcOf N k s) = hsK N k := rfl

/-- The list `[]` is in a representation of `G` exactly when `∅ ∈ G`. -/
theorem HBRows_nil (N : ℕ) (G : Finset (Finset (Fin N))) (l : List (List ℕ))
    (hG : RepG (fun v : Fin N => v.val) l G) :
    [] ∈ l ↔ ∅ ∈ G := by
  rw [hG.2 []]
  constructor
  · rintro ⟨E, hE, h⟩
    have hc0 : E.card = 0 := by
      have := HBEnc_length (fun v : Fin N => v.val) Fin.val_injective E
      rw [← h] at this
      simp only [List.length_nil] at this
      omega
    rwa [Finset.card_eq_zero.mp hc0] at hE
  · intro h
    exact ⟨∅, h, by simp [encG]⟩

theorem HBRows_row1 (N k s : ℕ) (H : List (List ℕ)) (hk : 2 ≤ k) (hs : 1 ≤ s) (hH : HsWF N k H)
    (S : Finset (VP (Fin N) (hsK N k))) :
    ((row1L (hcOf N k s) (hPlusL (hcOf N k s) H) (encG (vnum N (hsK N k)) S)).isSome = true ↔
      (hsRun1 (hsK N k) (csRuleC N (hsK N k) (hsD (hsK N k) s)) (hgOf N H) S).1 = S ∧
        ∅ ∉ hsG (hsK N k) (csRuleC N (hsK N k) (hsD (hsK N k) s)) (hgOf N H) S) ∧
    ∀ g, row1L (hcOf N k s) (hPlusL (hcOf N k s) H) (encG (vnum N (hsK N k)) S) = some g →
      g = hsGL N (run1L (hcOf N k s) (hPlusL (hcOf N k s) H) (encG (vnum N (hsK N k)) S)
          (t1N N (hsK N k))) (encG (vnum N (hsK N k)) S) ∧
      RepG (fun v : Fin N => v.val) g
        (hsG (hsK N k) (csRuleC N (hsK N k) (hsD (hsK N k) s)) (hgOf N H) S) := by
  obtain ⟨hk2, _, _⟩ := HBRows_hk N k hk
  have hk1 : 1 ≤ hsK N k := by omega
  have hT : t1N N (hsK N k) = hsT1 (Fin N) (hsK N k) := HBRun1_t1N N (hsK N k) hk1
  obtain ⟨h1, h2⟩ := HBRun1_run N k s H hk hs hH S (t1N N (hsK N k))
  have e : runN (csRuleC N (hsK N k) (hsD (hsK N k) s)) (hPlus (hsK N k) (hgOf N H)) S
      (t1N N (hsK N k)) = hsRun1 (hsK N k) (csRuleC N (hsK N k) (hsD (hsK N k) s)) (hgOf N H) S := by
    unfold hsRun1
    rw [hT]
  rw [e] at h1 h2
  have hG' : RepG (fun v : Fin N => v.val)
      (hsGL N (run1L (hcOf N k s) (hPlusL (hcOf N k s) H) (encG (vnum N (hsK N k)) S)
        (t1N N (hsK N k))) (encG (vnum N (hsK N k)) S))
      (hsG (hsK N k) (csRuleC N (hsK N k) (hsD (hsK N k) s)) (hgOf N H) S) :=
    HBStage2_G N (hsK N k) (hsRun1 (hsK N k) (csRuleC N (hsK N k) (hsD (hsK N k) s)) (hgOf N H) S).2
      _ h2 (run1L (hcOf N k s) (hPlusL (hcOf N k s) H) (encG (vnum N (hsK N k)) S)
        (t1N N (hsK N k))).1 S
  have hnil := HBRows_nil N _ _ hG'
  have hA : (run1L (hcOf N k s) (hPlusL (hcOf N k s) H) (encG (vnum N (hsK N k)) S)
      (t1N N (hsK N k))).1 = encG (vnum N (hsK N k)) S ↔
      (hsRun1 (hsK N k) (csRuleC N (hsK N k) (hsD (hsK N k) s)) (hgOf N H) S).1 = S := by
    rw [h1]
    exact HBEnc_inj _ (HBEnc_vnum_inj N (hsK N k)) _ _
  refine ⟨?_, ?_⟩
  · simp only [row1L, HBRows_hcN, HBRows_hcK, hA, hnil]
    by_cases hc1 : (hsRun1 (hsK N k) (csRuleC N (hsK N k) (hsD (hsK N k) s)) (hgOf N H) S).1 = S ∧
        ∅ ∉ hsG (hsK N k) (csRuleC N (hsK N k) (hsD (hsK N k) s)) (hgOf N H) S
    · rw [if_pos hc1]; simp [hc1]
    · rw [if_neg hc1]; simp [hc1]
  · intro g hg
    unfold row1L at hg
    dsimp only at hg
    rw [HBRows_hcN, HBRows_hcK] at hg
    split at hg
    · cases hg
      exact ⟨rfl, hG'⟩
    · cases hg

theorem HBRows_hi (N k s : ℕ) (H : List (List ℕ)) (hk : 2 ≤ k) (hs : 1 ≤ s) (hH : HsWF N k H)
    (S : Finset (VP (Fin N) (hsK N k))) (g : List (List ℕ))
    (hg : row1L (hcOf N k s) (hPlusL (hcOf N k s) H) (encG (vnum N (hsK N k)) S) = some g) :
    hsHiL (hcDl (hcOf N k s)) g = encG (fun v : Fin N => v.val)
      (hsHiP (hsK N k) (hsDl (hsK N k) s) (csRuleC N (hsK N k) (hsD (hsK N k) s)) (hgOf N H) S) := by
  obtain ⟨_, hGg⟩ := (HBRows_row1 N k s H hk hs hH S).2 g hg
  rw [HBRows_dl N k s hk, HBStage2_hi N (hsDl (hsK N k) s) g _ hGg]
  rfl

theorem HBRows_row2 (N k s : ℕ) (H : List (List ℕ)) (hk : 2 ≤ k) (hs : 1 ≤ s) (hH : HsWF N k H)
    (S : Finset (VP (Fin N) (hsK N k))) (S'' : Finset (Fin N)) (g : List (List ℕ))
    (hg : row1L (hcOf N k s) (hPlusL (hcOf N k s) H) (encG (vnum N (hsK N k)) S) = some g) :
    ((row2L (hcOf N k s) (encG (vnum N (hsK N k)) S) g (encG (fun v : Fin N => v.val) S'')).isSome =
        true ↔
      (hsRun2 (hsK N k) (csRuleC N (hsK N k) (hsD (hsK N k) s)) (degRuleC N (hsDl (hsK N k) s))
          (hgOf N H) S S'').1 = S'' ∧
        ∅ ∉ hsOutH (hsK N k) (csRuleC N (hsK N k) (hsD (hsK N k) s))
          (degRuleC N (hsDl (hsK N k) s)) (hgOf N H) S S'') ∧
    ∀ e, row2L (hcOf N k s) (encG (vnum N (hsK N k)) S) g (encG (fun v : Fin N => v.val) S'') =
        some e → e = hsEntL N (hsK N k) (hcOf N k s) (hPlusL (hcOf N k s) H) (S, S'') := by
  obtain ⟨hgeq, hGg⟩ := (HBRows_row1 N k s H hk hs hH S).2 g hg
  subst hgeq
  have hfc : Fintype.card (Fin N) = N := Fintype.card_fin N
  obtain ⟨hr2a, hr2b⟩ := HBStage2_run N (hsDl (hsK N k) s) _ _ hGg S'' N
  have hR2 : hsRun2 (hsK N k) (csRuleC N (hsK N k) (hsD (hsK N k) s)) (degRuleC N (hsDl (hsK N k) s))
      (hgOf N H) S S'' = runN (degRuleC N (hsDl (hsK N k) s))
        (hsG (hsK N k) (csRuleC N (hsK N k) (hsD (hsK N k) s)) (hgOf N H) S) S'' N := by
    unfold hsRun2
    rw [hfc]
  have hOut : hsOutH (hsK N k) (csRuleC N (hsK N k) (hsD (hsK N k) s))
      (degRuleC N (hsDl (hsK N k) s)) (hgOf N H) S S'' =
      (runN (degRuleC N (hsDl (hsK N k) s))
        (hsG (hsK N k) (csRuleC N (hsK N k) (hsD (hsK N k) s)) (hgOf N H) S) S'' N).2.image
        (fun E => E \ S'') := by
    unfold hsOutH
    rw [hR2]
  have hO := HBStage2_out N _ _ hr2b S''
  have hnil := HBRows_nil N _ _ hO
  have hc2 : (run2L (hsDl (hsK N k) s)
      (hsGL N (run1L (hcOf N k s) (hPlusL (hcOf N k s) H) (encG (vnum N (hsK N k)) S)
        (t1N N (hsK N k))) (encG (vnum N (hsK N k)) S))
      (encG (fun v : Fin N => v.val) S'') N).1 = encG (fun v : Fin N => v.val) S'' ↔
      (runN (degRuleC N (hsDl (hsK N k) s))
        (hsG (hsK N k) (csRuleC N (hsK N k) (hsD (hsK N k) s)) (hgOf N H) S) S'' N).1 = S'' := by
    rw [hr2a]
    exact HBEnc_inj _ Fin.val_injective _ _
  refine ⟨?_, ?_⟩
  · simp only [row2L, HBRows_hcN, HBRows_dl N k s hk, hc2, hnil, hR2, hOut]
    split_ifs with hc1
    · simp [hc1]
    · exact ⟨fun h => by simp at h, fun h => absurd h hc1⟩
  · intro e he
    unfold row2L at he
    dsimp only at he
    rw [HBRows_hcN, HBRows_dl N k s hk] at he
    split at he
    · cases he
      unfold hsEntL
      dsimp only
      rw [HBRows_dl N k s hk]
    · cases he

end RingCSP.Sparse3
