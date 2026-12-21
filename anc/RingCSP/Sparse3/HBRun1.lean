module

public import RingCSP.Sparse3.HBRule1
public import RingCSP.Sparse3.HRuleCS
public import RingCSP.Sparse.CSStep
public import RingCSP.Sparse.HGPad

@[expose] public section

namespace RingCSP.Sparse3

open Finset RingCSPSpecSparsify RingCSP.Sparse

private theorem HBRun1_key (N k s : ℕ) (hk : 2 ≤ k) (H : List (List ℕ)) (hH : HsWF N k H)
    (e' : List ℕ) (he' : e' ∈ H) :
    encG (vnum N (hsK N k)) (padE (hsK N k) (decG (fun v : Fin N => v.val) e')) =
      padL (hcOf N k s) (canonL e') := by
  obtain ⟨hK2, -, hKN, -⟩ := HMono_hsK N k hk
  obtain ⟨-, -, hlt⟩ := hH e' he'
  have hcm : ∀ n, n ∈ canonL e' ↔ n ∈ e' := fun n => by
    rw [← List.mem_toFinset, (HBSet_canonL e').2, List.mem_toFinset]
  have hdec : decG (fun v : Fin N => v.val) (canonL e') = decG (fun v : Fin N => v.val) e' := by
    unfold decG
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcm]
  have hEF : encG (fun v : Fin N => v.val) (decG (fun v : Fin N => v.val) e') = canonL e' := by
    rw [← hdec]
    refine HBEnc_encDec _ Fin.val_injective _ (HBSet_canonL e').1 ?_
    intro n hn
    exact ⟨⟨n, hlt n ((hcm n).mp hn)⟩, rfl⟩
  have hcard : (decG (fun v : Fin N => v.val) e').card = (canonL e').length := by
    rw [← hEF, HBEnc_length _ Fin.val_injective]
  have hFmem : ∀ n, (∃ w ∈ decG (fun v : Fin N => v.val) e', w.val = n) ↔ n ∈ e' := by
    intro n
    rw [← hcm, ← hEF, HBEnc_mem]
  have hR : rangeP (List.replicate (hsPadLen N) ()) (hsK N k - 1) = List.range (hsK N k - 1) :=
    HBSet_rangeP _ _ (by simp only [List.length_replicate, hsPadLen]; omega)
  unfold padL
  simp only [hcOf, hcMk, hcPad, hcN, hcK, hR]
  rw [← hcard]
  apply (HBSet_ext _ _ (HBEnc_pw _ _) (HBSet_lunion _ _ (HBSet_canonL e').1).1).2
  rw [(HBSet_lunion _ _ (HBSet_canonL e').1).2, HBLink_tf]
  ext n
  simp only [Finset.mem_image, Finset.mem_union, List.mem_toFinset, List.mem_map, List.mem_filter,
    List.mem_range, padE, Finset.mem_disjSum, Finset.mem_filter, Finset.mem_univ, true_and, vnum, hcm]
  constructor
  · rintro ⟨a, ha, hn⟩
    rcases ha with ⟨a1, ha1, rfl⟩ | ⟨b, hb, rfl⟩
    · left
      rw [← hFmem]
      exact ⟨a1, ha1, hn⟩
    · right
      exact ⟨b.val, ⟨b.isLt, decide_eq_true hb⟩, hn⟩
  · rintro (hn | ⟨a, ⟨ha1, ha2⟩, hn⟩)
    · rw [← hFmem] at hn
      obtain ⟨w, hw, hwn⟩ := hn
      exact ⟨Sum.inl w, Or.inl ⟨w, hw, rfl⟩, hwn⟩
    · exact ⟨Sum.inr ⟨a, ha1⟩, Or.inr ⟨⟨a, ha1⟩, of_decide_eq_true ha2, rfl⟩, hn⟩

private theorem HBRun1_step (N k s : ℕ) (hk : 2 ≤ k) (hs : 1 ≤ s)
    (x : Finset (VP (Fin N) (hsK N k)))
    (st : List ℕ × List (List ℕ)) (Sn : Finset (VP (Fin N) (hsK N k)) × Hyp (VP (Fin N) (hsK N k)))
    (h1 : st.1 = encG (vnum N (hsK N k)) Sn.1) (h2 : RepG (vnum N (hsK N k)) st.2 Sn.2)
    (hE : ∀ E ∈ Sn.2, E.Nonempty ∧ E.card ≤ hsK N k) :
    (run1StepL (hcOf N k s) (encG (vnum N (hsK N k)) x) st).1 =
        encG (vnum N (hsK N k))
          (runStep (csRuleC N (hsK N k) (hsD (hsK N k) s)) x Sn).1 ∧
      RepG (vnum N (hsK N k))
        (run1StepL (hcOf N k s) (encG (vnum N (hsK N k)) x) st).2
        (runStep (csRuleC N (hsK N k) (hsD (hsK N k) s)) x Sn).2 := by
  have hinj := HBEnc_vnum_inj N (hsK N k)
  have hrel := HBRule1_main N k s hk hs st.2 Sn.2 h2 hE Sn.1
  unfold run1StepL runStep
  generalize csRuleL (hcOf N k s) st.2 = L at hrel ⊢
  generalize csRuleC N (hsK N k) (hsD (hsK N k) s) Sn.1 Sn.2 = Rr at hrel ⊢
  cases hrel with
  | none => exact ⟨h1, h2⟩
  | @some a b hab =>
    obtain ⟨q, f⟩ := a
    obtain ⟨Q', F'⟩ := b
    obtain ⟨hq, hf⟩ := hab
    dsimp only at hq hf
    subst hq
    by_cases hsub : Q' ⊆ x
    · have hl1 : lsub (encG (vnum N (hsK N k)) Q') (encG (vnum N (hsK N k)) x) = true := by
        rw [HBSet_lsub, HBLink_tf, HBLink_tf]
        exact Finset.image_subset_image hsub
      dsimp only
      rw [if_pos hl1, if_pos hsub]
      refine ⟨?_, ?_⟩
      · dsimp only
        rw [h1]
        refine (HBSet_ext _ _ (HBSet_lunion _ _ (HBEnc_pw _ _)).1 (HBEnc_pw _ _)).2 ?_
        rw [(HBSet_lunion _ _ (HBEnc_pw _ _)).2, HBLink_tf, HBLink_tf, HBLink_tf, Finset.image_union]
      · exact HBLink_min _ hinj _ _ (HBLink_union _ hinj _ _ _ _ h2 hf)
    · have hl1 : ¬ lsub (encG (vnum N (hsK N k)) Q') (encG (vnum N (hsK N k)) x) = true := by
        intro h
        rw [HBSet_lsub, HBLink_tf, HBLink_tf, Finset.image_subset_image_iff hinj] at h
        exact hsub h
      dsimp only
      rw [if_neg hl1, if_neg hsub]
      refine ⟨h1, ?_⟩
      exact HBLink_min _ hinj _ _ (HBLink_ins _ hinj _ _ Q' h2)

theorem HBRun1_t1N (N k : ℕ) (hk : 1 ≤ k) : t1N N k = hsT1 (Fin N) k := by
  unfold t1N hsT1
  rw [HGPad_card]
  simp only [Fintype.card_fin]
  rw [show N + k - 1 = N + (k - 1) by omega]

theorem HBRun1_hP (N k s : ℕ) (H : List (List ℕ)) (hk : 2 ≤ k) (hH : HsWF N k H) :
    RepG (vnum N (hsK N k)) (hPlusL (hcOf N k s) H) (hPlus (hsK N k) (hgOf N H)) := by
  unfold RepG
  refine ⟨(HBHyp_hdedup _).1, fun e => ?_⟩
  unfold hPlusL hPlus
  rw [(HBHyp_hdedup _).2 e, List.mem_map]
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨e', he', rfl⟩
    refine ⟨padE (hsK N k) (decG (fun v : Fin N => v.val) e'), ⟨decG (fun v : Fin N => v.val) e', ?_, rfl⟩, ?_⟩
    · exact (HBEnc_hgOf N k H hH).2 _ |>.mpr ⟨e', he', rfl⟩
    · exact (HBRun1_key N k s hk H hH e' he').symm
  · rintro ⟨E', ⟨F, hF, rfl⟩, rfl⟩
    obtain ⟨e', he', rfl⟩ := (HBEnc_hgOf N k H hH).2 F |>.mp hF
    exact ⟨e', he', (HBRun1_key N k s hk H hH e' he').symm⟩

theorem HBRun1_run (N k s : ℕ) (H : List (List ℕ)) (hk : 2 ≤ k) (hs : 1 ≤ s) (hH : HsWF N k H)
    (x : Finset (VP (Fin N) (hsK N k))) (t : ℕ) :
    (run1L (hcOf N k s) (hPlusL (hcOf N k s) H) (encG (vnum N (hsK N k)) x) t).1 =
        encG (vnum N (hsK N k))
          (runN (csRuleC N (hsK N k) (hsD (hsK N k) s)) (hPlus (hsK N k) (hgOf N H)) x t).1 ∧
      RepG (vnum N (hsK N k))
        (run1L (hcOf N k s) (hPlusL (hcOf N k s) H) (encG (vnum N (hsK N k)) x) t).2
        (runN (csRuleC N (hsK N k) (hsD (hsK N k) s)) (hPlus (hsK N k) (hgOf N H)) x t).2 := by
  obtain ⟨hK2, -, -, -⟩ := HMono_hsK N k hk
  have hD : 1 ≤ hsD (hsK N k) s := by
    unfold hsD hsLs
    have : 0 < 40 * hsK N k ^ 2 * s * (Nat.log 2 s + 4) := by positivity
    omega
  have hp0 : (0 : ℚ) < 1 / (hsD (hsK N k) s : ℚ) := by
    have : (0 : ℚ) < (hsD (hsK N k) s : ℚ) := by exact_mod_cast (by omega : 0 < hsD (hsK N k) s)
    positivity
  have hR := HRuleCS_main N (hsK N k) (hsD (hsK N k) s) hK2 hD
  have hH0 := HGPad_unif (hsK N k) hK2 (hgOf N H) (HBEnc_hgOf N k H hH).1
  have hinv := CSStep_inv (hsK N k) hK2 _ hp0 _ hR (hPlus (hsK N k) (hgOf N H)) hH0 x
  have e1 : ∀ m, run1L (hcOf N k s) (hPlusL (hcOf N k s) H) (encG (vnum N (hsK N k)) x) (m + 1) =
      run1StepL (hcOf N k s) (encG (vnum N (hsK N k)) x)
        (run1L (hcOf N k s) (hPlusL (hcOf N k s) H) (encG (vnum N (hsK N k)) x) m) := by
    intro m
    unfold run1L
    rw [Function.iterate_succ_apply']
  have e2 : ∀ m, runN (csRuleC N (hsK N k) (hsD (hsK N k) s)) (hPlus (hsK N k) (hgOf N H)) x (m + 1) =
      runStep (csRuleC N (hsK N k) (hsD (hsK N k) s)) x
        (runN (csRuleC N (hsK N k) (hsD (hsK N k) s)) (hPlus (hsK N k) (hgOf N H)) x m) := by
    intro m
    unfold runN
    rw [Function.iterate_succ_apply']
  induction t with
  | zero =>
    show ([] : List ℕ) = encG (vnum N (hsK N k)) (∅ : Finset (VP (Fin N) (hsK N k))) ∧
      RepG (vnum N (hsK N k)) (hPlusL (hcOf N k s) H) (hPlus (hsK N k) (hgOf N H))
    exact ⟨by simp [encG], HBRun1_hP N k s H hk hH⟩
  | succ n ih =>
    rw [e1, e2]
    exact HBRun1_step N k s hk hs x _ _ ih.1 ih.2 (fun E hE => (hinv n).2.1 E hE)

end RingCSP.Sparse3
