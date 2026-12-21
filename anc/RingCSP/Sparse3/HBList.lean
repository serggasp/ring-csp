module

public import RingCSP.Sparse3.HBRows
public import RingCSP.Sparse3.HBSubs
public import RingCSP.Sparse3.HGPairs

@[expose] public section

namespace RingCSP.Sparse3

open Finset RingCSPSpecSparsify RingCSP.Sparse

private theorem HBList_fm {α β : Type} (l : List α) (g : α → Option β) (h : α → β)
    (hg : ∀ x ∈ l, ∀ e, g x = some e → e = h x) :
    l.filterMap g = (l.filter (fun x => (g x).isSome)).map h := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [List.filterMap_cons, List.filter_cons,
      ih (fun x hx e he => hg x (List.mem_cons_of_mem _ hx) e he)]
    cases hga : g a with
    | none => simp
    | some e => simp [hg a List.mem_cons_self e hga]

/-- The pairs of the candidate `l`. -/
private def HBList_F (N k' : ℕ) (hc : HCtx) (hP : List (List ℕ)) (l : List ℕ) :
    List (Finset (VP (Fin N) k') × Finset (Fin N)) :=
  match row1L hc hP l with
  | none => []
  | some g => (((List.range (2 ^ (hsHiL (hcDl hc) g).length)).map
        (subOfIdx (hsHiL (hcDl hc) g))).filter (fun l'' => (row2L hc l g l'').isSome)).map
      (fun l'' => (decG (vnum N k') l, decG (fun v : Fin N => v.val) l''))

private theorem HBList_F_none (N k' : ℕ) (hc : HCtx) (hP : List (List ℕ)) (l : List ℕ)
    (h : row1L hc hP l = none) : HBList_F N k' hc hP l = [] := by
  simp [HBList_F, h]

private theorem HBList_F_some (N k' : ℕ) (hc : HCtx) (hP : List (List ℕ)) (l : List ℕ)
    (g : List (List ℕ)) (h : row1L hc hP l = some g) :
    HBList_F N k' hc hP l = (((List.range (2 ^ (hsHiL (hcDl hc) g).length)).map
        (subOfIdx (hsHiL (hcDl hc) g))).filter (fun l'' => (row2L hc l g l'').isSome)).map
      (fun l'' => (decG (vnum N k') l, decG (fun v : Fin N => v.val) l'')) := by
  simp [HBList_F, h]

private theorem HBList_F_fst (N k' : ℕ) (hc : HCtx) (hP : List (List ℕ)) (l : List ℕ)
    (x : Finset (VP (Fin N) k') × Finset (Fin N)) (hx : x ∈ HBList_F N k' hc hP l) :
    x.1 = decG (vnum N k') l := by
  cases hg : row1L hc hP l with
  | none => rw [HBList_F_none N k' hc hP l hg] at hx; simp at hx
  | some g =>
    rw [HBList_F_some N k' hc hP l g hg, List.mem_map] at hx
    obtain ⟨_, _, rfl⟩ := hx
    rfl

theorem HBList_main (N k s : ℕ) (H : List (List ℕ)) (hk : 2 ≤ k) (hs : 1 ≤ s) (hH : HsWF N k H) :
    ∃ pl : List (Finset (VP (Fin N) (hsK N k)) × Finset (Fin N)),
      HsEnum (hsK N k) (hsPr (hsK N k) s) (hsDl (hsK N k) s)
          (csRuleC N (hsK N k) (hsD (hsK N k) s)) (degRuleC N (hsDl (hsK N k) s)) (hgOf N H) pl ∧
        hsListL N k s H = pl.map (hsEntL N (hsK N k) (hcOf N k s) (hPlusL (hcOf N k s) H)) := by
  classical
  obtain ⟨hk2, -, -, -⟩ := HMono_hsK N k hk
  have hvi := HBEnc_vnum_inj N (hsK N k)
  have hfi : Function.Injective (fun v : Fin N => v.val) := Fin.val_injective
  have hc1 : 1 ≤ hcC (hcOf N k s) := by
    show 1 ≤ N + hsK N k - 1
    omega
  obtain ⟨hcnd, hcmem⟩ := HBSubs_sCandL (hcC (hcOf N k s)) (hcM (hcOf N k s)) hc1
  -- the candidates are the encodings of sets
  have hcand : ∀ l ∈ sCandL (hcC (hcOf N k s)) (hcM (hcOf N k s)),
      encG (vnum N (hsK N k)) (decG (vnum N (hsK N k)) l) = l := by
    intro l hl
    obtain ⟨hp, -, hlt⟩ := (hcmem l).1 hl
    exact HBEnc_encDec _ hvi l hp (fun n hn => HBEnc_vnum_surj N (hsK N k) n (hlt n hn))
  -- the size condition
  have hD : 0 < hsD (hsK N k) s := by
    unfold hsD hsLs
    have : 0 < hsK N k := by omega
    have : 0 < s := by omega
    positivity
  have hcard : ∀ n : ℕ, (n : ℝ) ≤ 8 * ((hsK N k : ℕ) : ℝ) ^ 2 * ((hsPr (hsK N k) s : ℚ) : ℝ) *
      Fintype.card (VP (Fin N) (hsK N k)) ↔ n ≤ hcM (hcOf N k s) := by
    intro n
    have hM : hcM (hcOf N k s) = 8 * hsK N k ^ 2 * (N + (hsK N k - 1)) / hsD (hsK N k) s := by
      show 8 * hsK N k ^ 2 * (N + hsK N k - 1) / hsD (hsK N k) s = _
      congr 2
      omega
    rw [hM, Nat.le_div_iff_mul_le hD, ← Nat.cast_le (α := ℝ), HGPad_card, Fintype.card_fin]
    have hDr : (0 : ℝ) < (hsD (hsK N k) s : ℝ) := by exact_mod_cast hD
    simp only [hsPr]
    push_cast
    rw [show 8 * ((hsK N k : ℕ) : ℝ) ^ 2 * (1 / (hsD (hsK N k) s : ℝ)) *
        ((N : ℝ) + ((hsK N k - 1 : ℕ) : ℝ)) =
        8 * ((hsK N k : ℕ) : ℝ) ^ 2 * ((N : ℝ) + ((hsK N k - 1 : ℕ) : ℝ)) /
          (hsD (hsK N k) s : ℝ) by ring, le_div_iff₀ hDr]
  -- the sublists of `hi`
  have hsub : ∀ (S : Finset (VP (Fin N) (hsK N k))) (g : List (List ℕ)),
      row1L (hcOf N k s) (hPlusL (hcOf N k s) H) (encG (vnum N (hsK N k)) S) = some g →
      ∀ l'' ∈ (List.range (2 ^ (hsHiL (hcDl (hcOf N k s)) g).length)).map
          (subOfIdx (hsHiL (hcDl (hcOf N k s)) g)),
        encG (fun v : Fin N => v.val) (decG (fun v : Fin N => v.val) l'') = l'' ∧
        decG (fun v : Fin N => v.val) l'' ⊆ hsHiP (hsK N k) (hsDl (hsK N k) s)
          (csRuleC N (hsK N k) (hsD (hsK N k) s)) (hgOf N H) S := by
    intro S g hg l'' hl''
    have hhi := HBRows_hi N k s H hk hs hH S g hg
    have hp : (hsHiL (hcDl (hcOf N k s)) g).Pairwise (· < ·) := by rw [hhi]; exact HBEnc_pw _ _
    have hsl := ((HBSubs_subOfIdx _ hp).2 l'').1 hl''
    rw [hhi] at hsl
    refine ⟨HBEnc_encDec _ hfi l'' (hp.sublist (hhi ▸ hsl)) (fun n hn => ?_), fun v hv => ?_⟩
    · obtain ⟨w, -, hw⟩ := (HBEnc_mem _ _ n).1 (hsl.subset hn)
      exact ⟨w, hw⟩
    · simp only [decG, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      obtain ⟨w, hw, hwv⟩ := (HBEnc_mem _ _ _).1 (hsl.subset hv)
      rwa [← Fin.ext hwv]
  refine ⟨(sCandL (hcC (hcOf N k s)) (hcM (hcOf N k s))).flatMap
    (HBList_F N (hsK N k) (hcOf N k s) (hPlusL (hcOf N k s) H)), ⟨?_, ?_⟩, ?_⟩
  · -- duplicate-freeness
    rw [List.nodup_flatMap]
    refine ⟨fun l hl => ?_, hcnd.imp_of_mem fun {a b} ha hb hab x hxa hxb => ?_⟩
    · obtain ⟨S, rfl⟩ : ∃ S, l = encG (vnum N (hsK N k)) S := ⟨_, (hcand l hl).symm⟩
      cases hg : row1L (hcOf N k s) (hPlusL (hcOf N k s) H) (encG (vnum N (hsK N k)) S) with
      | none => rw [HBList_F_none _ _ _ _ _ hg]; exact List.nodup_nil
      | some g =>
        rw [HBList_F_some _ _ _ _ _ g hg]
        refine List.Nodup.map_on (fun x hx y hy hxy => ?_)
          ((HBSubs_subOfIdx _ ?_).1.filter _)
        · have hx' := (hsub S g hg x (List.mem_filter.1 hx).1).1
          have hy' := (hsub S g hg y (List.mem_filter.1 hy).1).1
          rw [← hx', ← hy', (Prod.mk.inj hxy).2]
        · rw [HBRows_hi N k s H hk hs hH S g hg]; exact HBEnc_pw _ _
    · apply hab
      rw [← hcand a ha, ← hcand b hb, ← HBList_F_fst _ _ _ _ _ x hxa, HBList_F_fst _ _ _ _ _ x hxb]
  · -- membership
    rintro ⟨S, S''⟩
    rw [HGPairs_mem, List.mem_flatMap]
    constructor
    · rintro ⟨l, hl, hx⟩
      obtain ⟨S0, rfl⟩ : ∃ S, l = encG (vnum N (hsK N k)) S := ⟨_, (hcand l hl).symm⟩
      cases hg : row1L (hcOf N k s) (hPlusL (hcOf N k s) H) (encG (vnum N (hsK N k)) S0) with
      | none => rw [HBList_F_none _ _ _ _ _ hg] at hx; simp at hx
      | some g =>
        rw [HBList_F_some _ _ _ _ _ g hg, List.mem_map] at hx
        obtain ⟨l'', hl'', heq⟩ := hx
        rw [List.mem_filter] at hl''
        obtain ⟨hl''1, hl''2⟩ := hl''
        rw [HBEnc_decG _ hvi] at heq
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        obtain ⟨he, hsubS⟩ := hsub S0 g hg l'' hl''1
        have hr1 := (HBRows_row1 N k s H hk hs hH S0).1.1 (by rw [hg]; rfl)
        rw [← he] at hl''2
        have hr2 := (HBRows_row2 N k s H hk hs hH S0 _ g hg).1.1 hl''2
        refine ⟨⟨(hcard _).2 ?_, hr1⟩, hsubS, hr2⟩
        rw [← HBEnc_length _ hvi]
        exact ((hcmem _).1 hl).2.1
    · rintro ⟨⟨hc, hr1, hG⟩, hsubH, hr2, hO⟩
      refine ⟨encG (vnum N (hsK N k)) S, (hcmem _).2 ⟨HBEnc_pw _ _, ?_, fun n hn => ?_⟩, ?_⟩
      · rw [HBEnc_length _ hvi]; exact (hcard _).1 hc
      · obtain ⟨w, -, rfl⟩ := (HBEnc_mem _ _ n).1 hn
        exact HBEnc_vnum_lt N (hsK N k) (by omega) w
      obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp ((HBRows_row1 N k s H hk hs hH S).1.2 ⟨hr1, hG⟩)
      have hhi := HBRows_hi N k s H hk hs hH S g hg
      have hp : (hsHiL (hcDl (hcOf N k s)) g).Pairwise (· < ·) := by rw [hhi]; exact HBEnc_pw _ _
      rw [HBList_F_some _ _ _ _ _ g hg, List.mem_map]
      refine ⟨encG (fun v : Fin N => v.val) S'', List.mem_filter.2 ⟨((HBSubs_subOfIdx _ hp).2 _).2
        ((HBSubs_sublist _ _ hp).2 ⟨HBEnc_pw _ _, fun n hn => ?_⟩),
        (HBRows_row2 N k s H hk hs hH S S'' g hg).1.2 ⟨hr2, hO⟩⟩, ?_⟩
      · rw [List.mem_toFinset] at hn ⊢
        obtain ⟨w, hw, rfl⟩ := (HBEnc_mem _ _ n).1 hn
        rw [hhi]
        exact (HBEnc_mem _ _ _).2 ⟨w, hsubH hw, rfl⟩
      · rw [HBEnc_decG _ hvi, HBEnc_decG _ hfi]
  · -- the equation
    show hsListC (hcOf N k s) (hPlusL (hcOf N k s) H) = _
    rw [hsListC, List.map_flatMap]
    refine List.flatMap_congr fun l hl => ?_
    obtain ⟨S, rfl⟩ : ∃ S, l = encG (vnum N (hsK N k)) S := ⟨_, (hcand l hl).symm⟩
    cases hg : row1L (hcOf N k s) (hPlusL (hcOf N k s) H) (encG (vnum N (hsK N k)) S) with
    | none => rw [HBList_F_none _ _ _ _ _ hg]; rfl
    | some g =>
      rw [HBList_F_some _ _ _ _ _ g hg, List.map_map]
      simp only [HBEnc_decG _ hvi]
      refine (HBList_fm _ _ _ fun x hx e he => ?_)
      obtain ⟨hx', -⟩ := hsub S g hg x hx
      rw [← hx'] at he
      rw [(HBRows_row2 N k s H hk hs hH S _ g hg).2 e he]
      simp only [Function.comp]

end RingCSP.Sparse3
