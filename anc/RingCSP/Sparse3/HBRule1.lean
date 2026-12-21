module

public import RingCSP.Sparse3.HBLink
public import RingCSP.Sparse3.HBSubs
public import RingCSP.Sparse3.HMono

@[expose] public section

namespace RingCSP.Sparse3

open Finset RingCSPSpecSparsify RingCSP.Sparse

private abbrev HBRule1_F {W : Type} (num : W → ℕ) (p : ℕ × Finset W) : ℕ × List ℕ :=
  (p.1, encG num p.2)

private theorem HBRule1_step {N K D : ℕ} (hc : HCtx) (hl : List (List ℕ)) (H : Hyp (VP (Fin N) K))
    (l : List ℕ) (hsO : sOfL hc hl l = sOfC K D H (decG (vnum N K) l))
    (hle : l = encG (vnum N K) (decG (vnum N K) l))
    (acc : Option (ℕ × Finset (VP (Fin N) K))) :
    csUpd hc hl (acc.map (HBRule1_F (vnum N K))) l =
      (csUpdC K D H acc (decG (vnum N K) l)).map (HBRule1_F (vnum N K)) := by
  have hlen : ∀ L : Finset (VP (Fin N) K), (encG (vnum N K) L).length = L.card :=
    HBEnc_length _ (HBEnc_vnum_inj N K)
  unfold csUpd csUpdC
  rw [hsO]
  rcases sOfC K D H (decG (vnum N K) l) with _ | s
  · rfl
  · rcases acc with _ | ⟨s0, L0⟩
    · simp only [Option.map, HBRule1_F]
      rw [← hle]
    · simp only [Option.map, HBRule1_F]
      have h1 : l.length = (decG (vnum N K) l).card := by rw [← hlen, ← hle]
      rw [hlen, h1]
      split_ifs
      · exact congrArg (fun x => some (s, x)) hle
      · rfl

private theorem HBRule1_fold {N K D : ℕ} (hc : HCtx) (hl : List (List ℕ)) (H : Hyp (VP (Fin N) K))
    (ls : List (List ℕ))
    (hls : ∀ l ∈ ls, sOfL hc hl l = sOfC K D H (decG (vnum N K) l) ∧
      l = encG (vnum N K) (decG (vnum N K) l))
    (acc : Option (ℕ × Finset (VP (Fin N) K))) :
    ls.foldl (csUpd hc hl) (acc.map (HBRule1_F (vnum N K))) =
      ((ls.map (decG (vnum N K))).foldl (csUpdC K D H) acc).map (HBRule1_F (vnum N K)) := by
  induction ls generalizing acc with
  | nil => rfl
  | cons l ls ih =>
    simp only [List.foldl_cons, List.map_cons]
    have h := hls l (by simp)
    rw [HBRule1_step hc hl H l h.1 h.2 acc]
    exact ih (fun l' hl' => hls l' (by simp [hl'])) _

private theorem HBRule1_gen (N K D : ℕ) (hc : HCtx) (hK2 : 2 ≤ K) (ehK : hcK hc = K)
    (ehD : hcD hc = D) (ehC : hcC hc = N + K - 1) (hpad : K ≤ (hcPad hc).length) (hD1 : 1 ≤ D)
    (hl : List (List ℕ)) (H : Hyp (VP (Fin N) K)) (hH : RepG (vnum N K) hl H)
    (hE : ∀ E ∈ H, E.Nonempty ∧ E.card ≤ K) (S : Finset (VP (Fin N) K)) :
    Option.Rel (fun a b => a.1 = encG (vnum N K) b.1 ∧ RepG (vnum N K) a.2 b.2)
      (csRuleL hc hl) (csRuleC N K D S H) := by
  have hinj := HBEnc_vnum_inj N K
  have hDpos : (0 : ℚ) < D := by exact_mod_cast hD1
  have hD1' : 1 ≤ hcD hc := ehD ▸ hD1
  have hpad' : hcK hc ≤ (hcPad hc).length := ehK ▸ hpad
  -- the stop test
  have hstop : csStop hc hl = decide (pw (1 / (D : ℚ)) (big H) ≤ 1 / (D : ℚ) * (cSet H).card) := by
    have hw := HBLink_wN (vnum N K) hinj hc hD1' hpad' (hbig hl) (big H)
      (HBLink_big _ hinj hl H hH) (fun E hE' => ehK ▸ (hE E (Finset.mem_filter.1 hE').1).2)
    have hcs := HBLink_cset (vnum N K) hinj (N + K - 1) (HBEnc_vnum_lt N K (by omega))
      (HBEnc_vnum_surj N K) hl H hH
    have hp : powP (hcPad hc) (hcD hc) (hcK hc - 1) = D ^ (K - 1) := by
      rw [HBSet_powP _ _ _ (by omega), ehD, ehK]
    unfold csStop
    rw [ehC, hcs, hp]
    rw [ehD, ehK] at hw
    rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
    rw [← @Nat.cast_le ℚ, hw]
    push_cast
    have hKs : (D : ℚ) ^ K = D * D ^ (K - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [hKs, mul_assoc]
    have hpos : (0 : ℚ) < D ^ (K - 1) := by positivity
    have e1 : (D : ℚ) * (D ^ (K - 1) * pw (1 / (D : ℚ)) (big H)) =
        (D * pw (1 / (D : ℚ)) (big H)) * D ^ (K - 1) := by ring
    rw [e1, mul_le_mul_iff_left₀ hpos, one_div_mul_eq_div, le_div_iff₀ hDpos, mul_comm]
  -- goodness
  have hgood : ∀ (L : Finset (VP (Fin N) K)) (s : ℕ),
      goodL hc hl s (encG (vnum N K) L) = true ↔ CSGood K (1 / (D : ℚ)) H s L := by
    intro L s
    have hw := HBLink_wN (vnum N K) hinj hc hD1' hpad' _ _ (HBLink_slink _ hinj hl H L s hH)
      (fun E hE' => by
        rw [ehK]
        obtain ⟨E', hE'1, rfl⟩ := Finset.mem_image.1 hE'
        exact (Finset.card_le_card Finset.sdiff_subset).trans (hE E' (Finset.mem_filter.1 hE'1).1).2)
    rw [ehD, ehK] at hw
    have hp : powP (hcPad hc) (hcD hc) (hcK hc) = D ^ K := by
      rw [HBSet_powP _ _ _ hpad', ehD, ehK]
    have hemp : (encG (vnum N K) L).isEmpty = true ↔ ¬ L.Nonempty := by
      rw [List.isEmpty_iff, ← List.length_eq_zero_iff, HBEnc_length _ hinj, Finset.card_eq_zero,
        Finset.not_nonempty_iff_eq_empty]
    have hcon : hl.contains (encG (vnum N K) L) = true ↔ L ∈ H := by
      rw [List.contains_iff_mem, hH.2]
      exact ⟨fun ⟨E, hE1, h⟩ => ((HBEnc_inj _ hinj L E).1 h) ▸ hE1, fun h => ⟨L, h, rfl⟩⟩
    have hwt : powP (hcPad hc) (hcD hc) (hcK hc) < 4 * hcK hc * wN hc (hslink (encG (vnum N K) L) hl s)
        ↔ 1 / (4 * (K : ℚ)) < pw (1 / (D : ℚ)) (sLink L H s) := by
      rw [hp, ehK, ← @Nat.cast_lt ℚ]
      push_cast
      rw [hw]
      have hK0 : (0 : ℚ) < 4 * K := by positivity
      have hpK : (0 : ℚ) < D ^ K := by positivity
      rw [div_lt_iff₀ hK0]
      have e : 4 * (K : ℚ) * (D ^ K * pw (1 / (D : ℚ)) (sLink L H s)) =
          D ^ K * (pw (1 / (D : ℚ)) (sLink L H s) * (4 * K)) := by ring
      rw [e]
      have h := (mul_lt_mul_iff_right₀ hpK : (D : ℚ) ^ K * 1 <
        D ^ K * (pw (1 / (D : ℚ)) (sLink L H s) * (4 * K)) ↔ _)
      rwa [mul_one] at h
    unfold goodL CSGood
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.eq_false_iff, ne_eq]
    rw [hemp, hcon, hwt, ehK]
    tauto
  have hsO : ∀ L : Finset (VP (Fin N) K), sOfL hc hl (encG (vnum N K) L) = sOfC K D H L := by
    intro L
    classical
    unfold sOfL sOfC
    rw [HBSet_rangeP _ _ (by omega), ehK, List.range'_eq_map_range]
    have hf : (fun s => goodL hc hl s (encG (vnum N K) L)) =
        fun s => decide (CSGood K (1 / (D : ℚ)) H s L) := by
      funext s
      rw [Bool.eq_iff_iff, hgood, decide_eq_true_iff]
    rw [hf]
    congr 1
    apply List.map_congr_left
    intro a _
    omega
  -- the candidates
  have hc1 : 1 ≤ min K (N + K - 1) := by omega
  have hls : ∀ l ∈ candL (N + K - 1) (min K (N + K - 1)),
      sOfL hc hl l = sOfC K D H (decG (vnum N K) l) ∧ l = encG (vnum N K) (decG (vnum N K) l) := by
    intro l hl'
    obtain ⟨hpw, -, hlt⟩ := ((HBSubs_candL _ _ hc1 (min_le_right _ _)).2 l).1 hl'
    have hle : l = encG (vnum N K) (decG (vnum N K) l) :=
      (HBEnc_encDec _ hinj l hpw (fun n hn => HBEnc_vnum_surj N K n (hlt n hn))).symm
    refine ⟨?_, hle⟩
    conv_lhs => rw [hle]
    exact hsO _
  have hfold := HBRule1_fold hc hl H _ hls none
  unfold csRuleL csRuleC
  rw [hstop, ehC, ehK]
  by_cases hP : pw (1 / (D : ℚ)) (big H) ≤ 1 / (D : ℚ) * (cSet H).card
  · simp only [hP, decide_true, ite_true]
    exact Option.Rel.none
  · simp only [hP, decide_false, ite_false, Bool.false_eq_true]
    rw [show (none : Option (ℕ × List ℕ)) = (none : Option (ℕ × Finset (VP (Fin N) K))).map
      (HBRule1_F (vnum N K)) from rfl, hfold]
    rcases ((candL (N + K - 1) (min K (N + K - 1))).map (decG (vnum N K))).foldl
      (csUpdC K D H) none with _ | ⟨s, L⟩
    · exact Option.Rel.none
    · exact Option.Rel.some ⟨rfl, HBLink_slink _ hinj hl H L s hH⟩

theorem HBRule1_main (N k s : ℕ) (hk : 2 ≤ k) (hs : 1 ≤ s) (hl : List (List ℕ))
    (H : Hyp (VP (Fin N) (hsK N k))) (hH : RepG (vnum N (hsK N k)) hl H)
    (hE : ∀ E ∈ H, E.Nonempty ∧ E.card ≤ hsK N k) (S : Finset (VP (Fin N) (hsK N k))) :
    Option.Rel (fun a b => a.1 = encG (vnum N (hsK N k)) b.1 ∧ RepG (vnum N (hsK N k)) a.2 b.2)
      (csRuleL (hcOf N k s) hl) (csRuleC N (hsK N k) (hsD (hsK N k) s) S H) := by
  obtain ⟨hK2, -, hKN, -⟩ := HMono_hsK N k hk
  refine HBRule1_gen N (hsK N k) (hsD (hsK N k) s) (hcOf N k s) hK2 rfl rfl rfl ?_ ?_ hl H hH hE S
  · simp only [hcOf, hcMk, hcPad, hsPadLen, List.length_replicate]; omega
  · simp only [hsD, hsLs]
    have : 0 < 40 * hsK N k ^ 2 * s * (Nat.log 2 s + 4) := by positivity
    omega

end RingCSP.Sparse3
