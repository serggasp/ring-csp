module

public import RingCSP.Sparse3.HBList
public import RingCSP.Sparse3.HBTransfer
public import RingCSP.Sparse3.HGThm
public import RingCSP.Sparse3.HRuleCS
public import RingCSP.Sparse3.HRuleDeg

@[expose] public section

namespace RingCSP.Sparse3

open Finset RingCSPSpecSparsify RingCSP.Sparse

private theorem HBFrozenE_gam (k : ℕ) (ε : ℝ) (hk : 2 ≤ k) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    0 ≤ hsGamma k ε := by
  unfold hsGamma
  exact mul_nonneg (by norm_num)
    (pow_nonneg (by linarith [HMono_base k ε hk hε0 hε1]) _)

private theorem HBFrozenE_trans (N k k' s : ℕ) (hk2 : 2 ≤ k') (hkk : k' ≤ k) (hs : 1 ≤ s)
    (x : List ℕ × List (List ℕ)) (y : Finset (Fin N) × Hyp (Fin N))
    (h1 : x.1 = encG (fun v : Fin N => v.val) y.1)
    (h2 : RepG (fun v : Fin N => v.val) x.2 y.2)
    (hy : (∀ E ∈ y.2, E.Nonempty ∧ E.card ≤ k' ∧ Disjoint E y.1) ∧
      (y.2.card : ℝ) ≤ hsGamma k' (1 / (s : ℝ)) * ((N : ℝ) + k') ∧
      ∀ v, deg y.2 v ≤ hsDelta k' (1 / (s : ℝ))) :
    x.1.Pairwise (· < ·) ∧ (∀ v ∈ x.1, v < N) ∧ x.2.Nodup ∧
      (∀ E ∈ x.2, E ≠ [] ∧ E.Pairwise (· < ·) ∧ E.length ≤ k ∧ (∀ v ∈ E, v < N) ∧
        Disjoint E.toFinset x.1.toFinset) ∧
      (x.2.length : ℝ) ≤ hsGamma k (1 / (s : ℝ)) * (N + k) ∧
      ∀ v, (x.2.filter fun E => v ∈ E).length ≤ hsDelta k (1 / (s : ℝ)) := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hε0 : (0 : ℝ) < 1 / (s : ℝ) := one_div_pos.mpr hs0
  have hε1 : 1 / (s : ℝ) ≤ 1 := by
    rw [div_le_one hs0]
    exact_mod_cast hs
  have hinj : Function.Injective (encG (fun v : Fin N => v.val)) :=
    fun S T h => (HBEnc_inj _ Fin.val_injective S T).mp h
  obtain ⟨hedge, hgam, hdeg⟩ := hy
  refine ⟨?_, ?_, h2.1, ?_, ?_, ?_⟩
  · rw [h1]
    exact HBEnc_pw _ _
  · intro v hv
    rw [h1] at hv
    obtain ⟨w, -, hw⟩ := (HBEnc_mem _ _ v).mp hv
    have hw' : (w : ℕ) = v := hw
    have := w.isLt
    omega
  · intro E hE
    obtain ⟨E', hE', rfl⟩ := (h2.2 E).mp hE
    obtain ⟨hne, hcard, hdisj⟩ := hedge E' hE'
    have hlen : (encG (fun v : Fin N => v.val) E').length = E'.card :=
      HBEnc_length _ Fin.val_injective E'
    refine ⟨?_, HBEnc_pw _ _, ?_, ?_, ?_⟩
    · intro h
      have h0 := hlen
      rw [h, List.length_nil] at h0
      have := Finset.card_pos.mpr hne
      omega
    · rw [hlen]
      omega
    · intro v hv
      obtain ⟨w, -, hw⟩ := (HBEnc_mem _ E' v).mp hv
      have hw' : (w : ℕ) = v := hw
      have := w.isLt
      omega
    · rw [h1, Finset.disjoint_left]
      intro n hn1 hn2
      rw [List.mem_toFinset] at hn1 hn2
      obtain ⟨w, hwE, hwn⟩ := (HBEnc_mem _ E' n).mp hn1
      obtain ⟨w', hwy, hwn'⟩ := (HBEnc_mem _ y.1 n).mp hn2
      have hww : w = w' := Fin.val_injective (hwn.trans hwn'.symm)
      subst hww
      exact Finset.disjoint_left.mp hdisj hwE hwy
  · have hcardeq : x.2.length = y.2.card := by
      rw [← List.toFinset_card_of_nodup h2.1]
      have hset : x.2.toFinset = y.2.image (encG (fun v : Fin N => v.val)) := by
        ext e
        rw [List.mem_toFinset, h2.2 e, Finset.mem_image]
        constructor
        · rintro ⟨E, hE, h⟩
          exact ⟨E, hE, h.symm⟩
        · rintro ⟨E, hE, h⟩
          exact ⟨E, hE, h.symm⟩
      rw [hset, Finset.card_image_of_injective _ hinj]
    have hg := HMono_gamma k k' (1 / (s : ℝ)) hk2 hkk hε0 hε1
    have hk2' : 2 ≤ k := le_trans hk2 hkk
    have hγ0 := HBFrozenE_gam k (1 / (s : ℝ)) hk2' hε0 hε1
    have hnk : (N : ℝ) + k' ≤ N + k := by
      have : (k' : ℝ) ≤ k := by exact_mod_cast hkk
      linarith
    rw [hcardeq]
    calc ((y.2.card : ℕ) : ℝ) ≤ hsGamma k' (1 / (s : ℝ)) * ((N : ℝ) + k') := hgam
      _ ≤ hsGamma k (1 / (s : ℝ)) * ((N : ℝ) + k) :=
        mul_le_mul hg hnk (by positivity) hγ0
  · have hfd : ∀ v : ℕ, (x.2.filter fun E => v ∈ E).length = degL v x.2 := by
      intro v
      unfold degL
      congr 1
    intro v
    rw [hfd v]
    by_cases hv : v < N
    · have hd : degL v x.2 = deg y.2 ⟨v, hv⟩ :=
        HBLink_deg (fun w : Fin N => w.val) Fin.val_injective x.2 y.2 h2 ⟨v, hv⟩
      rw [hd]
      exact le_trans (hdeg ⟨v, hv⟩) (HMono_delta k k' _ hk2 hkk hε0 hε1)
    · have hd : degL v x.2 = 0 :=
        HBLink_deg_out (fun w : Fin N => w.val) x.2 y.2 h2 v
          (fun w hw => by
            have hw' : (w : ℕ) = v := hw
            have := w.isLt
            omega)
      rw [hd]
      exact Nat.zero_le _

theorem HBFrozenE_main (N k s : ℕ) (H : List (List ℕ)) (hk : 2 ≤ k) (hs : 1 ≤ s)
    (hH : HsWF N k H) :
    ((hsListL N k s H).length : ℝ) ≤ (2 : ℝ) ^ ((N + k : ℝ) / s) ∧
    ∀ x ∈ hsListL N k s H, x.1.Pairwise (· < ·) ∧ (∀ v ∈ x.1, v < N) ∧ x.2.Nodup ∧
      (∀ E ∈ x.2, E ≠ [] ∧ E.Pairwise (· < ·) ∧ E.length ≤ k ∧ (∀ v ∈ E, v < N) ∧
        Disjoint E.toFinset x.1.toFinset) ∧
      (x.2.length : ℝ) ≤ hsGamma k (1 / (s : ℝ)) * (N + k) ∧
      ∀ v, (x.2.filter fun E => v ∈ E).length ≤ hsDelta k (1 / (s : ℝ)) := by
  obtain ⟨pl, hpl, hL⟩ := HBList_main N k s H hk hs hH
  obtain ⟨hk2, hkk, -, -⟩ := HMono_hsK N k hk
  have hD : 1 ≤ hsD (hsK N k) s := HParams_D_pos _ s hk2 hs
  have hR₁ : IsCSRule (hsK N k) (hsPr (hsK N k) s) (csRuleC N (hsK N k) (hsD (hsK N k) s)) :=
    HRuleCS_main N (hsK N k) (hsD (hsK N k) s) hk2 hD
  have hR₂ := HRuleDeg_main N (hsDl (hsK N k) s)
  obtain ⟨hlen0, hent0, -, -⟩ := HGThm_main (V := Fin N) (hsK N k) s hk2 hs _ hR₁ _ hR₂
    (hgOf N H) (HBEnc_hgOf N k H hH).1 pl hpl
  have hs0 : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  rw [hL]
  refine ⟨?_, ?_⟩
  · have h0 := hlen0
    simp only [List.length_map, Fintype.card_fin] at h0 ⊢
    refine le_trans h0 (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    apply div_le_div_of_nonneg_right _ hs0.le
    have : (hsK N k : ℝ) ≤ k := by exact_mod_cast hkk
    linarith
  · intro x hx
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
    obtain ⟨h1, h2⟩ := HBTransfer_entry N k s H hk hs hH z
    have hm : hsEntry (hsK N k) (csRuleC N (hsK N k) (hsD (hsK N k) s))
        (degRuleC N (hsDl (hsK N k) s)) (hgOf N H) z ∈
        pl.map (hsEntry (hsK N k) (csRuleC N (hsK N k) (hsD (hsK N k) s))
          (degRuleC N (hsDl (hsK N k) s)) (hgOf N H)) := List.mem_map_of_mem hz
    have hy := hent0 _ hm
    simp only [Fintype.card_fin] at hy
    exact HBFrozenE_trans N k (hsK N k) s hk2 hkk hs _ _ h1 h2 hy

end RingCSP.Sparse3
