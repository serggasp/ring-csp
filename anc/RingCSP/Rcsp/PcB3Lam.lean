module

public import RingCSP.Rcsp.PiecesDefs
public import RingCSP.Rcsp.PcB3Coord
public import RingCSP.Rcsp.PcN3Lam
public import RingCSP.Rcsp.PcN1Homog

@[expose] public section

namespace RingCSP.Rcsp.Pc

open MvPolynomial

private lemma PcB3Lam_filter (s : Multiset ℕ) :
    eM (s.filter (fun p => 0 < p)) = eM s ∧ (s.filter (fun p => 0 < p)).sum = s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp [eM]
  | cons a s ih =>
    obtain ⟨h1, h2⟩ := ih
    by_cases ha : 0 < a
    · rw [Multiset.filter_cons_of_pos _ ha]
      unfold eM at h1 ⊢
      refine ⟨?_, ?_⟩
      · simp only [Multiset.map_cons, Multiset.prod_cons, h1]
      · rw [Multiset.sum_cons, Multiset.sum_cons, h2]
    · rw [Multiset.filter_cons_of_neg _ ha]
      have ha0 : a = 0 := by omega
      subst ha0
      unfold eM at h1 ⊢
      refine ⟨?_, ?_⟩
      · simp only [Multiset.map_cons, Multiset.prod_cons, eN_zero, one_mul, h1]
      · rw [Multiset.sum_cons, zero_add, h2]

private lemma PcB3Lam_wcomp_eM (E : ℕ) (s : Multiset ℕ) :
    wcomp E (eM s) = if E = s.sum then eM s else 0 := by
  have h := eM_mem_VE s
  unfold VE at h
  unfold wcomp
  exact weightedHomogeneousComponent_of_mem h

theorem wcomp_mem_Lam (E : ℕ) {v : V} (hv : v ∈ Lam) : wcomp E v ∈ Lam := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s, rfl⟩ := hx
    rw [PcB3Lam_wcomp_eM]
    split_ifs
    · exact eM_mem_Lam s
    · exact Submodule.zero_mem _
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul n x _ hx => rw [map_zsmul]; exact Submodule.smul_mem _ n hx

theorem mem_Lam_of_wcomp {v : V} (h : ∀ E, wcomp E v ∈ Lam) : v ∈ Lam := by
  have hv : v = ∑ᶠ E, wcomp E v := by
    unfold wcomp
    exact (sum_weightedHomogeneousComponent wt v).symm
  rw [hv]
  exact finsum_induction (fun x : V => x ∈ Lam) (Submodule.zero_mem _)
    (fun x y hx hy => Submodule.add_mem _ hx hy) h

theorem coordE_int (E : ℕ) (ν : Nat.Partition E) {v : V} (hv : v ∈ Lam) :
    ∃ z : ℤ, coordE E ν v = z := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s, rfl⟩ := hx
    by_cases hs : E = s.sum
    · have hρ : ∃ ρ : Nat.Partition E, eM s = eP ρ :=
        ⟨⟨s.filter (fun p => 0 < p), fun hp => (Multiset.mem_filter.1 hp).2,
          by rw [(PcB3Lam_filter s).2]; exact hs.symm⟩, (PcB3Lam_filter s).1.symm⟩
      obtain ⟨ρ, he⟩ := hρ
      refine ⟨if ρ = ν then 1 else 0, ?_⟩
      rw [he, coordE_eP]
      split_ifs <;> simp
    · refine ⟨0, ?_⟩
      rw [← coordE_wcomp E ν (eM s), PcB3Lam_wcomp_eM]
      simp [hs]
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, by rw [map_add, ha, hb, Int.cast_add]⟩
  | smul n x _ hx =>
    obtain ⟨a, ha⟩ := hx
    exact ⟨n * a, by rw [map_zsmul, ha, zsmul_eq_mul, Int.cast_mul]⟩

theorem mem_Lam_of_coordE (E : ℕ) {v : V} (hv : v ∈ VE E)
    (h : ∀ ν : Nat.Partition E, ∃ z : ℤ, coordE E ν v = z) : v ∈ Lam := by
  choose z hz using h
  have key : v = ∑ ν : Nat.Partition E, ((z ν : ℤ) : ℚ) • eP ν := by
    refine (coordE_expand E v hv).trans ?_
    exact Finset.sum_congr rfl fun ν _ => by rw [hz ν]
  rw [key]
  refine Submodule.sum_mem _ (fun ν _ => ?_)
  rw [Int.cast_smul_eq_zsmul ℚ]
  exact Submodule.smul_mem _ _ (eM_mem_Lam _)

theorem coeff_zero_int {v : V} (hv : v ∈ Lam) : ∃ z : ℤ, v.coeff 0 = z := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s, rfl⟩ := hx
    by_cases hs : s.sum = 0
    · have h1 : eM s = 1 := by
        unfold eM
        refine Multiset.prod_eq_one ?_
        intro x hx
        obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hx
        have hp0 : p = 0 := by
          have := Multiset.le_sum_of_mem hp
          omega
        rw [hp0, eN_zero]
      refine ⟨1, ?_⟩
      rw [h1, coeff_one]
      simp
    · refine ⟨0, ?_⟩
      have hw := eM_mem_VE s
      unfold VE at hw
      rw [mem_weightedHomogeneousSubmodule] at hw
      have h0 : (eM s).coeff 0 = 0 := by
        by_contra hc
        exact hs (by rw [← hw hc]; simp)
      rw [h0]
      simp
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, by simp [ha, hb]⟩
  | smul n x _ hx =>
    obtain ⟨a, ha⟩ := hx
    exact ⟨n * a, by rw [← Int.cast_smul_eq_zsmul ℚ, coeff_smul, ha]; simp⟩

end RingCSP.Rcsp.Pc
