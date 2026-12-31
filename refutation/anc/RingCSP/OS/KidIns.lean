module

public import RingCSP.OS.Abs

@[expose] public section

namespace RingCSP.OS

open RingCSPSpecOaiSparsify

variable {M n k c : ℕ} {F : Fm} {H : FCl}

theorem KidIns_mem_sel (F : Fm) (c : ℕ) (H C : FCl) :
    C ∈ sel F c H ↔ C ∈ F ∧ C.card = c ∧ H ⊆ C :=
  Finset.mem_filter

theorem KidIns_mem_minimals (X : Fm) (C : FCl) :
    C ∈ minimals X ↔ C ∈ X ∧ ∀ D ∈ X, D ⊆ C → D = C :=
  Finset.mem_filter

theorem KidIns_sel_ne (hV : Viol M F c H) : ∃ C₀, C₀ ∈ sel F c H := by
  have h : 0 < (F.filter fun C => C.card = c ∧ H ⊆ C).card := hV.2.2.1
  obtain ⟨C₀, hC₀⟩ := Finset.card_pos.mp h
  exact ⟨C₀, hC₀⟩

theorem KidIns_card_pos (hV : Viol M F c H) : 0 < H.card :=
  Finset.card_pos.mpr hV.1

theorem KidIns_petal (F : Fm) (c : ℕ) (H C : FCl) (hC : C ∈ sel F c H) :
    (C \ H).card = c - H.card := by
  obtain ⟨-, hCc, hHC⟩ := (KidIns_mem_sel F c H C).mp hC
  rw [Finset.card_sdiff_of_subset hHC, hCc]

theorem KidIns_H_notin (hG : Good n k F) (hV : Viol M F c H) : H ∉ F := by
  obtain ⟨C₀, hC₀⟩ := KidIns_sel_ne hV
  obtain ⟨hC₀F, hC₀c, hHC₀⟩ := (KidIns_mem_sel F c H C₀).mp hC₀
  intro hHF
  have e : H = C₀ := hG.1 C₀ hC₀F H hHF hHC₀
  have e2 : H.card = C₀.card := congrArg Finset.card e
  have e3 := hV.2.1
  omega

theorem KidIns_min_below (Y : Fm) (D : FCl) (hD : D ∈ Y) :
    ∃ E ∈ minimals Y, E ⊆ D := by
  obtain ⟨E, hE, hmin⟩ := Finset.exists_min_image (Y.filter fun E => E ⊆ D)
    (fun E => E.card) ⟨D, Finset.mem_filter.mpr ⟨hD, Finset.Subset.refl D⟩⟩
  obtain ⟨hEY, hED⟩ := Finset.mem_filter.mp hE
  refine ⟨E, (KidIns_mem_minimals Y E).mpr ⟨hEY, fun E' hE' hE'E => ?_⟩, hED⟩
  have hc := hmin E' (Finset.mem_filter.mpr ⟨hE', hE'E.trans hED⟩)
  exact Finset.eq_of_subset_of_card_le hE'E hc

theorem KidIns_del_gen {F : Fm} (hA : ∀ C ∈ F, ∀ D ∈ F, D ⊆ C → D = C) (Y : Fm) (C : FCl)
    (hCF : C ∈ F) (hCY : C ∈ Y) (hCm : C ∉ minimals Y) :
    ∃ S ∈ minimals Y \ F, S ⊆ C ∧ S ≠ C := by
  have hex : ∃ D ∈ Y, D ⊆ C ∧ D ≠ C := by
    by_contra hne
    push_neg at hne
    exact hCm ((KidIns_mem_minimals Y C).mpr ⟨hCY, hne⟩)
  obtain ⟨D, hD, hDC, hDne⟩ := hex
  obtain ⟨E, hE, hED⟩ := KidIns_min_below Y D hD
  have hEC : E ⊆ C := hED.trans hDC
  have hEne : E ≠ C := by
    intro h
    apply hDne
    exact Finset.Subset.antisymm hDC (by rw [← h]; exact hED)
  have hEF : E ∉ F := fun hEF => hEne (hA C hCF E hEF hEC)
  exact ⟨E, Finset.mem_sdiff.mpr ⟨hE, hEF⟩, hEC, hEne⟩

theorem viol_c_le (hG : Good n k F) (hV : Viol M F c H) : 2 ≤ c ∧ c ≤ k := by
  obtain ⟨C₀, hC₀⟩ := KidIns_sel_ne hV
  obtain ⟨hC₀F, hC₀c, -⟩ := (KidIns_mem_sel F c H C₀).mp hC₀
  have h1 := KidIns_card_pos hV
  have h2 := hV.2.1
  have h3 := hG.2.2.2 C₀ hC₀F
  constructor <;> omega

theorem kidA_ins (hG : Good n k F) (hV : Viol M F c H) : kidA F c H \ F = {H} := by
  have hHF : H ∉ F := KidIns_H_notin hG hV
  obtain ⟨C₀, hC₀⟩ := KidIns_sel_ne hV
  obtain ⟨hC₀F, hC₀c, hHC₀⟩ := (KidIns_mem_sel F c H C₀).mp hC₀
  unfold kidA
  ext C
  rw [Finset.mem_sdiff, Finset.mem_singleton, KidIns_mem_minimals]
  constructor
  · rintro ⟨⟨hCY, -⟩, hCF⟩
    rcases Finset.mem_union.mp hCY with h | h
    · exact absurd (Finset.mem_sdiff.mp h).1 hCF
    · exact Finset.mem_singleton.mp h
  · intro hCH
    rw [hCH]
    refine ⟨⟨Finset.mem_union_right _ (Finset.mem_singleton_self H), ?_⟩, hHF⟩
    intro D hD hDH
    rcases Finset.mem_union.mp hD with h | h
    · exfalso
      have hDF : D ∈ F := (Finset.mem_sdiff.mp h).1
      have e1 : D = C₀ := hG.1 C₀ hC₀F D hDF (hDH.trans hHC₀)
      have e2 : D.card = C₀.card := congrArg Finset.card e1
      have e3 := Finset.card_le_card hDH
      have e4 := hV.2.1
      omega
    · exact Finset.mem_singleton.mp h

theorem petals_sub (hG : Good n k F) (hV : Viol M F c H) :
    (sel F c H).image (· \ H) ⊆ kidB F c H \ F := by
  intro P hP
  obtain ⟨C, hC, hCP⟩ := Finset.mem_image.mp hP
  obtain ⟨hCF, hCc, hHC⟩ := (KidIns_mem_sel F c H C).mp hC
  have hPeq : P = C \ H := hCP.symm
  subst hPeq
  have hHpos := KidIns_card_pos hV
  have hH2 := hV.2.1
  have hPcard := KidIns_petal F c H C hC
  rw [Finset.mem_sdiff]
  refine ⟨?_, ?_⟩
  · unfold kidB
    rw [KidIns_mem_minimals]
    refine ⟨Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hC)),
      ?_⟩
    intro D hD hDP
    rcases Finset.mem_union.mp hD with hD' | hD'
    · rcases Finset.mem_union.mp hD' with h1 | h2
      · exfalso
        obtain ⟨hDF, hDs⟩ := Finset.mem_sdiff.mp h1
        have hDC : D = C := hG.1 C hCF D hDF (hDP.trans Finset.sdiff_subset)
        exact hDs (by rw [KidIns_mem_sel, hDC]; exact ⟨hCF, hCc, hHC⟩)
      · obtain ⟨C', hC', hC'D⟩ := Finset.mem_image.mp h2
        have hDeq : D = C' \ H := hC'D.symm
        subst hDeq
        have hcard' := KidIns_petal F c H C' hC'
        exact Finset.eq_of_subset_of_card_le hDP (by omega)
    · exfalso
      obtain ⟨l, hl, hlD⟩ := Finset.mem_image.mp hD'
      have hDeq : D = {negL l} := hlD.symm
      subst hDeq
      have hnegP : negL l ∈ C \ H := hDP (Finset.mem_singleton_self _)
      exact (hG.2.1 C hCF l (hHC hl)) (Finset.mem_sdiff.mp hnegP).1
  · intro hPF
    have hEq := hG.1 C hCF (C \ H) hPF Finset.sdiff_subset
    have e : (C \ H).card = C.card := by rw [hEq]
    omega

theorem card_petals (F : Fm) (c : ℕ) (H : FCl) :
    ((sel F c H).image (· \ H)).card = deg F c H := by
  have hinj : Set.InjOn (· \ H) ↑(sel F c H) := by
    intro C hC C' hC' heq
    have hC1 : C ∈ sel F c H := hC
    have hC2 : C' ∈ sel F c H := hC'
    obtain ⟨-, -, hHC⟩ := (KidIns_mem_sel F c H C).mp hC1
    obtain ⟨-, -, hHC'⟩ := (KidIns_mem_sel F c H C').mp hC2
    have heq' : C \ H = C' \ H := heq
    rw [← Finset.sdiff_union_of_subset hHC, ← Finset.sdiff_union_of_subset hHC', heq']
  exact Finset.card_image_of_injOn hinj

theorem petal_card (F : Fm) (c : ℕ) (H : FCl) :
    ∀ P ∈ (sel F c H).image (· \ H), P.card = c - H.card := by
  intro P hP
  obtain ⟨C, hC, hCP⟩ := Finset.mem_image.mp hP
  have hPeq : P = C \ H := hCP.symm
  subst hPeq
  exact KidIns_petal F c H C hC

theorem kidB_ins_sub (hG : Good n k F) (hV : Viol M F c H) :
    kidB F c H \ F ⊆ (sel F c H).image (· \ H) ∪ units H := by
  intro S hS
  obtain ⟨hSk, hSF⟩ := Finset.mem_sdiff.mp hS
  unfold kidB at hSk
  obtain ⟨hSX, -⟩ := (KidIns_mem_minimals _ S).mp hSk
  rcases Finset.mem_union.mp hSX with h | h
  · rcases Finset.mem_union.mp h with h1 | h2
    · exact absurd (Finset.mem_sdiff.mp h1).1 hSF
    · exact Finset.mem_union_left _ h2
  · exact Finset.mem_union_right _ h

theorem kid_ins_width (hG : Good n k F) (hV : Viol M F c H) {X : Fm}
    (hX : X = kidA F c H ∨ X = kidB F c H) : ∀ S ∈ X \ F, 1 ≤ S.card ∧ S.card < c := by
  obtain ⟨hc2, -⟩ := viol_c_le hG hV
  have hH1 := KidIns_card_pos hV
  have hH2 := hV.2.1
  intro S hS
  rcases hX with rfl | rfl
  · rw [kidA_ins hG hV, Finset.mem_singleton] at hS
    subst hS
    exact ⟨hH1, hH2⟩
  · rcases Finset.mem_union.mp (kidB_ins_sub hG hV hS) with h | h
    · have hcard := petal_card F c H S h
      exact ⟨by omega, by omega⟩
    · obtain ⟨l, -, hlS⟩ := Finset.mem_image.mp h
      have hSeq : S = {negL l} := hlS.symm
      subst hSeq
      rw [Finset.card_singleton]
      exact ⟨by omega, by omega⟩

theorem kid_del (hG : Good n k F) (hV : Viol M F c H) {X : Fm}
    (hX : X = kidA F c H ∨ X = kidB F c H) : ∀ C ∈ F \ X, ∃ S ∈ X \ F, S ⊆ C ∧ S ≠ C := by
  have hH1 := KidIns_card_pos hV
  have hH2 := hV.2.1
  intro C hC
  obtain ⟨hCF, hCX⟩ := Finset.mem_sdiff.mp hC
  rcases hX with rfl | rfl
  · by_cases hCs : C ∈ sel F c H
    · obtain ⟨-, hCc, hHC⟩ := (KidIns_mem_sel F c H C).mp hCs
      refine ⟨H, ?_, hHC, ?_⟩
      · rw [kidA_ins hG hV]
        exact Finset.mem_singleton_self H
      · intro h
        have e : H.card = C.card := congrArg Finset.card h
        omega
    · have hCY : C ∈ F \ sel F c H ∪ {H} :=
        Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hCF, hCs⟩)
      obtain ⟨S, hS, hSC, hSne⟩ := KidIns_del_gen hG.1 _ C hCF hCY hCX
      exact ⟨S, hS, hSC, hSne⟩
  · by_cases hCs : C ∈ sel F c H
    · obtain ⟨-, hCc, hHC⟩ := (KidIns_mem_sel F c H C).mp hCs
      refine ⟨C \ H, petals_sub hG hV (Finset.mem_image_of_mem _ hCs), Finset.sdiff_subset, ?_⟩
      intro h
      have e := KidIns_petal F c H C hCs
      have e2 : (C \ H).card = C.card := by rw [h]
      omega
    · have hCY : C ∈ F \ sel F c H ∪ (sel F c H).image (· \ H) ∪ units H :=
        Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hCF, hCs⟩))
      obtain ⟨S, hS, hSC, hSne⟩ := KidIns_del_gen hG.1 _ C hCF hCY hCX
      exact ⟨S, hS, hSC, hSne⟩

end RingCSP.OS
