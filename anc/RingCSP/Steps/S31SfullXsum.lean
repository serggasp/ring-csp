module

public import RingCSP.Steps.ChkDefsB
public import AppVariablesStatement

@[expose] public section

namespace RingCSP.Steps

open Finset RingCSPSpecSteps PaddedDescent.F Groundwork

private theorem S31_inj (n : ℕ) (F : FmlS) (hF : FmlOK n F) :
    Function.Injective fun i : Fin F.length => toCl n (F.get i) := by
  intro i j hij
  have h := hF.1
  rw [List.nodup_iff_injective_get] at h
  have : (F.map (toCl n)).get ⟨i, by simp⟩ = (F.map (toCl n)).get ⟨j, by simp⟩ := by
    simpa using hij
  have := h this
  ext; simpa using congrArg Fin.val this

private theorem S31_fml (n : ℕ) (F : FmlS) :
    fmlSet n F = Finset.univ.image fun i : Fin F.length => toCl n (F.get i) := by
  ext C
  simp only [fmlSet, List.mem_toFinset, List.mem_map, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨i, rfl⟩ := List.get_of_mem ha
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨_, List.get_mem _ _, rfl⟩

private theorem S31_viol (n : ℕ) (F : FmlS) (φ : Asg n) :
    violSet (fmlSet n F) φ = (violIdx n F φ).image fun i : Fin F.length => toCl n (F.get i) := by
  rw [violSet, S31_fml, Finset.filter_image]
  rfl

private theorem S31_chk (n : ℕ) (F : FmlS) (l : List ℕ) (hl : ∀ i ∈ l, i < F.length) :
    (((l.filterMap fun i => F[i]?).map (toCl n)).toFinset : Finset (Clause n)) =
      (VariableBound.Fld.setD F.length l).image fun i : Fin F.length => toCl n (F.get i) := by
  ext C
  simp only [List.mem_toFinset, List.mem_map, List.mem_filterMap, Finset.mem_image,
    VariableBound.Fld.setD, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, ⟨i, hi, ha⟩, rfl⟩
    have hlt := hl i hi
    refine ⟨⟨i, hlt⟩, hi, ?_⟩
    rw [List.getElem?_eq_getElem hlt] at ha
    cases ha
    rfl
  · rintro ⟨i, hi, rfl⟩
    exact ⟨F.get i, ⟨i.val, hi, by simp⟩, rfl⟩

theorem sfull_eq_xsum (n nb : ℕ) (F : FmlS) (hF : FmlOK n F) (L : List (List ℕ))
    (hL : ∀ l ∈ L, ∀ i ∈ l, i < F.length) :
    Sfull (fmlSet n F) (chkOf n F L) (fun φ => psi1 (fmlSet n F) nb φ) =
      AppVariables.Xsum (violIdx n F) nb (VariableBound.chksD F.length L) := by
  have hinj := S31_inj n F hF
  unfold Sfull AppVariables.Xsum
  refine Finset.sum_congr rfl fun φ _ => ?_
  simp only [psi1]
  rw [S31_viol, Finset.card_image_of_injective _ hinj]
  congr 1
  unfold AppVariables.allEven VariableBound.chksD
  rw [List.map_map]
  rw [← Fin.prod_univ_fun_getElem]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [Function.comp, ParityChecks.ev]
  rw [chkOf, List.get_eq_getElem, S31_chk n F _ (hL _ (List.getElem_mem _)),
    ← Finset.image_inter _ _ hinj, Finset.card_image_of_injective _ hinj]

end RingCSP.Steps
