module

public import RingCSP.Sparse2.TPDefs
public import RingCSP.Cont.PMPrep
public import RingCSP.Cont.IODecode

@[expose] public section

namespace RingCSP.Sparse2

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecSpace2 RingCSPSpecCont RingCSPSpecSparsify RingCSPSpecSparsify2 RingCSP.ContSp RingCSP.WFree RingCSP.Cont RingCSP.Cont.Pack

/-- Elements of a compressed set are below `freshL`. -/
theorem TPrep_mem_flat (S : List (List ℕ)) (i x : ℕ) (hx : x ∈ S.getD i []) : x < freshL S := by
  have h1 : x ∈ S.flatten := by
    rcases getD_mem_or S i with h | h
    · exact List.mem_flatten.mpr ⟨_, h, hx⟩
    · rw [h] at hx; simp at hx
  have h2 := le_foldr_max h1
  unfold freshL
  omega

/-- Membership in a padded set: an old element, or a fresh one of index `i`. -/
theorem TPrep_mem_padL (d : ℕ) (S : List (List ℕ)) (i x : ℕ) (hx : x ∈ padL d S i) :
    x ∈ S.getD i [] ∨ ∃ t, t < d ∧ freshL S + d * i + t = x := by
  unfold padL at hx
  rw [List.mem_append, List.mem_map] at hx
  rcases hx with h | ⟨t, ht, hxt⟩
  · exact Or.inl h
  · rw [List.mem_range] at ht
    exact Or.inr ⟨t, by omega, hxt⟩

theorem TPrep_pad_len (d : ℕ) (S : List (List ℕ)) (i : ℕ) (hlen : (S.getD i []).length ≤ d) :
    (padL d S i).length = d := by
  unfold padL
  rw [List.length_append, List.length_map, List.length_range]
  omega

theorem TPrep_pad_lt (d : ℕ) (S : List (List ℕ)) (i : ℕ) (hi : i < S.length) (x : ℕ)
    (hx : x ∈ padL d S i) : x < pbound d S := by
  unfold pbound
  rcases TPrep_mem_padL d S i x hx with h | ⟨t, ht, hxt⟩
  · have := TPrep_mem_flat S i x h
    omega
  · have h1 : d * (i + 1) ≤ d * S.length := Nat.mul_le_mul_left d (by omega)
    have h2 : d * (i + 1) = d * i + d := by ring
    omega

theorem TPrep_pad_inj (d i j t t' F : ℕ) (ht : t < d) (ht' : t' < d)
    (h : F + d * i + t = F + d * j + t') : i = j := by
  rcases lt_trichotomy i j with hlt | heq | hgt
  · have h1 : d * (i + 1) ≤ d * j := Nat.mul_le_mul_left d (by omega)
    have h2 : d * (i + 1) = d * i + d := by ring
    omega
  · exact heq
  · have h1 : d * (j + 1) ≤ d * i := Nat.mul_le_mul_left d (by omega)
    have h2 : d * (j + 1) = d * j + d := by ring
    omega

/-- Padding keeps the disjointness relations of the compressed sets, and the pads are private. -/
theorem TPrep_pad_disj (d : ℕ) (S : List (List ℕ)) (i j : ℕ) (hij : i ≠ j) :
    Disjoint (padL d S i).toFinset (padL d S j).toFinset ↔
      Disjoint (S.getD i []).toFinset (S.getD j []).toFinset := by
  rw [Finset.disjoint_left, Finset.disjoint_left]
  constructor
  · intro h a ha hb
    apply h
    · exact List.mem_toFinset.mpr (by unfold padL; exact List.mem_append_left _ (List.mem_toFinset.mp ha))
    · exact List.mem_toFinset.mpr (by unfold padL; exact List.mem_append_left _ (List.mem_toFinset.mp hb))
  · intro h a ha hb
    rcases TPrep_mem_padL d S i a (List.mem_toFinset.mp ha) with ha' | ⟨t, ht, hat⟩ <;>
      rcases TPrep_mem_padL d S j a (List.mem_toFinset.mp hb) with hb' | ⟨t', ht', hbt⟩
    · exact h (List.mem_toFinset.mpr ha') (List.mem_toFinset.mpr hb')
    · have := TPrep_mem_flat S i a ha'
      omega
    · have := TPrep_mem_flat S j a hb'
      omega
    · exact hij (TPrep_pad_inj d i j t t' (freshL S) ht ht' (hat.trans hbt.symm))

/-- Adding `1` to every element keeps disjointness. -/
theorem TPrep_map_disj (X Y : List ℕ) :
    Disjoint (X.map (· + 1)).toFinset (Y.map (· + 1)).toFinset ↔
      Disjoint X.toFinset Y.toFinset := by
  rw [Finset.disjoint_left, Finset.disjoint_left]
  constructor
  · intro h a ha hb
    exact h (List.mem_toFinset.mpr (List.mem_map.mpr ⟨a, List.mem_toFinset.mp ha, rfl⟩))
      (List.mem_toFinset.mpr (List.mem_map.mpr ⟨a, List.mem_toFinset.mp hb, rfl⟩))
  · intro h a ha hb
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
    obtain ⟨y, hy, hxy⟩ := List.mem_map.mp (List.mem_toFinset.mp hb)
    have hxy' : x = y := by omega
    subst hxy'
    exact h (List.mem_toFinset.mpr hx) (List.mem_toFinset.mpr hy)

/-- Two indices of a packing with `k ≥ 2`. -/
theorem TPrep_pair (I : PackInst) (hk : 2 ≤ I.k) (i j : ℕ) (hij : i ≠ j) :
    I.IsPacking {i, j} ↔ (i < I.m ∧ j < I.m) ∧ Disjoint (I.setOf i) (I.setOf j) := by
  unfold PackInst.IsPacking
  rw [Finset.card_pair hij]
  constructor
  · rintro ⟨hm, _, hd⟩
    refine ⟨⟨hm i (by simp), hm j (by simp)⟩, ?_⟩
    exact hd (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
      (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) hij
  · rintro ⟨⟨hi, hj⟩, hd⟩
    refine ⟨?_, by omega, ?_⟩
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    · intro x hx y hy hxy
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      all_goals first | exact absurd rfl hxy | exact hd | exact hd.symm

/-- Compression keeps the disjointness of two sets. -/
theorem TPrep_comp_disj (t : SCT) (i j : ℕ) (hij : i ≠ j) (hi : i < t.2.2.1.length)
    (hj : j < t.2.2.1.length) :
    Disjoint ((toPack t).setOf i) ((toPack t).setOf j) ↔
      Disjoint ((compressSets t.2.2.1).getD i []).toFinset
        ((compressSets t.2.2.1).getD j []).toFinset := by
  have h2 := pkPrep_isPacking (2, t.2.1, t.2.2.1, t.2.2.2) {i, j}
  have hk1 : 2 ≤ (toPack (pkPrep (2, t.2.1, t.2.2.1, t.2.2.2))).k := le_refl 2
  have hk2 : 2 ≤ (toPack (2, t.2.1, t.2.2.1, t.2.2.2)).k := le_refl 2
  rw [TPrep_pair (toPack (pkPrep (2, t.2.1, t.2.2.1, t.2.2.2))) hk1 i j hij,
    TPrep_pair (toPack (2, t.2.1, t.2.2.1, t.2.2.2)) hk2 i j hij] at h2
  have hm' := pkPrep_m (2, t.2.1, t.2.2.1, t.2.2.2)
  have hi' : i < (toPack (pkPrep (2, t.2.1, t.2.2.1, t.2.2.2))).m := by rw [hm']; exact hi
  have hj' : j < (toPack (pkPrep (2, t.2.1, t.2.2.1, t.2.2.2))).m := by rw [hm']; exact hj
  constructor
  · intro hd
    exact (h2.mpr ⟨⟨hi, hj⟩, hd⟩).2
  · intro hd
    exact (h2.mp ⟨⟨hi', hj'⟩, hd⟩).2

/-- The sets of the prepared instance have `d` elements, the same as the padded compressed sets. -/
theorem TPrep_spec (d : ℕ) (hd : 1 ≤ d) (t : SCT) (hWF : (toPack t).WellFormed)
    (hcard : ∀ i < (toPack t).m, ((toPack t).setOf i).card ≤ d) :
    PIOK (tpInst d t) d ∧ (toSP (tpInst d t)).WellFormed d ∧
      (∀ A ∈ piSets (tpInst d t), A.length = d) ∧
      (piSets (tpInst d t)).length = (toPack t).m ∧ piWt (tpInst d t) = t.2.2.2 ∧
      piW (tpInst d t) = t.2.1 ∧
      (∀ P : Finset ℕ, (toPack t).IsPacking P ↔
        (toSP (tpInst d t)).IsPackIn (Finset.Icc 1 (piN (tpInst d t))) P ∧ P.card ≤ t.1) ∧
      ∀ P : Finset ℕ, (toPack t).weight P = (toSP (tpInst d t)).weight P := by
  obtain ⟨hwl, hwW⟩ := hWF
  have hSm : (compressSets t.2.2.1).length = t.2.2.1.length := by
    simp [compressSets]
  have hsort : ∀ A ∈ compressSets t.2.2.1, A.Pairwise (· < ·) := fun A hA => pkPrep_sorted t A hA
  have hSlen : ∀ i < (compressSets t.2.2.1).length,
      ((compressSets t.2.2.1).getD i []).length ≤ d := by
    intro i hi
    have hi' : i < (toPack t).m := by
      show i < t.2.2.1.length
      rw [← hSm]; exact hi
    have h3 : ((compressSets t.2.2.1).getD i []).length = ((toPack t).setOf i).card :=
      pkPrep_length t i
    rw [h3]; exact hcard i hi'
  have hPS : piSets (tpInst d t) =
      (psetsL d (compressSets t.2.2.1)).map (fun A => A.map (· + 1)) := rfl
  have hlenP : (psetsL d (compressSets t.2.2.1)).length = t.2.2.1.length := by
    simp [psetsL, hSm]
  have hsetsLen : (piSets (tpInst d t)).length = (toPack t).m := by
    rw [hPS, List.length_map, hlenP]; rfl
  have hPiWl : (piWt (tpInst d t)).length = (piSets (tpInst d t)).length := by
    rw [hsetsLen]; exact hwl
  have hgetD : ∀ i < (compressSets t.2.2.1).length,
      (piSets (tpInst d t)).getD i [] = (padL d (compressSets t.2.2.1) i).map (· + 1) := by
    intro i hi
    rw [hPS]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, psetsL, List.getElem?_range hi]
    simp
  have hmemSets : ∀ A ∈ piSets (tpInst d t), ∃ i < (compressSets t.2.2.1).length,
      A = (padL d (compressSets t.2.2.1) i).map (· + 1) := by
    intro A hA
    rw [hPS, List.mem_map] at hA
    obtain ⟨B, hB, rfl⟩ := hA
    have hB' : B ∈ (List.range (compressSets t.2.2.1).length).map
        (padL d (compressSets t.2.2.1)) := hB
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hB'
    exact ⟨i, List.mem_range.mp hi, rfl⟩
  have hset : ∀ A ∈ piSets (tpInst d t), A ≠ [] ∧ A.toFinset.card ≤ d ∧
      ∀ v ∈ A, 1 ≤ v ∧ v ≤ piN (tpInst d t) := by
    intro A hA
    obtain ⟨i, hi, rfl⟩ := hmemSets A hA
    refine ⟨?_, ?_, ?_⟩
    · apply List.ne_nil_of_length_pos
      rw [List.length_map, TPrep_pad_len d _ i (hSlen i hi)]
      omega
    · refine (List.toFinset_card_le _).trans ?_
      simp [TPrep_pad_len d _ i (hSlen i hi)]
    · intro v hv
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
      have hlt := TPrep_pad_lt d (compressSets t.2.2.1) i hi x hx
      show 1 ≤ x + 1 ∧ x + 1 ≤ pbound d (compressSets t.2.2.1)
      exact ⟨by omega, by omega⟩
  have hlenA : ∀ A ∈ piSets (tpInst d t), A.length = d := by
    intro A hA
    obtain ⟨i, hi, rfl⟩ := hmemSets A hA
    rw [List.length_map, TPrep_pad_len d _ i (hSlen i hi)]
  have hsetOf : ∀ i < (compressSets t.2.2.1).length,
      (toSP (tpInst d t)).setOf i = ((padL d (compressSets t.2.2.1) i).map (· + 1)).toFinset := by
    intro i hi
    show ((piSets (tpInst d t)).getD i []).toFinset = _
    rw [hgetD i hi]
  have hsetOfMem : ∀ i < t.2.2.1.length, ∀ x ∈ (toSP (tpInst d t)).setOf i,
      x ≤ piN (tpInst d t) ∧ 1 ≤ x := by
    intro i hi x hx
    have hi' : i < (compressSets t.2.2.1).length := by rw [hSm]; exact hi
    rw [hsetOf i hi', List.mem_toFinset, List.mem_map] at hx
    obtain ⟨v, hv, rfl⟩ := hx
    have hlt := TPrep_pad_lt d (compressSets t.2.2.1) i hi' v hv
    show v + 1 ≤ pbound d (compressSets t.2.2.1) ∧ 1 ≤ v + 1
    exact ⟨by omega, by omega⟩
  have hdisj : ∀ a b, a < t.2.2.1.length → b < t.2.2.1.length → a ≠ b →
      (Disjoint ((toPack t).setOf a) ((toPack t).setOf b) ↔
        Disjoint ((toSP (tpInst d t)).setOf a) ((toSP (tpInst d t)).setOf b)) := by
    intro a b ha hb hab
    have ha' : a < (compressSets t.2.2.1).length := by rw [hSm]; exact ha
    have hb' : b < (compressSets t.2.2.1).length := by rw [hSm]; exact hb
    rw [hsetOf a ha', hsetOf b hb', TPrep_map_disj, TPrep_pad_disj d _ a b hab]
    exact TPrep_comp_disj t a b hab ha hb
  refine ⟨⟨hPiWl, hset⟩, ⟨hPiWl, fun w hw => hwW w hw, hset⟩, hlenA, hsetsLen, rfl, rfl, ?_,
    fun P => rfl⟩
  intro P
  constructor
  · rintro ⟨hPm, hPk, hPd⟩
    refine ⟨⟨fun i hi => ⟨?_, ?_⟩, ?_⟩, hPk⟩
    · show i < (piSets (tpInst d t)).length
      rw [hsetsLen]; exact hPm i hi
    · intro x hx
      rw [Finset.mem_Icc]
      exact ⟨(hsetOfMem i (hPm i hi) x (Finset.mem_coe.mpr hx)).2,
        (hsetOfMem i (hPm i hi) x (Finset.mem_coe.mpr hx)).1⟩
    · intro a ha b hb hab
      exact (hdisj a b (hPm a (Finset.mem_coe.mp ha)) (hPm b (Finset.mem_coe.mp hb)) hab).mp
        (hPd ha hb hab)
  · rintro ⟨⟨hF, hFd⟩, hPk⟩
    have hlt : ∀ i ∈ P, i < (toPack t).m := by
      intro i hi
      have h : i < (piSets (tpInst d t)).length := (hF i hi).1
      rw [hsetsLen] at h
      exact h
    refine ⟨hlt, hPk, ?_⟩
    intro a ha b hb hab
    exact (hdisj a b (hlt a (Finset.mem_coe.mp ha)) (hlt b (Finset.mem_coe.mp hb)) hab).mpr
      (hFd ha hb hab)

theorem TPrep_dec (d : ℕ) (I : PackInst) : tpPackIn d (encNats I.nats) = (I.k, tpInst d (packT I)) := by
  have h := decPack_enc I
  unfold tpPackIn
  generalize decSC (encNats I.nats) = x at h ⊢
  subst h
  rfl

end RingCSP.Sparse2
