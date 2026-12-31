import PaperII.Proofs.Enc7BijRecv

/-! `enc:bijection-fixed`: the primary fields of a fixed term, and the primary fields of a term
determined by the fixed term they give. -/

namespace PaperII.Batch7.Proofs.Bij

open PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6 PaperII.Batch7 PaperII.Batch7.PF
open PaperII.Batch7.Proofs PaperII.Batch7.Proofs.TreePart

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ}

/-- The fixed data `(𝔣, T, c)` (codes as a total function, `none` on `T`). -/
abbrev FD (x : RedInput) (C : ℕ) :=
  Fields x C × Finset (Fin (M1 x)) × (Fin (M1 x) → Option (CodeT x))

/-- The codes match `T`: `c_e` is given exactly for the edges outside `T`. -/
def Match (T : Finset (Fin (M1 x))) (cf : Fin (M1 x) → Option (CodeT x)) : Prop :=
  ∀ e, e ∈ T ↔ cf e = none

/-- The fields of an item or dummy edge `e` for fixed data. -/
def einfoOf (𝔣 : Fields x C) (T : Finset (Fin (M1 x))) (cf : Fin (M1 x) → Option (CodeT x))
    (e : Fin (M1 x)) : EInfo x C :=
  if h : IsItemE x e then
    ⟨𝔣.j (itemOf x e h), 𝔣.b (itemOf x e h), decide (e ∈ T), if e ∈ T then none else cf e⟩
  else ⟨⟨0, D_pos⟩, false, decide (e ∈ T), if e ∈ T then none else cf e⟩

/-- The primary fields of fixed data at a vertex. -/
def primOf (a : FD x C) (y : Fin (nV x)) : Prim x C :=
  ⟨match desEdge x y with
    | some e => einfoOf a.1 a.2.1 a.2.2 e
    | none => EInfo.dflt x C,
   if h : (y : ℕ) < n x then a.1.bdm ⟨y, h⟩ else none,
   if h : (y : ℕ) < n x then a.1.bdp ⟨y, h⟩ else none⟩

/-- The fixed data of primary fields (codes reset to `none` on `T`). -/
def fdOf (pr : Fin (nV x) → Prim x C) : FD x C :=
  ((primData pr).1, (primData pr).2.1,
    fun e => if e ∈ (primData pr).2.1 then none else (primData pr).2.2 e)

lemma itemE_item (i : Fin (nI x)) : IsItemE x (itemE i) := by
  unfold IsItemE itemE; simp; have := i.2; omega

lemma itemOf_itemE (i : Fin (nI x)) (h : IsItemE x (itemE i)) : itemOf x (itemE i) h = i := by
  ext; simp [itemOf, itemE]

lemma einfoOf_itemE (𝔣 : Fields x C) (T : Finset (Fin (M1 x))) (cf : Fin (M1 x) → Option (CodeT x))
    (i : Fin (nI x)) : einfoOf 𝔣 T cf (itemE i) =
      ⟨𝔣.j i, 𝔣.b i, decide (itemE i ∈ T), if itemE i ∈ T then none else cf (itemE i)⟩ := by
  unfold einfoOf; rw [dif_pos (itemE_item i), itemOf_itemE]

lemma desEdge_port (i : Fin (nI x)) : desEdge x (port x i false) = some (itemE i) := by
  rw [← (ends_itemE i).1]; exact desEdge_ends _ (itemE_not_copy i)

lemma itemE_itemOf (e : Fin (M1 x)) (h : IsItemE x e) : itemE (itemOf x e h) = e := by
  ext; simp [itemOf, itemE]; have := h.1; omega

lemma ends_fst_item (e : Fin (M1 x)) (h : IsItemE x e) : (ends x e).1 = port x (itemOf x e h) false := by
  conv_lhs => rw [← itemE_itemOf e h]
  exact (ends_itemE _).1

lemma anchor_val (v : Fin (n x)) : ((anchor x v : Fin (nV x)) : ℕ) = v := rfl

lemma noncopy_of_desEdge {y : Fin (nV x)} {e : Fin (M1 x)} (h : desEdge x y = some e) :
    ¬ IsCopy x e := (desEdge_eq_some.1 h).1

lemma primShape_primOf {a : FD x C} (hm : Match a.2.1 a.2.2) (y : Fin (nV x)) :
    PrimShape y (primOf a y) := by
  refine ⟨?_, fun hy => ?_⟩
  · unfold primOf
    cases hd : desEdge x y with
    | none => rfl
    | some e =>
      simp only
      refine ⟨?_, fun hi => ?_⟩
      · unfold einfoOf
        by_cases hT : e ∈ a.2.1
        · split_ifs <;> simp [hT]
        · have : (a.2.2 e).isSome = true := by
            rw [Option.isSome_iff_ne_none]; exact fun h => hT ((hm e).2 h)
          split_ifs <;> simp [hT, this]
      · unfold einfoOf; rw [dif_neg hi]; exact ⟨rfl, rfl⟩
  · simp only [primOf]; rw [dif_neg (by omega), dif_neg (by omega)]; exact ⟨rfl, rfl⟩

lemma own_primOf_ends {a : FD x C} (e : Fin (M1 x)) (h : ¬ IsCopy x e) :
    (primOf a (ends x e).1).own = einfoOf a.1 a.2.1 a.2.2 e := by
  simp only [primOf]; rw [desEdge_ends e h]

lemma primData_primOf {a : FD x C} (hT : a.2.1 ∈ STC x) (hm : Match a.2.1 a.2.2) :
    fdOf (primOf a) = a ∧ ∀ e ∉ a.2.1, (primData (primOf a)).2.2 e = if e ∈ a.2.1 then none else a.2.2 e := by
  obtain ⟨𝔣, T, cf⟩ := a
  have hcopy : ∀ e, IsCopy x e → e ∈ T := fun e he => by
    have := (Finset.mem_filter.1 hT).2.1
    exact this (Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩)
  have hT' : (primData (primOf (𝔣, T, cf))).2.1 = T := by
    ext e
    simp only [primData, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hc : IsCopy x e
    · simp [hc, hcopy e hc]
    · rw [own_primOf_ends e hc]
      unfold einfoOf
      split_ifs <;> simp [hc]
  have hF : (primData (primOf (𝔣, T, cf))).1 = 𝔣 := by
    simp only [primData, primOf]
    cases 𝔣 with
    | mk j b bdm bdp =>
      congr 1
      · funext i; rw [desEdge_port]
        show (einfoOf _ T cf (itemE i)).j = _
        rw [einfoOf_itemE]
      · funext i; rw [desEdge_port]
        show (einfoOf _ T cf (itemE i)).b = _
        rw [einfoOf_itemE]
      · funext v; rw [dif_pos (show ((anchor x v : Fin _) : ℕ) < n x from v.2)]; rfl
      · funext v; rw [dif_pos (show ((anchor x v : Fin _) : ℕ) < n x from v.2)]; rfl
  have hcode : ∀ e ∉ T, (primData (primOf (𝔣, T, cf))).2.2 e = if e ∈ T then none else cf e := by
    intro e he
    have hc : ¬ IsCopy x e := fun hc => he (hcopy e hc)
    simp only [primData]
    rw [own_primOf_ends e hc]
    unfold einfoOf
    split_ifs <;> rfl
  refine ⟨?_, hcode⟩
  unfold fdOf
  rw [hF, hT']
  congr 1
  congr 1
  funext e
  by_cases he : e ∈ T
  · rw [if_pos he]; exact ((hm e).1 he).symm
  · rw [if_neg he, hcode e he, if_neg he]

/-- Primary fields of the format of their vertices are determined by the fixed data they give. -/
lemma primOf_fdOf {pr : Fin (nV x) → Prim x C} (hP : ∀ v, PrimShape v (pr v)) :
    primOf (fdOf pr) = pr := by
  funext y
  have hy := hP y
  obtain ⟨h1, h2⟩ := hy
  have hown : (primOf (fdOf pr) y).own = (pr y).own := by
    simp only [primOf]
    cases hd : desEdge x y with
    | none => rw [hd] at h1; exact h1.symm
    | some e =>
      rw [hd] at h1
      simp only
      have hc := noncopy_of_desEdge hd
      have hy1 : (ends x e).1 = y := (desEdge_eq_some.1 hd).2
      obtain ⟨hw1, hw2⟩ := h1
      have hmb : decide (e ∈ (fdOf pr).2.1) = (pr y).own.mb := by
        simp only [fdOf, primData, Finset.mem_filter, Finset.mem_univ, true_and, hc, false_or, hy1]
        simp
      have hT : e ∈ (fdOf pr).2.1 ↔ (pr y).own.mb = true := by rw [← hmb]; simp
      have hcd2 : (primData pr).2.2 e = (pr y).own.code := by simp only [primData]; rw [hy1]
      refine einfo_ext ?_ ?_ ?_ ?_
      · unfold einfoOf
        by_cases hi : IsItemE x e
        · rw [dif_pos hi]; simp only [fdOf, primData]; rw [← ends_fst_item e hi, hy1]
        · rw [dif_neg hi]; exact Fin.ext (hw2 hi).1.symm
      · unfold einfoOf
        by_cases hi : IsItemE x e
        · rw [dif_pos hi]; simp only [fdOf, primData]; rw [← ends_fst_item e hi, hy1]
        · rw [dif_neg hi]; exact (hw2 hi).2.symm
      · unfold einfoOf
        by_cases hi : IsItemE x e
        · rw [dif_pos hi]; exact hmb
        · rw [dif_neg hi]; exact hmb
      · have hcode : (einfoOf (fdOf pr).1 (fdOf pr).2.1 (fdOf pr).2.2 e).code =
            if e ∈ (fdOf pr).2.1 then none else (fdOf pr).2.2 e := by
          unfold einfoOf; split_ifs <;> rfl
        rw [hcode]
        by_cases he : e ∈ (fdOf pr).2.1
        · rw [if_pos he]
          have hmb' := hT.1 he
          cases hh : (pr y).own.code with
          | none => rfl
          | some _ => have := hw1.1 (by simp [hh]); rw [hmb'] at this; simp at this
        · rw [if_neg he]
          simp only [fdOf] at he ⊢
          rw [if_neg he, hcd2]
  have hbd : (primOf (fdOf pr) y).bdm = (pr y).bdm ∧ (primOf (fdOf pr) y).bdp = (pr y).bdp := by
    simp only [primOf]
    by_cases hn : (y : ℕ) < n x
    · rw [dif_pos hn, dif_pos hn]
      simp only [fdOf, primData]
      have : anchor x ⟨y, hn⟩ = y := Fin.ext rfl
      rw [this]; exact ⟨rfl, rfl⟩
    · rw [dif_neg hn, dif_neg hn]
      obtain ⟨a, b⟩ := h2 (by omega)
      exact ⟨a.symm, b.symm⟩
  cases hq : primOf (fdOf pr) y
  cases hp : pr y
  rw [hq, hp] at hown hbd
  simp only at hown hbd
  rw [hown, hbd.1, hbd.2]

end

end PaperII.Batch7.Proofs.Bij
