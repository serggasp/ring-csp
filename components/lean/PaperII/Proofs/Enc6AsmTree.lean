/-
Decomposition trees (Paper II, Appendix A, paragraph *Assembly*), for `enc:assembly-fixed`:
nodes at one depth are disjoint, ancestors, unique depths, leaves, hosts of internal nodes,
masses of internal nodes, the decomposition tree of a node, frontiers.
Does not depend on `TandonHyp`.
-/
import PaperII.Proofs.Enc6ExpoBase

namespace PaperII.Batch6.AsmTree

open PaperII.Batch6 Expo Asm CentroidsProof ExpoBase

open Classical

variable {n : ℕ} {F : Frame n} {T : SimpleGraph (Fin n)}

/-! ### Basic facts -/

lemma dec_sub {S Y : Finset (Fin n)} {d : ℕ} (h : DecNode F T S Y d) : Y ⊆ S := by
  induction h with
  | root => exact subset_rfl
  | leaf _ _ hc ih => exact (Finset.singleton_subset_iff.mpr (lc_mem F T hc)).trans ih
  | sub _ _ _ _ ih => exact (child_sub T).trans ih

lemma dec_subtree {S Y : Finset (Fin n)} {d : ℕ} (hS : IsSubtree T S) (h : DecNode F T S Y d) :
    IsSubtree T Y := by
  induction h with
  | root => exact hS
  | leaf _ _ _ _ => exact singleton_subtree T _
  | sub _ _ _ hy _ => exact comp_subtree T hy

lemma dec_nonempty {S Y : Finset (Fin n)} {d : ℕ} (hS : IsSubtree T S) (h : DecNode F T S Y d) :
    Y.Nonempty := (dec_subtree hS h).1

/-- Inversion at a positive depth. -/
lemma dec_inv {S Y : Finset (Fin n)} {d : ℕ} (h : DecNode F T S Y (d + 1)) :
    ∃ S' c, DecNode F T S S' d ∧ 2 ≤ S'.card ∧ IsLC F T S' c ∧
      (Y = {c} ∨ ∃ y ∈ S'.erase c, Y = comp T (S'.erase c) y) := by
  cases h with
  | leaf h1 h2 h3 => exact ⟨_, _, h1, h2, h3, Or.inl rfl⟩
  | sub h1 h2 h3 h4 => exact ⟨_, _, h1, h2, h3, Or.inr ⟨_, h4, rfl⟩⟩

lemma dec_zero {S Y : Finset (Fin n)} (h : DecNode F T S Y 0) : Y = S := by
  cases h; rfl

/-- A child is a proper subset of its parent. -/
lemma child_ssub' {S' Y : Finset (Fin n)} {c : Fin n} (h2 : 2 ≤ S'.card) (hc : IsLC F T S' c)
    (hY : Y = {c} ∨ ∃ y ∈ S'.erase c, Y = comp T (S'.erase c) y) : Y ⊂ S' := by
  rcases hY with rfl | ⟨y, _, rfl⟩
  · refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.singleton_subset_iff.mpr (lc_mem F T hc), ?_⟩
    intro he; rw [← he] at h2; simp at h2
  · exact child_ssub T (lc_mem F T hc)

/-- Nodes at one depth are equal or disjoint. -/
lemma dec_same_depth (hh : H0 F T) {S : Finset (Fin n)} :
    ∀ {d : ℕ} {Y Y' : Finset (Fin n)}, DecNode F T S Y d → DecNode F T S Y' d →
      (Y ∩ Y').Nonempty → Y = Y' := by
  intro d
  induction d with
  | zero => intro Y Y' h h' _; rw [dec_zero h, dec_zero h']
  | succ d ih =>
    intro Y Y' h h' hne
    obtain ⟨S1, c1, h1, _, hc1, hY⟩ := dec_inv h
    obtain ⟨S2, c2, h2, _, hc2, hY'⟩ := dec_inv h'
    obtain ⟨z, hz⟩ := hne
    have hz1 : z ∈ S1 := (child_ssub' (by assumption) hc1 hY).1 (Finset.mem_inter.mp hz).1
    have hz2 : z ∈ S2 := (child_ssub' (by assumption) hc2 hY').1 (Finset.mem_inter.mp hz).2
    have hS := ih h1 h2 ⟨z, Finset.mem_inter.mpr ⟨hz1, hz2⟩⟩
    subst hS
    have := lc_unique F T hc1 hc2; subst this
    obtain ⟨hzY, hzY'⟩ := Finset.mem_inter.mp hz
    rcases hY with rfl | ⟨y, _, rfl⟩ <;> rcases hY' with rfl | ⟨y', _, rfl⟩
    · rfl
    · rw [Finset.mem_singleton.mp hzY] at hzY'; exact absurd hzY' (not_mem_child T)
    · rw [Finset.mem_singleton.mp hzY'] at hzY; exact absurd hzY (not_mem_child T)
    · rw [← comp_eq_of_mem T _ hzY, comp_eq_of_mem T _ hzY']

/-- Ancestors at every smaller depth. -/
lemma dec_anc {S Y : Finset (Fin n)} {d' : ℕ} (h : DecNode F T S Y d') :
    ∀ d ≤ d', ∃ Z, DecNode F T S Z d ∧ Y ⊆ Z := by
  induction h with
  | root => intro d hd; rw [Nat.le_zero.mp hd]; exact ⟨S, DecNode.root, subset_rfl⟩
  | @leaf S' c d0 h1 h2 h3 ih =>
    intro d hd
    rcases Nat.lt_or_ge d (d0 + 1) with hlt | hge
    · obtain ⟨Z, hZ, hsub⟩ := ih d (by omega)
      exact ⟨Z, hZ, (Finset.singleton_subset_iff.mpr (lc_mem F T h3)).trans hsub⟩
    · rw [show d = d0 + 1 by omega]; exact ⟨_, DecNode.leaf h1 h2 h3, subset_rfl⟩
  | @sub S' c y d0 h1 h2 h3 h4 ih =>
    intro d hd
    rcases Nat.lt_or_ge d (d0 + 1) with hlt | hge
    · obtain ⟨Z, hZ, hsub⟩ := ih d (by omega)
      exact ⟨Z, hZ, (child_sub T).trans hsub⟩
    · rw [show d = d0 + 1 by omega]; exact ⟨_, DecNode.sub h1 h2 h3 h4, subset_rfl⟩

/-- A deeper node meeting a node lies in it. -/
lemma dec_nested (hh : H0 F T) {S Y Y' : Finset (Fin n)} {d d' : ℕ} (h : DecNode F T S Y d)
    (h' : DecNode F T S Y' d') (hd : d ≤ d') (hne : (Y ∩ Y').Nonempty) : Y' ⊆ Y := by
  obtain ⟨Z, hZ, hsub⟩ := dec_anc h' d hd
  obtain ⟨z, hz⟩ := hne
  have := dec_same_depth hh hZ h ⟨z, Finset.mem_inter.mpr ⟨hsub (Finset.mem_inter.mp hz).2,
    (Finset.mem_inter.mp hz).1⟩⟩
  rw [← this]; exact hsub

/-- A node lies at one depth. -/
lemma dec_depth_unique (hh : H0 F T) {S Y : Finset (Fin n)} (hS : IsSubtree T S) {d d' : ℕ}
    (h : DecNode F T S Y d) (h' : DecNode F T S Y d') : d = d' := by
  have key : ∀ {d d'}, DecNode F T S Y d → DecNode F T S Y d' → d < d' → False := by
    intro d d' h h' hlt
    obtain ⟨Z, hZ, hsub⟩ := dec_anc h' (d + 1) hlt
    obtain ⟨W, c, hW, h2, hc, hZW⟩ := dec_inv hZ
    have hss := child_ssub' h2 hc hZW
    obtain ⟨y, hy⟩ := dec_nonempty hS h
    have := dec_same_depth hh hW h ⟨y, Finset.mem_inter.mpr ⟨hss.1 (hsub hy), hy⟩⟩
    subst this
    exact (Finset.ssubset_iff_subset_ne.mp (Finset.ssubset_of_subset_of_ssubset hsub hss)).2 rfl
  rcases lt_trichotomy d d' with hlt | heq | hgt
  · exact (key h h' hlt).elim
  · exact heq
  · exact (key h' h hgt).elim

/-- Every vertex is a leaf. -/
lemma dec_leaf (hh : H0 F T) {S : Finset (Fin n)} (hS : IsSubtree T S) {v : Fin n} (hv : v ∈ S) :
    ∃ d, DecNode F T S {v} d := by
  let C := (Finset.univ : Finset (Finset (Fin n))).filter fun Y => (∃ d, DecNode F T S Y d) ∧ v ∈ Y
  have hne : C.Nonempty := ⟨S, by simp [C, hv]; exact ⟨0, DecNode.root⟩⟩
  obtain ⟨Y, hY, hmin⟩ := C.exists_min_image Finset.card hne
  simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hY hmin
  obtain ⟨⟨d, hd⟩, hvY⟩ := hY
  by_cases h1 : Y.card ≤ 1
  · have : Y = {v} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hvY, fun x hx =>
      Finset.card_le_one.mp h1 x hx v hvY⟩
    exact ⟨d, this ▸ hd⟩
  push Not at h1
  obtain ⟨c, hc⟩ := lc_exists F T hh (dec_subtree hS hd)
  by_cases hvc : v = c
  · subst hvc; exact ⟨d + 1, DecNode.leaf hd h1 hc⟩
  · have hv' : v ∈ Y.erase c := Finset.mem_erase.mpr ⟨hvc, hvY⟩
    have := hmin _ ⟨⟨d + 1, DecNode.sub hd h1 hc hv'⟩, self_mem_comp T _ hv'⟩
    have := Finset.card_lt_card (child_ssub T (y := v) (lc_mem F T hc))
    omega

/-- A node with a node strictly below it is internal. -/
lemma dec_internal_of_desc (hh : H0 F T) {S Y Y' : Finset (Fin n)} (hS : IsSubtree T S) {d d' : ℕ}
    (h : DecNode F T S Y d) (h' : DecNode F T S Y' d') (hlt : d < d') (hsub : Y' ⊆ Y) :
    2 ≤ Y.card := by
  by_contra hc
  push Not at hc
  obtain ⟨y, hy⟩ := dec_nonempty hS h'
  have hY1 : Y = {y} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hsub hy, fun x hx =>
    Finset.card_le_one.mp (by omega) x hx y (hsub hy)⟩
  have hY' : Y' = Y := by
    rw [hY1]; exact Finset.eq_singleton_iff_unique_mem.mpr ⟨hy, fun x hx => by
      have := hsub hx; rw [hY1] at this; exact Finset.mem_singleton.mp this⟩
  rw [hY'] at h'
  have := dec_depth_unique hh hS h h'; omega

/-- A vertex hosts at most one internal node. -/
lemma dec_host_unique (hh : H0 F T) {S Y Y' : Finset (Fin n)} (hS : IsSubtree T S) {d d' : ℕ}
    {v : Fin n} (h : DecNode F T S Y d) (h' : DecNode F T S Y' d') (h2 : 2 ≤ Y.card)
    (h2' : 2 ≤ Y'.card) (hv : IsLC F T Y v) (hv' : IsLC F T Y' v) : Y = Y' := by
  have key : ∀ {Y Y' : Finset (Fin n)} {d d' : ℕ}, DecNode F T S Y d → DecNode F T S Y' d' →
      2 ≤ Y'.card → IsLC F T Y v → IsLC F T Y' v → d < d' → False := by
    intro Y Y' d d' h h' h2' hv hv' hlt
    have hvY' := lc_mem F T hv'
    obtain ⟨Z, hZ, hsub⟩ := dec_anc h' (d + 1) hlt
    obtain ⟨W, c, hW, _, hc, hZW⟩ := dec_inv hZ
    have hWY := dec_same_depth hh hW h ⟨v, Finset.mem_inter.mpr
      ⟨(child_ssub' (by assumption) hc hZW).1 (hsub hvY'), lc_mem F T hv⟩⟩
    subst hWY
    have := lc_unique F T hc hv; subst this
    rcases hZW with rfl | ⟨y, _, rfl⟩
    · have : Y' ⊆ {c} := hsub
      have := Finset.card_le_card this; simp at this; omega
    · exact not_mem_child T (hsub hvY')
  rcases lt_trichotomy d d' with hlt | heq | hgt
  · exact (key h h' h2' hv hv' hlt).elim
  · subst heq; exact dec_same_depth hh h h' ⟨v, Finset.mem_inter.mpr ⟨lc_mem F T hv, lc_mem F T hv'⟩⟩
  · exact (key h' h h2 hv' hv hgt).elim

/-! ### Masses -/

lemma massOf_ge_card (hh : H0 F T) (Y : Finset (Fin n)) : Y.card ≤ F.massOf Y := by
  unfold Frame.massOf
  have := Finset.card_nsmul_le_sum Y F.mass 1 fun v _ => hh.pos v
  simpa using this

/-- An internal node at depth `d` has at most `2^{-d}` of the mass. -/
lemma dec_mass {S Y : Finset (Fin n)} {d : ℕ} (h : DecNode F T S Y d) (h2 : 2 ≤ Y.card) :
    2 ^ d * F.massOf Y ≤ F.massOf S := by
  induction h with
  | root => simp
  | leaf _ _ _ _ => simp at h2
  | @sub S' c y d0 h1 h2' h3 h4 ih =>
    have := lc_half F T h3 h4
    have := ih h2'
    rw [pow_succ]
    calc 2 ^ d0 * 2 * F.massOf (comp T (S'.erase c) y) =
        2 ^ d0 * (2 * F.massOf (comp T (S'.erase c) y)) := by ring
      _ ≤ 2 ^ d0 * F.massOf S' := Nat.mul_le_mul_left _ (by assumption)
      _ ≤ F.massOf S := by assumption

/-! ### The decomposition tree of a node -/

lemma dec_lift {S Y Y' : Finset (Fin n)} {d e : ℕ} (h : DecNode F T S Y d)
    (h' : DecNode F T Y Y' e) : DecNode F T S Y' (d + e) := by
  induction h' with
  | root => exact h
  | leaf _ h2 h3 ih => exact DecNode.leaf ih h2 h3
  | sub _ h2 h3 h4 ih => exact DecNode.sub ih h2 h3 h4

lemma dec_lower (hh : H0 F T) {S Y : Finset (Fin n)} (hS : IsSubtree T S) {d : ℕ}
    (h : DecNode F T S Y d) : ∀ (e : ℕ) {Y' : Finset (Fin n)}, DecNode F T S Y' (d + e) → Y' ⊆ Y →
      DecNode F T Y Y' e := by
  intro e
  induction e with
  | zero =>
    intro Y' h' hsub
    obtain ⟨y, hy⟩ := dec_nonempty hS h'
    have := dec_same_depth hh h' h ⟨y, Finset.mem_inter.mpr ⟨hy, hsub hy⟩⟩
    subst this; exact DecNode.root
  | succ e ih =>
    intro Y' h' hsub
    obtain ⟨Z, c, hZ, h2, hc, hY'⟩ := dec_inv (show DecNode F T S Y' (d + e + 1) from h')
    have hss := child_ssub' h2 hc hY'
    obtain ⟨y, hy⟩ := dec_nonempty hS h'
    have hZY : Z ⊆ Y := dec_nested hh h hZ (by omega)
      ⟨y, Finset.mem_inter.mpr ⟨hsub hy, hss.1 hy⟩⟩
    have hZ' := ih hZ hZY
    rcases hY' with rfl | ⟨y', hy', rfl⟩
    · exact DecNode.leaf hZ' h2 hc
    · exact DecNode.sub hZ' h2 hc hy'

/-! ### Frontiers -/

lemma fr_node {S Y : Finset (Fin n)} {ℓ0 : ℕ} (h : Y ∈ Fr F T ℓ0 S) : ∃ d, DecNode F T S Y d := by
  rcases h with h | ⟨d, _, h, _⟩
  · exact ⟨_, h⟩
  · exact ⟨d, h⟩

/-- The frontier partitions the root. -/
lemma fr_partition (hh : H0 F T) {S : Finset (Fin n)} (hS : IsSubtree T S) (ℓ0 : ℕ) {v : Fin n}
    (hv : v ∈ S) : ∃ Y ∈ Fr F T ℓ0 S, v ∈ Y ∧ ∀ Y' ∈ Fr F T ℓ0 S, v ∈ Y' → Y' = Y := by
  obtain ⟨dv, hdv⟩ := dec_leaf hh hS hv
  have uniq : ∀ Y ∈ Fr F T ℓ0 S, ∀ Y' ∈ Fr F T ℓ0 S, v ∈ Y → v ∈ Y' → Y' = Y := by
    have single : ∀ {Z Z' : Finset (Fin n)}, Z.card = 1 → v ∈ Z → Z' ⊆ Z → Z'.Nonempty →
        Z' = Z := by
      intro Z Z' h1 hvZ hsub hne
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
      rw [ha] at hsub ⊢
      exact (Finset.subset_singleton_iff.mp hsub).resolve_left (Finset.nonempty_iff_ne_empty.mp hne)
    intro Y hY Y' hY' hvY hvY'
    rcases hY with hY | ⟨d, hd, hY, h1⟩ <;> rcases hY' with hY' | ⟨d', hd', hY', h1'⟩
    · exact dec_same_depth hh hY' hY ⟨v, Finset.mem_inter.mpr ⟨hvY', hvY⟩⟩
    · have := dec_nested hh hY' hY hd'.le ⟨v, Finset.mem_inter.mpr ⟨hvY', hvY⟩⟩
      exact (single h1' hvY' this (dec_nonempty hS hY)).symm
    · have := dec_nested hh hY hY' hd.le ⟨v, Finset.mem_inter.mpr ⟨hvY, hvY'⟩⟩
      exact single h1 hvY this (dec_nonempty hS hY')
    · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
      obtain ⟨b, hb⟩ := Finset.card_eq_one.mp h1'
      rw [ha] at hvY ⊢; rw [hb] at hvY' ⊢
      rw [← Finset.mem_singleton.mp hvY, ← Finset.mem_singleton.mp hvY']
  rcases Nat.lt_or_ge dv ℓ0 with hlt | hge
  · exact ⟨{v}, Or.inr ⟨dv, hlt, hdv, by simp⟩, Finset.mem_singleton_self v,
      fun Y' hY' hvY' => uniq _ (Or.inr ⟨dv, hlt, hdv, by simp⟩) Y' hY' (by simp) hvY'⟩
  · obtain ⟨Z, hZ, hsub⟩ := dec_anc hdv ℓ0 hge
    have hvZ := hsub (Finset.mem_singleton_self v)
    exact ⟨Z, Or.inl hZ, hvZ, fun Y' hY' hvY' => uniq _ (Or.inl hZ) Y' hY' hvZ hvY'⟩

/-- The children of a node, as a finite set (at most four of them for degree at most `3`). -/
noncomputable def children (Y : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  (Finset.univ.filter fun c => IsLC F T Y c).biUnion fun c =>
    insert {c} ((Finset.univ.filter (T.Adj c)).image (comp T (Y.erase c)))

lemma children_card (hdeg : ∀ v, (Finset.univ.filter (T.Adj v)).card ≤ 3) (Y : Finset (Fin n)) :
    (children (F := F) (T := T) Y).card ≤ 4 := by
  unfold children
  refine (Finset.card_biUnion_le).trans ?_
  have h1 : (Finset.univ.filter fun c => IsLC F T Y c).card ≤ 1 :=
    Finset.card_le_one.mpr fun a ha b hb =>
      lc_unique F T (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
  calc ∑ c ∈ Finset.univ.filter (fun c => IsLC F T Y c),
        (insert {c} ((Finset.univ.filter (T.Adj c)).image (comp T (Y.erase c)))).card
      ≤ ∑ _c ∈ Finset.univ.filter (fun c => IsLC F T Y c), 4 := by
        apply Finset.sum_le_sum
        intro c _
        exact (Finset.card_insert_le _ _).trans (by
          have := (Finset.card_image_le (s := Finset.univ.filter (T.Adj c))
            (f := comp T (Y.erase c))).trans (hdeg c)
          omega)
    _ ≤ 4 := by rw [Finset.sum_const, smul_eq_mul]; nlinarith

lemma mem_children {S Y Y' : Finset (Fin n)} (hS : IsSubtree T S) {d : ℕ}
    (hY : DecNode F T S Y d) {c : Fin n} (hc : IsLC F T Y c)
    (hY' : Y' = {c} ∨ ∃ y ∈ Y.erase c, Y' = comp T (Y.erase c) y) :
    Y' ∈ children (F := F) (T := T) Y := by
  unfold children
  refine Finset.mem_biUnion.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩, ?_⟩
  rcases hY' with rfl | ⟨y, hy, rfl⟩
  · exact Finset.mem_insert_self _ _
  · apply Finset.mem_insert_of_mem
    obtain ⟨p⟩ := (dec_subtree hS hY).2 c (lc_mem F T hc) y (Finset.mem_of_mem_erase hy)
    rcases exit_lemma T Y c p (Finset.ne_of_mem_erase hy) with ⟨c', hadj, hc', hR⟩ | ⟨h, _⟩
    · refine Finset.mem_image.mpr ⟨c', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, ?_⟩
      exact comp_eq_of_mem T _ ((mem_comp _ _ _ _).mpr ⟨hy, hR.symm⟩)
    · exact absurd rfl h

/-- At most `4^{ℓ_0}` frontier elements. -/
lemma fr_card (hdeg : ∀ v, (Finset.univ.filter (T.Adj v)).card ≤ 3) {S : Finset (Fin n)}
    (hS : IsSubtree T S) (ℓ0 : ℕ) : (Fr F T ℓ0 S).ncard ≤ 4 ^ ℓ0 := by
  let N : ℕ → Finset (Finset (Fin n)) := fun d => Finset.univ.filter fun Y => DecNode F T S Y d
  let L : ℕ → Finset (Finset (Fin n)) := fun d =>
    Finset.univ.filter fun Y => ∃ d' < d, DecNode F T S Y d' ∧ Y.card = 1
  have hstep : ∀ d, (N d).card + (L d).card ≤ 4 ^ d := by
    intro d
    induction d with
    | zero =>
      have h1 : N 0 = {S} := by
        ext Y; simp only [N, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨dec_zero, fun h => h ▸ DecNode.root⟩
      have h2 : L 0 = ∅ := by ext Y; simp [L]
      rw [h1, h2]; simp
    | succ d ih =>
      set Ni := (N d).filter fun Y => 2 ≤ Y.card
      set Nl := (N d).filter fun Y => ¬ 2 ≤ Y.card
      have hN : N (d + 1) ⊆ Ni.biUnion (children (F := F) (T := T)) := by
        intro Y hY
        simp only [N, Finset.mem_filter, Finset.mem_univ, true_and] at hY
        obtain ⟨S', c, hS', h2, hc, hY'⟩ := dec_inv hY
        exact Finset.mem_biUnion.mpr ⟨S', Finset.mem_filter.mpr ⟨by simp [N, hS'], h2⟩,
          mem_children hS hS' hc hY'⟩
      have hL : L (d + 1) ⊆ L d ∪ Nl := by
        intro Y hY
        simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hY
        obtain ⟨d', hd', hY, h1⟩ := hY
        rcases Nat.lt_or_ge d' d with hlt | hge
        · have : Y ∈ L d := by
            simp only [L, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨d', hlt, hY, h1⟩
          exact Finset.mem_union_left _ this
        · rw [show d' = d by omega] at hY
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨by simp [N, hY], by omega⟩)
      have c1 := (Finset.card_le_card hN).trans Finset.card_biUnion_le
      have c2 : ∑ Y ∈ Ni, (children (F := F) (T := T) Y).card ≤ 4 * Ni.card := by
        rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_le_sum fun Y _ => children_card hdeg Y
      have c3 := (Finset.card_le_card hL).trans (Finset.card_union_le _ _)
      have c4 : Ni.card + Nl.card = (N d).card :=
        Finset.card_filter_add_card_filter_not (s := N d) (fun Y => 2 ≤ Y.card)
      rw [pow_succ]
      omega
  have hsub : Fr F T ℓ0 S ⊆ ↑(N ℓ0 ∪ L ℓ0) := by
    intro Y hY
    rcases hY with hY | hY
    · exact Finset.mem_coe.mpr (Finset.mem_union_left _ (by simp [N, hY]))
    · have : Y ∈ L ℓ0 := by
        simp only [L, Finset.mem_filter, Finset.mem_univ, true_and]; exact hY
      exact Finset.mem_coe.mpr (Finset.mem_union_right _ this)
  calc (Fr F T ℓ0 S).ncard ≤ (↑(N ℓ0 ∪ L ℓ0) : Set (Finset (Fin n))).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (N ℓ0 ∪ L ℓ0).card := Set.ncard_coe_finset _
    _ ≤ (N ℓ0).card + (L ℓ0).card := Finset.card_union_le _ _
    _ ≤ 4 ^ ℓ0 := hstep ℓ0

end PaperII.Batch6.AsmTree
