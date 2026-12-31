/-
`enc:record-fixed` (Paper II, Appendix A, Part F): the record identity of the copy graph,
`PF.EncRecordFixedM`. If some domain is empty, both sides vanish (the twin constraint of that
variable has an empty box, so `ϖ(𝔣) = 0` for all fields); otherwise every `lo ≤ hi ≤ n0^C` and the
corrected count `count_fixed` applies. Does not depend on `TandonHyp`.
-/
import PaperII.Proofs.Enc7CountFixed

namespace PaperII.Batch7.Proofs.Count

open PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6 PaperII.Batch7 PaperII.Batch7.PF

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ}

lemma toFin_dn (j : Fin (D x C)) : toFin (x := x) (C := C) (dn j) = j := by
  unfold toFin dn; ext; simp only; have := j.2; omega

lemma map_toFin {q q' : ℕ} :
    ((firstDiff x C q q').map (toFin (x := x) (C := C))).map dn = firstDiff x C q q' := by
  cases h : firstDiff x C q q' with
  | none => rfl
  | some m =>
    have := (fd_some.1 h).1
    simp [dn_toFin this.1 this.2]

lemma dig_false_of_lt {q q' m : ℕ} (hq : q < 2 ^ D x C) (hq' : q' < 2 ^ D x C) (hlt : q < q')
    (h : firstDiff x C q q' = some m) : dig x C q m = false := by
  by_contra hb
  have hb' : dig x C q m = true := by simpa using hb
  have h2 : dig x C q' m = false := by
    have := dig_ne_flip (fd_some.1 h).2.1 hb'; simpa using this
  rw [fd_symm] at h
  have := lt_of_fd hq' hq h h2
  omega

lemma key_mod (a : Fin (n x) → ℤ) (v : Fin (n x)) : κ x a v % 2 ^ Di x = ι x v := by
  unfold κ NF.key
  exact FirstDiffProof.mod_key _ _ _ (ι_lt_Di v)

lemma key_lt {B : ℕ} (hH : x.Hyp B C) {a : Fin (n x) → ℤ} (ha : a ∈ asg x) (v : Fin (n x)) :
    κ x a v < 2 ^ D x C := by
  have h := (mem_asg.1 ha) v
  have hle : (a v).toNat ≤ x.I0.n0 ^ C := by have := hi1_le hH v; omega
  exact key_bound _ hle v

lemma key_bounds {a : Fin (n x) → ℤ} (ha : a ∈ asg x) (v : Fin (n x)) :
    α x v ≤ κ x a v ∧ κ x a v ≤ ω x v := by
  have h := (mem_asg.1 ha) v
  unfold α ω κ NF.key
  constructor
  · have : NF.lo1 x v ≤ (a v).toNat := by omega
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ this) _
  · have : (a v).toNat ≤ NF.hi1 x v := by omega
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ this) _

/-- The fields of an assignment. -/
def fieldsOf (a : Fin (n x) → ℤ) : Fields x C where
  j i := toFin ((firstDiff x C (κ x a ((items x).get i).1) (κ x a ((items x).get i).2)).getD 1)
  b i := dig x C (κ x a ((items x).get i).1)
    (dn (toFin (x := x) (C := C)
      ((firstDiff x C (κ x a ((items x).get i).1) (κ x a ((items x).get i).2)).getD 1)))
  bdm v := (firstDiff x C (α x v) (κ x a v)).map toFin
  bdp v := (firstDiff x C (ω x v) (κ x a v)).map toFin

/-- The arc condition of the record identity. -/
def ArcsOK (a : Fin (n x) → ℤ) : Prop := ∀ p ∈ arcs x, κ x a p.1 < κ x a p.2

lemma extends_fieldsOf {B : ℕ} (hH : x.Hyp B C) {a : Fin (n x) → ℤ} (ha : a ∈ asg x) :
    Extends (fieldsOf (C := C) a) a := by
  refine ⟨fun i => ?_, fun v => ⟨(key_bounds ha v).1, (key_bounds ha v).2, map_toFin.symm, map_toFin.symm⟩⟩
  have hne : κ x a ((items x).get i).1 ≠ κ x a ((items x).get i).2 := by
    intro h
    have := congrArg (· % 2 ^ Di x) h
    simp only [key_mod] at this
    exact item_ne x i ((tieRank_spec x).1 this)
  cases h : firstDiff x C (κ x a ((items x).get i).1) (κ x a ((items x).get i).2) with
  | none => exact absurd ((fd_none_eq (key_lt hH ha _) (key_lt hH ha _)).1 h) hne
  | some m =>
    have hm := (fd_some.1 h).1
    simp only [fieldsOf, h, Option.getD_some, dn_toFin hm.1 hm.2, and_self]

lemma allowed_fieldsOf {B : ℕ} (hH : x.Hyp B C) {a : Fin (n x) → ℤ} (ha : a ∈ asg x)
    (hlo : ∀ u, x.I0.lo u ≤ x.I0.n0 ^ C) : (fieldsOf (C := C) a).Allowed := by
  intro v
  have hα : α x v < 2 ^ D x C := key_bound _ (lo1_le hlo v) v
  have hω : ω x v < 2 ^ D x C := key_bound _ (hi1_le hH v) v
  have hk := key_lt hH ha v
  obtain ⟨b1, b2⟩ := key_bounds ha v
  constructor
  · intro j hj
    simp only [fieldsOf] at hj
    cases h : firstDiff x C (α x v) (κ x a v) with
    | none => rw [h] at hj; simp at hj
    | some m =>
      rw [h] at hj
      simp only [Option.map_some, Option.some.injEq] at hj
      have hm := (fd_some.1 h).1
      have e : dn j = m := by rw [← hj, dn_toFin hm.1 hm.2]
      rw [e]
      have hne : α x v ≠ κ x a v := fun he => by
        rw [he] at h; exact (fd_some.1 h).2.1 rfl
      exact dig_false_of_lt hα hk (lt_of_le_of_ne b1 hne) h
  · intro j hj
    simp only [fieldsOf] at hj
    cases h : firstDiff x C (ω x v) (κ x a v) with
    | none => rw [h] at hj; simp at hj
    | some m =>
      rw [h] at hj
      simp only [Option.map_some, Option.some.injEq] at hj
      have hm := (fd_some.1 h).1
      have e : dn j = m := by rw [← hj, dn_toFin hm.1 hm.2]
      rw [e]
      have hne : κ x a v ≠ ω x v := fun he => by
        rw [he] at h; exact (fd_some.1 h).2.1 rfl
      have h' := h
      rw [fd_symm] at h'
      have := dig_false_of_lt hk hω (lt_of_le_of_ne b2 hne) h'
      have := dig_ne_flip (fd_some.1 h').2.1 this
      simpa using this

lemma arc_item {i : Fin (nI x)} (hi : IsArc x i) : (items x).get i ∈ arcs x := by
  rw [items_arc i hi]; exact List.get_mem _ _

lemma dir_fieldsOf {B : ℕ} (hH : x.Hyp B C) {a : Fin (n x) → ℤ} (ha : a ∈ asg x)
    (harc : ArcsOK a) : (fieldsOf (C := C) a).Dir := by
  intro i hi
  have hlt := harc _ (arc_item hi)
  obtain ⟨hfd, hb⟩ := (extends_fieldsOf (C := C) hH ha).1 i
  rw [← hb]
  exact dig_false_of_lt (key_lt hH ha _) (key_lt hH ha _) hlt hfd

lemma fields_unique {a : Fin (n x) → ℤ} {𝔣 : Fields x C} (h : Extends 𝔣 a) :
    𝔣 = fieldsOf a := by
  have hj : ∀ i, (fieldsOf (C := C) a).j i = 𝔣.j i := by
    intro i
    simp only [fieldsOf, (h.1 i).1, Option.getD_some, toFin_dn]
  obtain ⟨j, b, bdm, bdp⟩ := 𝔣
  have hj' : (fieldsOf (C := C) a).j = j := funext hj
  simp only [fieldsOf, Fields.mk.injEq] at hj' ⊢
  refine ⟨hj'.symm, ?_, ?_, ?_⟩
  · funext i
    rw [congrFun hj' i]
    exact ((h.1 i).2).symm
  · funext v
    rw [(h.2 v).2.2.1, Option.map_map]
    simp [Function.comp_def, toFin_dn]
  · funext v
    rw [(h.2 v).2.2.2, Option.map_map]
    simp [Function.comp_def, toFin_dn]

lemma arcsOK_of_dir {a : Fin (n x) → ℤ} {𝔣 : Fields x C} (hlt : ∀ v, κ x a v < 2 ^ D x C)
    (h : Extends 𝔣 a) (hdir : 𝔣.Dir) : ArcsOK a := by
  intro p hp
  obtain ⟨idx, hidx⟩ := List.mem_iff_get.1 hp
  have hm : (idx : ℕ) < m1 x := idx.2
  let i : Fin (nI x) := ⟨idx, by have := nI_eq x; omega⟩
  have hi : (items x).get i = p := by rw [items_arc i hm]; exact hidx
  obtain ⟨hfd, hb⟩ := h.1 i
  rw [hi] at hfd hb
  rw [hdir i hm] at hb
  exact lt_of_fd (hlt _) (hlt _) hfd hb


/-! ### The identity -/

/-- The fields summed over in the record identity. -/
abbrev FD (x : RedInput) (C : ℕ) : Finset (Fields x C) :=
  Finset.univ.filter fun 𝔣 : Fields x C => 𝔣.Allowed ∧ 𝔣.Dir

lemma sum_fields {B : ℕ} (hH : x.Hyp B C) (hlo : ∀ u, x.I0.lo u ≤ x.I0.n0 ^ C)
    (g : (Fin (n x) → ℤ) → ℚ) :
    ∑ 𝔣 ∈ FD x C, ∑ a ∈ (asg x).filter (Extends 𝔣), g a =
      ∑ a ∈ (asg x).filter ArcsOK, g a := by
  rw [Finset.sum_comm' (t' := (asg x).filter ArcsOK) (s' := fun a => {fieldsOf (C := C) a})]
  · simp
  · intro 𝔣 a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hA, hdir⟩, ha, he⟩
      exact ⟨fields_unique he, ha, arcsOK_of_dir (key_lt hH ha) he hdir⟩
    · rintro ⟨rfl, ha, harc⟩
      exact ⟨⟨allowed_fieldsOf hH ha hlo, dir_fieldsOf hH ha harc⟩, ha, extends_fieldsOf hH ha⟩

lemma empty_case {w : Fin x.I0.n0} (hw : x.I0.hi w < x.I0.lo w) :
    asg x = ∅ ∧ ∀ 𝔣 : Fields x C, varpi 𝔣 = 0 := by
  have hlo := KeysProof.lo1_old x w
  have hhi := KeysProof.hi1_old x w
  constructor
  · refine Finset.eq_empty_of_forall_notMem fun a ha => ?_
    have := (mem_asg.1 ha) (NF.old x w)
    rw [hlo, hhi] at this
    omega
  · intro 𝔣
    have hmem : NF.eqCon x (NF.old x w) (NF.twin x w) ∈ cons1 x := by
      unfold cons1 NF.I1
      simp only
      exact List.mem_append_right _ (List.mem_map.2 ⟨w, List.mem_finRange _, rfl⟩)
    obtain ⟨c, hc⟩ := List.mem_iff_get.1 hmem
    unfold varpi
    apply Finset.prod_eq_zero (Finset.mem_univ c)
    unfold varpiC varpiRel
    rw [dif_neg]
    rintro ⟨bb, hbb, -⟩
    unfold scopeBox at hbb
    rw [Fintype.mem_piFinset] at hbb
    have hin : NF.old x w ∈ ((cons1 x).get c).scope := by rw [hc]; simp [NF.eqCon]
    have := hbb ⟨_, hin⟩
    rw [Finset.mem_Icc, hlo, hhi] at this
    omega

lemma prod_ite_list {α : Type*} (l : List α) (P : α → Prop) [DecidablePred P] :
    (l.map fun c => if P c then (1 : ℚ) else 0).prod = if ∀ c ∈ l, P c then 1 else 0 := by
  induction l with
  | nil => simp
  | cons c l ih =>
    simp only [List.map_cons, List.prod_cons, ih, List.forall_mem_cons]
    by_cases h1 : P c <;> by_cases h2 : ∀ c ∈ l, P c <;> simp [h1, h2]

lemma record_part1 {B : ℕ} (hH : PFHyp B C x) (A : (Fin (k x) → Bool) → ℤ) :
    ∑ a ∈ (asg x).filter ArcsOK, (A (restrU x a) : ℚ) * wcons x a = recSum (C := C) x A := by
  by_cases hE : ∃ w, x.I0.hi w < x.I0.lo w
  · obtain ⟨w, hw⟩ := hE
    obtain ⟨h1, h2⟩ := empty_case (C := C) hw
    rw [h1]
    unfold recSum
    simp [h2]
  · have hlo : ∀ u, x.I0.lo u ≤ x.I0.n0 ^ C := fun u => by
      have := hH.1.1.1 u; push Not at hE; have := hE u; omega
    rw [← sum_fields hH.1 hlo]
    unfold recSum
    apply Finset.sum_congr rfl
    intro 𝔣 h𝔣
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h𝔣
    rw [Finset.sum_eq_single (Tstar 𝔣) (fun T _ hT => by simp [hT])
      (fun h => absurd (Tstar_mem 𝔣) h)]
    have hv : ∀ a ∈ (asg x).filter (Extends 𝔣),
        (A (restrU x a) : ℚ) * wcons x a = (A (aU 𝔣) : ℚ) * varpi 𝔣 := by
      intro a ha
      rw [Finset.mem_filter] at ha
      obtain ⟨e1, e2, -⟩ := count_values 𝔣 hH a ha.1 ha.2
      rw [e1, e2]
    rw [Finset.sum_congr rfl hv, Finset.sum_const, nsmul_eq_mul]
    have hc := count_fixed 𝔣 hH.1 hlo h𝔣.1
    change ((asg x).filter (Extends 𝔣)).card = _ at hc
    rw [hc, if_pos rfl, one_mul]
    split_ifs <;> push_cast <;> ring

lemma summand {B : ℕ} (hH : PFHyp B C x) (A : (Fin (k x) → Bool) → ℕ)
    (a : Fin (NF.I1 x).n0 → ℤ) (ha : a ∈ (NF.I1 x).assignments) :
    (if ArcsOK a then (((A (restrU x a) : ℤ)) : ℚ) * wcons x a else 0) =
      (A (fun i => decide (a (NF.old x (x.uIso i).1) = 1)) : ℚ) * (NF.I1 x).weight a := by
  unfold OrderInst.weight
  have hiff : (∀ c ∈ (NF.I1 x).cmp, c.holds a) ↔ ArcsOK a := by
    rw [KeysProof.cmp_iff_keys x (ι x) (tieRank_spec x) a ha]
    unfold ArcsOK arcs
    simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    rfl
  have hw : (List.map (fun c => if c.holds a then (1 : ℚ) else 0) (NF.I1 x).cmp).prod =
      if ArcsOK a then 1 else 0 := by
    rw [prod_ite_list]
    by_cases h : ArcsOK a
    · rw [if_pos h, if_pos (hiff.2 h)]
    · rw [if_neg h, if_neg (fun h' => h (hiff.1 h'))]
  have hf : (List.map (fun c => c.f fun y => a y.1) (NF.I1 x).further).prod =
      wcons x a := rfl
  rw [hw, hf]
  by_cases h : ArcsOK a
  · rw [if_pos h, if_pos h]
    push_cast
    exact (congrArg (((A (restrU x a) : ℕ) : ℚ) * ·) (one_mul (wcons x a))).symm
  · rw [if_neg h, if_neg h]
    simp

theorem encRecordFixedM : PF.EncRecordFixedM := by
  intro B C x hH
  have p1 := record_part1 (C := C) hH
  have e : (asg x).filter (fun a => ∀ p ∈ arcs x, κ x a p.1 < κ x a p.2) =
      (asg x).filter ArcsOK := by ext a; simp only [Finset.mem_filter]; rfl
  refine ⟨fun A => ?_, fun A => ?_⟩
  · show ∑ a ∈ (asg x).filter (fun a => ∀ p ∈ arcs x, κ x a p.1 < κ x a p.2),
      (A (restrU x a) : ℚ) * wcons x a = _
    rw [e]; exact p1 A
  rw [← p1, ← KeysProof.za1_eq x hH.2 A]
  unfold NF.ZA1
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a ha
  exact summand hH A a ha

end

end PaperII.Batch7.Proofs.Count

#print axioms PaperII.Batch7.Proofs.Count.encRecordFixedM
