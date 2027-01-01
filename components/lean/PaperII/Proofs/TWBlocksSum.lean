/-
The step *wide blocks* of thm:tandon-width: the congruence `A(a) ≡ Σ_φ Π_c f_c (mod π)` and the
bound `A(a) ≤ (π-1)^J`. Does not depend on `TandonHyp`.
-/
import PaperII.Proofs.TWBlocksBasic

namespace PaperII.Batch5
namespace TWBlocksProof

open TW

variable (I : WideInst) (a : Fin (Uset I).card → Bool)

/-- Assignments of the auxiliary variables. -/
abbrev AA := (y : Fin I.na) → Fin (I.adom y)

/-- The condition of the sum in `T_𝒲`. -/
def cond (j : ℕ) (ω : CVar I → Bool) (b : AA I) : Prop :=
  ∀ y, ¬ internal I j y →
    (b y : ℕ) = if j ∈ blocksOf I (.inr y) then carried I a ω j (.inr y) else 0

/-- The summand of `T_𝒲`. -/
noncomputable def gfun (j : ℕ) (ω : CVar I → Bool) (b : AA I) : ℚ :=
  blockProd I j (fun u => (carried I a ω j (.inl u) : ℤ)) b

open Classical in
/-- The sum in `T_𝒲`. -/
noncomputable def sval (j : ℕ) (ω : CVar I → Bool) : ℚ :=
  ∑ b : AA I, if cond I a j ω b then gfun I a j ω b else 0

open Classical in
lemma Tval_eq (π : ℕ) (ω : CVar I → Bool) (j : ℕ) :
    Tval I π a ω j = if Consistent I a ω j then (⌊sval I a j ω⌋ % (π : ℤ)).toNat else 0 := by
  unfold Tval sval cond gfun
  congr
  funext b
  split_ifs <;> rfl

/-- All blocks consistent. -/
def AllCons (ω : CVar I → Bool) : Prop := ∀ j < nBlocks I, Consistent I a ω j

/-- Integers among the rationals. -/
def IsInt (q : ℚ) : Prop := ∃ z : ℤ, q = z

lemma isInt_list_prod (l : List ℚ) (h : ∀ q ∈ l, IsInt q) : IsInt l.prod := by
  induction l with
  | nil => exact ⟨1, by simp⟩
  | cons q l ih =>
    obtain ⟨z, hz⟩ := h q (List.mem_cons_self ..)
    obtain ⟨w, hw⟩ := ih fun r hr => h r (List.mem_cons_of_mem _ hr)
    exact ⟨z * w, by rw [List.prod_cons, hz, hw]; push_cast; ring⟩

lemma isInt_sum {ι : Type} (s : Finset ι) (f : ι → ℚ) (h : ∀ i ∈ s, IsInt (f i)) :
    IsInt (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert i s hi ih =>
    obtain ⟨z, hz⟩ := h i (Finset.mem_insert_self _ _)
    obtain ⟨w, hw⟩ := ih fun r hr => h r (Finset.mem_insert_of_mem hr)
    exact ⟨z + w, by rw [Finset.sum_insert hi, hz, hw]; push_cast; ring⟩

variable {I a}

lemma carried_inl_01 {ω : CVar I → Bool} (hc : AllCons I a ω) {j : ℕ} {u : Fin I.ord.n0}
    (hj : j ∈ blocksOf I (.inl u)) :
    (carried I a ω j (.inl u) : ℤ) = 0 ∨ (carried I a ω j (.inl u) : ℤ) = 1 := by
  have hne := cands_ne_nil (a := a) (ω := ω) hj (Or.inl rfl)
  have := (hc j (lt_of_mem_blocksOf I hj) (.inl u) hj).2 hne
  have h2 : carried I a ω j (.inl u) < 2 := this
  omega

lemma sval_isInt (hNF : NF I) {ω : CVar I → Bool} (hc : AllCons I a ω) (j : ℕ) :
    IsInt (sval I a j ω) := by
  classical
  unfold sval
  apply isInt_sum
  intro b _
  split_ifs
  · unfold gfun blockProd
    apply isInt_list_prod
    intro q hq
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hq
    have hkj : blk I k = j := by simpa using (List.mem_filter.mp hk).2
    obtain ⟨z, hz⟩ := hNF.2.2.2.2.2.2.2 (I.wide.get k) (List.get_mem _ _)
      (fun x => (carried I a ω j (.inl x) : ℤ)) (fun y => b y) (fun x => by
        apply carried_inl_01 hc
        rw [← hkj]; exact blk_mem_blocksOf I x.2)
    exact ⟨z, hz⟩
  · exact ⟨0, by simp⟩

variable (I a) in
open Classical in
/-- The integer `Σ_ω [ω consistent] Π_𝒲 ⌊T-sum⌋`. -/
noncomputable def Mint : ℤ :=
  ∑ ω : CVar I → Bool, if AllCons I a ω then
    ∏ j ∈ Finset.range (nBlocks I), ⌊sval I a j ω⌋ else 0

lemma Afun_modEq (π : ℕ) (hπ : 0 < π) : (Afun I π a : ℤ) ≡ Mint I a [ZMOD π] := by
  classical
  unfold Afun Mint
  push_cast
  apply Int.ModEq.sum
  intro ω _
  by_cases hc : AllCons I a ω
  · rw [if_pos hc]
    apply Int.ModEq.prod
    intro j hj
    rw [Tval_eq, if_pos (hc j (Finset.mem_range.mp hj))]
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hπ.ne'))]
    exact Int.mod_modEq _ _
  · rw [if_neg hc]
    unfold AllCons at hc
    push_neg at hc
    obtain ⟨j, hj, hnc⟩ := hc
    rw [Finset.prod_eq_zero (Finset.mem_range.mpr hj)]
    rw [Tval_eq, if_neg hnc]; rfl

/-! ### Gluing block assignments -/

lemma two_le_hh_of_not_internal {x : Fin I.na} {j : ℕ} (hj : j ∈ blocksOf I (.inr x))
    (hn : ¬ internal I j x) : 2 ≤ hh I (.inr x) := by
  unfold hh
  unfold internal at hn
  match h : blocksOf I (.inr x), hj with
  | [], hj => simp at hj
  | [z], hj =>
    exfalso; simp at hj; subst hj; exact hn h
  | _ :: _ :: _, _ => simp

lemma mem_of_internal {x : Fin I.na} {j : ℕ} (h : internal I j x) : j ∈ blocksOf I (.inr x) := by
  unfold internal at h; rw [h]; exact List.mem_singleton_self _

lemma blocksOf_ne_nil (hNF : NF I) (y : Fin I.na) : blocksOf I (.inr y) ≠ [] := by
  obtain ⟨c, hc, hy⟩ := hNF.2.2.2.1 y
  obtain ⟨k, rfl⟩ := List.get_of_mem hc
  exact List.ne_nil_of_mem (blk_mem_blocksOf I (x := .inr y) hy)

variable (I a)

/-- `b` restricted to the variables of block `j` (others `0`). -/
noncomputable def reset (hA : ∀ y, 0 < I.adom y) (b : AA I) (j : ℕ) : AA I := fun y =>
  if j ∈ blocksOf I (.inr y) then b y else ⟨0, hA y⟩

/-- From an assignment of the auxiliary variables to copy variables and block assignments. -/
noncomputable def psi (hA : ∀ y, 0 < I.adom y) (b : AA I) :
    (CVar I → Bool) × (Fin (nBlocks I) → AA I) :=
  (enc I a b, fun j => reset I hA b j)

/-- Back: every auxiliary variable takes its value in its first block. -/
noncomputable def phi (hA : ∀ y, 0 < I.adom y) (x : (CVar I → Bool) × (Fin (nBlocks I) → AA I)) :
    AA I := fun y =>
  if h : blocksOf I (.inr y) ≠ [] then
    x.2 ⟨(blocksOf I (.inr y)).head h, lt_of_mem_blocksOf I (List.head_mem h)⟩ y
  else ⟨0, hA y⟩

open Classical in
/-- The glued pairs. -/
noncomputable def Pset : Finset ((CVar I → Bool) × (Fin (nBlocks I) → AA I)) :=
  Finset.univ.filter fun x => AllCons I a x.1 ∧ ∀ j : Fin (nBlocks I), cond I a j x.1 (x.2 j)

/-- The product of the block summands. -/
noncomputable def Gw (x : (CVar I → Bool) × (Fin (nBlocks I) → AA I)) : ℚ :=
  ∏ j : Fin (nBlocks I), gfun I a j x.1 (x.2 j)

/-- The product of the wide constraints. -/
noncomputable def Ww (b : AA I) : ℚ :=
  ∏ k : Fin I.wide.length, (I.wide.get k).f (fun z => aInt I a z) (fun y => b y)

variable {I a}

lemma psi_mem (hA : ∀ y, 0 < I.adom y) (b : AA I) : psi I a hA b ∈ Pset I a := by
  classical
  unfold Pset
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, fun j _ => consistent_enc b j, fun j y hn => ?_⟩
  show ((reset I hA b j y : Fin _) : ℕ) = _
  unfold reset
  by_cases hj : (j : ℕ) ∈ blocksOf I (.inr y)
  · rw [if_pos hj, if_pos hj]
    have hne := cands_ne_nil (a := a) (ω := enc I a b) hj
      (Or.inr (two_le_hh_of_not_internal hj hn))
    exact (carried_enc b hj hne).symm
  · rw [if_neg hj, if_neg hj]

lemma phi_psi (hNF : NF I) (hA : ∀ y, 0 < I.adom y) (b : AA I) : phi I hA (psi I a hA b) = b := by
  funext y
  unfold phi
  rw [dif_pos (blocksOf_ne_nil hNF y)]
  show reset I hA b _ y = b y
  unfold reset
  rw [if_pos (List.head_mem _)]

lemma p_eq_cval {ω : CVar I → Bool} {p : Fin (nBlocks I) → AA I} (hc : AllCons I a ω)
    (hp : ∀ j : Fin (nBlocks I), cond I a j ω (p j)) (j : Fin (nBlocks I)) (y : Fin I.na)
    (hj : (j : ℕ) ∈ blocksOf I (.inr y)) (hn : ¬ internal I j y) :
    ((p j y : Fin _) : ℕ) = cval I a ω (.inr y) := by
  rw [hp j y hn, if_pos hj]
  exact carried_cval hc hj (cands_ne_nil hj (Or.inr (two_le_hh_of_not_internal hj hn)))

lemma psi_phi (hA : ∀ y, 0 < I.adom y) {x : (CVar I → Bool) × (Fin (nBlocks I) → AA I)}
    (hx : x ∈ Pset I a) : psi I a hA (phi I hA x) = x := by
  classical
  obtain ⟨ω, p⟩ := x
  unfold Pset at hx
  rw [Finset.mem_filter] at hx
  obtain ⟨_, hc, hp⟩ := hx
  have hphi : ∀ y (h : blocksOf I (.inr y) ≠ []), phi I hA (ω, p) y =
      p ⟨(blocksOf I (.inr y)).head h, lt_of_mem_blocksOf I (List.head_mem h)⟩ y := by
    intro y h; unfold phi; rw [dif_pos h]
  have henc : enc I a (phi I hA (ω, p)) = ω := by
    apply enc_of_cval hc
    intro y h2
    have hne : blocksOf I (.inr y) ≠ [] := by
      intro he; unfold hh at h2; rw [he] at h2; simp at h2
    rw [hphi y hne]
    apply p_eq_cval hc hp _ y (List.head_mem hne)
    intro hi
    unfold internal at hi
    unfold hh at h2
    rw [hi] at h2
    simp at h2
  unfold psi
  refine Prod.ext henc (funext fun j => funext fun y => Fin.ext ?_)
  show ((reset I hA (phi I hA (ω, p)) j y : Fin _) : ℕ) = p j y
  unfold reset
  by_cases hj : (j : ℕ) ∈ blocksOf I (.inr y)
  · rw [if_pos hj]
    have hne : blocksOf I (.inr y) ≠ [] := List.ne_nil_of_mem hj
    rw [hphi y hne]
    by_cases hi : internal I j y
    · have hh1 : (blocksOf I (.inr y)).head hne = j := by
        unfold internal at hi; simp only [hi, List.head_cons]
      have : (⟨(blocksOf I (.inr y)).head hne, lt_of_mem_blocksOf I (List.head_mem hne)⟩ :
          Fin (nBlocks I)) = j := Fin.ext hh1
      rw [this]
    · have h2 := two_le_hh_of_not_internal hj hi
      rw [p_eq_cval hc hp j y hj hi]
      apply p_eq_cval hc hp _ y (List.head_mem hne)
      intro hi'
      unfold internal at hi'
      unfold hh at h2
      rw [hi'] at h2
      simp at h2
  · rw [if_neg hj]
    have hn : ¬ internal I j y := fun hi => hj (mem_of_internal hi)
    rw [hp j y hn, if_neg hj]

lemma blockProd_eq (j : ℕ) (aI : Fin I.ord.n0 → ℤ) (b : AA I) :
    blockProd I j aI b = ∏ k ∈ Finset.univ.filter (fun k : Fin I.wide.length => blk I k = j),
      (I.wide.get k).f (fun z => aI z) (fun y => b y) := by
  unfold blockProd
  rw [prod_filter_map_ite, ← Fin.prod_univ_def, Finset.prod_filter]
  simp

lemma Ww_eq_Gw (hA : ∀ y, 0 < I.adom y) (b : AA I) : Ww I a b = Gw I a (psi I a hA b) := by
  classical
  unfold Gw Ww psi gfun
  dsimp only
  let blkF : Fin I.wide.length → Fin (nBlocks I) := fun k => ⟨blk I k, blk_lt I k⟩
  rw [← Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := blkF)
    (fun _ _ => Finset.mem_univ _)]
  apply Finset.prod_congr rfl
  intro j _
  rw [blockProd_eq]
  have hf : Finset.univ.filter (fun k : Fin I.wide.length => blk I k = (j : ℕ)) =
      Finset.univ.filter (fun k => blkF k = j) := by
    ext k; simp [blkF, Fin.ext_iff]
  rw [hf]
  apply Finset.prod_congr rfl
  intro k hk
  have hkj : blk I k = j := by
    have := (Finset.mem_filter.mp hk).2; simpa [blkF, Fin.ext_iff] using this
  congr 1
  · funext z
    have hz : (j : ℕ) ∈ blocksOf I (.inl z.1) := hkj ▸ blk_mem_blocksOf I (x := .inl z.1) z.2
    rw [carried_enc b hz (cands_ne_nil hz (Or.inl rfl))]
    rfl
  · funext y
    have hy : (j : ℕ) ∈ blocksOf I (.inr y.1) := hkj ▸ blk_mem_blocksOf I (x := .inr y.1) y.2
    show b y = reset I hA b j y
    unfold reset
    rw [if_pos hy]

open Classical in
lemma sum_Gw (hA : ∀ y, 0 < I.adom y) :
    (∑ ω : CVar I → Bool, if AllCons I a ω then
      ∏ j ∈ Finset.range (nBlocks I), sval I a j ω else 0) = ∑ x ∈ Pset I a, Gw I a x := by
  classical
  have e1 : ∀ ω, (∏ j ∈ Finset.range (nBlocks I), sval I a j ω) =
      ∑ p : Fin (nBlocks I) → AA I, if (∀ j : Fin (nBlocks I), cond I a j ω (p j)) then
        ∏ j : Fin (nBlocks I), gfun I a j ω (p j) else 0 := by
    intro ω
    rw [← Fin.prod_univ_eq_prod_range]
    have : ∀ j : Fin (nBlocks I), sval I a j ω =
        ∑ b ∈ (Finset.univ : Finset (AA I)), if cond I a j ω b then gfun I a j ω b else 0 := by
      intro j; unfold sval; apply Finset.sum_congr rfl; intro b _; split_ifs <;> rfl
    simp only [this]
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    apply Finset.sum_congr rfl
    intro p _
    rw [Finset.prod_ite_zero]
    simp
  simp only [e1]
  unfold Pset Gw
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro ω _
  by_cases hc : AllCons I a ω
  · rw [if_pos hc]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hp : ∀ j : Fin (nBlocks I), cond I a j ω (p j)
    · rw [if_pos hp, if_pos ⟨hc, hp⟩]
    · rw [if_neg hp, if_neg (fun h => hp h.2)]
  · rw [if_neg hc]
    symm
    apply Finset.sum_eq_zero
    intro p _
    rw [if_neg (fun h => hc h.1)]

lemma wideSum_eq : wideSum I a = ∑ b : AA I, Ww I a b := by
  unfold wideSum Ww WideInst.wideWeight
  apply Finset.sum_congr rfl
  intro b _
  conv_lhs => rw [← List.map_get_finRange I.wide, List.map_map]
  rw [← Fin.prod_univ_def]
  rfl

open Classical in
theorem sum_eq_wideSum (hNF : NF I) :
    (∑ ω : CVar I → Bool, if AllCons I a ω then
      ∏ j ∈ Finset.range (nBlocks I), sval I a j ω else 0) = wideSum I a := by
  have hA : ∀ y, 0 < I.adom y := fun y => by have := hNF.2.2.1 y; omega
  rw [sum_Gw hA, wideSum_eq]
  symm
  apply Finset.sum_nbij' (psi I a hA) (phi I hA)
  · intro b _; exact psi_mem hA b
  · intro x _; exact Finset.mem_univ _
  · intro b _; exact phi_psi hNF hA b
  · intro x hx; exact psi_phi hA hx
  · intro b _; exact Ww_eq_Gw hA b

/-- **(B1)** `A(a) ≡ Σ_φ Π_c f_c (mod π)`. -/
theorem afun_congr (hNF : NF I) (π : ℕ) (hπ : 0 < π) :
    ∃ z : ℤ, (Afun I π a : ℚ) - wideSum I a = π * z := by
  classical
  obtain ⟨z, hz⟩ := (Afun_modEq (a := a) π hπ).dvd
  have hM : (Mint I a : ℚ) = wideSum I a := by
    rw [← sum_eq_wideSum hNF]
    unfold Mint
    push_cast
    apply Finset.sum_congr rfl
    intro ω _
    by_cases hc : AllCons I a ω
    · rw [if_pos hc, if_pos hc]
      apply Finset.prod_congr rfl
      intro j _
      obtain ⟨w, hw⟩ := sval_isInt hNF hc j
      rw [hw, Int.floor_intCast]
    · rw [if_neg hc, if_neg hc]
  refine ⟨-z, ?_⟩
  rw [← hM]
  have : ((Mint I a - Afun I π a : ℤ) : ℚ) = ((π * z : ℤ) : ℚ) := by rw [hz]
  push_cast at this ⊢
  linarith

/-! ### The bound `A(a) ≤ (π-1)^J` -/

lemma two_le_filter_length {α : Type} (l : List α) (P : α → Bool) (k1 k2 : Fin l.length)
    (hne : k1 ≠ k2) (h1 : P (l.get k1)) (h2 : P (l.get k2)) : 2 ≤ (l.filter P).length := by
  have e : l.filter P = ((List.finRange l.length).filter (fun k => P (l.get k))).map l.get := by
    conv_lhs => rw [← List.map_get_finRange l]
    rw [List.filter_map]; rfl
  rw [e, List.length_map]
  have hnd : ((List.finRange l.length).filter (fun k => P (l.get k))).Nodup :=
    (List.nodup_finRange _).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  have hsub : ({k1, k2} : Finset (Fin l.length)) ⊆
      ((List.finRange l.length).filter (fun k => P (l.get k))).toFinset := by
    intro k hk
    rw [List.mem_toFinset, List.mem_filter]
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact ⟨List.mem_finRange _, h1⟩
    · rw [Finset.mem_singleton.mp hk]; exact ⟨List.mem_finRange _, h2⟩
  calc 2 = ({k1, k2} : Finset (Fin l.length)).card := (Finset.card_pair hne).symm
    _ ≤ _ := Finset.card_le_card hsub

lemma filter_len_of_hh {y : Fin I.na} (h : 2 ≤ hh I (.inr y)) :
    2 ≤ (I.wide.filter fun c => decide (y ∈ c.ascope)).length := by
  have h0 : 0 < (blocksOf I (.inr y)).length := by unfold hh at h; omega
  have h1 : 1 < (blocksOf I (.inr y)).length := by unfold hh at h; omega
  obtain ⟨_, k1, hk1, hy1⟩ := (mem_blocksOf I).1 (List.getElem_mem h0)
  obtain ⟨_, k2, hk2, hy2⟩ := (mem_blocksOf I).1 (List.getElem_mem h1)
  have hne : k1 ≠ k2 := by
    intro he
    rw [he, hk2] at hk1
    have := (List.Nodup.getElem_inj_iff (blocksOf_nodup I _)).1 hk1
    omega
  exact two_le_filter_length I.wide _ k1 k2 hne (by simpa [inW] using hy1)
    (by simpa [inW] using hy2)

lemma enc_congr {b1 b2 : AA I} (h : ∀ y, 2 ≤ hh I (.inr y) → b1 y = b2 y) :
    enc I a b1 = enc I a b2 := by
  funext v
  obtain ⟨x, i, bit⟩ := v
  have hi := i.isLt
  cases x with
  | inl u => rfl
  | inr y =>
    show bitsOf _ (b1 y : ℕ) bit = bitsOf _ (b2 y : ℕ) bit
    rw [h y (by omega)]

lemma Tval_lt (π : ℕ) (hπ : 0 < π) (ω : CVar I → Bool) (j : ℕ) : Tval I π a ω j < π := by
  rw [Tval_eq]
  split_ifs
  · have h1 := Int.emod_nonneg ⌊sval I a j ω⌋ (by exact_mod_cast hπ.ne' : (π : ℤ) ≠ 0)
    have h2 := Int.emod_lt_of_pos ⌊sval I a j ω⌋ (by exact_mod_cast hπ : (0 : ℤ) < π)
    omega
  · exact hπ

/-- If the product of the block values at `ω` is nonzero, then `ω` encodes an assignment of the
auxiliary variables at which every wide constraint is nonzero. -/
lemma nonzero_witness (hNF : NF I) (π : ℕ) (ω : CVar I → Bool)
    (h : ∏ j ∈ Finset.range (nBlocks I), Tval I π a ω j ≠ 0) :
    ∃ b : AA I, ω = enc I a b ∧ ∀ k : Fin I.wide.length,
      (I.wide.get k).f (fun z => aInt I a z) (fun y => b y) ≠ 0 := by
  classical
  have hA : ∀ y, 0 < I.adom y := fun y => by have := hNF.2.2.1 y; omega
  rw [Finset.prod_ne_zero_iff] at h
  have hc : AllCons I a ω := by
    intro j hj
    by_contra hn
    exact h j (Finset.mem_range.mpr hj) (by rw [Tval_eq, if_neg hn])
  have hs : ∀ j : Fin (nBlocks I), ∃ b, cond I a j ω b ∧ gfun I a j ω b ≠ 0 := by
    intro j
    have hT := h j (Finset.mem_range.mpr j.isLt)
    have hs0 : sval I a j ω ≠ 0 := by
      intro h0
      apply hT
      rw [Tval_eq, if_pos (hc j j.isLt), h0]
      simp
    unfold sval at hs0
    obtain ⟨b, _, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs0
    by_cases hcb : cond I a j ω b
    · rw [if_pos hcb] at hb; exact ⟨b, hcb, hb⟩
    · rw [if_neg hcb] at hb; exact absurd rfl hb
  choose p hp1 hp2 using hs
  have hx : (ω, p) ∈ Pset I a := by
    unfold Pset; rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hc, hp1⟩
  refine ⟨phi I hA (ω, p), ?_, ?_⟩
  · have := congrArg Prod.fst (psi_phi (a := a) hA hx)
    exact this.symm
  · have hW : Ww I a (phi I hA (ω, p)) ≠ 0 := by
      rw [Ww_eq_Gw hA, psi_phi hA hx]
      unfold Gw
      exact Finset.prod_ne_zero_iff.mpr fun j _ => hp2 j
    unfold Ww at hW
    intro k
    exact Finset.prod_ne_zero_iff.mp hW k (Finset.mem_univ _)

/-- An integer assignment in the box agreeing with `aInt a` on `U`. -/
noncomputable def aBox (a : Fin (Uset I).card → Bool) : Fin I.ord.n0 → ℤ := fun u =>
  if u ∈ Uset I then aInt I a u else I.ord.lo u

lemma aBox_mem (hNF : NF I) : aBox a ∈ I.ord.assignments := by
  unfold OrderInst.assignments
  rw [Fintype.mem_piFinset]
  intro u
  rw [Finset.mem_Icc]
  unfold aBox
  split_ifs with hu
  · obtain ⟨c, hc, huc⟩ := (Finset.mem_filter.mp hu).2
    obtain ⟨hl, hh'⟩ := hNF.1 c hc u huc
    rw [hl, hh']
    have := yval_le_one (a := a) u
    unfold aInt
    constructor <;> push_cast <;> omega
  · exact ⟨le_rfl, by exact_mod_cast hNF.2.2.2.2.2.1 u⟩

lemma f_aBox (k : Fin I.wide.length) (b : AA I) :
    (I.wide.get k).f (fun z => aBox a z) (fun y => b y) =
      (I.wide.get k).f (fun z => aInt I a z) (fun y => b y) := by
  congr 1
  funext z
  unfold aBox
  have : (z : Fin I.ord.n0) ∈ Uset I :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, List.get_mem _ _, z.2⟩
  rw [if_pos this]

/-- **(B2)** `A(a) ≤ (π-1)^{number of blocks}`. -/
theorem afun_le (hNF : NF I) (π : ℕ) (hπ : 0 < π) : Afun I π a ≤ (π - 1) ^ nBlocks I := by
  classical
  unfold Afun
  set F : (CVar I → Bool) → ℕ := fun ω => ∏ j ∈ Finset.range (nBlocks I), Tval I π a ω j
  have hF : ∀ ω, F ω ≤ (π - 1) ^ nBlocks I := by
    intro ω
    have := Finset.prod_le_pow_card (Finset.range (nBlocks I)) (fun j => Tval I π a ω j) (π - 1)
      (fun j _ => by have := Tval_lt (a := a) π hπ ω j; omega)
    simpa using this
  have huniq : ∀ ω1 ω2, F ω1 ≠ 0 → F ω2 ≠ 0 → ω1 = ω2 := by
    intro ω1 ω2 h1 h2
    obtain ⟨b1, rfl, hb1⟩ := nonzero_witness hNF π ω1 h1
    obtain ⟨b2, rfl, hb2⟩ := nonzero_witness hNF π ω2 h2
    apply enc_congr
    intro y hy
    refine hNF.2.1 (aBox a) (aBox_mem hNF) b1 b2 ?_ ?_ y (filter_len_of_hh hy)
    · intro c hc
      obtain ⟨k, rfl⟩ := List.get_of_mem hc
      rw [f_aBox]; exact hb1 k
    · intro c hc
      obtain ⟨k, rfl⟩ := List.get_of_mem hc
      rw [f_aBox]; exact hb2 k
  rw [← Finset.sum_filter_ne_zero]
  have hcard : (Finset.univ.filter fun ω => F ω ≠ 0).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro x hx y hy
    exact huniq x y (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
  calc ∑ ω ∈ Finset.univ.filter (fun ω => F ω ≠ 0), F ω
      ≤ (Finset.univ.filter fun ω => F ω ≠ 0).card • (π - 1) ^ nBlocks I :=
        Finset.sum_le_card_nsmul _ _ _ fun ω _ => hF ω
    _ ≤ 1 • (π - 1) ^ nBlocks I := by gcongr
    _ = _ := one_smul _ _

end TWBlocksProof
end PaperII.Batch5
