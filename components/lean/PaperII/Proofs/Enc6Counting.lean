/-
Proof of `enc:counting` (Paper II, Appendix A): `EncCountingM`. Does not depend on `TandonHyp`.
-/
import PaperII.Spec.Batch6

namespace PaperII.Batch6.CountingProof

open PaperII.Batch5.Enc PaperII.Batch6 Loc Loc.LocalSystem

open Classical

variable {nU : ℕ} (L : LocalSystem nU) (o : L.OuterData)

/-! ### Codes and decoding -/

lemma card_le_two_pow (γ : L.Chan) : (L.domain o γ).card ≤ 2 ^ L.nVar o γ := by
  unfold nVar
  exact (le_max_right 1 _).trans (Nat.le_pow_clog (by norm_num) _)

lemma cd_inj (γ : L.Chan) {M M' : Finset (L.Link × List Bool)} (hM : M ∈ L.domain o γ)
    (hM' : M' ∈ L.domain o γ) (h : L.cd o γ M = L.cd o γ M') : M = M' := by
  unfold cd at h
  rw [dif_pos hM, dif_pos hM'] at h
  have hlt : ∀ N (hN : N ∈ L.domain o γ),
      ((L.domain o γ).equivFin ⟨N, hN⟩ : ℕ) < 2 ^ L.nVar o γ :=
    fun N hN => lt_of_lt_of_le ((L.domain o γ).equivFin ⟨N, hN⟩).2 (card_le_two_pow L o γ)
  have : ((L.domain o γ).equivFin ⟨M, hM⟩ : ℕ) = (L.domain o γ).equivFin ⟨M', hM'⟩ := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < L.nVar o γ
    · exact congrFun h ⟨i, hi⟩
    · push Not at hi
      rw [Nat.testBit_eq_false_of_lt ((hlt M hM).trans_le (Nat.pow_le_pow_right (by norm_num) hi)),
        Nat.testBit_eq_false_of_lt ((hlt M' hM').trans_le (Nat.pow_le_pow_right (by norm_num) hi))]
  have := (L.domain o γ).equivFin.injective (Fin.ext this)
  exact congrArg Subtype.val this

lemma decode_cd (γ : L.Chan) {M : Finset (L.Link × List Bool)} (hM : M ∈ L.domain o γ) :
    L.decode o γ (L.cd o γ M) = some M := by
  unfold decode
  have hex : ∃ M' ∈ L.domain o γ, L.cd o γ M' = L.cd o γ M := ⟨M, hM, rfl⟩
  rw [dif_pos hex]
  congr 1
  exact cd_inj L o γ hex.choose_spec.1 hM hex.choose_spec.2

lemma decode_some (γ : L.Chan) {m : Fin (L.nVar o γ) → Bool} {M : Finset (L.Link × List Bool)}
    (h : L.decode o γ m = some M) : M ∈ L.domain o γ ∧ L.cd o γ M = m := by
  unfold decode at h
  split_ifs at h with hex
  cases h
  exact hex.choose_spec

/-! ### Messages -/

lemma mem_msg (x : L.Term) (γ : L.Chan) (ψ : L.Link) (p : List Bool) :
    (ψ, p) ∈ L.msg x γ ↔ ψ ∈ L.potLinks γ ∧ L.pay ψ (x (L.snd ψ)) = some p := by
  unfold msg
  simp only [Finset.mem_image, Finset.mem_filter, Prod.mk.injEq]
  constructor
  · rintro ⟨ψ', ⟨hψ', hs⟩, rfl, rfl⟩
    refine ⟨hψ', ?_⟩
    cases h : L.pay ψ' (x (L.snd ψ')) with
    | none => rw [h] at hs; simp at hs
    | some q => simp
  · rintro ⟨hψ, hp⟩
    exact ⟨ψ, ⟨hψ, by rw [hp]; rfl⟩, rfl, by rw [hp]; rfl⟩

lemma lookup_msg (x : L.Term) (γ : L.Chan) (ψ : L.Link) (hψ : ψ ∈ L.potLinks γ) :
    L.lookup (L.msg x γ) ψ = L.pay ψ (x (L.snd ψ)) := by
  unfold lookup
  split_ifs with hex
  · have := (mem_msg L x γ ψ _).mp hex.choose_spec
    exact this.2.symm
  · cases h : L.pay ψ (x (L.snd ψ)) with
    | none => rfl
    | some q => exact absurd ⟨q, (mem_msg L x γ ψ q).mpr ⟨hψ, h⟩⟩ hex

lemma msgIn_eq (x : L.Term) (g : Fin L.J) (γ : L.Chan) (hg : γ.1.1 = g) :
    L.msgIn g (L.restrictB x g) γ = L.msg x γ := by
  unfold msgIn msg
  have : ∀ ψ ∈ L.potLinks γ, L.payIn g (L.restrictB x g) ψ = L.pay ψ (x (L.snd ψ)) := by
    intro ψ hψ
    unfold potLinks at hψ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hψ
    unfold payIn
    rw [dif_pos (hψ.2.1.trans hg)]
    rfl
  rw [Finset.filter_congr (fun ψ hψ => by rw [this ψ hψ])]
  apply Finset.image_congr
  intro ψ hψ
  simp only [Finset.coe_filter] at hψ
  simp only [this ψ hψ.1]

lemma mem_words (k : ℕ) (l : List Bool) : l ∈ Codes.words k ↔ l.length = k := by
  unfold Codes.words
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨f, rfl⟩; simp
  · rintro rfl; exact ⟨fun i => l.get i, List.ofFn_get l⟩

lemma msg_mem_domain_iff (x : L.Term) (γ : L.Chan) :
    L.msg x γ ∈ L.domain o γ ↔ (L.outer x).cnt γ = o.cnt γ ∧ (L.outer x).len γ = o.len γ := by
  unfold domain msgDomain
  simp only [Finset.mem_filter, Finset.mem_powerset, outer]
  have hinj : ((L.msg x γ).image Prod.fst).card = (L.msg x γ).card := by
    apply Finset.card_image_of_injOn
    intro a ha b hb hab
    obtain ⟨a1, a2⟩ := a
    obtain ⟨b1, b2⟩ := b
    simp only at hab
    subst hab
    have h1 := ((mem_msg L x γ _ _).mp ha).2
    have h2 := ((mem_msg L x γ _ _).mp hb).2
    rw [h1] at h2; cases h2; rfl
  rw [hinj]
  constructor
  · rintro ⟨_, h1, _, h3⟩; exact ⟨h1, h3⟩
  · rintro ⟨h1, h3⟩
    refine ⟨?_, h1, h1, h3⟩
    intro e he
    obtain ⟨ψ, p⟩ := e
    have := (mem_msg L x γ _ _).mp he
    rw [Finset.mem_product]
    refine ⟨this.1, ?_⟩
    unfold wordsUpTo
    rw [Finset.mem_biUnion]
    refine ⟨p.length, ?_, (mem_words _ _).mpr rfl⟩
    rw [Finset.mem_range, ← h3]
    have : p.length ≤ ∑ e ∈ L.msg x γ, e.2.length :=
      Finset.single_le_sum (f := fun e : L.Link × List Bool => e.2.length)
        (fun _ _ => Nat.zero_le _) he
    omega

/-! ### Locality of the block conditions -/

lemma cnd_congr (g : Fin L.J) (φ φ' : Fin (Fintype.card (L.VarT o)) → Bool) (xg : L.BTuple g)
    (hm : ∀ γ : L.Chan, (γ.1.1 = g ∨ γ.1.2.1 = g) →
      (fun i => φ (L.ve o (.inl ⟨γ, i⟩))) = fun i => φ' (L.ve o (.inl ⟨γ, i⟩)))
    (hy : ∀ u, L.blk (L.cellU u) = g → φ (L.ve o (.inr u)) = φ' (L.ve o (.inr u))) :
    L.Cnd o g φ xg ↔ L.Cnd o g φ' xg := by
  unfold Cnd
  simp only
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr Iff.rfl ?_)))
  · refine forall_congr' fun γ => imp_congr_right fun h => ?_
    rw [hm γ h]
  · refine forall_congr' fun γ => imp_congr_right fun h => ?_
    rw [hm γ (Or.inl h)]
  · refine forall_congr' fun δ => ?_
    have : ∀ ψ : {ψ // L.rcv ψ = δ.1}, ∀ hne : L.blk (L.snd ψ.1) ≠ g,
        (fun i => φ (L.ve o (.inl ⟨⟨(L.blk (L.snd ψ.1), g, L.ty ψ.1), hne⟩, i⟩))) =
        fun i => φ' (L.ve o (.inl ⟨⟨(L.blk (L.snd ψ.1), g, L.ty ψ.1), hne⟩, i⟩)) :=
      fun ψ hne => hm _ (Or.inr rfl)
    simp only [this]
  · refine forall_congr' fun u => forall_congr' fun hu => ?_
    rw [hy u hu]

/-! ### The block conditions characterise the terms -/

lemma recv_eq (x : L.Term) (g : Fin L.J) (m : (γ : L.Chan) → Fin (L.nVar o γ) → Bool)
    (hdec : ∀ γ : L.Chan, γ.1.2.1 = g → L.decode o γ (m γ) = some (L.msg x γ))
    (δ : {δ // L.blk δ = g}) :
    (fun ψ : {ψ // L.rcv ψ = δ.1} =>
      if L.blk (L.snd ψ.1) = g then L.payIn g (L.restrictB x g) ψ.1
      else if hne : L.blk (L.snd ψ.1) ≠ g then
        match L.decode o ⟨(L.blk (L.snd ψ.1), g, L.ty ψ.1), hne⟩
          (m ⟨(L.blk (L.snd ψ.1), g, L.ty ψ.1), hne⟩) with
        | some M => L.lookup M ψ.1
        | none => none
      else none) = fun ψ => L.pay ψ.1 (x (L.snd ψ.1)) := by
  funext ψ
  by_cases hs : L.blk (L.snd ψ.1) = g
  · rw [if_pos hs]
    unfold payIn
    rw [dif_pos hs]
    rfl
  · rw [if_neg hs, dif_pos hs]
    rw [hdec _ rfl]
    simp only
    apply lookup_msg
    unfold potLinks
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [ψ.2]; exact δ.2

lemma outer_ext {a b : L.OuterData} (h1 : a.sub = b.sub) (h2 : a.cnt = b.cnt)
    (h3 : a.len = b.len) : a = b := by
  cases a; cases b; simp only at h1 h2 h3; subst h1 h2 h3; rfl

lemma sub_eq (x : L.Term) (g : Fin L.J) (i : Fin L.k) :
    ∑ δ : {δ // L.blk δ = g}, L.add δ.1 (L.restrictB x g δ) i = (L.outer x).sub g i := by
  unfold outer
  simp only
  rw [Finset.sum_subtype (Finset.univ.filter fun δ => L.blk δ = g) (p := fun δ => L.blk δ = g)
    (by simp)]
  rfl

lemma ve_inl (γ : L.Chan) (i : Fin (L.nVar o γ)) (x : L.Term) :
    L.asg o x (L.ve o (.inl ⟨γ, i⟩)) = L.cd o γ (L.msg x γ) i := by
  unfold asg; rw [Equiv.symm_apply_apply]

lemma ve_inr (u : Fin nU) (x : L.Term) : L.asg o x (L.ve o (.inr u)) = L.out x u := by
  unfold asg; rw [Equiv.symm_apply_apply]

theorem cnd_iff (φ : Fin (Fintype.card (L.VarT o)) → Bool) (x : L.Term) :
    (∀ g, L.Cnd o g φ (L.restrictB x g)) ↔ L.Valid x ∧ L.outer x = o ∧ φ = L.asg o x := by
  constructor
  · intro hC
    have hdec : ∀ γ : L.Chan, L.decode o γ (fun i => φ (L.ve o (.inl ⟨γ, i⟩))) =
        some (L.msg x γ) := by
      intro γ
      have := (hC γ.1.1).2.1 γ rfl
      rw [this, msgIn_eq L x _ γ rfl]
    have hdom : ∀ γ, L.msg x γ ∈ L.domain o γ := fun γ => (decode_some L o γ (hdec γ)).1
    have hcd : ∀ γ, L.cd o γ (L.msg x γ) = fun i => φ (L.ve o (.inl ⟨γ, i⟩)) :=
      fun γ => (decode_some L o γ (hdec γ)).2
    refine ⟨?_, ?_, ?_⟩
    · intro δ
      have h3 := (hC (L.blk δ)).2.2.1 ⟨δ, rfl⟩
      convert h3 using 2
      · rfl
      funext ψ
      by_cases hs : L.blk (L.snd ψ.1) = L.blk δ
      · rw [if_pos hs]; unfold payIn; rw [dif_pos hs]; rfl
      · rw [if_neg hs, dif_pos hs, hdec]
        simp only
        rw [lookup_msg]
        unfold potLinks
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [ψ.2]
    · apply outer_ext
      · funext g i
        rw [← sub_eq]
        exact (hC g).2.2.2.1 i
      · funext γ; exact ((msg_mem_domain_iff L o x γ).mp (hdom γ)).1
      · funext γ; exact ((msg_mem_domain_iff L o x γ).mp (hdom γ)).2
    · funext v
      rw [← (L.ve o).apply_symm_apply v]
      rcases (L.ve o).symm v with ⟨γ, i⟩ | u
      · rw [ve_inl, hcd]
      · rw [ve_inr]
        exact (hC (L.blk (L.cellU u))).2.2.2.2 u rfl
  · rintro ⟨hV, hO, rfl⟩ g
    have hdom : ∀ γ, L.msg x γ ∈ L.domain o γ := fun γ =>
      (msg_mem_domain_iff L o x γ).mpr ⟨by rw [hO], by rw [hO]⟩
    have hm : ∀ γ : L.Chan, (fun i => L.asg o x (L.ve o (.inl ⟨γ, i⟩))) = L.cd o γ (L.msg x γ) := by
      intro γ; funext i; exact ve_inl L o γ i x
    have hdec : ∀ γ : L.Chan, L.decode o γ (fun i => L.asg o x (L.ve o (.inl ⟨γ, i⟩))) =
        some (L.msg x γ) := by
      intro γ; rw [hm]; exact decode_cd L o γ (hdom γ)
    unfold Cnd
    simp only
    refine ⟨fun γ _ => by rw [hdec]; rfl, fun γ hγ => by rw [hdec, msgIn_eq L x g γ hγ], ?_, ?_, ?_⟩
    · intro δ
      convert hV δ.1 using 2
      · rfl
      funext ψ
      by_cases hs : L.blk (L.snd ψ.1) = g
      · rw [if_pos hs]; unfold payIn; rw [dif_pos hs]; rfl
      · rw [if_neg hs, dif_pos hs, hdec]
        simp only
        rw [lookup_msg]
        unfold potLinks
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [ψ.2]; exact δ.2
    · intro i; rw [sub_eq, hO]
    · intro u hu
      rw [ve_inr]
      rfl

/-! ### The count -/

lemma value_eq (g : Fin L.J) (φ : Fin (Fintype.card (L.VarT o)) → Bool) :
    L.value o g (fun v => if h : v ∈ L.scope o g then φ v else false) = L.value o g φ := by
  unfold value
  congr 2
  ext xg
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  apply cnd_congr
  · intro γ hγ
    funext i
    have : L.ve o (.inl ⟨γ, i⟩) ∈ L.scope o g := by
      unfold scope
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
      exact hγ
    simp [this]
  · intro u hu
    have : L.ve o (.inr u) ∈ L.scope o g := by
      unfold scope
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
      exact hu
    simp [this]

lemma prod_value (φ : Fin (L.inst o).nX → Bool) :
    ((L.inst o).cons.map fun c => c.f fun z => φ z.1).prod =
      ((Finset.univ.filter fun x => L.Valid x ∧ L.outer x = o ∧ φ = L.asg o x).card : ℤ) := by
  have h1 : ((L.inst o).cons.map fun c => c.f fun z => φ z.1).prod = ∏ g, L.value o g φ := by
    show (List.map (fun c : BoolConstraint (Fintype.card (L.VarT o)) ℤ => c.f fun z => φ z.1)
      (List.ofFn fun g => (⟨L.scope o g, fun b => L.value o g fun v =>
        if h : v ∈ L.scope o g then b ⟨v, h⟩ else false⟩ :
          BoolConstraint (Fintype.card (L.VarT o)) ℤ))).prod = _
    rw [List.map_ofFn, List.prod_ofFn]
    exact Finset.prod_congr rfl fun g _ => value_eq L o g φ
  rw [h1]
  unfold value
  rw [← Nat.cast_prod, ← Fintype.card_piFinset]
  congr 1
  symm
  apply Finset.card_nbij' (fun x g => L.restrictB x g) (fun t δ => t (L.blk δ) ⟨δ, rfl⟩)
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq,
      Fintype.coe_piFinset, Set.mem_pi, Set.mem_univ, forall_const] at hx ⊢
    exact (cnd_iff L o φ x).mpr hx
  · intro t ht
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq,
      Fintype.coe_piFinset, Set.mem_pi, Set.mem_univ, forall_const] at ht ⊢
    apply (cnd_iff L o φ _).mp
    intro g
    convert ht g using 1
    funext δ
    obtain ⟨d, rfl⟩ := δ
    rfl
  · intro x _; rfl
  · intro t _
    funext g δ
    obtain ⟨d, rfl⟩ := δ
    rfl

lemma readY_asg (x : L.Term) : (L.inst o).readY (k := nU) (L.asg o x) = L.out x := by
  funext i
  unfold YInst.readY
  rw [dif_pos (by simp [inst])]
  show L.asg o x (L.ve o (.inr ⟨i, _⟩)) = _
  rw [ve_inr]

lemma length_filter_ofFn {α : Type} {n : ℕ} (f : Fin n → α) (p : α → Bool) :
    ((List.ofFn f).filter p).length = (Finset.univ.filter fun i => p (f i) = true).card := by
  rw [List.ofFn_eq_map, List.filter_map, List.length_map]
  rfl

lemma zaz_eq (A : (Fin nU → Bool) → ℤ) : YInst.ZAz (L.inst o) A =
      ∑ x ∈ Finset.univ.filter (fun x => L.Valid x ∧ L.outer x = o), A (L.out x) := by
    unfold YInst.ZAz
    simp only [prod_value]
    have : ∀ φ : Fin (L.inst o).nX → Bool, A ((L.inst o).readY φ) *
        ((Finset.univ.filter fun x => L.Valid x ∧ L.outer x = o ∧ φ = L.asg o x).card : ℤ) =
        ∑ x, if (L.Valid x ∧ L.outer x = o) ∧ φ = L.asg o x then A ((L.inst o).readY φ) else 0 := by
      intro φ
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
        mul_comm]
      simp only [and_assoc]
    refine (Finset.sum_congr rfl fun φ _ => this φ).trans ?_
    rw [Finset.sum_comm, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : L.Valid x ∧ L.outer x = o
    · simp only [hx, true_and, if_true]
      refine (Finset.sum_eq_single (f := fun φ : Fin (L.inst o).nX → Bool =>
        if φ = L.asg o x then A ((L.inst o).readY φ) else 0) (L.asg o x) ?_ ?_).trans ?_
      · intro φ _ hφ; exact if_neg hφ
      · intro h; exact absurd (Finset.mem_univ _) h
      · exact (if_pos rfl).trans (congrArg A (readY_asg L o x))
    · simp [hx]

theorem encCountingM : EncCountingM := by
  intro nU L o A
  refine ⟨zaz_eq L o A, cnd_iff L o, ?_, ?_⟩
  · refine ⟨fun a b h => Sum.inr_injective ((L.ve o).injective h),
      fun (z : Fin (Fintype.card (L.VarT o))) => ?_⟩
    unfold YInst.occ
    show (List.filter (fun c : BoolConstraint (Fintype.card (L.VarT o)) ℤ => decide (z ∈ c.scope))
      (List.ofFn fun g => (⟨L.scope o g, fun b => L.value o g fun v =>
        if h : v ∈ L.scope o g then b ⟨v, h⟩ else false⟩ :
          BoolConstraint (Fintype.card (L.VarT o)) ℤ))).length = _
    rw [length_filter_ofFn]
    simp only [decide_eq_true_eq]
    rw [← (L.ve o).apply_symm_apply z]
    rcases (L.ve o).symm z with ⟨γ, i⟩ | u
    · have hne : ¬ ∃ u, (L.inst o).y u = L.ve o (.inl ⟨γ, i⟩) := by
        rintro ⟨u, hu⟩
        have := (L.ve o).injective hu
        simp at this
      rw [if_neg hne]
      have : (Finset.univ.filter fun g => L.ve o (.inl ⟨γ, i⟩) ∈ L.scope o g) =
          {γ.1.1, γ.1.2.1} := by
        ext g
        simp only [scope, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply,
          Finset.mem_insert, Finset.mem_singleton]
        constructor <;> rintro (h | h) <;> simp [h]
      rw [this, Finset.card_pair γ.2]
    · rw [if_pos ⟨u, rfl⟩]
      have : (Finset.univ.filter fun g => L.ve o (.inr u) ∈ L.scope o g) =
          {L.blk (L.cellU u)} := by
        ext g
        simp only [scope, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply,
          Finset.mem_singleton]
        exact eq_comm
      rw [this, Finset.card_singleton]
  · intro O hO
    simp only [zaz_eq]
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter L.Valid) (t := O)
      (g := L.outer) (fun x hx => hO x (Finset.mem_filter.mp hx).2)]
    apply Finset.sum_congr rfl
    intro o' _
    rw [Finset.filter_filter]

end PaperII.Batch6.CountingProof

#print axioms PaperII.Batch6.CountingProof.encCountingM
