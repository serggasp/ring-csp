import PaperII.Spec.Batch8h

/-! `enc:bijection` (Part G): **the generic admissibility conditions.** For every local system and
every locally valid term with nonnegative additive quantities, the outer data have subtotals in
`[0, subBOf]`, counts at most the number of potential links of the channel, lengths at most the
count times the largest payload of the type, and the caps per block `W_G |Ξ_g|` (modelling
choice 1 of `Batch8h`). Only the totals per kind, the counts per type and the assembly weight are
specific to `ℒ_{𝔟,F,𝔛}` and the trial systems. Also: membership in `admSetOf` is `AdmG`. -/

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch6

open Classical

noncomputable section

variable {nU : ℕ} (L : Loc.LocalSystem nU)

/-- The paid links of a channel. -/
def paidOn (t : L.Term) (γ : L.Chan) : Finset L.Link :=
  (L.potLinks γ).filter fun ψ => (L.pay ψ (t (L.snd ψ))).isSome

lemma cnt_eq (t : L.Term) (γ : L.Chan) : (L.outer t).cnt γ = (paidOn L t γ).card := by
  show (L.msg t γ).card = _
  unfold Loc.LocalSystem.msg
  refine card_image_of_injOn fun a _ a' _ e => ?_
  simp only [Prod.mk.injEq] at e
  exact e.1

lemma len_eq (t : L.Term) (γ : L.Chan) : (L.outer t).len γ = ∑ ψ ∈ paidOn L t γ, plen L t ψ := by
  show ∑ e ∈ L.msg t γ, e.2.length = _
  unfold Loc.LocalSystem.msg
  rw [sum_image fun a _ a' _ e => by simp only [Prod.mk.injEq] at e; exact e.1]
  refine sum_congr rfl fun ψ hψ => ?_
  simp only [paidOn, mem_filter] at hψ
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 hψ.2
  simp [plen, hp]

lemma mem_paidOn {t : L.Term} {γ : L.Chan} {ψ : L.Link} :
    ψ ∈ paidOn L t γ ↔ L.ty ψ = γ.1.2.2 ∧ L.blk (L.snd ψ) = γ.1.1 ∧ L.blk (L.rcv ψ) = γ.1.2.1 ∧
      (L.pay ψ (t (L.snd ψ))).isSome := by
  simp [paidOn, Loc.LocalSystem.potLinks, and_assoc]

/-- **Subtotals** lie in `[0, subBOf]` when the additive quantities are nonnegative. -/
theorem sub_bounds (hadd : ∀ δ z i, 0 ≤ L.add δ z i) (t : L.Term) (g : Fin L.J) (i : Fin L.k) :
    0 ≤ (L.outer t).sub g i ∧ (L.outer t).sub g i ≤ subBOf L := by
  show 0 ≤ ∑ δ ∈ univ.filter (fun δ => L.blk δ = g), L.add δ (t δ) i ∧
    ∑ δ ∈ univ.filter (fun δ => L.blk δ = g), L.add δ (t δ) i ≤ _
  refine ⟨sum_nonneg fun δ _ => hadd δ _ i, ?_⟩
  set M := (univ : Finset (Σ δ : L.Cell, L.X δ)).sup fun q => univ.sup fun i => (L.add q.1 q.2 i).toNat
  have hle : ∀ δ, L.add δ (t δ) i ≤ M := by
    intro δ
    have h1 : (L.add δ (t δ) i).toNat ≤ univ.sup fun i => (L.add δ (t δ) i).toNat :=
      le_sup (f := fun i => (L.add δ (t δ) i).toNat) (mem_univ i)
    have h2 : (univ.sup fun i => (L.add δ (t δ) i).toNat) ≤ M :=
      le_sup (f := fun q : (Σ δ : L.Cell, L.X δ) => univ.sup fun i => (L.add q.1 q.2 i).toNat)
        (mem_univ ⟨δ, t δ⟩)
    have h3 : L.add δ (t δ) i = ((L.add δ (t δ) i).toNat : ℤ) := (Int.toNat_of_nonneg (hadd δ _ i)).symm
    rw [h3]; exact_mod_cast h1.trans h2
  calc ∑ δ ∈ univ.filter (fun δ => L.blk δ = g), L.add δ (t δ) i
      ≤ ∑ δ ∈ univ.filter (fun δ => L.blk δ = g), (M : ℤ) := sum_le_sum fun δ _ => hle δ
    _ ≤ ∑ δ : L.Cell, (M : ℤ) := sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun _ _ _ => by positivity)
    _ = (subBOf L : ℤ) := by
        rw [sum_const, card_univ, nsmul_eq_mul]; unfold subBOf; push_cast; rfl

/-- **Counts and lengths** per channel. -/
theorem cnt_len_bounds (t : L.Term) (γ : L.Chan) :
    (L.outer t).cnt γ ≤ (L.potLinks γ).card ∧
      (L.outer t).len γ ≤ (L.outer t).cnt γ * maxPayOf L γ.1.2.2 := by
  rw [cnt_eq, len_eq]
  refine ⟨card_filter_le _ _, ?_⟩
  refine (sum_le_sum fun ψ hψ => ?_).trans_eq (by rw [sum_const, smul_eq_mul, mul_comm])
  have hty := ((mem_paidOn L).1 hψ).1
  have := le_sup (f := fun q : (Σ ψ : L.Link, L.X (L.snd ψ)) =>
    if L.ty q.1 = γ.1.2.2 then ((L.pay q.1 q.2).map List.length).getD 0 else 0)
    (mem_univ ⟨ψ, t (L.snd ψ)⟩)
  simp only [hty, if_true] at this
  exact this

/-! ### The caps per block -/

lemma cellLoad_le {t : L.Term} (ht : L.Valid t) (δ : L.Cell) : cellLoad L t δ ≤ WGof L := by
  have h1 : cellLoad L t δ ≤ univ.sup (cellLoad L t) := le_sup (mem_univ δ)
  have h2 : univ.sup (cellLoad L t) ≤ WGof L :=
    le_sup (f := fun t => univ.sup (cellLoad L t)) (mem_filter.2 ⟨mem_univ t, ht⟩)
  exact h1.trans h2

/-- Summing over the channels with a property of the blocks of their links. -/
lemma sum_chan_le (t : L.Term) (S : Finset L.Chan) (side : L.Link → L.Cell) (g : Fin L.J)
    (hP : ∀ γ ψ, γ ∈ S → ψ ∈ paidOn L t γ → L.blk (side ψ) = g) (f : L.Link → ℕ) :
    ∑ γ ∈ S, ∑ ψ ∈ paidOn L t γ, f ψ ≤
      ∑ δ ∈ univ.filter (fun δ => L.blk δ = g),
        ∑ ψ ∈ univ.filter (fun ψ => side ψ = δ ∧ (L.pay ψ (t (L.snd ψ))).isSome), f ψ := by
  rw [← sum_biUnion]
  · rw [← sum_biUnion]
    · refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)
      intro ψ hψ
      rw [mem_biUnion] at hψ
      simp only [mem_biUnion, mem_filter, mem_univ, true_and]
      obtain ⟨γ, hγ, hψ⟩ := hψ
      exact ⟨side ψ, hP γ ψ hγ hψ, rfl, ((mem_paidOn L).1 hψ).2.2.2⟩
    · intro δ _ δ' _ hne
      simp only [Function.onFun]
      rw [disjoint_left]
      intro ψ h1 h2
      simp only [mem_filter] at h1 h2
      exact hne (h1.2.1.symm.trans h2.2.1)
  · intro γ _ γ' _ hne
    simp only [Function.onFun]
    rw [disjoint_left]
    intro ψ h1 h2
    have a := (mem_paidOn L).1 h1
    have a' := (mem_paidOn L).1 h2
    exact hne (Subtype.ext (Prod.ext (a.2.1.symm.trans a'.2.1) (Prod.ext (a.2.2.1.symm.trans a'.2.2.1)
      (a.1.symm.trans a'.1))))

/-- **The caps per block**: counts and lengths from, and into, every block. -/
theorem block_caps {t : L.Term} (ht : L.Valid t) (g : Fin L.J) :
    ∑ γ ∈ univ.filter (fun γ : L.Chan => γ.1.1 = g), (L.outer t).cnt γ ≤ WGof L * blkSizeOf L g ∧
    ∑ γ ∈ univ.filter (fun γ : L.Chan => γ.1.1 = g), (L.outer t).len γ ≤ WGof L * blkSizeOf L g ∧
    ∑ γ ∈ univ.filter (fun γ : L.Chan => γ.1.2.1 = g), (L.outer t).cnt γ ≤ WGof L * blkSizeOf L g ∧
    ∑ γ ∈ univ.filter (fun γ : L.Chan => γ.1.2.1 = g), (L.outer t).len γ ≤ WGof L * blkSizeOf L g := by
  have hS : ∀ γ ψ, γ ∈ univ.filter (fun γ : L.Chan => γ.1.1 = g) → ψ ∈ paidOn L t γ →
      L.blk (L.snd ψ) = g :=
    fun γ ψ hγ hψ => ((mem_paidOn L).1 hψ).2.1.trans (mem_filter.1 hγ).2
  have hR : ∀ γ ψ, γ ∈ univ.filter (fun γ : L.Chan => γ.1.2.1 = g) → ψ ∈ paidOn L t γ →
      L.blk (L.rcv ψ) = g :=
    fun γ ψ hγ hψ => ((mem_paidOn L).1 hψ).2.2.1.trans (mem_filter.1 hγ).2
  have fin : ∀ (F : L.Cell → ℕ), (∀ δ, F δ ≤ WGof L) →
      ∑ δ ∈ univ.filter (fun δ => L.blk δ = g), F δ ≤ WGof L * blkSizeOf L g := by
    intro F hF
    calc _ ≤ ∑ δ ∈ univ.filter (fun δ => L.blk δ = g), WGof L := sum_le_sum fun δ _ => hF δ
      _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]; rfl
  have e1 : ∀ δ, univ.filter (fun ψ => L.snd ψ = δ ∧ (L.pay ψ (t (L.snd ψ))).isSome) = sentSet L t δ :=
    fun δ => rfl
  have e2 : ∀ δ, univ.filter (fun ψ => L.rcv ψ = δ ∧ (L.pay ψ (t (L.snd ψ))).isSome) = recvSet L t δ :=
    fun δ => rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp_rw [cnt_eq, card_eq_sum_ones]
    refine (sum_chan_le L t _ L.snd g hS _).trans (fin _ fun δ => ?_)
    rw [e1, ← card_eq_sum_ones]
    exact le_trans (le_max_left _ _ |>.trans (le_max_left _ _)) (cellLoad_le L ht δ)
  · simp_rw [len_eq]
    refine (sum_chan_le L t _ L.snd g hS _).trans (fin _ fun δ => ?_)
    rw [e1]
    exact le_trans (le_max_left _ _ |>.trans (le_max_right _ _)) (cellLoad_le L ht δ)
  · simp_rw [cnt_eq, card_eq_sum_ones]
    refine (sum_chan_le L t _ L.rcv g hR _).trans (fin _ fun δ => ?_)
    rw [e2, ← card_eq_sum_ones]
    exact le_trans (le_max_right _ _ |>.trans (le_max_left _ _)) (cellLoad_le L ht δ)
  · simp_rw [len_eq]
    refine (sum_chan_le L t _ L.rcv g hR _).trans (fin _ fun δ => ?_)
    rw [e2]
    exact le_trans (le_max_right _ _ |>.trans (le_max_right _ _)) (cellLoad_le L ht δ)

/-- **Admissibility of the outer data of a valid term reduces to the specific conditions**: the
totals per kind, the counts per type and the assembly weight. -/
theorem admG_of (hadd : ∀ δ z i, 0 ≤ L.add δ z i) {t : L.Term} (ht : L.Valid t)
    (kd : L.Ty → Fin 8) (cT lT : Fin 8 → ℕ) (tc : L.Ty → ℕ) (aw : L.Ty → ℕ) (aB : ℕ)
    (hkind : ∀ κ : Fin 8,
      ∑ γ ∈ univ.filter (fun γ : L.Chan => kd γ.1.2.2 = κ), (L.outer t).cnt γ ≤ cT κ ∧
      ∑ γ ∈ univ.filter (fun γ : L.Chan => kd γ.1.2.2 = κ), (L.outer t).len γ ≤ lT κ)
    (hty : ∀ ϑ : L.Ty, ∑ γ ∈ univ.filter (fun γ : L.Chan => γ.1.2.2 = ϑ), (L.outer t).cnt γ ≤ tc ϑ)
    (hasm : ∑ γ : L.Chan, aw γ.1.2.2 * (L.outer t).cnt γ ≤ aB) :
    AdmG L kd cT lT tc aw aB (L.outer t) :=
  ⟨sub_bounds L hadd t, cnt_len_bounds L t, block_caps L ht, hkind, hty, hasm⟩

/-- **Membership in `admSetOf` is `AdmG`.** -/
theorem mem_admSetOf (kd : L.Ty → Fin 8) (cT lT : Fin 8 → ℕ) (tc : L.Ty → ℕ) (aw : L.Ty → ℕ)
    (aB : ℕ) (o : L.OuterData) :
    o ∈ admSetOf L kd cT lT tc aw aB ↔ AdmG L kd cT lT tc aw aB o := by
  unfold admSetOf
  rw [mem_filter]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  obtain ⟨hsub, -, -, hkind, -, -⟩ := h
  have hc : ∀ γ : L.Chan, o.cnt γ ≤ ∑ κ, cT κ := fun γ =>
    (single_le_sum (f := o.cnt) (fun _ _ => Nat.zero_le _)
      (by simp : γ ∈ univ.filter fun γ' : L.Chan => kd γ'.1.2.2 = kd γ.1.2.2)).trans
      ((hkind (kd γ.1.2.2)).1.trans (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ _)))
  have hl : ∀ γ : L.Chan, o.len γ ≤ ∑ κ, lT κ := fun γ =>
    (single_le_sum (f := o.len) (fun _ _ => Nat.zero_le _)
      (by simp : γ ∈ univ.filter fun γ' : L.Chan => kd γ'.1.2.2 = kd γ.1.2.2)).trans
      ((hkind (kd γ.1.2.2)).2.trans (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ _)))
  refine mem_image.2 ⟨(fun g i => ⟨(o.sub g i).toNat, by have := (hsub g i).2; omega⟩,
    fun γ => ⟨o.cnt γ, Nat.lt_succ_of_le (hc γ)⟩, fun γ => ⟨o.len γ, Nat.lt_succ_of_le (hl γ)⟩),
    mem_univ _, ?_⟩
  cases o
  simp only [Loc.LocalSystem.OuterData.mk.injEq, and_true]
  funext g i
  exact Int.toNat_of_nonneg (hsub g i).1

end

end PaperII.Batch8.G.BijG

#print axioms PaperII.Batch8.G.BijG.admG_of
#print axioms PaperII.Batch8.G.BijG.mem_admSetOf
