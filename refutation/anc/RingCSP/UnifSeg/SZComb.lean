module

public import RingCSP.UnifSeg.SZDefs
public import RingCSP.UnifSeg.SNReach
public import RingCSP.Unif.UZComb

@[expose] public section

namespace RingCSP.UnifSeg

open RingCSPSpec RingCSP.Rcsp RingCSP.Alg RingCSP.Unif

variable (c1 cp : ℕ)

private theorem SZComb_stable (n : SNode) (f : ℕ) (hf : (uTreeS c1 cp).height n ≤ f) :
    (uTreeS c1 cp).uwork f n = uwzS c1 cp n :=
  (uTreeS c1 cp).uwork_stable n (fun m _ => uTreeS_heightOK c1 cp m) n .refl f hf

private theorem SZComb_succ (n : SNode) (hnl : ¬ (uTreeS c1 cp).IsLeaf n) :
    ∃ m, (uTreeS c1 cp).height n = m + 1 ∧
      ∀ k < (uTreeS c1 cp).arity n, (uTreeS c1 cp).uwork m ((uTreeS c1 cp).child n k) =
        uwzS c1 cp ((uTreeS c1 cp).child n k) := by
  obtain ⟨hpos, hch⟩ := (uTreeS_heightOK c1 cp n).1 hnl
  refine ⟨(uTreeS c1 cp).height n - 1, by omega, fun k hk => SZComb_stable c1 cp _ _ ?_⟩
  have := hch k hk
  omega

private theorem SZComb_sum (n : SNode) (hk : (uTreeS c1 cp).kind n = .sum) :
    uwzS c1 cp n = 1 + ∑ k ∈ Finset.range ((uTreeS c1 cp).arity n),
      uwzS c1 cp ((uTreeS c1 cp).child n k) := by
  obtain ⟨m, hm, hc⟩ := SZComb_succ c1 cp n (by simp [UTree.IsLeaf, hk])
  unfold uwzS
  rw [hm]
  simp only [UTree.uwork, hk]
  congr 1
  exact Finset.sum_congr rfl fun k hk' => hc k (Finset.mem_range.1 hk')

private theorem SZComb_prod (n : SNode) (hk : (uTreeS c1 cp).kind n = .prod) :
    uwzS c1 cp n = 1 + ∑ k ∈ Finset.range ((uTreeS c1 cp).arity n),
      uwzS c1 cp ((uTreeS c1 cp).child n k) := by
  obtain ⟨m, hm, hc⟩ := SZComb_succ c1 cp n (by simp [UTree.IsLeaf, hk])
  unfold uwzS
  rw [hm]
  simp only [UTree.uwork, hk]
  congr 1
  exact Finset.sum_congr rfl fun k hk' => hc k (Finset.mem_range.1 hk')

private theorem SZComb_choose (n : SNode) (hk : (uTreeS c1 cp).kind n = .choose) :
    (uTreeS c1 cp).argminIdx n < (uTreeS c1 cp).arity n ∧
    uwzS c1 cp n = (uTreeS c1 cp).arity n + 1 +
      uwzS c1 cp ((uTreeS c1 cp).child n ((uTreeS c1 cp).argminIdx n)) := by
  have hlt := (uTreeS c1 cp).argminIdx_lt n ((uTreeS_heightOK c1 cp n).2 hk)
  obtain ⟨m, hm, hc⟩ := SZComb_succ c1 cp n (by simp [UTree.IsLeaf, hk])
  refine ⟨hlt, ?_⟩
  unfold uwzS
  rw [hm]
  simp only [UTree.uwork, hk]
  rw [hc _ hlt]
  rfl

private theorem SZComb_const (n : SNode) (hk : (uTreeS c1 cp).kind n = .const) :
    uwzS c1 cp n = (emitConst (O := UO) ((uTreeS c1 cp).cval n) 0).length := by
  unfold uwzS
  cases (uTreeS c1 cp).height n <;> simp [UTree.uwork, hk]

private theorem SZComb_eval (n : SNode) (hk : (uTreeS c1 cp).kind n = .eval) :
    uwzS c1 cp n = 1 := by
  unfold uwzS
  cases (uTreeS c1 cp).height n <;> simp [UTree.uwork, hk]

private theorem SZComb_sum_le (a t : ℕ) (f : ℕ → ℕ) (h : ∀ k < a, f k ≤ t) :
    ∑ k ∈ Finset.range a, f k ≤ a * t := by
  calc ∑ k ∈ Finset.range a, f k ≤ ∑ _k ∈ Finset.range a, t :=
        Finset.sum_le_sum fun k hk => h k (Finset.mem_range.1 hk)
    _ = a * t := by simp

theorem uwzS_ev (q : UO) : uwzS c1 cp (.ev q) = 1 :=
  SZComb_eval c1 cp _ rfl

theorem uwzS_cst (v : ℤ) : uwzS c1 cp (.cst v) = (emitConst (O := UO) v 0).length :=
  SZComb_const c1 cp _ rfl

private theorem SZComb_cst0 : uwzS c1 cp (.cst 0) = 1 := by
  rw [uwzS_cst]
  simp [emitConst, emitNat]

theorem uwzS_rtSumS (sd : SData) (c : ℕ) (w : List ℕ) :
    uwzS c1 cp (.rtSumS sd c w) = 1 + cProd sd c := by
  rw [SZComb_sum c1 cp _ rfl]
  congr 1
  change ∑ k ∈ Finset.range (cProd sd c), uwzS c1 cp ((uTreeS c1 cp).child (.rtSumS sd c w) k) = _
  rw [Finset.sum_congr rfl (g := fun _ => 1)]
  · simp
  intro k _
  simp only [uTreeS, SNode.child]
  split_ifs
  · exact uwzS_ev c1 cp _
  · exact SZComb_cst0 c1 cp

theorem uwzS_vertexNode_amp (T : List (List ℕ)) (s : ℕ) (st : STab) (K : ℕ) (pi : List ℕ)
    (ctx : SCtx) (v : ℕ) (w : List ℕ) (t B₀ : ℕ)
    (ht : ∀ A z, A < pi.length * pi.length → uwzS c1 cp (SNode.oracleNode ctx A z) ≤ t)
    (hL : ∀ q a b ℓ, |LfS' T st pi.length s q a b ℓ| ≤ 2 ^ B₀)
    (hR : ∀ q a b ℓ, |RfS' T st pi.length s q a b ℓ| ≤ 2 ^ B₀) :
    uwzS c1 cp (SNode.vertexNode (.amp T s st K pi) ctx v w) ≤ max t (2 * B₀ + 3) := by
  have hc : ∀ z : ℤ, |z| ≤ 2 ^ B₀ → uwzS c1 cp (.cst z) ≤ 2 * B₀ + 3 := by
    intro z hz
    rw [uwzS_cst]
    have h1 := emitConst_length_le (O := UO) z 0
    have h2 : Nat.size z.natAbs ≤ B₀ + 1 := by
      rw [Nat.size_le]
      have : (z.natAbs : ℤ) ≤ 2 ^ B₀ := by rw [Int.natCast_natAbs]; exact hz
      have : z.natAbs ≤ 2 ^ B₀ := by exact_mod_cast this
      rw [pow_succ]
      have := Nat.one_le_two_pow (n := B₀)
      omega
    omega
  simp only [SNode.vertexNode]
  split_ifs with h1 h2
  · exact le_max_of_le_left (ht _ _ h1)
  · exact le_max_of_le_right (hc _ (hL _ _ _ _))
  · exact le_max_of_le_right (hc _ (hR _ _ _ _))

private theorem SZComb_lineProd (fr : SFrame) (ctx : SCtx) (a : ℕ) (w : List ℕ) (y tv : ℕ)
    (hv : ∀ v w', v ∈ members fr.bN fr.mu a → uwzS c1 cp (SNode.vertexNode fr ctx v w') ≤ tv) :
    uwzS c1 cp (.lineProd fr ctx a w y) ≤ 1 + (members fr.bN fr.mu a).length * tv := by
  rw [SZComb_prod c1 cp _ rfl]
  gcongr
  apply SZComb_sum_le
  intro i hi
  apply hv
  change i < (members fr.bN fr.mu a).length at hi
  rw [List.getD_eq_getElem _ _ hi]
  exact List.getElem_mem hi

theorem uwzS_lineSum_le (fr : SFrame) (ctx : SCtx) (a : ℕ) (w : List ℕ) (tv : ℕ)
    (hv : ∀ v w', v ∈ members fr.bN fr.mu a → uwzS c1 cp (SNode.vertexNode fr ctx v w') ≤ tv) :
    uwzS c1 cp (.lineSum fr ctx a w) ≤
      1 + fr.lineD a a * (1 + (members fr.bN fr.mu a).length * tv) := by
  rw [SZComb_sum c1 cp _ rfl]
  gcongr
  exact SZComb_sum_le _ _ _ fun y _ => SZComb_lineProd c1 cp fr ctx a w y tv hv

private theorem SZComb_classProd (fr : SFrame) (ctx : SCtx) (A : ℕ) (z : List ℕ) (y tl : ℕ)
    (hl : ∀ a w, a ∈ members fr.g fr.piF A → uwzS c1 cp (.lineSum fr ctx a w) ≤ tl) :
    uwzS c1 cp (.classProd fr ctx A z y) ≤ 1 + (members fr.g fr.piF A).length * tl := by
  rw [SZComb_prod c1 cp _ rfl]
  gcongr
  apply SZComb_sum_le
  intro i hi
  apply hl
  change i < (members fr.g fr.piF A).length at hi
  rw [List.getD_eq_getElem _ _ hi]
  exact List.getElem_mem hi

theorem uwzS_classSum_le (fr : SFrame) (ctx : SCtx) (A : ℕ) (z : List ℕ) (tl : ℕ)
    (hl : ∀ a w, a ∈ members fr.g fr.piF A → uwzS c1 cp (.lineSum fr ctx a w) ≤ tl) :
    uwzS c1 cp (.classSum fr ctx A z) ≤ 1 + fr.d A A * (1 + (members fr.g fr.piF A).length * tl) := by
  rw [SZComb_sum c1 cp _ rfl]
  gcongr
  exact SZComb_sum_le _ _ _ fun y _ => SZComb_classProd c1 cp fr ctx A z y tl hl

theorem uwzS_znf_brute_le (ks : List SLevel) (pad : List Unit) (fr : SFrame) (ctx : SCtx)
    (h : ampOKS ks fr = false) (t : ℕ)
    (ht : ∀ A z, A < fr.K → uwzS c1 cp (SNode.oracleNode (fr :: ctx) A z) ≤ t) :
    uwzS c1 cp (.znf ks pad (fr :: ctx)) ≤ 1 + fr.shape.cdProd (fun _ => 0) 0 0 * (1 + fr.K * t) := by
  rw [SZComb_sum c1 cp _ rfl]
  have ha : (uTreeS c1 cp).arity (.znf ks pad (fr :: ctx)) = fr.shape.cdProd (fun _ => 0) 0 0 := by
    simp [uTreeS, SNode.arity, h]
  rw [ha]
  gcongr
  apply SZComb_sum_le
  intro y _
  have hc : (uTreeS c1 cp).child (.znf ks pad (fr :: ctx)) y = .bfProd y (fr :: ctx) := by
    simp [uTreeS, SNode.child, h]
  rw [hc, SZComb_prod c1 cp _ rfl]
  gcongr
  apply SZComb_sum_le
  intro a ha
  exact ht _ _ ha

theorem uwzS_znf_amp_le (ks : List SLevel) (pad : List Unit) (fr : SFrame) (ctx : SCtx)
    (h : ampOKS ks fr = true) (ts : ℕ)
    (hs : ∀ s < (stabOf c1 cp pad (lamFrS fr) (hL0 ks)).NC ^ nRect (hG ks),
      uwzS c1 cp (.sigma ks pad (stabOf c1 cp pad (lamFrS fr) (hL0 ks)) s (fr :: ctx)) ≤ ts) :
    uwzS c1 cp (.znf ks pad (fr :: ctx)) ≤
      2 + (stabOf c1 cp pad (lamFrS fr) (hL0 ks)).NC ^ nRect (hG ks) * ts := by
  rw [SZComb_sum c1 cp _ rfl]
  have ha : (uTreeS c1 cp).arity (.znf ks pad (fr :: ctx)) = 1 := by
    simp [uTreeS, SNode.arity, h]
  have hc : (uTreeS c1 cp).child (.znf ks pad (fr :: ctx)) 0 =
      .ampSum ks pad (stabOf c1 cp pad (lamFrS fr) (hL0 ks)) (fr :: ctx) := by
    simp [uTreeS, SNode.child, h]
  rw [ha, Finset.sum_range_one, hc, SZComb_sum c1 cp _ rfl]
  have := SZComb_sum_le _ _ _ hs
  change 1 + (1 + ∑ k ∈ Finset.range ((stabOf c1 cp pad (lamFrS fr) (hL0 ks)).NC ^ nRect (hG ks)),
    uwzS c1 cp (.sigma ks pad (stabOf c1 cp pad (lamFrS fr) (hL0 ks)) k (fr :: ctx))) ≤ _
  omega

theorem uwzS_sigma_le (K' g' l0 : ℕ) (ks : List SLevel) (pad : List Unit) (st : STab) (s : ℕ)
    (fr : SFrame) (ctx : SCtx) (hK : 1 ≤ K') (k₀ : ℕ) (hk₀ : k₀ < K' ^ g') (tc : ℕ)
    (hc : ∀ k < K' ^ g',
      (ampFrameS ((K', g', l0) :: ks) st s fr k).score ≤
          (ampFrameS ((K', g', l0) :: ks) st s fr k₀).score →
      uwzS c1 cp (.znf ks pad (ampFrameS ((K', g', l0) :: ks) st s fr k :: fr :: ctx)) ≤ tc) :
    uwzS c1 cp (.sigma ((K', g', l0) :: ks) pad st s (fr :: ctx)) ≤ K' ^ g' + 1 + tc := by
  have hk : (uTreeS c1 cp).kind (.sigma ((K', g', l0) :: ks) pad st s (fr :: ctx)) = .choose := by
    simp [uTreeS, SNode.kind, sigOKS, hK]
  obtain ⟨hlt, heq⟩ := SZComb_choose c1 cp _ hk
  have hle := (uTreeS c1 cp).argminIdx_le (.sigma ((K', g', l0) :: ks) pad st s (fr :: ctx)) k₀ hk₀
  rw [heq]
  change K' ^ g' + 1 + _ ≤ _
  gcongr
  exact hc _ hlt hle

theorem uwzS_root_le (K g l0 : ℕ) (ks : List SLevel) (pad : List Unit) (sd : SData) (hK : 1 ≤ K)
    (k₀ : ℕ) (hk₀ : k₀ < K ^ (K ^ 6)) (tc : ℕ)
    (hc : ∀ k < K ^ (K ^ 6), (genFrameS sd K k).score ≤ (genFrameS sd K k₀).score →
      uwzS c1 cp (.znf ks pad [genFrameS sd K k]) ≤ tc) :
    uwzS c1 cp (.root ((K, g, l0) :: ks) pad sd) ≤ K ^ (K ^ 6) + 1 + tc := by
  have hk : (uTreeS c1 cp).kind (.root ((K, g, l0) :: ks) pad sd) = .choose := by
    simp [uTreeS, SNode.kind, rootOKS, hK]
  obtain ⟨hlt, heq⟩ := SZComb_choose c1 cp _ hk
  have hle := (uTreeS c1 cp).argminIdx_le (.root ((K, g, l0) :: ks) pad sd) k₀ hk₀
  rw [heq]
  change K ^ (K ^ 6) + 1 + _ ≤ _
  gcongr
  exact hc _ hlt hle

end RingCSP.UnifSeg
