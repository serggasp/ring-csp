module

public import RingCSP.Unif.UZDefs
public import RingCSP.Unif.USem
public import RingCSP.Unif.UNHeight
public import RingCSP.Unif.UConst

@[expose] public section

namespace RingCSP.Unif

open RingCSPSpec RingCSP.Rcsp RingCSP.Alg

variable (c1 : ℕ)

private theorem UZComb_stable (n : UNode) (f : ℕ) (hf : (uTree c1).height n ≤ f) :
    (uTree c1).uwork f n = uwz c1 n :=
  (uTree c1).uwork_stable n (fun m _ => uTree_heightOK c1 m) n .refl f hf

private theorem UZComb_succ (n : UNode) (hnl : ¬ (uTree c1).IsLeaf n) :
    ∃ m, (uTree c1).height n = m + 1 ∧
      ∀ k < (uTree c1).arity n, (uTree c1).uwork m ((uTree c1).child n k) =
        uwz c1 ((uTree c1).child n k) := by
  obtain ⟨hpos, hch⟩ := (uTree_heightOK c1 n).1 hnl
  refine ⟨(uTree c1).height n - 1, by omega, fun k hk => UZComb_stable c1 _ _ ?_⟩
  have := hch k hk
  omega

private theorem UZComb_sum (n : UNode) (hk : (uTree c1).kind n = .sum) :
    uwz c1 n = 1 + ∑ k ∈ Finset.range ((uTree c1).arity n), uwz c1 ((uTree c1).child n k) := by
  obtain ⟨m, hm, hc⟩ := UZComb_succ c1 n (by simp [UTree.IsLeaf, hk])
  unfold uwz
  rw [hm]
  simp only [UTree.uwork, hk]
  congr 1
  exact Finset.sum_congr rfl fun k hk' => hc k (Finset.mem_range.1 hk')

private theorem UZComb_prod (n : UNode) (hk : (uTree c1).kind n = .prod) :
    uwz c1 n = 1 + ∑ k ∈ Finset.range ((uTree c1).arity n), uwz c1 ((uTree c1).child n k) := by
  obtain ⟨m, hm, hc⟩ := UZComb_succ c1 n (by simp [UTree.IsLeaf, hk])
  unfold uwz
  rw [hm]
  simp only [UTree.uwork, hk]
  congr 1
  exact Finset.sum_congr rfl fun k hk' => hc k (Finset.mem_range.1 hk')

private theorem UZComb_choose (n : UNode) (hk : (uTree c1).kind n = .choose) :
    (uTree c1).argminIdx n < (uTree c1).arity n ∧
    uwz c1 n = (uTree c1).arity n + 1 + uwz c1 ((uTree c1).child n ((uTree c1).argminIdx n)) := by
  have hlt := (uTree c1).argminIdx_lt n ((uTree_heightOK c1 n).2 hk)
  obtain ⟨m, hm, hc⟩ := UZComb_succ c1 n (by simp [UTree.IsLeaf, hk])
  refine ⟨hlt, ?_⟩
  unfold uwz
  rw [hm]
  simp only [UTree.uwork, hk]
  rw [hc _ hlt]
  rfl

private theorem UZComb_const (n : UNode) (hk : (uTree c1).kind n = .const) :
    uwz c1 n = (emitConst (O := UO) ((uTree c1).cval n) 0).length := by
  unfold uwz
  cases (uTree c1).height n <;> simp [UTree.uwork, hk]

private theorem UZComb_eval (n : UNode) (hk : (uTree c1).kind n = .eval) : uwz c1 n = 1 := by
  unfold uwz
  cases (uTree c1).height n <;> simp [UTree.uwork, hk]

private theorem UZComb_sum_le (a t : ℕ) (f : ℕ → ℕ) (h : ∀ k < a, f k ≤ t) :
    ∑ k ∈ Finset.range a, f k ≤ a * t := by
  calc ∑ k ∈ Finset.range a, f k ≤ ∑ _k ∈ Finset.range a, t :=
        Finset.sum_le_sum fun k hk => h k (Finset.mem_range.1 hk)
    _ = a * t := by simp

theorem uwz_ev (q : UO) : uwz c1 (.ev q) = 1 :=
  UZComb_eval c1 _ rfl

theorem uwz_cst (v : ℤ) : uwz c1 (.cst v) = (emitConst (O := UO) v 0).length :=
  UZComb_const c1 _ rfl

private theorem UZComb_cst0 : uwz c1 (.cst 0) = 1 := by
  rw [uwz_cst]
  simp [emitConst, emitNat]

theorem uwz_rtSumS (sd : SData) (c : ℕ) (w : List ℕ) :
    uwz c1 (.rtSumS sd c w) = 1 + cProd sd c := by
  rw [UZComb_sum c1 _ rfl]
  congr 1
  change ∑ k ∈ Finset.range (cProd sd c), uwz c1 (UNode.child c1 (.rtSumS sd c w) k) = _
  rw [Finset.sum_congr rfl (g := fun _ => 1)]
  · simp
  intro k _
  simp only [UNode.child]
  split_ifs
  · exact uwz_ev c1 _
  · exact UZComb_cst0 c1

theorem uwz_vertexNode_amp (T : List (List ℕ)) (s : ℕ) (tab : PTab) (K : ℕ) (pi : List ℕ)
    (ctx : UCtx) (v : ℕ) (w : List ℕ) (t B₀ : ℕ)
    (ht : ∀ A z, A < pi.length * pi.length → uwz c1 (UNode.oracleNode ctx A z) ≤ t)
    (hL : ∀ q a b ℓ, |LfU T tab pi.length s q a b ℓ| ≤ 2 ^ B₀)
    (hR : ∀ q a b ℓ, |RfU T tab pi.length s q a b ℓ| ≤ 2 ^ B₀) :
    uwz c1 (UNode.vertexNode (.amp T s tab K pi) ctx v w) ≤ max t (2 * B₀ + 3) := by
  have hc : ∀ z : ℤ, |z| ≤ 2 ^ B₀ → uwz c1 (.cst z) ≤ 2 * B₀ + 3 := by
    intro z hz
    rw [uwz_cst]
    have h1 := emitConst_length_le (O := UO) z 0
    have h2 : Nat.size z.natAbs ≤ B₀ + 1 := by
      rw [Nat.size_le]
      have : (z.natAbs : ℤ) ≤ 2 ^ B₀ := by rw [Int.natCast_natAbs]; exact hz
      have : z.natAbs ≤ 2 ^ B₀ := by exact_mod_cast this
      rw [pow_succ]
      have := Nat.one_le_two_pow (n := B₀)
      omega
    omega
  simp only [UNode.vertexNode]
  split_ifs with h1 h2
  · exact le_max_of_le_left (ht _ _ h1)
  · exact le_max_of_le_right (hc _ (hL _ _ _ _))
  · exact le_max_of_le_right (hc _ (hR _ _ _ _))

private theorem UZComb_lineProd (fr : UFrame) (ctx : UCtx) (a : ℕ) (w : List ℕ) (y tv : ℕ)
    (hv : ∀ v w', v ∈ members fr.bN fr.mu a → uwz c1 (UNode.vertexNode fr ctx v w') ≤ tv) :
    uwz c1 (.lineProd fr ctx a w y) ≤ 1 + (members fr.bN fr.mu a).length * tv := by
  rw [UZComb_prod c1 _ rfl]
  gcongr
  apply UZComb_sum_le
  intro i hi
  apply hv
  change i < (members fr.bN fr.mu a).length at hi
  rw [List.getD_eq_getElem _ _ hi]
  exact List.getElem_mem hi

theorem uwz_lineSum_le (fr : UFrame) (ctx : UCtx) (a : ℕ) (w : List ℕ) (tv : ℕ)
    (hv : ∀ v w', v ∈ members fr.bN fr.mu a → uwz c1 (UNode.vertexNode fr ctx v w') ≤ tv) :
    uwz c1 (.lineSum fr ctx a w) ≤ 1 + fr.lineD a a * (1 + (members fr.bN fr.mu a).length * tv) := by
  rw [UZComb_sum c1 _ rfl]
  gcongr
  exact UZComb_sum_le _ _ _ fun y _ => UZComb_lineProd c1 fr ctx a w y tv hv

private theorem UZComb_classProd (fr : UFrame) (ctx : UCtx) (A : ℕ) (z : List ℕ) (y tl : ℕ)
    (hl : ∀ a w, a ∈ members fr.g fr.piF A → uwz c1 (.lineSum fr ctx a w) ≤ tl) :
    uwz c1 (.classProd fr ctx A z y) ≤ 1 + (members fr.g fr.piF A).length * tl := by
  rw [UZComb_prod c1 _ rfl]
  gcongr
  apply UZComb_sum_le
  intro i hi
  apply hl
  change i < (members fr.g fr.piF A).length at hi
  rw [List.getD_eq_getElem _ _ hi]
  exact List.getElem_mem hi

theorem uwz_classSum_le (fr : UFrame) (ctx : UCtx) (A : ℕ) (z : List ℕ) (tl : ℕ)
    (hl : ∀ a w, a ∈ members fr.g fr.piF A → uwz c1 (.lineSum fr ctx a w) ≤ tl) :
    uwz c1 (.classSum fr ctx A z) ≤ 1 + fr.d A A * (1 + (members fr.g fr.piF A).length * tl) := by
  rw [UZComb_sum c1 _ rfl]
  gcongr
  exact UZComb_sum_le _ _ _ fun y _ => UZComb_classProd c1 fr ctx A z y tl hl

theorem uwz_znf_brute_le (ks : List (ℕ × ℕ)) (fr : UFrame) (ctx : UCtx)
    (h : ampOKU ks fr = false) (t : ℕ)
    (ht : ∀ A z, A < fr.K → uwz c1 (UNode.oracleNode (fr :: ctx) A z) ≤ t) :
    uwz c1 (.znf ks (fr :: ctx)) ≤ 1 + fr.shape.cdProd (fun _ => 0) 0 0 * (1 + fr.K * t) := by
  rw [UZComb_sum c1 _ rfl]
  have ha : (uTree c1).arity (.znf ks (fr :: ctx)) = fr.shape.cdProd (fun _ => 0) 0 0 := by
    simp [uTree, UNode.arity, h]
  rw [ha]
  gcongr
  apply UZComb_sum_le
  intro y _
  have hc : (uTree c1).child (.znf ks (fr :: ctx)) y = .bfProd y (fr :: ctx) := by
    simp [uTree, UNode.child, h]
  rw [hc, UZComb_prod c1 _ rfl]
  gcongr
  apply UZComb_sum_le
  intro a ha
  exact ht _ _ ha

theorem uwz_znf_amp_le (ks : List (ℕ × ℕ)) (fr : UFrame) (ctx : UCtx) (h : ampOKU ks fr = true)
    (ts : ℕ)
    (hs : ∀ s < (piecesTab c1 (lamFr fr)).N ^ nRect (ks.headD (0, 0)).2,
      uwz c1 (.sigma ks (piecesTab c1 (lamFr fr)) s (fr :: ctx)) ≤ ts) :
    uwz c1 (.znf ks (fr :: ctx)) ≤
      2 + (piecesTab c1 (lamFr fr)).N ^ nRect (ks.headD (0, 0)).2 * ts := by
  rw [UZComb_sum c1 _ rfl]
  have ha : (uTree c1).arity (.znf ks (fr :: ctx)) = 1 := by
    simp [uTree, UNode.arity, h]
  have hc : (uTree c1).child (.znf ks (fr :: ctx)) 0 =
      .ampSum ks (piecesTab c1 (lamFr fr)) (fr :: ctx) := by
    simp [uTree, UNode.child, h]
  rw [ha, Finset.sum_range_one, hc, UZComb_sum c1 _ rfl]
  have := UZComb_sum_le _ _ _ hs
  change 1 + (1 + ∑ k ∈ Finset.range ((piecesTab c1 (lamFr fr)).N ^ nRect (ks.headD (0, 0)).2),
    uwz c1 (.sigma ks (piecesTab c1 (lamFr fr)) k (fr :: ctx))) ≤ _
  omega

theorem uwz_sigma_le (K' g' : ℕ) (ks : List (ℕ × ℕ)) (tab : PTab) (s : ℕ) (fr : UFrame)
    (ctx : UCtx) (hK : 1 ≤ K') (k₀ : ℕ) (hk₀ : k₀ < K' ^ g') (tc : ℕ)
    (hc : ∀ k < K' ^ g',
      (ampFrame ((K', g') :: ks) tab s fr k).score ≤ (ampFrame ((K', g') :: ks) tab s fr k₀).score →
      uwz c1 (.znf ks (ampFrame ((K', g') :: ks) tab s fr k :: fr :: ctx)) ≤ tc) :
    uwz c1 (.sigma ((K', g') :: ks) tab s (fr :: ctx)) ≤ K' ^ g' + 1 + tc := by
  have hk : (uTree c1).kind (.sigma ((K', g') :: ks) tab s (fr :: ctx)) = .choose := by
    simp [uTree, UNode.kind, sigOKU, hK]
  obtain ⟨hlt, heq⟩ := UZComb_choose c1 _ hk
  have hle := (uTree c1).argminIdx_le (.sigma ((K', g') :: ks) tab s (fr :: ctx)) k₀ hk₀
  rw [heq]
  change K' ^ g' + 1 + _ ≤ _
  gcongr
  exact hc _ hlt hle

theorem uwz_root_le (K g : ℕ) (ks : List (ℕ × ℕ)) (sd : SData) (hK : 1 ≤ K) (k₀ : ℕ)
    (hk₀ : k₀ < K ^ (K ^ 6)) (tc : ℕ)
    (hc : ∀ k < K ^ (K ^ 6), (genFrameU sd K k).score ≤ (genFrameU sd K k₀).score →
      uwz c1 (.znf ks [genFrameU sd K k]) ≤ tc) :
    uwz c1 (.root ((K, g) :: ks) sd) ≤ K ^ (K ^ 6) + 1 + tc := by
  have hk : (uTree c1).kind (.root ((K, g) :: ks) sd) = .choose := by
    simp [uTree, UNode.kind, rootOKU, hK]
  obtain ⟨hlt, heq⟩ := UZComb_choose c1 _ hk
  have hle := (uTree c1).argminIdx_le (.root ((K, g) :: ks) sd) k₀ hk₀
  rw [heq]
  change K ^ (K ^ 6) + 1 + _ ≤ _
  gcongr
  exact hc _ hlt hle

end RingCSP.Unif
