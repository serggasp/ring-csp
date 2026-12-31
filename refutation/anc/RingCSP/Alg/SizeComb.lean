module

public import RingCSP.Alg.SizeDefs
public import RingCSP.Alg.NodeHeight
public import RingCSP.Alg.TreeSem

@[expose] public section

namespace RingCSP.Alg

open RingCSP.Rcsp RingCSP.Front

/-! ### Levels -/

theorem ksOf_zero : ksOf 0 = [Kseq 0] := by
  simp [ksOf, List.range_succ]

theorem ksOf_succ (j : ℕ) : ksOf (j + 1) = Kseq (j + 1) :: ksOf j := by
  simp [ksOf, List.range_succ]

theorem ksOf_headD (j : ℕ) : (ksOf j).headD 0 = Kseq j := by
  simp [ksOf, List.range_succ]

theorem ksOf_tail_succ (j : ℕ) : (ksOf (j + 1)).tail = ksOf j := by
  simp [ksOf_succ]

/-! ### Fuel -/

/-- Any fuel at least the height gives `tsz`. -/
theorem tsz_of_le (f : ℕ) (n : Node) (h : rcspTree.height n ≤ f) : rcspTree.tsize f n = tsz n := by
  have h1 := rcspTree.tsize_stable n (fun m _ => heightOK_all m) n TreeSpec.Reach.refl f h
  unfold tsz
  exact h1

theorem one_le_tsz (n : Node) : 1 ≤ tsz n := by
  unfold tsz
  exact rcspTree.one_le_tsize _ n

private theorem SizeComb_sumprod_le (n : Node)
    (hk : rcspTree.kind n = Kind.sum ∨ rcspTree.kind n = Kind.prod) (t : ℕ)
    (ht : ∀ k < rcspTree.arity n, tsz (rcspTree.child n k) ≤ t) :
    tsz n ≤ 1 + rcspTree.arity n * t := by
  have hne : rcspTree.kind n ≠ Kind.leaf := by
    rcases hk with h | h <;> rw [h] <;> decide
  have hH := heightOK_all n
  unfold TreeSpec.HeightOK at hH
  obtain ⟨hp, hchild⟩ := hH.1 hne
  obtain ⟨f, hf⟩ : ∃ f, rcspTree.height n = f + 1 := ⟨rcspTree.height n - 1, by omega⟩
  have key : ∀ k < rcspTree.arity n, rcspTree.tsize f (rcspTree.child n k) ≤ t := by
    intro k hk'
    have h2 := hchild k hk'
    rw [tsz_of_le f (rcspTree.child n k) (by omega)]
    exact ht k hk'
  unfold tsz
  rw [hf]
  exact rcspTree.tsize_sum_le f n hk t key

private theorem SizeComb_choose_arg (n : Node) (hk : rcspTree.kind n = Kind.choose)
    (hpos : 0 < rcspTree.arity n) (k₀ : ℕ) (hk₀ : k₀ < rcspTree.arity n) (tc : ℕ)
    (hc : ∀ k < rcspTree.arity n, rcspTree.score n k ≤ rcspTree.score n k₀ →
      tsz (rcspTree.child n k) ≤ tc) :
    tsz n ≤ rcspTree.arity n + 1 + tc := by
  have hH := heightOK_all n
  unfold TreeSpec.HeightOK at hH
  have hne : rcspTree.kind n ≠ Kind.leaf := by
    rw [hk]; decide
  obtain ⟨hp, hchild⟩ := hH.1 hne
  obtain ⟨f, hf⟩ : ∃ f, rcspTree.height n = f + 1 := ⟨rcspTree.height n - 1, by omega⟩
  have hlt := rcspTree.argminIdx_lt n hpos
  have hle := rcspTree.argminIdx_le n k₀ hk₀
  have hcb : tsz (rcspTree.child n (rcspTree.argminIdx n)) ≤ tc := hc _ hlt hle
  have hfs : rcspTree.height (rcspTree.child n (rcspTree.argminIdx n)) ≤ f := by
    have := hchild _ hlt
    omega
  have e1 : rcspTree.tsize (f + 1) n
      = rcspTree.arity n + 1 + rcspTree.tsize f (rcspTree.child n (rcspTree.argminIdx n)) := by
    simp only [TreeSpec.tsize, hk]
  unfold tsz
  rw [hf, e1, tsz_of_le f _ hfs]
  omega

private theorem SizeComb_getD_mem (l : List ℕ) (i : ℕ) (hi : i < l.length) :
    l.getD i 0 ∈ l := by
  simp [List.getD_eq_getElem?_getD, hi]

/-! ### Leaves and vertices -/

theorem tsz_leaf (v : ℤ) : tsz (Node.leaf v) = 1 := by
  unfold tsz
  simp [rcspTree, Node.height, TreeSpec.tsize]

theorem tsz_rtSum (G : RCNF) (c : ℕ) (w : List ℕ) :
    tsz (Node.rtSum G c w) = 1 + 2 ^ (scopeL G.scopes c).length := by
  have hh : rcspTree.height (Node.rtSum G c w) = 0 + 1 := rfl
  unfold tsz
  rw [hh]
  simp [TreeSpec.tsize, rcspTree, Node.kind, Node.arity]

theorem tsz_vertexNode_gen (G : RCNF) (K : ℕ) (pi : List ℕ) (ctx : Ctx) (v : ℕ) (w : List ℕ) :
    tsz (Node.vertexNode (.gen G K pi) ctx v w) = 1 + 2 ^ (scopeL G.scopes v).length := by
  exact tsz_rtSum G v w

/-- A vertex of an amplification frame is a cell (an oracle of the context below) or a
constraint leaf. -/
theorem tsz_vertexNode_amp (T : List (List ℕ)) (s K : ℕ) (pi : List ℕ) (ctx : Ctx) (v : ℕ)
    (w : List ℕ) (t : ℕ)
    (ht : ∀ A z, A < pi.length * pi.length → tsz (Node.oracleNode ctx A z) ≤ t) :
    tsz (Node.vertexNode (.amp T s K pi) ctx v w) ≤ max t 1 := by
  simp only [Node.vertexNode]
  split_ifs with h1 h2
  · exact le_trans (ht _ _ h1) (le_max_left _ _)
  · rw [tsz_leaf]; exact le_max_right _ _
  · rw [tsz_leaf]; exact le_max_right _ _

/-! ### Merge nodes -/

/-- A line: a sum over the inner assignments of the line of products over its vertices. -/
theorem tsz_lineSum_le (fr : Frame) (ctx : Ctx) (a : ℕ) (w : List ℕ) (tv : ℕ)
    (hv : ∀ v w', v ∈ members fr.bN fr.mu a → tsz (Node.vertexNode fr ctx v w') ≤ tv) :
    tsz (Node.lineSum fr ctx a w) ≤
      1 + fr.lineD a a * (1 + (members fr.bN fr.mu a).length * tv) := by
  have hprod : ∀ k, k < fr.lineD a a →
      tsz (Node.lineProd fr ctx a w k) ≤ 1 + (members fr.bN fr.mu a).length * tv := by
    intro k _
    have hk2 : rcspTree.kind (Node.lineProd fr ctx a w k) = Kind.prod := rfl
    exact SizeComb_sumprod_le _ (Or.inr hk2) tv (fun i hi => by
      have hi' : i < (members fr.bN fr.mu a).length := hi
      exact hv ((members fr.bN fr.mu a).getD i 0) _ (SizeComb_getD_mem _ i hi'))
  exact SizeComb_sumprod_le (Node.lineSum fr ctx a w) (Or.inl rfl)
    (1 + (members fr.bN fr.mu a).length * tv) (fun k hk' => hprod k hk')

/-- A class: a sum over the inner assignments of the class of products over its lines. -/
theorem tsz_classSum_le (fr : Frame) (ctx : Ctx) (A : ℕ) (z : List ℕ) (tl : ℕ)
    (hl : ∀ a w, a ∈ members fr.g fr.piF A → tsz (Node.lineSum fr ctx a w) ≤ tl) :
    tsz (Node.classSum fr ctx A z) ≤
      1 + fr.d A A * (1 + (members fr.g fr.piF A).length * tl) := by
  have hprod : ∀ k, k < fr.d A A →
      tsz (Node.classProd fr ctx A z k) ≤ 1 + (members fr.g fr.piF A).length * tl := by
    intro k _
    have hk2 : rcspTree.kind (Node.classProd fr ctx A z k) = Kind.prod := rfl
    exact SizeComb_sumprod_le _ (Or.inr hk2) tl (fun i hi => by
      have hi' : i < (members fr.g fr.piF A).length := hi
      exact hl ((members fr.g fr.piF A).getD i 0) _ (SizeComb_getD_mem _ i hi'))
  exact SizeComb_sumprod_le (Node.classSum fr ctx A z) (Or.inl rfl)
    (1 + (members fr.g fr.piF A).length * tl) (fun k hk' => hprod k hk')

/-- The product over the classes of one brute-force assignment. -/
theorem tsz_bfProd_le (y : ℕ) (fr : Frame) (ctx : Ctx) (t : ℕ)
    (ht : ∀ A z, A < fr.K → tsz (Node.oracleNode (fr :: ctx) A z) ≤ t) :
    tsz (Node.bfProd y (fr :: ctx)) ≤ 1 + fr.K * t := by
  have hk : rcspTree.kind (Node.bfProd y (fr :: ctx)) = Kind.prod := rfl
  exact SizeComb_sumprod_le _ (Or.inr hk) t (fun k hk' => ht k _ hk')

/-- The number of brute-force assignments is the product of the class sizes over the pairs. -/
theorem shape_cdProd_eq (fr : Frame) :
    fr.shape.cdProd (fun _ => 0) 0 0 = ((pairs fr.K).map fun e => fr.d e.1 e.2).prod := by
  simp [Frame.shape, shapeCG, CG.cdProd, edgesOver]

/-- A brute-force `znf` node. -/
theorem tsz_znf_brute_le (ks : List ℕ) (fr : Frame) (ctx : Ctx) (h : ampOK ks fr = false)
    (t : ℕ) (ht : ∀ A z, A < fr.K → tsz (Node.oracleNode (fr :: ctx) A z) ≤ t) :
    tsz (Node.znf ks (fr :: ctx)) ≤ 1 + fr.shape.cdProd (fun _ => 0) 0 0 * (1 + fr.K * t) := by
  have hk : rcspTree.kind (Node.znf ks (fr :: ctx)) = Kind.sum := rfl
  have hc : ∀ k, rcspTree.child (Node.znf ks (fr :: ctx)) k = Node.bfProd k (fr :: ctx) := by
    intro k
    simp [rcspTree, Node.child, h]
  have ha : rcspTree.arity (Node.znf ks (fr :: ctx)) = fr.shape.cdProd (fun _ => 0) 0 0 := by
    simp [rcspTree, Node.arity, h]
  have hA := SizeComb_sumprod_le (Node.znf ks (fr :: ctx)) (Or.inl hk) (1 + fr.K * t)
    (fun k _ => by
      rw [hc k]
      exact tsz_bfProd_le k fr ctx t ht)
  rw [ha] at hA
  exact hA

/-- An amplification `znf` node: a sum over the piece choices of `sigma` nodes. -/
theorem tsz_znf_amp_le (ks : List ℕ) (fr : Frame) (ctx : Ctx) (h : ampOK ks fr = true)
    (ts : ℕ) (hs : ∀ s < 2 ^ nRect (ks.headD 0 ^ 6), tsz (Node.sigma ks s (fr :: ctx)) ≤ ts) :
    tsz (Node.znf ks (fr :: ctx)) ≤ 1 + 2 ^ nRect (ks.headD 0 ^ 6) * ts := by
  have hk : rcspTree.kind (Node.znf ks (fr :: ctx)) = Kind.sum := rfl
  have hc : ∀ k, rcspTree.child (Node.znf ks (fr :: ctx)) k = Node.sigma ks k (fr :: ctx) := by
    intro k
    simp [rcspTree, Node.child, h]
  have ha : rcspTree.arity (Node.znf ks (fr :: ctx)) = 2 ^ nRect (ks.headD 0 ^ 6) := by
    simp [rcspTree, Node.arity, h]
  have hA := SizeComb_sumprod_le (Node.znf ks (fr :: ctx)) (Or.inl hk) ts
    (fun k hk' => by
      rw [hc k]
      apply hs k
      rw [ha] at hk'
      exact hk')
  rw [ha] at hA
  exact hA

/-! ### Choose nodes -/

/-- A `sigma` node pays its scan and the size of its argmin child; it suffices to bound the
children whose score is at most that of one candidate `k₀`. -/
theorem tsz_sigma_le (K' : ℕ) (ks : List ℕ) (s : ℕ) (fr : Frame) (ctx : Ctx) (hK : 1 ≤ K')
    (k₀ : ℕ) (hk₀ : k₀ < K' ^ (K' ^ 6)) (tc : ℕ)
    (hc : ∀ k < K' ^ (K' ^ 6),
      (sigFrame (K' :: ks) s fr k).score ≤ (sigFrame (K' :: ks) s fr k₀).score →
      tsz (Node.znf ks (sigFrame (K' :: ks) s fr k :: fr :: ctx)) ≤ tc) :
    tsz (Node.sigma (K' :: ks) s (fr :: ctx)) ≤ K' ^ (K' ^ 6) + 1 + tc := by
  have hK' : 0 < K' := by omega
  have hk : rcspTree.kind (Node.sigma (K' :: ks) s (fr :: ctx)) = Kind.choose := by
    simp [rcspTree, Node.kind, sigOK, hK]
  exact SizeComb_choose_arg (Node.sigma (K' :: ks) s (fr :: ctx)) hk (pow_pos hK' _)
    k₀ hk₀ tc hc

/-- The root pays its scan and the size of its argmin child. -/
theorem tsz_root_le (K : ℕ) (ks : List ℕ) (G : RCNF) (hK : 1 ≤ K) (k₀ : ℕ)
    (hk₀ : k₀ < K ^ (K ^ 6)) (tc : ℕ)
    (hc : ∀ k < K ^ (K ^ 6), (genFrame G K k).score ≤ (genFrame G K k₀).score →
      tsz (Node.znf ks [genFrame G K k]) ≤ tc) :
    tsz (Node.root (K :: ks) G) ≤ K ^ (K ^ 6) + 1 + tc := by
  have hK' : 0 < K := by omega
  have hk : rcspTree.kind (Node.root (K :: ks) G) = Kind.choose := by
    simp [rcspTree, Node.kind, rootOK, hK]
  exact SizeComb_choose_arg (Node.root (K :: ks) G) hk (pow_pos hK' _)
    k₀ hk₀ tc hc

end RingCSP.Alg
