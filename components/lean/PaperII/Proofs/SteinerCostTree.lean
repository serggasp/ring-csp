/-
Proof of `cor:steiner-cost-values (ii)` (`PaperII.Batch3.CorSteinerCostValuesII`). Does not depend
on `TandonHyp`.

Core (on any finite vertex type, with `G_i` the edges of class `≤ i`):
* `tree_ge`: a spanning tree `T ≤ G` has at most `|V| - k(G_i)` edges of class `≤ i` (a forest in
  `G_i`) and exactly `|V| - 1` edges, so by Abel summation (`abel`) and `w` increasing its cost is at
  least `Σ_i w_i (k(G_{i-1}) - k(G_i))`.
* `tree_eq`: nested spanning forests of `G_0 ≤ G_1 ≤ ⋯` (Kruskal) give a spanning tree with exactly
  `|V| - k(G_i)` edges of class `≤ i`, so with cost `Σ_i w_i (k(G_{i-1}) - k(G_i))`.
Then the trees of `G` containing `K` and meeting `𝓕` correspond to their vertex sets `U`, which are
the sets counted in (i) with `a_r = 1`.
-/
import PaperII.Proofs.ConnTools

namespace PaperII.Batch3.SteinerTreeProof

open PaperII PaperII.Batch1 PaperII.Batch2 PaperII.Batch3 SimpleGraph

/-! ## Abel summation -/

lemma abel (W Z : ℕ → ℝ) (N : ℕ) (hW : ∀ i, i + 1 < N → W i ≤ W (i + 1)) (hZ : ∀ i, 0 ≤ Z i) :
    ∀ m, 1 ≤ m → m ≤ N →
      ∑ i ∈ Finset.range m, W i * (Z i - (if i = 0 then 0 else Z (i - 1))) ≤ W (m - 1) * Z (m - 1)
  | 0, h, _ => by omega
  | 1, _, _ => by simp
  | m + 2, _, hm => by
    rw [Finset.sum_range_succ]
    have ih := abel W Z N hW hZ (m + 1) (by omega) (by omega)
    simp only [show m + 1 - 1 = m by omega] at ih
    simp only [show m + 2 - 1 = m + 1 by omega, if_neg (show m + 1 ≠ 0 by omega),
      show m + 1 - 1 = m by omega]
    have h1 := mul_le_mul_of_nonneg_right (hW m (by omega)) (hZ m)
    nlinarith

/-! ## Core -/

section Core

open Classical

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (r : ℕ) (c : Sym2 V → Fin r)

/-- `G_i`: the edges of class `≤ i`. -/
def Gs (i : ℕ) : SimpleGraph V := G.deleteEdges {e | i < (c e : ℕ)}

/-- `k(G_i)`. -/
noncomputable def kk (i : ℕ) : ℕ := Nat.card (Gs G r c i).ConnectedComponent

/-- The number of edges of `F` of class `≤ i`. -/
noncomputable def cnt (F : SimpleGraph V) (i : ℕ) : ℕ :=
  (Finset.univ.filter fun e : Sym2 V => e ∈ F.edgeSet ∧ (c e : ℕ) ≤ i).card

variable {G r c}

lemma cnt_eq_ncard (F : SimpleGraph V) (i : ℕ) :
    cnt r c F i = (F.deleteEdges {e | i < (c e : ℕ)}).edgeSet.ncard := by
  rw [edgeSet_deleteEdges, cnt, ← Set.ncard_coe_finset]
  congr 1; ext e; simp [not_lt]

lemma forest_card (F : SimpleGraph V) (hF : F.IsAcyclic) :
    F.edgeSet.ncard + Nat.card F.ConnectedComponent = Nat.card V :=
  hF.ncard_edgeSet_add_card_connectedComponent

lemma cnt_le (T : SimpleGraph V) (hT : T.IsAcyclic) (hTG : T ≤ G) (i : ℕ) :
    cnt r c T i + kk G r c i ≤ Nat.card V := by
  rw [cnt_eq_ncard]
  have hF : (T.deleteEdges {e | i < (c e : ℕ)}).IsAcyclic := hT.anti (deleteEdges_le _)
  have h1 := forest_card _ hF
  have h2 : kk G r c i ≤ Nat.card (T.deleteEdges {e | i < (c e : ℕ)}).ConnectedComponent :=
    ConnectedComponent.card_le_card_of_le (deleteEdges_mono hTG)
  omega

lemma Gs_top (i : ℕ) (hi : r ≤ i + 1) : Gs G r c i = G := by
  ext u v
  simp only [Gs, deleteEdges_adj, Set.mem_setOf_eq, not_lt, and_iff_left_iff_imp]
  intro _; have := (c s(u, v)).isLt; omega

lemma cnt_top (F : SimpleGraph V) (i : ℕ) (hi : r ≤ i + 1) : cnt r c F i = F.edgeSet.ncard := by
  rw [cnt_eq_ncard]
  congr 2
  rw [deleteEdges_eq_self, Set.disjoint_left]
  intro e _ he
  have := (c e).isLt
  simp only [Set.mem_setOf_eq] at he
  omega

lemma kk_eq_of_reach (F : SimpleGraph V) (i : ℕ) (h : F.Reachable = (Gs G r c i).Reachable) :
    Nat.card F.ConnectedComponent = kk G r c i := by
  unfold kk
  show Nat.card (Quot F.Reachable) = Nat.card (Quot (Gs G r c i).Reachable)
  rw [h]

open Finset in
lemma cnt_split (F : SimpleGraph V) (i : ℕ) :
    cnt r c F i = (if i = 0 then 0 else cnt r c F (i - 1)) +
      (univ.filter fun e : Sym2 V => e ∈ F.edgeSet ∧ (c e : ℕ) = i).card := by
  unfold cnt
  rw [← Finset.card_filter_add_card_filter_not (p := fun e : Sym2 V => (c e : ℕ) = i),
    Finset.filter_filter, Finset.filter_filter, add_comm]
  congr 1
  · split_ifs with h
    · subst h
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro e _; omega
    · congr 1; ext e; simp only [mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, by omega⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by omega⟩, by omega⟩
  · congr 1; ext e; simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨⟨h1, h3.le⟩, h3⟩

lemma cost_eq (W : ℕ → ℝ) (T : SimpleGraph V) :
    ∑ e ∈ Finset.univ.filter (· ∈ T.edgeSet), W (c e) =
      ∑ i ∈ Finset.range r, W i * ((cnt r c T i : ℝ) - (if i = 0 then 0 else (cnt r c T (i - 1) : ℝ))) := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun e : Sym2 V => ((c e : ℕ)))
    (t := Finset.range r) (fun e _ => Finset.mem_range.mpr (c e).isLt)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.filter_filter]
  have : ∀ e ∈ Finset.univ.filter (fun e : Sym2 V => e ∈ T.edgeSet ∧ (c e : ℕ) = i),
      W (c e) = W i := by
    intro e he; simp only [Finset.mem_filter] at he; rw [he.2.2]
  rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  have := cnt_split (c := c) T i
  split_ifs with h
  · rw [this, if_pos h]; push_cast; ring
  · rw [this, if_neg h]; push_cast; ring

/-- The value `Σ_i w_i (k(G_{i-1}) - k(G_i))`, `k(G_{-1}) = |V|`. -/
noncomputable def tval (G : SimpleGraph V) (r : ℕ) (c : Sym2 V → Fin r) (W : ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range r, W i *
    (((if i = 0 then Nat.card V else kk G r c (i - 1) : ℕ) : ℝ) - (kk G r c i : ℝ))

lemma tree_ge (W : ℕ → ℝ) (hW : ∀ i, i + 1 < r → W i ≤ W (i + 1)) (hr : 1 ≤ r)
    (T : SimpleGraph V) (hT : T.IsTree) (hTG : T ≤ G) :
    tval G r c W ≤ ∑ e ∈ Finset.univ.filter (· ∈ T.edgeSet), W (c e) := by
  rw [cost_eq]
  set Z : ℕ → ℝ := fun i => (Nat.card V : ℝ) - kk G r c i - cnt r c T i with hZ
  have hZ0 : ∀ i, 0 ≤ Z i := by
    intro i
    have := cnt_le (r := r) (c := c) T hT.isAcyclic hTG i
    simp only [hZ]
    have : ((cnt r c T i : ℕ) : ℝ) + (kk G r c i : ℝ) ≤ (Nat.card V : ℝ) := by exact_mod_cast this
    linarith
  have hlast : Z (r - 1) = 0 := by
    simp only [hZ]
    rw [cnt_top (c := c) T (r - 1) (by omega)]
    have h1 := hT.ncard_edgeSet_add_one
    have h2 : kk G r c (r - 1) = 1 := by
      unfold kk
      rw [Gs_top (r - 1) (by omega), card_connectedComponent_eq_one_iff]
      exact hT.connected.mono hTG
    rw [h2]
    have : (T.edgeSet.ncard : ℝ) + 1 = Nat.card V := by exact_mod_cast h1
    push_cast; linarith
  have key := abel W Z r hW hZ0 r hr le_rfl
  rw [hlast, mul_zero] at key
  unfold tval
  have : ∑ i ∈ Finset.range r, W i *
      (((if i = 0 then Nat.card V else kk G r c (i - 1) : ℕ) : ℝ) - (kk G r c i : ℝ)) -
      ∑ i ∈ Finset.range r, W i * ((cnt r c T i : ℝ) - (if i = 0 then 0 else (cnt r c T (i - 1) : ℝ))) =
      ∑ i ∈ Finset.range r, W i * (Z i - (if i = 0 then 0 else Z (i - 1))) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hZ]
    split_ifs <;> ring
  linarith

lemma chain (j : ℕ) (hj : j < r) :
    ∃ F : SimpleGraph V, F ≤ Gs G r c j ∧ F.IsAcyclic ∧ F.Reachable = (Gs G r c j).Reachable ∧
      ∀ i ≤ j, cnt r c F i + kk G r c i = Nat.card V := by
  have top : ∀ (j : ℕ) (F : SimpleGraph V), F ≤ Gs G r c j → F.IsAcyclic →
      F.Reachable = (Gs G r c j).Reachable → cnt r c F j + kk G r c j = Nat.card V := by
    intro j F hle hac hre
    have e1 : F.deleteEdges {e | j < (c e : ℕ)} = F := by
      rw [deleteEdges_eq_self, Set.disjoint_left]
      intro e he he'
      have := edgeSet_mono hle he
      rw [Gs, edgeSet_deleteEdges] at this
      exact this.2 he'
    rw [cnt_eq_ncard, e1, ← kk_eq_of_reach F j hre]
    exact forest_card F hac
  induction j with
  | zero =>
    obtain ⟨F, -, hle, hac, hre⟩ := (Gs G r c 0).exists_isAcyclic_reachable_eq_le_of_le_of_isAcyclic
      bot_le isAcyclic_bot
    refine ⟨F, hle, hac, hre, fun i hi => ?_⟩
    obtain rfl : i = 0 := by omega
    exact top 0 F hle hac hre
  | succ j ih =>
    obtain ⟨F, hle, hac, hre, hcnt⟩ := ih (by omega)
    have hmono : Gs G r c j ≤ Gs G r c (j + 1) := by
      refine deleteEdges_anti fun e he => ?_
      simp only [Set.mem_setOf_eq] at he ⊢; omega
    obtain ⟨F', hFF', hle', hac', hre'⟩ :=
      (Gs G r c (j + 1)).exists_isAcyclic_reachable_eq_le_of_le_of_isAcyclic (hle.trans hmono) hac
    refine ⟨F', hle', hac', hre', fun i hi => ?_⟩
    rcases Nat.lt_or_ge i (j + 1) with hi' | hi'
    · rw [← hcnt i (by omega)]
      congr 1
      unfold cnt
      congr 1
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨he, hc⟩
        refine ⟨?_, hc⟩
        by_contra hne
        induction e using Sym2.ind with
        | _ u v =>
        have huv : F'.Adj u v := he
        have hG : (Gs G r c j).Adj u v := by
          have := hle' huv
          simp only [Gs, deleteEdges_adj, Set.mem_setOf_eq, not_lt] at this ⊢
          exact ⟨this.1, by omega⟩
        have hreach : F.Reachable u v := by rw [hre]; exact hG.reachable
        have hsub : F ≤ F'.deleteEdges {s(u, v)} := by
          intro a b hab
          rw [deleteEdges_adj]
          refine ⟨hFF' hab, fun h => hne ?_⟩
          rw [Set.mem_singleton_iff] at h
          rw [← h]; exact hab
        exact (isAcyclic_iff_forall_adj_isBridge.mp hac' huv) (hreach.mono hsub)
      · rintro ⟨he, hc⟩; exact ⟨edgeSet_mono hFF' he, hc⟩
    · obtain rfl : i = j + 1 := by omega
      exact top (j + 1) F' hle' hac' hre'

lemma tree_eq (W : ℕ → ℝ) (hr : 1 ≤ r) (hG : G.Connected) :
    ∃ T : SimpleGraph V, T.IsTree ∧ T ≤ G ∧
      ∑ e ∈ Finset.univ.filter (· ∈ T.edgeSet), W (c e) = tval G r c W := by
  obtain ⟨F, hle, hac, hre, hcnt⟩ := chain (G := G) (c := c) (r - 1) (by omega)
  rw [Gs_top (r - 1) (by omega)] at hle hre
  have hconn : F.Connected := by
    rw [connected_iff]
    refine ⟨fun u v => ?_, hG.nonempty⟩
    rw [hre]; exact hG.preconnected u v
  refine ⟨F, ⟨hconn, hac⟩, hle, ?_⟩
  rw [cost_eq]
  unfold tval
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  congr 1
  have h1 := hcnt i (by omega)
  split_ifs with h
  · have : (cnt r c F i : ℝ) + kk G r c i = Nat.card V := by exact_mod_cast h1
    push_cast; linarith
  · have h2 := hcnt (i - 1) (by omega)
    have : (cnt r c F i : ℝ) + kk G r c i = Nat.card V := by exact_mod_cast h1
    have : (cnt r c F (i - 1) : ℝ) + kk G r c (i - 1) = Nat.card V := by exact_mod_cast h2
    linarith

end Core

/-! ## The instance -/

section Spec

open Classical

variable (X : VGraph) (r : ℕ) (ecl : Sym2 (Fin X.n) → Fin r)

/-- The class map on the edges of `G[S]`. -/
def cS (S : Set (Fin X.n)) (e : Sym2 ↥S) : Fin r := ecl (e.map Subtype.val)

/-- `w`, extended by `0` to `ℕ`. -/
noncomputable def Wf (w : Fin r → ℝ) (j : ℕ) : ℝ := if h : j < r then w ⟨j, h⟩ else 0

lemma Wf_mono (w : Fin r → ℝ) (hw : StrictMono w) (i : ℕ) (hi : i + 1 < r) : Wf r w i ≤ Wf r w (i + 1) := by
  simp only [Wf, dif_pos (show i < r by omega), dif_pos hi]
  exact hw.monotone (Fin.mk_le_mk.mpr (by omega))

lemma Wf_fin (w : Fin r → ℝ) (i : Fin r) : Wf r w i = w i := by simp [Wf, i.isLt]

lemma Gi_induce (S : Set (Fin X.n)) (i : Fin r) :
    (SteinerCost.Gi X r ecl i).induce S = Gs (X.G.induce S) r (cS X r ecl S) i := by
  ext a b
  simp [SteinerCost.Gi, Gs, cS]
  constructor
  · rintro ⟨-, (⟨h1, h2⟩ | ⟨h1, h2⟩)⟩
    · exact ⟨h1, h2⟩
    · exact ⟨h1.symm, by rwa [Sym2.eq_swap]⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1.ne, Or.inl ⟨h1, h2⟩⟩

lemma kInd_eq (S : Set (Fin X.n)) (i : Fin r) :
    kInd (SteinerCost.Gi X r ecl i) S = kk (X.G.induce S) r (cS X r ecl S) i := by
  unfold kInd kk; rw [Gi_induce]

/-- The tuple value of a set `U`. -/
noncomputable def tv (w : Fin r → ℝ) (U : Finset (Fin X.n)) : ℝ :=
  (costOf X.κ U : ℝ) + ∑ i : Fin r, w i *
    (((SteinerCost.aPrev r U.card (fun i => kInd (SteinerCost.Gi X r ecl i) (U : Set (Fin X.n))) i : ℕ) : ℝ) -
      ((fun i => kInd (SteinerCost.Gi X r ecl i) (U : Set (Fin X.n))) i : ℝ))

lemma tv_eq (w : Fin r → ℝ) (U : Finset (Fin X.n)) (S : Set (Fin X.n)) (hUS : (U : Set (Fin X.n)) = S) :
    tv X r ecl w U = costOf X.κ U + tval (X.G.induce S) r (cS X r ecl S) (Wf r w) := by
  subst hUS
  unfold tv tval
  congr 1
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Wf_fin]
  simp only [kInd_eq]
  congr 2
  unfold SteinerCost.aPrev
  split_ifs with h
  · simp
  · rfl

lemma sum_edges (H : X.G.Subgraph) (f : Sym2 (Fin X.n) → ℝ) :
    ∑ e ∈ Finset.univ.filter (· ∈ H.edgeSet), f e =
      ∑ e ∈ Finset.univ.filter (· ∈ H.coe.edgeSet), f (e.map Subtype.val) := by
  refine Eq.trans ?_ (Finset.sum_map (Finset.univ.filter (· ∈ H.coe.edgeSet))
    ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩ f)
  congr 1
  ext e
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk]
  rw [← H.image_coe_edgeSet_coe, Set.mem_image]

lemma conn_of (S : Set (Fin X.n)) (hr : 1 ≤ r)
    (h1 : ∀ i : Fin r, (i : ℕ) + 1 = r → kInd (SteinerCost.Gi X r ecl i) S = 1) :
    (X.G.induce S).Connected := by
  have := h1 ⟨r - 1, by omega⟩ (by simp only; omega)
  rw [kInd_eq] at this
  unfold kk at this
  rw [Gs_top _ (by simp only; omega)] at this
  exact card_connectedComponent_eq_one_iff.mp this

lemma good_of_conn (S : Set (Fin X.n)) (hS : (X.G.induce S).Connected) (i : Fin r)
    (hi : (i : ℕ) + 1 = r) : kInd (SteinerCost.Gi X r ecl i) S = 1 := by
  rw [kInd_eq]
  unfold kk
  rw [Gs_top _ (by omega)]
  exact card_connectedComponent_eq_one_iff.mpr hS

lemma tree_case (w : Fin r → ℝ) (hw : StrictMono w) (hr : 1 ≤ r) (H : X.G.Subgraph)
    (hH : H.coe.IsTree) :
    (∀ i : Fin r, (i : ℕ) + 1 = r →
      kInd (SteinerCost.Gi X r ecl i) ((Finset.univ.filter (· ∈ H.verts) : Finset (Fin X.n)) :
        Set (Fin X.n)) = 1) ∧
    tv X r ecl w (Finset.univ.filter (· ∈ H.verts)) ≤
      (costOf X.κ (Finset.univ.filter (· ∈ H.verts)) : ℝ) +
        ∑ e ∈ (Finset.univ.filter (· ∈ H.edgeSet) : Finset (Sym2 (Fin X.n))), w (ecl e) := by
  have hUS : ((Finset.univ.filter (· ∈ H.verts) : Finset (Fin X.n)) : Set (Fin X.n)) = H.verts := by
    ext; simp
  have hTG : H.coe ≤ X.G.induce H.verts := fun a b h => H.adj_sub h
  refine ⟨fun i hi => ?_, ?_⟩
  · rw [hUS]; exact good_of_conn X r ecl _ (hH.connected.mono hTG) i hi
  rw [tv_eq X r ecl w _ _ hUS, sum_edges]
  have key := tree_ge (c := cS X r ecl H.verts) (Wf r w) (Wf_mono r w hw) hr H.coe hH hTG
  have hsum : ∑ e ∈ Finset.univ.filter (· ∈ H.coe.edgeSet), w (ecl (e.map Subtype.val)) =
      ∑ e ∈ Finset.univ.filter (· ∈ H.coe.edgeSet), Wf r w (cS X r ecl H.verts e) := by
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Wf_fin]; rfl
  rw [hsum]
  exact (add_le_add_iff_left _).mpr key

/-- The subgraph of `G` given by a graph on `U` below `G[U]`. -/
def subOf (U : Finset (Fin X.n)) (T : SimpleGraph ↥(U : Set (Fin X.n)))
    (hT : T ≤ X.G.induce (U : Set (Fin X.n))) : X.G.Subgraph where
  verts := (U : Set (Fin X.n))
  Adj u v := ∃ (hu : u ∈ U) (hv : v ∈ U), T.Adj ⟨u, hu⟩ ⟨v, hv⟩
  adj_sub := by rintro u v ⟨hu, hv, h⟩; exact hT h
  edge_vert := by rintro u v ⟨hu, hv, h⟩; exact hu
  symm := ⟨by rintro u v ⟨hu, hv, h⟩; exact ⟨hv, hu, h.symm⟩⟩

lemma coe_subOf (U : Finset (Fin X.n)) (T : SimpleGraph ↥(U : Set (Fin X.n)))
    (hT : T ≤ X.G.induce (U : Set (Fin X.n))) : (subOf X U T hT).coe = T := by
  ext a b
  simp only [subOf]
  constructor
  · rintro ⟨_, _, h⟩; exact h
  · intro h; exact ⟨a.2, b.2, h⟩

lemma sum_edges_sub (U : Finset (Fin X.n)) (T : SimpleGraph ↥(U : Set (Fin X.n)))
    (hT : T ≤ X.G.induce (U : Set (Fin X.n))) (f : Sym2 (Fin X.n) → ℝ) :
    ∑ e ∈ Finset.univ.filter (· ∈ (subOf X U T hT).edgeSet), f e =
      ∑ e ∈ (Finset.univ : Finset (Sym2 ↥(U : Set (Fin X.n)))).filter (· ∈ T.edgeSet),
        f (e.map Subtype.val) := by
  refine Eq.trans ?_ (Finset.sum_map
    ((Finset.univ : Finset (Sym2 ↥(U : Set (Fin X.n)))).filter (· ∈ T.edgeSet))
    ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩ f)
  congr 1
  ext e
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk]
  rw [← (subOf X U T hT).image_coe_edgeSet_coe, coe_subOf, Set.mem_image]
  exact Iff.rfl

lemma tree_of (w : Fin r → ℝ) (hr : 1 ≤ r) (U : Finset (Fin X.n))
    (h1 : ∀ i : Fin r, (i : ℕ) + 1 = r → kInd (SteinerCost.Gi X r ecl i) (U : Set (Fin X.n)) = 1) :
    ∃ H : X.G.Subgraph, H.coe.IsTree ∧ H.verts = (U : Set (Fin X.n)) ∧
      tv X r ecl w U = (costOf X.κ (Finset.univ.filter (· ∈ H.verts)) : ℝ) +
        ∑ e ∈ (Finset.univ.filter (· ∈ H.edgeSet) : Finset (Sym2 (Fin X.n))), w (ecl e) := by
  obtain ⟨T, hT, hTG, hsum⟩ := tree_eq (c := cS X r ecl (U : Set (Fin X.n))) (Wf r w) hr
    (conn_of X r ecl _ hr h1)
  refine ⟨subOf X U T hTG, by rw [coe_subOf]; exact hT, rfl, ?_⟩
  have hU : (Finset.univ.filter (· ∈ (subOf X U T hTG).verts)) = U := by
    ext v; simp [subOf]
  rw [hU, tv_eq X r ecl w U _ rfl, sum_edges_sub, ← hsum]
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Wf_fin]; rfl

lemma tuple_of (K : Finset (Fin X.n)) (𝓕 : List (Finset (Fin X.n))) (w : Fin r → ℝ)
    (U : Finset (Fin X.n))
    (h1 : ∀ i : Fin r, (i : ℕ) + 1 = r → kInd (SteinerCost.Gi X r ecl i) (U : Set (Fin X.n)) = 1)
    (hK : K ⊆ U) (hF : ∀ F ∈ 𝓕, (U ∩ F).Nonempty) :
    tv X r ecl w U ∈ SteinerCost.tupleValues X r ecl K 𝓕 w := by
  refine ⟨U.card, costOf X.κ U, fun i => kInd (SteinerCost.Gi X r ecl i) (U : Set (Fin X.n)),
    fun i hi => h1 i hi, ?_, rfl⟩
  rw [SteinerCost.count]
  refine Finset.card_ne_zero.mpr ⟨U, ?_⟩
  rw [Finset.mem_filter]
  exact ⟨Finset.mem_univ _, hK, hF, rfl, rfl, fun i => rfl⟩

lemma tuple_cases (K : Finset (Fin X.n)) (𝓕 : List (Finset (Fin X.n))) (w : Fin r → ℝ) (y : ℝ)
    (hy : y ∈ SteinerCost.tupleValues X r ecl K 𝓕 w) :
    ∃ U : Finset (Fin X.n), K ⊆ U ∧ (∀ F ∈ 𝓕, (U ∩ F).Nonempty) ∧
      (∀ i : Fin r, (i : ℕ) + 1 = r → kInd (SteinerCost.Gi X r ecl i) (U : Set (Fin X.n)) = 1) ∧
      y = tv X r ecl w U := by
  classical
  obtain ⟨s, h, a, ha, hc, rfl⟩ := hy
  obtain ⟨U, hU⟩ := Finset.card_ne_zero.mp hc
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hU
  obtain ⟨hK, hF, hs, hh, hk⟩ := hU
  have hs' : U.card = s := by exact_mod_cast hs
  have hh' : costOf X.κ U = h := by exact_mod_cast hh
  have hk' : a = fun i => kInd (SteinerCost.Gi X r ecl i) (U : Set (Fin X.n)) := by
    funext i; have := hk i; exact_mod_cast this.symm
  subst hs' hh' hk'
  exact ⟨U, hK, hF, ha, rfl⟩

end Spec

theorem corSteinerCostValuesII : CorSteinerCostValuesII := by
  intro X r ecl K 𝓕 w hr hw x
  classical
  have hA : ∀ y ∈ SteinerCost.tupleValues X r ecl K 𝓕 w, y ∈ SteinerCost.treeCosts X r ecl K 𝓕 w := by
    intro y hy
    obtain ⟨U, hK, hF, h1, rfl⟩ := tuple_cases X r ecl K 𝓕 w y hy
    obtain ⟨H, hH, hV, hc⟩ := tree_of X r ecl w hr U h1
    refine ⟨H, hH, ?_, ?_, hc⟩
    · rw [hV]; exact_mod_cast hK
    · intro F hFm
      obtain ⟨v, hv⟩ := hF F hFm
      rw [Finset.mem_inter] at hv
      exact ⟨v, hv.2, by rw [hV]; exact hv.1⟩
  have hB : ∀ y ∈ SteinerCost.treeCosts X r ecl K 𝓕 w,
      ∃ z ∈ SteinerCost.tupleValues X r ecl K 𝓕 w, z ≤ y := by
    rintro y ⟨H, hH, hK, hF, rfl⟩
    obtain ⟨h1, hle⟩ := tree_case X r ecl w hw hr H hH
    refine ⟨_, tuple_of X r ecl K 𝓕 w _ h1 ?_ ?_, hle⟩
    · intro v hv; simpa using hK (Finset.mem_coe.mpr hv)
    · intro F hFm
      obtain ⟨v, hvF, hvH⟩ := hF F hFm
      exact ⟨v, by simp [hvF, hvH]⟩
  constructor
  · rintro ⟨hx, hlow⟩
    obtain ⟨z, hz, hzx⟩ := hB x hx
    have hxz : x = z := le_antisymm (hlow (hA z hz)) hzx
    subst hxz
    exact ⟨hz, fun y hy => hlow (hA y hy)⟩
  · rintro ⟨hx, hlow⟩
    exact ⟨hA x hx, fun y hy => by
      obtain ⟨z, hz, hzy⟩ := hB y hy
      exact (hlow hz).trans hzy⟩


end PaperII.Batch3.SteinerTreeProof

#print axioms PaperII.Batch3.SteinerTreeProof.corSteinerCostValuesII
