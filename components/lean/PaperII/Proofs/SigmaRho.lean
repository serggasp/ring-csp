/-
Proof of `cor:sigma-rho`, reduction form (`PaperII.Batch3.CorSigmaRhoR`). Does not depend on
`TandonHyp`.

For an assignment `φ` of the vertex variables (the set `U`), the only counter values with nonzero
product are `z*_{v,ℓ} = min{k_v+1, Σ_{u ∈ N_{v,1} ∪ ⋯ ∪ N_{v,ℓ}} x_u}` (`bstar`); at them the block
constraints are `1` and the last constraint of `v` reads `d_U(v)`.
-/
import PaperII.Proofs.ConnectedSets

namespace PaperII.Batch3.SigmaRhoProof

open PaperII PaperII.Batch1 PaperII.Batch2 PaperII.VEWide PaperII.Batch3.ConnCommon

variable (X : VGraph) (k : ℕ)

lemma beta_pos (v : Fin X.n) : 1 ≤ SigmaRho.beta X k v := by
  unfold SigmaRho.beta
  exact Nat.clog_pos (by norm_num) (by omega)

/-- `P(t)`: the number of selected vertices among the first `t` neighbours. -/
def P (U : Finset (Fin X.n)) (v : Fin X.n) (t : ℕ) : ℕ :=
  (((SigmaRho.nbrs X v).take t).map fun u => bn (decide (u ∈ U))).sum

lemma P_add_block (U : Finset (Fin X.n)) (v : Fin X.n) (l : ℕ) :
    P X U v ((l + 1) * SigmaRho.beta X k v) = P X U v (l * SigmaRho.beta X k v) +
      ((SigmaRho.block X k v l).map fun u => bn (decide (u ∈ U))).sum := by
  unfold P SigmaRho.block
  rw [show (l + 1) * SigmaRho.beta X k v = l * SigmaRho.beta X k v + SigmaRho.beta X k v by ring,
    List.take_add, List.map_append, List.sum_append]

lemma tv_mul_ge (v : Fin X.n) : SigmaRho.deg X v ≤ SigmaRho.tv X k v * SigmaRho.beta X k v := by
  have hb := beta_pos X k v
  unfold SigmaRho.tv
  have := Nat.div_add_mod (SigmaRho.deg X v + SigmaRho.beta X k v - 1) (SigmaRho.beta X k v)
  have := Nat.mod_lt (SigmaRho.deg X v + SigmaRho.beta X k v - 1) (show 0 < SigmaRho.beta X k v by omega)
  rw [mul_comm]
  omega

lemma tv_pos_iff (v : Fin X.n) : 0 < SigmaRho.tv X k v ↔ 0 < SigmaRho.deg X v := by
  have hb := beta_pos X k v
  unfold SigmaRho.tv
  rw [Nat.div_pos_iff]
  omega

lemma P_full (U : Finset (Fin X.n)) (v : Fin X.n) (t : ℕ) (ht : SigmaRho.deg X v ≤ t) :
    P X U v t = (X.nbhd v ∩ U).card := by
  unfold P
  rw [List.take_of_length_le ht]
  unfold SigmaRho.nbrs
  have hnd : ((List.finRange X.n).filter fun u => X.G.Adj v u).Nodup := (List.nodup_finRange _).filter _
  rw [show (((List.finRange X.n).filter fun u => X.G.Adj v u).map fun u => bn (decide (u ∈ U))) =
      (((List.finRange X.n).filter fun u => X.G.Adj v u).map fun u => if u ∈ U then 1 else 0) from
    List.map_congr_left fun u _ => by simp [bn]]
  rw [← List.sum_toFinset _ hnd, Finset.sum_boole]
  have : ((List.finRange X.n).filter fun u => X.G.Adj v u).toFinset = X.nbhd v := by
    ext u; simp [VGraph.nbhd]
  rw [this, Finset.filter_mem_eq_inter]; simp

lemma P_zero (U : Finset (Fin X.n)) (v : Fin X.n) : P X U v 0 = 0 := by simp [P]

/-- `z*_{v,ℓ+1}`. -/
def zs (U : Finset (Fin X.n)) (v : Fin X.n) (l : ℕ) : ℕ :=
  min (SigmaRho.kv X k v + 1) (P X U v ((l + 1) * SigmaRho.beta X k v))

/-- The counter values `z*`. -/
def bstar (U : Finset (Fin X.n)) : (y : Fin (SigmaRho.na X k)) → Fin (SigmaRho.adom X k y) :=
  fun y => ⟨zs X k U (finSigmaFinEquiv.symm y).1 (finSigmaFinEquiv.symm y).2, by
    unfold SigmaRho.adom zs; omega⟩

lemma bstar_zIdx (U : Finset (Fin X.n)) (v : Fin X.n) (l : Fin (SigmaRho.tv X k v)) :
    ((bstar X k U (SigmaRho.zIdx X k v l) : Fin _) : ℕ) = zs X k U v l := by
  show zs X k U (finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨v, l⟩)).1
    (finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨v, l⟩)).2 = _
  rw [Equiv.symm_apply_apply]

variable (σ ρ : Fin X.n → Finset ℕ) (j2 : ℕ)

lemma cval_block (U : Finset (Fin X.n)) (b : (y : Fin (SigmaRho.na X k)) → Fin (SigmaRho.adom X k y))
    (v : Fin X.n) (l : Fin (SigmaRho.tv X k v)) :
    (SigmaRho.data X k σ ρ j2).cval (SigmaRho.blockW X k v l) (fun x : Fin X.n => decide (x ∈ U)) b =
      if ((b (SigmaRho.zIdx X k v l) : Fin _) : ℕ) = min (SigmaRho.kv X k v + 1)
        ((if (l : ℕ) = 0 then 0 else
          ((b (SigmaRho.zIdx X k v ⟨l - 1, by have := l.isLt; omega⟩) : Fin _) : ℕ)) +
          ((SigmaRho.block X k v l).map fun u => bn (decide (u ∈ U))).sum) then 1 else 0 := by
  unfold WVEData.cval SigmaRho.blockW wcOf
  dsimp only
  have hb : ∀ u ∈ SigmaRho.block X k v l, (if h : u ∈ (SigmaRho.block X k v l).toFinset then
      decide (u ∈ U) else false) = decide (u ∈ U) := fun u hu => by
    rw [dif_pos (List.mem_toFinset.2 hu)]
  rw [List.map_congr_left (fun u hu => congrArg bn (hb u hu))]
  have h1 : SigmaRho.zIdx X k v l ∈ ({SigmaRho.zIdx X k v l} ∪ (if (l : ℕ) = 0 then ∅ else
      {SigmaRho.zIdx X k v ⟨l - 1, by have := l.isLt; omega⟩}) : Finset (Fin (SigmaRho.na X k))) := by
    simp
  simp only [dif_pos h1]
  by_cases hl : (l : ℕ) = 0
  · simp only [hl, if_true]
  · simp only [hl, if_false]
    simp only [Finset.mem_union, Finset.mem_singleton, or_true, dite_true]

lemma block_bstar (U : Finset (Fin X.n)) (v : Fin X.n) (l : Fin (SigmaRho.tv X k v)) :
    (SigmaRho.data X k σ ρ j2).cval (SigmaRho.blockW X k v l) (fun x : Fin X.n => decide (x ∈ U))
      (bstar X k U) = 1 := by
  rw [cval_block, bstar_zIdx, if_pos]
  unfold zs
  rw [P_add_block]
  by_cases hl : (l : ℕ) = 0
  · simp only [hl, if_true, P_zero, zero_add, zero_mul]
  · simp only [hl, if_false]
    rw [bstar_zIdx]
    unfold zs
    have : (l : ℕ) - 1 + 1 = l := by omega
    rw [this]
    omega

lemma uniq (U : Finset (Fin X.n)) (b : (y : Fin (SigmaRho.na X k)) → Fin (SigmaRho.adom X k y))
    (h : ∀ v (l : Fin (SigmaRho.tv X k v)), (SigmaRho.data X k σ ρ j2).cval (SigmaRho.blockW X k v l)
      (fun x : Fin X.n => decide (x ∈ U)) b = 1) : b = bstar X k U := by
  have key : ∀ v (n : ℕ) (hn : n < SigmaRho.tv X k v),
      ((b (SigmaRho.zIdx X k v ⟨n, hn⟩) : Fin _) : ℕ) = zs X k U v n := by
    intro v n
    induction n with
    | zero =>
      intro hn
      have h0 := h v ⟨0, hn⟩
      rw [cval_block] at h0
      rw [ite_eq_left_iff] at h0
      have h1 := not_not.mp (fun hc => absurd (h0 hc) (by norm_num))
      simp only [Fin.val_mk, ite_true, zero_add] at h1
      rw [h1]; unfold zs; rw [P_add_block]; simp [P_zero]
    | succ n ih =>
      intro hn
      have h0 := h v ⟨n + 1, hn⟩
      rw [cval_block] at h0
      rw [ite_eq_left_iff] at h0
      have h1 := not_not.mp (fun hc => absurd (h0 hc) (by norm_num))
      simp only [show ((⟨n + 1, hn⟩ : Fin _) : ℕ) ≠ 0 from Nat.add_one_ne_zero n, if_false] at h1
      rw [h1]
      have e : ((b (SigmaRho.zIdx X k v ⟨n + 1 - 1, by omega⟩) : Fin _) : ℕ) = zs X k U v n :=
        ih (by omega)
      rw [e]
      unfold zs
      rw [P_add_block X k U v (n + 1)]
      omega
  funext y
  obtain ⟨⟨v, l⟩, rfl⟩ := finSigmaFinEquiv.surjective y
  apply Fin.ext
  have e1 := key v l l.isLt
  have e2 := bstar_zIdx X k U v l
  simp only [SigmaRho.zIdx] at e1 e2
  rw [e1, e2]

lemma deg_eq (v : Fin X.n) : SigmaRho.deg X v = (X.nbhd v).card := by
  unfold SigmaRho.deg SigmaRho.nbrs
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
  congr 1; ext u; simp [VGraph.nbhd]

lemma dU_eq (U : Finset (Fin X.n)) (v : Fin X.n) :
    min (SigmaRho.kv X k v + 1) ((X.nbhd v ∩ U).card) = SigmaRho.dU X k U v := by
  unfold SigmaRho.dU SigmaRho.kv
  have h1 : (X.nbhd v ∩ U).card ≤ SigmaRho.deg X v := by
    rw [deg_eq]; exact Finset.card_le_card Finset.inter_subset_left
  omega

abbrev Asg := (y : Fin (SigmaRho.na X k)) → Fin (SigmaRho.adom X k y)

/-- Constraint value at `(U, b)` in clean types. -/
def cv (c : SigmaRho.WC X k) (U : Finset (Fin X.n)) (b : Asg X k) : ℚ :=
  c.f (fun x => decide (x.1 ∈ U)) (fun y => b y)

lemma cval_cv (c : SigmaRho.WC X k) (U : Finset (Fin X.n)) (b : Asg X k) :
    (SigmaRho.data X k σ ρ j2).cval c (fun x : Fin X.n => decide (x ∈ U)) b = cv X k c U b := rfl

lemma block01 (U : Finset (Fin X.n)) (b : Asg X k) (v : Fin X.n) (l : Fin (SigmaRho.tv X k v)) :
    (SigmaRho.data X k σ ρ j2).cval (SigmaRho.blockW X k v l) (fun x : Fin X.n => decide (x ∈ U)) b = 1 ∨
    (SigmaRho.data X k σ ρ j2).cval (SigmaRho.blockW X k v l) (fun x : Fin X.n => decide (x ∈ U)) b = 0 := by
  rw [cval_block]; split_ifs <;> simp

lemma edge_prod (U : Finset (Fin X.n)) (b : Asg X k) :
    ((SigmaRho.edgeW X k j2).map fun c => cv X k c U b).prod =
      (j2 : ℚ) ^ X.eIn U := by
  unfold SigmaRho.edgeW VGraph.eIn
  rw [List.map_map, ← ConnSetsProof.prod_ite_pow]
  congr 1
  refine List.map_congr_left fun e _ => ?_
  simp only [Function.comp, cv, wcOf, Finset.mem_insert, Finset.mem_singleton, true_or,
    or_true, dite_true]
  by_cases h1 : e.1 ∈ U <;> by_cases h2 : e.2 ∈ U <;> simp [h1, h2]

/-- The condition on `v`. -/
def cond (U : Finset (Fin X.n)) (v : Fin X.n) : Prop :=
  if v ∈ U then SigmaRho.dU X k U v ∈ σ v else SigmaRho.dU X k U v ∈ ρ v

instance (U : Finset (Fin X.n)) (v : Fin X.n) : Decidable (cond X k σ ρ U v) := by
  unfold cond; infer_instance

lemma vert_bstar (U : Finset (Fin X.n)) (v : Fin X.n) :
    ((SigmaRho.vertW X k σ ρ v).map fun c => cv X k c U (bstar X k U)).prod =
      if cond X k σ ρ U v then 1 else 0 := by
  unfold SigmaRho.vertW
  by_cases ht : 0 < SigmaRho.tv X k v
  · rw [dif_pos ht, List.map_append, List.prod_append, List.map_map]
    rw [List.prod_eq_one (fun x hx => by
      obtain ⟨l, _, rfl⟩ := List.mem_map.1 hx
      exact block_bstar X k σ ρ 0 U v l)]
    rw [one_mul]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    simp only [cv, wcOf, Finset.mem_singleton, dite_true]
    have e := bstar_zIdx X k U v ⟨SigmaRho.tv X k v - 1, by omega⟩
    have hz : zs X k U v (SigmaRho.tv X k v - 1) = SigmaRho.dU X k U v := by
      unfold zs
      rw [show SigmaRho.tv X k v - 1 + 1 = SigmaRho.tv X k v by omega,
        P_full X U v _ (tv_mul_ge X k v), dU_eq]
    simp only [Fin.val_mk] at e
    rw [e, hz]
    unfold cond
    by_cases hv : v ∈ U <;> simp [hv]
  · rw [dif_neg ht]
    have hd : SigmaRho.deg X v = 0 := by have := (tv_pos_iff X k v).not.1 ht; omega
    have h0 : SigmaRho.dU X k U v = 0 := by
      have h1 : (X.nbhd v ∩ U).card ≤ SigmaRho.deg X v := by
        rw [deg_eq]; exact Finset.card_le_card Finset.inter_subset_left
      unfold SigmaRho.dU; omega
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    simp only [cv, wcOf, Finset.mem_singleton, dite_true]
    unfold cond
    by_cases hv : v ∈ U <;> simp [hv, h0]

lemma vert_zero (U : Finset (Fin X.n)) (b : Asg X k) (v : Fin X.n) (l : Fin (SigmaRho.tv X k v))
    (h : cv X k (SigmaRho.blockW X k v l) U b = 0) :
    ((SigmaRho.vertW X k σ ρ v).map fun c => cv X k c U b).prod = 0 := by
  unfold SigmaRho.vertW
  have ht : 0 < SigmaRho.tv X k v := by have := l.isLt; omega
  rw [dif_pos ht]
  apply List.prod_eq_zero
  rw [← h]
  apply List.mem_map_of_mem
  exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_finRange l))

lemma prod_flatMap {α β : Type*} (l : List α) (f : α → List β) (g : β → ℚ) :
    ((l.flatMap f).map g).prod = (l.map fun a => ((f a).map g).prod).prod := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, ih]

lemma prod_all (U : Finset (Fin X.n)) (b : Asg X k) :
    (((List.finRange X.n).flatMap (SigmaRho.vertW X k σ ρ)).map fun c => cv X k c U b).prod =
      if b = bstar X k U then (if ∀ v, cond X k σ ρ U v then 1 else 0) else 0 := by
  rw [prod_flatMap, ← Fin.prod_univ_def]
  by_cases hb : b = bstar X k U
  · subst hb
    rw [if_pos rfl, Finset.prod_congr rfl fun v _ => vert_bstar X k σ ρ U v, Finset.prod_boole]
    simp
  · rw [if_neg hb]
    have : ¬ ∀ v (l : Fin (SigmaRho.tv X k v)), (SigmaRho.data X k σ ρ 0).cval (SigmaRho.blockW X k v l)
        (fun x : Fin X.n => decide (x ∈ U)) b = 1 := fun h' => hb (uniq X k σ ρ 0 U b h')
    push_neg at this
    obtain ⟨v, l, hl⟩ := this
    have h0 := (block01 X k σ ρ 0 U b v l).resolve_left hl
    exact Finset.prod_eq_zero (Finset.mem_univ v) (vert_zero X k σ ρ U b v l h0)

lemma weight_eq (U : Finset (Fin X.n)) (b : Asg X k) :
    (SigmaRho.data X k σ ρ j2).weight (fun x : Fin X.n => decide (x ∈ U)) b =
      (j2 : ℚ) ^ X.eIn U * if b = bstar X k U then (if ∀ v, cond X k σ ρ U v then 1 else 0) else 0 := by
  show (if ∀ c ∈ ([] : List (Clause X.n)), c.holds (fun x : Fin X.n => decide (x ∈ U)) then 1 else 0) *
    ((SigmaRho.edgeW X k j2 ++ (List.finRange X.n).flatMap (SigmaRho.vertW X k σ ρ)).map
      fun c => cv X k c U b).prod = _
  rw [List.map_append, List.prod_append, edge_prod, prod_all]
  simp

lemma sum_b (U : Finset (Fin X.n)) :
    ∑ b : Asg X k, (SigmaRho.data X k σ ρ j2).weight (fun x : Fin X.n => decide (x ∈ U)) b =
      (j2 : ℚ) ^ X.eIn U * (if ∀ v, cond X k σ ρ U v then 1 else 0) := by
  simp_rw [weight_eq]
  rw [← Finset.mul_sum, Finset.sum_ite_eq']
  simp

lemma cond_iff (U : Finset (Fin X.n)) : (∀ v, cond X k σ ρ U v) ↔
    (∀ v ∈ U, SigmaRho.dU X k U v ∈ σ v) ∧ ∀ v ∉ U, SigmaRho.dU X k U v ∈ ρ v := by
  unfold cond
  constructor
  · intro h
    exact ⟨fun v hv => by have := h v; rwa [if_pos hv] at this,
      fun v hv => by have := h v; rwa [if_neg hv] at this⟩
  · intro h v
    split_ifs with hv
    · exact h.1 v hv
    · exact h.2 v hv

open Classical in
theorem phi_eq (s h : ℤ) :
    (SigmaRho.data X k σ ρ j2).Phi s h (fun _ => 1) =
      ∑ U : Finset (Fin X.n), (if (U.card : ℤ) = s ∧ (costOf X.κ U : ℤ) = h ∧ X.Conn U ∧
        ∀ v, cond X k σ ρ U v then (1 : ℚ) else 0) * (j2 : ℚ) ^ X.eIn U := by
  classical
  unfold WVEData.Phi
  rw [Finset.sum_filter]
  refine (sum_bool (n := X.n) _).trans ?_
  refine Finset.sum_congr rfl fun U _ => ?_
  show (if ((((Finset.univ.filter fun v : Fin X.n => decide (v ∈ U) = true)).card : ℤ) = s ∧
      (costOf X.κ (Finset.univ.filter fun v : Fin X.n => decide (v ∈ U) = true) : ℤ) = h ∧
      (∀ i : Fin 1, (kInd X.G {v : Fin X.n | decide (v ∈ U) = true} : ℤ) = 1) ∧
      ∀ F ∈ ([] : List (Finset (Fin X.n))),
        ((Finset.univ.filter fun v : Fin X.n => decide (v ∈ U) = true) ∩ F).Nonempty)
    then ∑ b : Asg X k, (SigmaRho.data X k σ ρ j2).weight (fun x : Fin X.n => decide (x ∈ U)) b
    else 0) = _
  rw [sum_b]
  simp only [filter_decide, setOf_decide, Fin.forall_fin_one, List.not_mem_nil, false_imp_iff,
    imp_true_iff, and_true]
  have hk : ((kInd X.G (U : Set (Fin X.n)) : ℤ) = 1) ↔ X.Conn U := by
    rw [VGraph.Conn, ← kInd_eq_one_iff]; omega
  simp only [hk]
  split_ifs <;> first | (exfalso; tauto) | simp

theorem count_eq (s : ℤ) (i : ℕ) (h : ℤ) :
    (SigmaRho.count X k σ ρ s i h : ℚ) =
      ∑ j2 ∈ Finset.Icc 1 (X.m + 1), nu X.m i j2 * (SigmaRho.data X k σ ρ j2).Phi s h (fun _ => 1) := by
  classical
  simp_rw [phi_eq]
  rw [interp1 _ _ (fun U => X.eIn U) X.m i (fun U _ => ConnSetsProof.eIn_le X U)]
  unfold SigmaRho.count
  rw [Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun U _ => ?_
  have hc := cond_iff X k σ ρ U
  split_ifs <;> first | rfl | (exfalso; tauto) | simp_all

/-! ## Sizes -/

lemma deg_le (v : Fin X.n) : SigmaRho.deg X v + 1 ≤ X.n := by
  rw [deg_eq]
  have : X.nbhd v ⊆ Finset.univ.erase v := fun u hu => by
    simp only [VGraph.nbhd, Finset.mem_filter] at hu
    exact Finset.mem_erase.2 ⟨fun h => X.G.irrefl (h ▸ hu.2), Finset.mem_univ _⟩
  have h := Finset.card_le_card this
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at h
  have := v.isLt
  omega

lemma kv_le (v : Fin X.n) : SigmaRho.kv X k v ≤ SigmaRho.deg X v := min_le_right _ _

lemma adom_le (y : Fin (SigmaRho.na X k)) : SigmaRho.adom X k y ≤ X.n + 1 := by
  unfold SigmaRho.adom
  have := kv_le X k (finSigmaFinEquiv.symm y).1
  have := deg_le X (finSigmaFinEquiv.symm y).1
  omega

lemma adom_zIdx (v : Fin X.n) (l : Fin (SigmaRho.tv X k v)) :
    SigmaRho.adom X k (SigmaRho.zIdx X k v l) = SigmaRho.kv X k v + 2 := by
  unfold SigmaRho.adom SigmaRho.zIdx
  rw [Equiv.symm_apply_apply]

lemma kv_le_pow (v : Fin X.n) : SigmaRho.kv X k v + 2 ≤ 2 ^ SigmaRho.beta X k v :=
  Nat.le_pow_clog (by norm_num) _

lemma pow_beta_lt (v : Fin X.n) : 2 ^ SigmaRho.beta X k v < 2 * (SigmaRho.kv X k v + 2) := by
  have h := Nat.pow_pred_clog_lt_self 2 (show 1 < SigmaRho.kv X k v + 2 by omega)
  have hb := beta_pos X k v
  unfold SigmaRho.beta at hb ⊢
  have e : Nat.clog 2 (SigmaRho.kv X k v + 2) = (Nat.clog 2 (SigmaRho.kv X k v + 2)).pred + 1 :=
    (Nat.succ_pred_eq_of_pos hb).symm
  have : 2 ^ Nat.clog 2 (SigmaRho.kv X k v + 2) = 2 * 2 ^ (Nat.clog 2 (SigmaRho.kv X k v + 2)).pred := by
    conv_lhs => rw [e]
    rw [pow_succ, mul_comm]
  omega

lemma beta_le (v : Fin X.n) : SigmaRho.beta X k v ≤ SigmaRho.deg X v + 1 := by
  unfold SigmaRho.beta
  apply Nat.clog_le_of_le_pow
  have := kv_le X k v
  have : SigmaRho.deg X v + 2 ≤ 2 ^ (SigmaRho.deg X v + 1) := by
    have := Nat.lt_two_pow_self (n := SigmaRho.deg X v)
    rw [pow_succ]; omega
  omega

lemma beta_le_clog (v : Fin X.n) : SigmaRho.beta X k v ≤ Nat.clog 2 (X.n + 1) := by
  unfold SigmaRho.beta
  apply Nat.clog_mono_right
  have := kv_le X k v; have := deg_le X v; omega

lemma logb_adom (v : Fin X.n) (l : Fin (SigmaRho.tv X k v)) :
    Real.logb 2 (SigmaRho.adom X k (SigmaRho.zIdx X k v l) : ℝ) ≤ SigmaRho.beta X k v := by
  rw [adom_zIdx]
  have h := kv_le_pow X k v
  calc Real.logb 2 ((SigmaRho.kv X k v + 2 : ℕ) : ℝ) ≤ Real.logb 2 ((2 ^ SigmaRho.beta X k v : ℕ) : ℝ) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast h)
    _ = SigmaRho.beta X k v := by
        push_cast; rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; ring

lemma tv_le (v : Fin X.n) : SigmaRho.tv X k v ≤ SigmaRho.deg X v := by
  have hb := beta_pos X k v
  unfold SigmaRho.tv
  apply Nat.lt_succ_iff.mp
  rw [Nat.div_lt_iff_lt_mul (by omega)]
  rcases Nat.eq_zero_or_pos (SigmaRho.deg X v) with h | h
  · rw [h]; omega
  · have : SigmaRho.deg X v ≤ SigmaRho.deg X v * SigmaRho.beta X k v := Nat.le_mul_of_pos_right _ hb
    rw [Nat.succ_mul]; omega

lemma tv_beta_le (v : Fin X.n) :
    SigmaRho.tv X k v * SigmaRho.beta X k v + 1 ≤ SigmaRho.deg X v + SigmaRho.beta X k v := by
  have hb := beta_pos X k v
  unfold SigmaRho.tv
  have := Nat.div_mul_le_self (SigmaRho.deg X v + SigmaRho.beta X k v - 1) (SigmaRho.beta X k v)
  omega

lemma S_eq (j2 : ℕ) : (SigmaRho.data X k σ ρ j2).S = 2 * X.n := by
  simp [WVEData.S, WVEData.n, SigmaRho.data]; ring

lemma m_eq (j2 : ℕ) : (SigmaRho.data X k σ ρ j2).m = X.m := by
  simp [WVEData.m, SigmaRho.data, VGraph.m, length_edgeList]

/-! ## Widths -/

/-- Width in clean types. -/
noncomputable def cw (c : SigmaRho.WC X k) : ℝ :=
  c.bscope.card + ∑ y ∈ c.ascope, Real.logb 2 (SigmaRho.adom X k y : ℝ)

lemma cwidth_cw (j2 : ℕ) (c : SigmaRho.WC X k) : (SigmaRho.data X k σ ρ j2).cwidth c = cw X k c := rfl

lemma block_length (v : Fin X.n) (l : ℕ) : (SigmaRho.block X k v l).length ≤ SigmaRho.beta X k v := by
  unfold SigmaRho.block; exact List.length_take_le _ _

lemma sum_block_length (v : Fin X.n) (t : ℕ) :
    ∑ l ∈ Finset.range t, (SigmaRho.block X k v l).length =
      ((SigmaRho.nbrs X v).take (t * SigmaRho.beta X k v)).length := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ, ih, show (t + 1) * SigmaRho.beta X k v =
      t * SigmaRho.beta X k v + SigmaRho.beta X k v by ring, List.take_add, List.length_append]
    rfl

lemma sum_block_le (v : Fin X.n) :
    ∑ l : Fin (SigmaRho.tv X k v), ((SigmaRho.block X k v l).length : ℝ) ≤ SigmaRho.deg X v := by
  have := sum_block_length X k v (SigmaRho.tv X k v)
  rw [← Fin.sum_univ_eq_sum_range] at this
  have h2 : ((SigmaRho.nbrs X v).take (SigmaRho.tv X k v * SigmaRho.beta X k v)).length ≤
      SigmaRho.deg X v := List.length_take_le' _ _
  exact_mod_cast this ▸ h2

lemma ascope_block_card (v : Fin X.n) (l : Fin (SigmaRho.tv X k v)) :
    (SigmaRho.blockW X k v l).ascope.card ≤ 2 := by
  unfold SigmaRho.blockW wcOf
  dsimp only
  refine (Finset.card_union_le _ _).trans ?_
  split_ifs <;> simp

lemma cw_block (v : Fin X.n) (l : Fin (SigmaRho.tv X k v)) :
    cw X k (SigmaRho.blockW X k v l) ≤
      (SigmaRho.block X k v l).length + 2 * SigmaRho.beta X k v := by
  unfold cw
  have h1 : ((SigmaRho.blockW X k v l).bscope.card : ℝ) ≤ (SigmaRho.block X k v l).length := by
    unfold SigmaRho.blockW wcOf
    exact_mod_cast List.toFinset_card_le _
  have h2 : ∑ y ∈ (SigmaRho.blockW X k v l).ascope, Real.logb 2 (SigmaRho.adom X k y : ℝ) ≤
      (SigmaRho.blockW X k v l).ascope.card • (SigmaRho.beta X k v : ℝ) := by
    apply Finset.sum_le_card_nsmul
    intro y hy
    unfold SigmaRho.blockW wcOf at hy
    simp only [Finset.mem_union, Finset.mem_singleton] at hy
    rcases hy with rfl | hy
    · exact logb_adom X k v l
    · split_ifs at hy
      · simp at hy
      · simp only [Finset.mem_singleton] at hy
        rw [hy]; exact logb_adom X k v _
  have h3 := ascope_block_card X k v l
  rw [nsmul_eq_mul] at h2
  have h4 : ((SigmaRho.blockW X k v l).ascope.card : ℝ) ≤ 2 := by exact_mod_cast h3
  have h5 : (0 : ℝ) ≤ SigmaRho.beta X k v := by positivity
  nlinarith

lemma vert_cw (v : Fin X.n) :
    (((SigmaRho.vertW X k σ ρ v).map (cw X k)).sum ≤ 6 * SigmaRho.deg X v + 5) ∧
    ∀ c ∈ SigmaRho.vertW X k σ ρ v, cw X k c ≤ 3 * Nat.clog 2 (X.n + 1) := by
  have hbc := beta_le_clog X k v
  have hb1 := beta_pos X k v
  unfold SigmaRho.vertW
  by_cases ht : 0 < SigmaRho.tv X k v
  · rw [dif_pos ht]
    have hlast : cw X k (wcOf {v} {SigmaRho.zIdx X k v ⟨SigmaRho.tv X k v - 1, by omega⟩} fun B A =>
        if B v then (if A (SigmaRho.zIdx X k v ⟨SigmaRho.tv X k v - 1, by omega⟩) ∈ σ v then 1 else 0)
        else (if A (SigmaRho.zIdx X k v ⟨SigmaRho.tv X k v - 1, by omega⟩) ∈ ρ v then 1 else 0)) ≤
        1 + SigmaRho.beta X k v := by
      unfold cw wcOf
      simp only [Finset.card_singleton, Finset.sum_singleton, Nat.cast_one]
      linarith [logb_adom X k v ⟨SigmaRho.tv X k v - 1, by omega⟩]
    constructor
    · rw [List.map_append, List.sum_append, List.map_map]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [← Fin.sum_univ_def]
      have hs : ∑ l : Fin (SigmaRho.tv X k v), (cw X k ∘ SigmaRho.blockW X k v) l ≤
          ∑ l : Fin (SigmaRho.tv X k v), (((SigmaRho.block X k v l).length : ℝ) +
            2 * SigmaRho.beta X k v) := Finset.sum_le_sum fun l _ => cw_block X k v l
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at hs
      have h1 := sum_block_le X k v
      have h2 := tv_beta_le X k v
      have h3 := beta_le X k v
      have h2' : (SigmaRho.tv X k v : ℝ) * SigmaRho.beta X k v + 1 ≤
          SigmaRho.deg X v + SigmaRho.beta X k v := by exact_mod_cast h2
      have h3' : (SigmaRho.beta X k v : ℝ) ≤ SigmaRho.deg X v + 1 := by exact_mod_cast h3
      nlinarith
    · intro c hc
      have hbc' : (SigmaRho.beta X k v : ℝ) ≤ Nat.clog 2 (X.n + 1) := by exact_mod_cast hbc
      have hb1' : (1 : ℝ) ≤ SigmaRho.beta X k v := by exact_mod_cast hb1
      rcases List.mem_append.1 hc with hc | hc
      · obtain ⟨l, _, rfl⟩ := List.mem_map.1 hc
        have := cw_block X k v l
        have h4 : ((SigmaRho.block X k v l).length : ℝ) ≤ SigmaRho.beta X k v := by
          exact_mod_cast block_length X k v l
        linarith
      · rw [List.mem_singleton] at hc
        rw [hc]; linarith
  · rw [dif_neg ht]
    have hw : cw X k (wcOf {v} ∅ fun B _ => if B v then (if 0 ∈ σ v then 1 else 0)
        else (if 0 ∈ ρ v then 1 else 0)) = 1 := by
      unfold cw wcOf; simp
    constructor
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hw]
      have : (0 : ℝ) ≤ SigmaRho.deg X v := by positivity
      linarith
    · intro c hc
      rw [List.mem_singleton] at hc
      rw [hc, hw]
      have : 1 ≤ Nat.clog 2 (X.n + 1) := Nat.clog_pos (by norm_num) (by have := v.isLt; omega)
      have : (1 : ℝ) ≤ Nat.clog 2 (X.n + 1) := by exact_mod_cast this
      linarith

lemma edge_cw (j2 : ℕ) : ∀ c ∈ SigmaRho.edgeW X k j2, cw X k c = 2 := by
  intro c hc
  unfold SigmaRho.edgeW at hc
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hc
  have := ((mem_edgeList X.G e).1 he).1
  unfold cw wcOf
  simp [Finset.card_pair this.ne]

lemma sum_flatMap {α β : Type*} (l : List α) (f : α → List β) (g : β → ℝ) :
    ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, ih]

lemma foldr_max_le (l : List ℝ) (B : ℝ) (hB : 0 ≤ B) (h : ∀ x ∈ l, x ≤ B) : l.foldr max 0 ≤ B := by
  induction l with
  | nil => simpa
  | cons a l ih =>
    simp only [List.foldr_cons]
    exact max_le (h a (List.mem_cons_self ..)) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

lemma sum_deg : ∑ v, (SigmaRho.deg X v : ℝ) = 2 * X.m := by
  have := ConnSetsProof.sum_nbhd X
  simp_rw [deg_eq]
  exact_mod_cast this

lemma L_le (j2 : ℕ) : (SigmaRho.data X k σ ρ j2).L ≤ 5 * X.n + 16 * X.m := by
  show ((SigmaRho.edgeW X k j2 ++ (List.finRange X.n).flatMap (SigmaRho.vertW X k σ ρ)).map
    (cw X k)).sum ≤ _
  rw [List.map_append, List.sum_append, sum_flatMap, ← Fin.sum_univ_def,
    List.map_congr_left (edge_cw X k j2), List.map_const', List.sum_replicate]
  have h1 : ∑ v, ((SigmaRho.vertW X k σ ρ v).map (cw X k)).sum ≤
      ∑ v : Fin X.n, (6 * (SigmaRho.deg X v : ℝ) + 5) :=
    Finset.sum_le_sum fun v _ => (vert_cw X k σ ρ v).1
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_deg, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at h1
  have hm : (SigmaRho.edgeW X k j2).length = X.m := by simp [SigmaRho.edgeW, VGraph.m]
  rw [hm, nsmul_eq_mul]
  have : (0 : ℝ) ≤ X.m := by positivity
  linarith

lemma Bw_le (j2 : ℕ) : (SigmaRho.data X k σ ρ j2).Bw ≤ 3 * Nat.clog 2 (X.n + 1) := by
  show ((SigmaRho.edgeW X k j2 ++ (List.finRange X.n).flatMap (SigmaRho.vertW X k σ ρ)).map
    (cw X k)).foldr max 0 ≤ _
  apply foldr_max_le _ _ (by positivity)
  intro x hx
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
  rcases List.mem_append.1 hc with hc | hc
  · rw [edge_cw X k j2 c hc]
    unfold SigmaRho.edgeW at hc
    obtain ⟨e, _, _⟩ := List.mem_map.1 hc
    have : 1 ≤ Nat.clog 2 (X.n + 1) := Nat.clog_pos (by norm_num) (by have := e.1.isLt; omega)
    have : (1 : ℝ) ≤ Nat.clog 2 (X.n + 1) := by exact_mod_cast this
    linarith
  · obtain ⟨v, _, hv⟩ := List.mem_flatMap.1 hc
    exact (vert_cw X k σ ρ v).2 c hv

/-! ## Encoding length -/

/-- The properties of a constraint used for the encoding bound. -/
def Good (R : ℕ) (c : SigmaRho.WC X k) : Prop :=
  c.ascope.card ≤ 2 ∧ 2 ^ c.bscope.card ≤ 4 * (X.n + 1) ∧ ∀ B A, ratBits (c.f B A) ≤ R

lemma table_card {R : ℕ} (c : SigmaRho.WC X k) (hc : Good X k R c) :
    Fintype.card ((c.bscope → Bool) × ((y : c.ascope) → Fin (SigmaRho.adom X k y))) ≤
      4 * (X.n + 1) ^ 3 := by
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, Fintype.card_pi]
  simp only [Fintype.card_fin]
  have h1 : ∏ y : ↥c.ascope, SigmaRho.adom X k y.1 ≤ (X.n + 1) ^ 2 := by
    calc ∏ y : ↥c.ascope, SigmaRho.adom X k y.1 ≤ (X.n + 1) ^ (Finset.univ : Finset ↥c.ascope).card :=
          Finset.prod_le_pow_card _ _ _ fun y _ => adom_le X k y
      _ ≤ (X.n + 1) ^ 2 := by
          apply Nat.pow_le_pow_right (by omega)
          rw [Finset.card_univ, Fintype.card_coe]; exact hc.1
  calc 2 ^ c.bscope.card * ∏ y : ↥c.ascope, SigmaRho.adom X k y.1 ≤ (4 * (X.n + 1)) * (X.n + 1) ^ 2 :=
        Nat.mul_le_mul hc.2.1 h1
    _ = 4 * (X.n + 1) ^ 3 := by ring

lemma wcons_le {R : ℕ} (j2 : ℕ) (c : SigmaRho.WC X k) (hc : Good X k R c) :
    (SigmaRho.data X k σ ρ j2).wconsLen c ≤
      X.n * (X.n + 1) + 2 * (SigmaRho.na X k + 1) + 4 * (X.n + 1) ^ 3 * R := by
  show c.bscope.card * (Nat.size X.n + 1) + c.ascope.card * (Nat.size (SigmaRho.na X k) + 1) +
    ∑ e : (c.bscope → Bool) × ((y : c.ascope) → Fin (SigmaRho.adom X k y)), ratBits (c.f e.1 e.2) ≤ _
  have h1 : c.bscope.card ≤ X.n := by
    simpa using Finset.card_le_univ c.bscope
  have h2 := size_le_self X.n
  have h3 := size_le_self (SigmaRho.na X k)
  have h4 : ∑ e : (c.bscope → Bool) × ((y : c.ascope) → Fin (SigmaRho.adom X k y)),
      ratBits (c.f e.1 e.2) ≤ 4 * (X.n + 1) ^ 3 * R := by
    calc _ ≤ (Finset.univ : Finset ((c.bscope → Bool) × ((y : c.ascope) → Fin (SigmaRho.adom X k y)))).card
          • R := Finset.sum_le_card_nsmul _ _ _ fun e _ => hc.2.2 e.1 e.2
      _ ≤ _ := by
          rw [smul_eq_mul, Finset.card_univ]
          exact Nat.mul_le_mul_right _ (table_card X k c hc)
  have h5 : c.bscope.card * (Nat.size X.n + 1) ≤ X.n * (X.n + 1) := Nat.mul_le_mul h1 (by omega)
  have h6 : c.ascope.card * (Nat.size (SigmaRho.na X k) + 1) ≤ 2 * (SigmaRho.na X k + 1) :=
    Nat.mul_le_mul hc.1 (by omega)
  omega

lemma ratBits_01 (p : Prop) [Decidable p] : ratBits (if p then (1 : ℚ) else 0) ≤ 3 := by
  split_ifs
  · rw [ratBits_one]
  · rw [ratBits_zero]; omega

lemma edge_good (j2 : ℕ) : ∀ c ∈ SigmaRho.edgeW X k j2, Good X k (j2 + 3) c := by
  intro c hc
  unfold SigmaRho.edgeW at hc
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hc
  have := ((mem_edgeList X.G e).1 he).1
  refine ⟨by simp [wcOf], ?_, ?_⟩
  · simp only [wcOf, Finset.card_pair this.ne]
    omega
  · intro B A
    have key : ∀ p : Bool, ratBits (if p = true then (j2 : ℚ) else 1) ≤ j2 + 3 := by
      intro p
      split_ifs
      · have := ratBits_nat_le j2; omega
      · rw [ratBits_one]; omega
    exact key _

lemma vert_good (R : ℕ) (hR : 3 ≤ R) (v : Fin X.n) :
    ∀ c ∈ SigmaRho.vertW X k σ ρ v, Good X k R c := by
  have h2 : 2 ≤ 4 * (X.n + 1) := by omega
  unfold SigmaRho.vertW
  by_cases ht : 0 < SigmaRho.tv X k v
  · rw [dif_pos ht]
    intro c hc
    rcases List.mem_append.1 hc with hc | hc
    · obtain ⟨l, _, rfl⟩ := List.mem_map.1 hc
      refine ⟨ascope_block_card X k v l, ?_, ?_⟩
      · have hb : (SigmaRho.blockW X k v l).bscope.card ≤ SigmaRho.beta X k v := by
          unfold SigmaRho.blockW wcOf
          exact (List.toFinset_card_le _).trans (block_length X k v l)
        have := pow_beta_lt X k v
        have := kv_le X k v; have := deg_le X v
        have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hb
        omega
      · intro B A
        unfold SigmaRho.blockW wcOf
        exact (ratBits_01 _).trans hR
    · rw [List.mem_singleton] at hc
      subst hc
      refine ⟨by simp [wcOf], by simp [wcOf]; omega, ?_⟩
      intro B A
      simp only [wcOf]
      split_ifs <;> first | (rw [ratBits_one]; omega) | (rw [ratBits_zero]; omega)
  · rw [dif_neg ht]
    intro c hc
    rw [List.mem_singleton] at hc
    subst hc
    refine ⟨by simp [wcOf], by simp [wcOf]; omega, ?_⟩
    intro B A
    simp only [wcOf]
    split_ifs <;> first | (rw [ratBits_one]; omega) | (rw [ratBits_zero]; omega)

lemma sum_map_le' {α : Type} (l : List α) (f : α → ℕ) (b : ℕ) (h : ∀ x ∈ l, f x ≤ b) :
    (l.map f).sum ≤ l.length * b := by
  have := List.sum_le_card_nsmul (l.map f) b (by
    intro x hx; obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx; exact h a ha)
  simpa using this

lemma na_le : SigmaRho.na X k ≤ X.n * X.n := by
  unfold SigmaRho.na
  calc ∑ v, SigmaRho.tv X k v ≤ ∑ _v : Fin X.n, X.n :=
        Finset.sum_le_sum fun v _ => by have := tv_le X k v; have := deg_le X v; omega
    _ = X.n * X.n := by simp

lemma vertW_length (v : Fin X.n) : (SigmaRho.vertW X k σ ρ v).length ≤ X.n := by
  unfold SigmaRho.vertW
  have := tv_le X k v; have := deg_le X v
  split_ifs <;> simp <;> omega

lemma wide_length (j2 : ℕ) : (SigmaRho.data X k σ ρ j2).wide.length ≤ 2 * X.n * X.n := by
  show (SigmaRho.edgeW X k j2 ++ (List.finRange X.n).flatMap (SigmaRho.vertW X k σ ρ)).length ≤ _
  rw [List.length_append, List.length_flatMap]
  have h1 : (SigmaRho.edgeW X k j2).length ≤ X.n ^ 2 := by
    simpa [SigmaRho.edgeW] using length_edgeList_le X.G
  have h2 := sum_map_le' (List.finRange X.n) (fun v => (SigmaRho.vertW X k σ ρ v).length) X.n
    (fun v _ => vertW_length X k σ ρ v)
  rw [List.length_finRange] at h2
  nlinarith

lemma wide_good (j2 : ℕ) : ∀ c ∈ (SigmaRho.data X k σ ρ j2).wide, Good X k (j2 + 3) c := by
  intro c hc
  rcases List.mem_append.1 hc with hc | hc
  · exact edge_good X k j2 c hc
  · obtain ⟨v, _, hv⟩ := List.mem_flatMap.1 hc
    exact vert_good X k σ ρ (j2 + 3) (by omega) v c hv

lemma encLen_le (C j2 : ℕ) (hκ : CostsBounded X.κ X.n C) (hj : j2 ≤ X.m + 1) :
    (SigmaRho.data X k σ ρ j2).encLen ≤ 80 * (X.n + 1) ^ (C + 7) := by
  set N := X.n + 1 with hN
  have hN1 : 1 ≤ N := by omega
  have hp : ∀ a, a ≤ C + 7 → N ^ a ≤ N ^ (C + 7) := fun a ha => Nat.pow_le_pow_right hN1 ha
  have hna := na_le X k
  have hm := length_edgeList_le X.G
  have hjm : j2 + 3 ≤ X.n ^ 2 + 4 := by unfold VGraph.m at hj; omega
  -- the wide constraints
  have hW : ((SigmaRho.data X k σ ρ j2).wide.map (SigmaRho.data X k σ ρ j2).wconsLen).sum ≤
      2 * X.n * X.n * (X.n * (X.n + 1) + 2 * (SigmaRho.na X k + 1) + 4 * (X.n + 1) ^ 3 * (j2 + 3)) :=
    sum_map_le' _ _ _ (fun c hc => wcons_le X k σ ρ j2 c (wide_good X k σ ρ j2 c hc)) |>.trans
      (Nat.mul_le_mul_right _ (wide_length X k σ ρ j2))
  have hA : ∑ y, Nat.size (SigmaRho.adom X k y) ≤ SigmaRho.na X k * (X.n + 1) := by
    calc ∑ y, Nat.size (SigmaRho.adom X k y) ≤ ∑ _y : Fin (SigmaRho.na X k), (X.n + 1) :=
          Finset.sum_le_sum fun y _ => (size_le_self _).trans (adom_le X k y)
      _ = _ := by simp
  have hK : ∑ v, Nat.size (X.κ v) ≤ X.n * X.n ^ C := by
    calc ∑ v, Nat.size (X.κ v) ≤ ∑ _v : Fin X.n, X.n ^ C :=
          Finset.sum_le_sum fun v _ => (size_le_self _).trans (hκ v)
      _ = _ := by simp
  have hs := size_le_self X.n
  show 1 + X.n + SigmaRho.na X k + (∑ y, Nat.size (SigmaRho.adom X k y)) +
    ((SigmaRho.data X k σ ρ j2).wide.map (SigmaRho.data X k σ ρ j2).wconsLen).sum +
    ([] : List (Clause X.n)).length * (2 * Nat.size X.n + 4) +
    (∑ _i : Fin 1, (X.n + X.n ^ 2 + X.n * (Nat.size X.n + 1))) +
    X.n * (Nat.size X.n + 1) + 1 + (([] : List (Finset (Fin X.n))).map fun F =>
      F.card * (Nat.size X.n + 1) + 1).sum + ∑ v, Nat.size (X.κ v) ≤ _
  simp only [List.length_nil, zero_mul, add_zero, List.map_nil, List.sum_nil, Finset.univ_unique,
    Finset.sum_singleton]
  -- crude bounds by powers of `N`
  have e1 : X.n ≤ N := by omega
  have hx : X.n * X.n ^ C ≤ N ^ (C + 1) := by
    rw [pow_succ, mul_comm]; exact Nat.mul_le_mul (Nat.pow_le_pow_left e1 C) e1
  have hWN : 2 * X.n * X.n * (X.n * (X.n + 1) + 2 * (SigmaRho.na X k + 1) + 4 * (X.n + 1) ^ 3 * (j2 + 3))
      ≤ 2 * N * N * (N * N + 2 * (N * N + 1) + 4 * N ^ 3 * (N ^ 2 + 4)) := by
    have : SigmaRho.na X k ≤ N * N := hna.trans (Nat.mul_le_mul e1 e1)
    have : j2 + 3 ≤ N ^ 2 + 4 := hjm.trans (by gcongr)
    gcongr
  have hWN2 : 2 * N * N * (N * N + 2 * (N * N + 1) + 4 * N ^ 3 * (N ^ 2 + 4)) ≤ 50 * N ^ 7 := by
    have h1 : N ^ 2 ≤ N ^ 3 := Nat.pow_le_pow_right hN1 (by norm_num)
    have h2 : N ^ 3 ≤ N ^ 5 := Nat.pow_le_pow_right hN1 (by norm_num)
    have h3 : 1 ≤ N ^ 2 := Nat.one_le_pow _ _ hN1
    have : 2 * N * N * (N * N + 2 * (N * N + 1) + 4 * N ^ 3 * (N ^ 2 + 4)) =
      2 * N ^ 2 * (3 * N ^ 2 + 2 + 4 * N ^ 5 + 16 * N ^ 3) := by ring
    rw [this]
    have : 3 * N ^ 2 + 2 + 4 * N ^ 5 + 16 * N ^ 3 ≤ 25 * N ^ 5 := by nlinarith
    calc 2 * N ^ 2 * (3 * N ^ 2 + 2 + 4 * N ^ 5 + 16 * N ^ 3) ≤ 2 * N ^ 2 * (25 * N ^ 5) :=
          Nat.mul_le_mul_left _ this
      _ = 50 * N ^ 7 := by ring
  have t1 := hp 1 (by omega); have t2 := hp 2 (by omega); have t3 := hp 3 (by omega)
  have t7 := hp 7 (by omega); have tC := hp (C + 1) (by omega)
  have t0 : 1 ≤ N ^ (C + 7) := Nat.one_le_pow _ _ hN1
  simp only [pow_one] at t1
  have q1 : SigmaRho.na X k ≤ N ^ 2 := by nlinarith
  have q2 : SigmaRho.na X k * (X.n + 1) ≤ N ^ 3 := by
    rw [pow_succ]; exact Nat.mul_le_mul q1 le_rfl
  have q3 : X.n ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left e1 2
  have q4 : X.n * (Nat.size X.n + 1) ≤ N ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul e1 (by omega)
  omega

/-! ## The hypotheses of (iii) -/

lemma S'_le (j2 : ℕ) : (SigmaRho.data X k σ ρ j2).S' ≤ (SigmaRho.data X k σ ρ j2).S ^ 2 := by
  have hS := S_eq X k σ ρ j2
  have hm := m_eq X k σ ρ j2
  have hl := length_edgeList_le X.G
  unfold VGraph.m at hm
  simp only [WVEData.S', hS, hm]
  simp only [SigmaRho.data, List.length_nil, List.map_nil, List.sum_nil, add_zero]
  nlinarith

lemma block_mem (j2 : ℕ) (v : Fin X.n) (l : Fin (SigmaRho.tv X k v)) :
    SigmaRho.blockW X k v l ∈ (SigmaRho.data X k σ ρ j2).wide := by
  show SigmaRho.blockW X k v l ∈ SigmaRho.edgeW X k j2 ++ (List.finRange X.n).flatMap (SigmaRho.vertW X k σ ρ)
  apply List.mem_append_right
  apply List.mem_flatMap.2
  refine ⟨v, List.mem_finRange v, ?_⟩
  unfold SigmaRho.vertW
  rw [dif_pos (by have := l.isLt; omega)]
  exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_finRange l))

lemma det_U (j2 : ℕ) (U : Finset (Fin X.n)) (b : Asg X k)
    (h : ∀ c ∈ (SigmaRho.data X k σ ρ j2).wide,
      (SigmaRho.data X k σ ρ j2).cval c (fun x : Fin X.n => decide (x ∈ U)) b ≠ 0) :
    b = bstar X k U := by
  apply uniq X k σ ρ j2 U b
  intro v l
  exact (block01 X k σ ρ j2 U b v l).resolve_right (h _ (block_mem X k σ ρ j2 v l))

lemma determined (j2 : ℕ) : (SigmaRho.data X k σ ρ j2).Determined := by
  intro φ b b' hb hb' y _
  obtain ⟨U, rfl⟩ : ∃ U : Finset (Fin X.n), φ = fun x : Fin X.n => decide (x ∈ U) :=
    ⟨(finsetEquiv X.n).symm φ, ((finsetEquiv X.n).apply_symm_apply φ).symm⟩
  rw [det_U X k σ ρ j2 U b hb, det_U X k σ ρ j2 U b' hb']

lemma auxUsed (j2 : ℕ) : (SigmaRho.data X k σ ρ j2).AuxUsed := by
  intro y
  obtain ⟨⟨v, l⟩, rfl⟩ := finSigmaFinEquiv.surjective y
  refine ⟨SigmaRho.blockW X k v l, block_mem X k σ ρ j2 v l, ?_⟩
  show SigmaRho.zIdx X k v l ∈ (SigmaRho.blockW X k v l).ascope
  unfold SigmaRho.blockW wcOf
  simp

lemma L_nonneg (j2 : ℕ) : 0 ≤ (SigmaRho.data X k σ ρ j2).L := by
  apply List.sum_nonneg
  intro x hx
  obtain ⟨c, _, rfl⟩ := List.mem_map.1 hx
  show 0 ≤ cw X k c
  unfold cw
  apply add_nonneg (by positivity)
  apply Finset.sum_nonneg
  intro y _
  apply Real.logb_nonneg (by norm_num)
  have : 2 ≤ SigmaRho.adom X k y := by unfold SigmaRho.adom; omega
  exact_mod_cast (show 1 ≤ SigmaRho.adom X k y by omega)

theorem corSigmaRhoR : CorSigmaRhoR := by
  intro C _
  refine ⟨C + 7 + 80, fun X k σ ρ hκ => ⟨fun s i h _ => count_eq X k σ ρ s i h, ?_⟩⟩
  intro j2 _ hj2
  refine ⟨S_eq X k σ ρ j2, S'_le X k σ ρ j2, L_le X k σ ρ j2, Bw_le X k σ ρ j2, fun hn => ?_⟩
  have hS := S_eq X k σ ρ j2
  refine ⟨le_rfl, fun x => Or.inl ⟨0, x, rfl⟩, fun _ _ h => h, determined X k σ ρ j2,
    auxUsed X k σ ρ j2, fun v => ?_, ?_⟩
  · rw [hS]
    exact (hκ v).trans (Nat.pow_le_pow_left (by omega) C)
  · have h1 := encLen_le X k σ ρ C j2 hκ hj2
    have h2 : 80 * (X.n + 1) ^ (C + 7) ≤ (X.n + 1) ^ (C + 7 + 80) :=
      le_pow_of_le_mul (by omega) le_rfl
    have h3 : (X.n + 1) ^ (C + 7 + 80) ≤ (SigmaRho.data X k σ ρ j2).S ^ (C + 7 + 80) := by
      rw [hS]; exact Nat.pow_le_pow_left (by omega) _
    have h4 : ((SigmaRho.data X k σ ρ j2).encLen : ℝ) ≤
        ((SigmaRho.data X k σ ρ j2).S : ℝ) ^ (C + 7 + 80) := by
      exact_mod_cast h1.trans (h2.trans h3)
    refine h4.trans (pow_le_pow_left₀ (by positivity) ?_ _)
    have := L_nonneg X k σ ρ j2
    linarith

end PaperII.Batch3.SigmaRhoProof
