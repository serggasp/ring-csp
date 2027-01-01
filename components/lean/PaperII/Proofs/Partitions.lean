/-
Paper II, `cor:partitions`, reduction form: proof of `PaperII.Batch4.CorPartitionsR`. Does not
depend on `TandonHyp`.

Route. A labelling `a` defines the partition `ofLab a` into its fibres; its cost is `labCost a`.
(i) Every partition into `j` blocks is `ofLab a` for exactly `j!` surjections `a` onto `Fin j`
(`card_surj`). (ii), (iii) The partition functions are sums of monomials `z^{labCost a}`
(`leastRead_sum`); every partition that separates the terminals (pairs) is `ofLab` of a labelling
in `{0, …, n-1}` that increases along the terminals (`lab`, by ranks of keys). (iv) Summing out the
colours gives `s^{k(G_a)}` (`card_colours`); lem:surjections and the interpolation in `s` keep the
surjections with `k(G_a) = j`, which are those whose blocks are connected (`kGa_eq_iff`).
-/
import PaperII.Proofs.Fas
import PaperII.Proofs.Surjections
import PaperII.Proofs.ConnCommon

namespace PaperII.Batch4.PartProof

open PaperII PaperII.Batch1 PaperII.Batch2 PaperII.Batch4.OrderEnc Polynomial

/-! ## Partitions of labellings -/

section lab

variable {n : ℕ}

/-- The partition of `Fin n` into the fibres of a labelling. -/
def ofLab {β : Type} [DecidableEq β] (a : Fin n → β) : Part n :=
  @Finpartition.ofSetoid _ _ _ (Setoid.ker a) (fun x y => decEq (a x) (a y))

lemma sameBlock_iff_mem (P : Part n) (u v : Fin n) : SameBlock P u v ↔ u ∈ P.part v :=
  (Finpartition.mem_part_iff_exists P).symm

lemma sameBlock_iff_part (P : Part n) (u v : Fin n) : SameBlock P u v ↔ P.part u = P.part v := by
  rw [sameBlock_iff_mem]
  exact P.mem_part_iff_part_eq_part (Finset.mem_univ _) (Finset.mem_univ _)

lemma sameBlock_symm (P : Part n) {u v : Fin n} (h : SameBlock P u v) : SameBlock P v u := by
  rw [sameBlock_iff_part] at *; exact h.symm

lemma sameBlock_ofLab {β : Type} [DecidableEq β] (a : Fin n → β) (u v : Fin n) :
    SameBlock (ofLab a) u v ↔ a u = a v := by
  rw [sameBlock_iff_mem]
  unfold ofLab
  rw [Finpartition.mem_part_ofSetoid_iff_rel]
  exact eq_comm

lemma part_ext (P Q : Part n) (h : ∀ u v, SameBlock P u v ↔ SameBlock Q u v) : P = Q := by
  have hpart : ∀ u, P.part u = Q.part u := fun u => by
    ext w; rw [← sameBlock_iff_mem, ← sameBlock_iff_mem]; exact h w u
  have key : ∀ (P Q : Part n), (∀ u, P.part u = Q.part u) → ∀ p ∈ P.parts, p ∈ Q.parts := by
    intro P Q hpq p hp
    obtain ⟨u, hu⟩ := P.nonempty_of_mem_parts hp
    rw [← P.part_eq_of_mem hp hu, hpq u]
    exact Q.part_mem.2 (Finset.mem_univ u)
  exact Finpartition.ext (Finset.ext fun p =>
    ⟨key P Q hpart p, key Q P (fun u => (hpart u).symm) p⟩)

/-- `a` labels the blocks of `P` injectively. -/
def Fits {β : Type} (a : Fin n → β) (P : Part n) : Prop := ∀ u v, a u = a v ↔ SameBlock P u v

lemma ofLab_eq_iff {β : Type} [DecidableEq β] (a : Fin n → β) (P : Part n) :
    ofLab a = P ↔ Fits a P := by
  constructor
  · rintro rfl u v; exact (sameBlock_ofLab a u v).symm
  · intro h; exact part_ext _ _ fun u v => (sameBlock_ofLab a u v).trans (h u v)

lemma card_parts_ofLab {j : ℕ} (a : Fin n → Fin j) (ha : Function.Surjective a) :
    (ofLab a).parts.card = j := by
  have e : (ofLab a).parts = (Finset.univ.image a).image
      (fun y => Finset.univ.filter fun w => y = a w) := by
    rw [Finset.image_image]
    rfl
  rw [e, Finset.card_image_of_injOn, Finset.image_univ_of_surjective ha, Finset.card_univ,
    Fintype.card_fin]
  intro y hy y' _ hyy
  obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
  simp only at hyy
  have : v ∈ Finset.univ.filter fun w => y' = a w := hyy ▸ (by simp)
  simpa [eq_comm] using this

/-- The block of `v` as an element of the parts. -/
def blk (P : Part n) (v : Fin n) : ↥P.parts := ⟨P.part v, P.part_mem.2 (Finset.mem_univ v)⟩

lemma blk_eq_iff (P : Part n) (u v : Fin n) : blk P u = blk P v ↔ SameBlock P u v := by
  rw [sameBlock_iff_part, blk, blk, Subtype.mk.injEq]

lemma blk_surj (P : Part n) : Function.Surjective (blk P) := by
  rintro ⟨b, hb⟩
  obtain ⟨v, hv⟩ := P.nonempty_of_mem_parts hb
  exact ⟨v, Subtype.ext (P.part_eq_of_mem hb hv)⟩

/-- The labellings of the blocks of `P` by an equivalence. -/
def lift {j : ℕ} (P : Part n) (e : ↥P.parts ≃ Fin j) : Fin n → Fin j := fun v => e (blk P v)

lemma fits_lift {j : ℕ} (P : Part n) (e : ↥P.parts ≃ Fin j) : Fits (lift P e) P := fun u v => by
  simp only [lift]; rw [e.apply_eq_iff_eq, blk_eq_iff]

open Classical in
lemma card_fiber (j : ℕ) (P : Part n) (hP : P.parts.card = j) :
    (Finset.univ.filter fun a : Fin n → Fin j => Function.Surjective a ∧ Fits a P).card =
      j.factorial := by
  classical
  have himg : (Finset.univ.filter fun a : Fin n → Fin j => Function.Surjective a ∧ Fits a P) =
      Finset.univ.image (lift P) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨hs, hf⟩
      have hb : ∀ b : ↥P.parts, ∃ v, blk P v = b := blk_surj P
      choose rep hrep using hb
      refine ⟨Equiv.ofBijective (fun b => a (rep b)) ⟨fun b b' h => ?_, fun y => ?_⟩, ?_⟩
      · rw [← hrep b, ← hrep b']
        exact (blk_eq_iff P _ _).2 ((hf _ _).1 h)
      · obtain ⟨v, rfl⟩ := hs y
        exact ⟨blk P v, (hf _ _).2 ((blk_eq_iff P _ _).1 (hrep _))⟩
      · funext v
        exact (hf _ _).2 ((blk_eq_iff P _ _).1 (hrep _))
    · rintro ⟨e, rfl⟩
      refine ⟨fun y => ?_, fits_lift P e⟩
      obtain ⟨v, hv⟩ := blk_surj P (e.symm y)
      exact ⟨v, by simp [lift, hv]⟩
  rw [himg, Finset.card_image_of_injective]
  · rw [Finset.card_univ]
    have : Fintype.card ↥P.parts = Fintype.card (Fin j) := by simp [hP]
    rw [Fintype.card_equiv (Fintype.equivOfCardEq this)]
    simp [hP]
  · intro e e' h
    ext b : 1
    obtain ⟨v, rfl⟩ := blk_surj P b
    exact congrFun h v

/-- Every partition into `j` blocks arises from `j!` surjections. -/
theorem card_surj (j : ℕ) (Q : Part n → Prop) [DecidablePred Q] :
    (Finset.univ.filter fun a : Fin n → Fin j => Function.Surjective a ∧ Q (ofLab a)).card =
      j.factorial * (Finset.univ.filter fun P : Part n => P.parts.card = j ∧ Q P).card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := ofLab) (t := Finset.univ.filter fun P : Part n =>
    P.parts.card = j ∧ Q P)]
  · rw [Finset.sum_const_nat (m := j.factorial), mul_comm]
    intro P hP
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hP
    rw [Finset.filter_filter]
    convert card_fiber j P hP.1 using 2
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨hs, -⟩, he⟩; exact ⟨hs, (ofLab_eq_iff a P).1 he⟩
    · rintro ⟨hs, hf⟩
      have he := (ofLab_eq_iff a P).2 hf
      exact ⟨⟨hs, he ▸ hP.2⟩, he⟩
  · intro a ha
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha ⊢
    exact ⟨card_parts_ofLab a ha.1, ha.2⟩

end lab

/-! ## Values of the constraints -/

lemma eqOn_val {N : ℕ} (s : Finset (Fin N)) (A : Fin N → ℤ) {u w : Fin N} (hu : u ∈ s) (hw : w ∈ s) :
    eqOn (fun u v => if u ∈ s ∧ v ∈ s then decide (A u < A v) else false) u w = decide (A u = A w) := by
  simp only [eqOn, hu, hw, and_self, ite_true]
  by_cases h : A u = A w
  · simp [h]
  · rcases lt_or_gt_of_ne h with h' | h' <;> simp [h, h', not_lt.2 h'.le]

lemma prod_X_pow {α : Type} (L : List α) (f : α → ℕ) :
    (L.map fun e => (X : ℚ[X]) ^ f e).prod = X ^ (L.map f).sum := by
  induction L with
  | nil => simp
  | cons e L ih => simp [ih, pow_add]

lemma prod_ite_all {α : Type} (L : List α) (p : α → Prop) [DecidablePred p] :
    (L.map fun e => if p e then (1 : ℚ[X]) else 0).prod = if ∀ e ∈ L, p e then 1 else 0 := by
  induction L with
  | nil => simp
  | cons e L ih =>
    simp only [List.map_cons, List.prod_cons, ih, List.forall_mem_cons]
    by_cases h : p e <;> simp [h]

lemma pairC_val {N : ℕ} (u u' : Fin N) (A : Fin N → ℤ) :
    (pairC u u' : OrderConstraint N ℚ[X]).f (fun x => A x) = if A u ≠ A u' then 1 else 0 := by
  refine (ocOfLt_f (N := N) _ _ A).trans ?_
  have h1 : u ∈ ({u, u'} : Finset (Fin N)) := by simp
  have h2 : u' ∈ ({u, u'} : Finset (Fin N)) := by simp
  rw [eqOn_val _ _ h1 h2]
  by_cases h : A u = A u' <;> simp [h]

variable (Y : PGraph)

lemma edgeC_val {N : ℕ} (au av : Fin N) (e : Fin Y.n × Fin Y.n) (A : Fin N → ℤ) :
    (Y.edgeC au av e).f (fun x => A x) =
      X ^ (if A au = A av then Y.κeq e.1 e.2 else Y.κne e.1 e.2) := by
  refine (ocOfLt_f (N := N) _ _ A).trans ?_
  have h1 : au ∈ ({au, av} : Finset (Fin N)) := by simp
  have h2 : av ∈ ({au, av} : Finset (Fin N)) := by simp
  rw [eqOn_val _ _ h1 h2]
  by_cases h : A au = A av <;> simp [h, Batch4.zpow]

/-- The cost of the partition of a labelling, read off the labels. -/
def labCost {β : Type} [DecidableEq β] (a : Fin Y.n → β) : ℕ :=
  (Y.edges.map fun e => if a e.1 = a e.2 then Y.κeq e.1 e.2 else Y.κne e.1 e.2).sum

lemma labCost_comp {β γ : Type} [DecidableEq β] [DecidableEq γ] (g : β → γ) (hg : Function.Injective g)
    (a : Fin Y.n → β) : labCost Y (fun v => g (a v)) = labCost Y a := by
  unfold labCost
  congr 1
  refine List.map_congr_left fun e _ => ?_
  simp only [hg.eq_iff]

lemma cost_of_fits {β : Type} [DecidableEq β] (a : Fin Y.n → β) (P : Part Y.n) (h : Fits a P) :
    Y.cost P = labCost Y a := by
  classical
  unfold PGraph.cost labCost
  congr 1
  refine List.map_congr_left fun e _ => ?_
  by_cases hs : a e.1 = a e.2
  · simp only [hs, ((h _ _).1 hs), ite_true]
  · have : ¬ SameBlock P e.1 e.2 := fun h' => hs ((h _ _).2 h')
    simp only [hs, this, ite_false]

lemma cost_ofLab {β : Type} [DecidableEq β] (a : Fin Y.n → β) : Y.cost (ofLab a) = labCost Y a :=
  cost_of_fits Y a _ ((ofLab_eq_iff a _).1 rfl)

lemma prod_edges {N : ℕ} (au : Fin Y.n → Fin N) (A : Fin N → ℤ) :
    ((Y.edges.map fun e => Y.edgeC (au e.1) (au e.2) e).map fun c => c.f fun x => A x).prod =
      X ^ labCost Y (fun v => A (au v)) := by
  rw [List.map_map, labCost, ← prod_X_pow]
  congr 1
  refine List.map_congr_left fun e _ => ?_
  exact edgeC_val Y _ _ e A

/-! ## Part (i) -/

lemma surjSum1 (j : ℕ) :
    Y.data1.surjSum j = ∑ a ∈ Finset.univ.filter (fun a : Fin Y.n → Fin j =>
      Function.Surjective a ∧ ∀ h ∈ Y.data1.H, h.holds (fun x => ((a x : ℕ) : ℤ))),
      X ^ labCost Y a := by
  refine Finset.sum_congr rfl fun a _ => ?_
  refine (prod_edges Y (N := Y.n) id (fun x => ((a x : ℕ) : ℤ))).trans ?_
  rw [labCost_comp Y (fun y : Fin j => ((y : ℕ) : ℤ)) (fun y y' h => Fin.ext (by simpa using h))]
  rfl

theorem part1 (j h : ℕ) : ((j.factorial * Y.count1 j h : ℕ) : ℚ) = (Y.data1.surjSum j).coeff h := by
  classical
  rw [surjSum1, Polynomial.finsetSum_coeff]
  simp only [coeff_X_pow]
  rw [Finset.sum_boole, Finset.filter_filter, PGraph.count1, ← card_surj]
  congr 2
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, cost_ofLab]
  constructor
  · rintro ⟨hs, he⟩; exact ⟨⟨hs, fun c hc => absurd hc List.not_mem_nil⟩, he.symm⟩
  · rintro ⟨⟨hs, -⟩, he⟩; exact ⟨hs, he.symm⟩

/-! ## Least-cost reading -/

lemma leastRead_sum {α : Type} (S : Finset α) (e : α → ℕ) (K : Set ℕ)
    (hK : ∀ k, k ∈ K ↔ ∃ x ∈ S, e x = k) : LeastRead (∑ x ∈ S, (X : ℚ[X]) ^ e x) K := by
  classical
  set Z := ∑ x ∈ S, (X : ℚ[X]) ^ e x
  have hne : ∀ k, Z.coeff k ≠ 0 ↔ k ∈ K := by
    intro k
    have hc : Z.coeff k = ((S.filter fun x => e x = k).card : ℚ) := by
      simp only [Z, Polynomial.finsetSum_coeff, coeff_X_pow]
      rw [Finset.sum_boole]
      simp only [eq_comm]
    rw [hc, Nat.cast_ne_zero, Finset.card_ne_zero, Finset.filter_nonempty_iff, hK]
  have hZ : Z ≠ 0 ↔ K.Nonempty := by
    constructor
    · intro h
      exact ⟨_, (hne _).1 (mt trailingCoeff_eq_zero.1 h)⟩
    · rintro ⟨k, hk⟩ h0
      exact (hne k).2 hk (by rw [h0, coeff_zero])
  refine ⟨hZ, fun hK' => ⟨(hne _).1 (mt trailingCoeff_eq_zero.1 (hZ.2 hK')), fun k hk => ?_⟩⟩
  exact natTrailingDegree_le_of_ne_zero ((hne k).2 hk)

/-! ## Labellings of partitions by ranks -/

section rank

variable {n : ℕ}

/-- The rank of `x` in a finite set of naturals. -/
def rank (K : Finset ℕ) (x : ℕ) : ℕ := (K.filter (· < x)).card

lemma rank_lt_rank {K : Finset ℕ} {x y : ℕ} (hx : x ∈ K) (hxy : x < y) : rank K x < rank K y := by
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun z hz => ?_).2 ⟨x, ?_, ?_⟩)
  · simp only [Finset.mem_filter] at hz ⊢; exact ⟨hz.1, hz.2.trans hxy⟩
  · simp [hx, hxy]
  · simp

lemma rank_lt_card {K : Finset ℕ} {x : ℕ} (hx : x ∈ K) : rank K x < K.card :=
  Finset.card_lt_card ((Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).2 ⟨x, hx, by simp⟩)

lemma rank_eq_iff {K : Finset ℕ} {x y : ℕ} (hx : x ∈ K) (hy : y ∈ K) :
    rank K x = rank K y ↔ x = y := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  rcases lt_trichotomy x y with h' | h' | h'
  · exact absurd h (rank_lt_rank hx h').ne
  · exact h'
  · exact absurd h (rank_lt_rank hy h').ne'

variable (us : List (Fin n)) (P : Part n)

/-- Key of a vertex: its index among the terminals, or `p + v` for a non-terminal. -/
def gkey (w : Fin n) : ℕ := if w ∈ us then us.idxOf w else us.length + w

lemma gkey_inj : Function.Injective (gkey us) := by
  intro w w' h
  unfold gkey at h
  by_cases hw : w ∈ us <;> by_cases hw' : w' ∈ us <;> simp only [hw, hw', ite_true, ite_false] at h
  · exact (List.idxOf_inj hw).1 h
  · have := List.idxOf_lt_length_of_mem hw; omega
  · have := List.idxOf_lt_length_of_mem hw'; omega
  · exact Fin.ext (by omega)

/-- Key of a block: the least key of its vertices. -/
def keyF (b : Finset (Fin n)) : ℕ := if h : b.Nonempty then (b.image (gkey us)).min' (h.image _) else 0

/-- Key of the block of `v`. -/
def key (v : Fin n) : ℕ := keyF us (P.part v)

lemma part_ne (v : Fin n) : (P.part v).Nonempty := P.part_nonempty.2 (Finset.mem_univ v)

lemma key_le (v w : Fin n) (hw : w ∈ P.part v) : key us P v ≤ gkey us w := by
  unfold key keyF
  rw [dite_eq_left_of_eq_true (eq_true (part_ne P v))]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hw)

lemma key_mem (v : Fin n) : ∃ w ∈ P.part v, gkey us w = key us P v := by
  unfold key keyF
  rw [dite_eq_left_of_eq_true (eq_true (part_ne P v))]
  exact Finset.mem_image.1 (Finset.min'_mem _ _)

lemma key_eq_iff (u v : Fin n) : key us P u = key us P v ↔ SameBlock P u v := by
  rw [sameBlock_iff_part]
  refine ⟨fun h => ?_, fun h => by unfold key; rw [h]⟩
  obtain ⟨w, hw, hwk⟩ := key_mem us P u
  obtain ⟨w', hw', hwk'⟩ := key_mem us P v
  have : w = w' := gkey_inj us (hwk.trans (h.trans hwk'.symm))
  subst this
  rw [← P.part_eq_of_mem (P.part_mem.2 (Finset.mem_univ u)) hw,
    ← P.part_eq_of_mem (P.part_mem.2 (Finset.mem_univ v)) hw']

lemma key_term (hP : us.Pairwise fun u u' => ¬ SameBlock P u u') (u : Fin n) (hu : u ∈ us) : key us P u = us.idxOf u := by
  have hg : gkey us u = us.idxOf u := by simp [gkey, hu]
  refine le_antisymm (hg ▸ key_le us P u u (P.mem_part_self.2 (Finset.mem_univ u))) ?_
  obtain ⟨w, hw, hwk⟩ := key_mem us P u
  rw [← hwk, ← hg]
  by_cases hwu : w ∈ us
  · by_cases he : w = u
    · rw [he]
    · have : Std.Symm (fun u u' => ¬ SameBlock P u u') := ⟨fun a b h h' => h (sameBlock_symm P h')⟩
      exact absurd ((sameBlock_iff_mem P w u).2 hw) (hP.forall hwu hu he)
  · have := List.idxOf_lt_length_of_mem hu
    simp only [gkey, hwu, hu, ite_true, ite_false]
    omega

/-- The labelling of `P` by the ranks of the keys of the blocks. -/
def rk (v : Fin n) : ℕ := rank (Finset.univ.image (key us P)) (key us P v)

lemma rk_lt (v : Fin n) : rk us P v < n := by
  refine (rank_lt_card (Finset.mem_image_of_mem _ (Finset.mem_univ v))).trans_le ?_
  exact Finset.card_image_le.trans (by simp)

lemma rk_eq_iff (u v : Fin n) : rk us P u = rk us P v ↔ SameBlock P u v := by
  rw [rk, rk, rank_eq_iff (Finset.mem_image_of_mem _ (Finset.mem_univ u))
    (Finset.mem_image_of_mem _ (Finset.mem_univ v)), key_eq_iff]

lemma idxOf_zip {α : Type} [DecidableEq α] :
    ∀ l : List α, l.Nodup → ∀ p ∈ l.zip l.tail, l.idxOf p.1 < l.idxOf p.2
  | [], _, p, hp => by simp at hp
  | [x], _, p, hp => by simp at hp
  | x :: y :: t, hnd, p, hp => by
    simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons] at hp
    have hx : x ∉ y :: t := (List.nodup_cons.1 hnd).1
    rcases hp with rfl | hp
    · have hxy : x ≠ y := fun h => hx (h ▸ List.mem_cons_self)
      rw [List.idxOf_cons_self, List.idxOf_cons_ne _ hxy]
      omega
    · have ih := idxOf_zip (y :: t) (List.nodup_cons.1 hnd).2 p hp
      have h1 : p.1 ∈ y :: t := (List.of_mem_zip hp).1
      have h2 : p.2 ∈ y :: t := List.mem_cons_of_mem _ (List.of_mem_zip hp).2
      have n1 : x ≠ p.1 := fun h => hx (h ▸ h1)
      have n2 : x ≠ p.2 := fun h => hx (h ▸ h2)
      rw [List.idxOf_cons_ne _ n1, List.idxOf_cons_ne _ n2]
      omega

lemma pairwise_of_zip {α : Type} {R : α → α → Prop} (hR : ∀ a b c, R a b → R b c → R a c) :
    ∀ l : List α, (∀ p ∈ l.zip l.tail, R p.1 p.2) → l.Pairwise R
  | [], _ => List.Pairwise.nil
  | [x], _ => List.pairwise_singleton _ _
  | x :: y :: t, h => by
    have h1 : R x y := h (x, y) (by simp)
    have ih := pairwise_of_zip hR (y :: t) fun p hp => h p (by
      simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons] at hp ⊢; exact Or.inr hp)
    refine List.Pairwise.cons (fun z hz => ?_) ih
    rcases List.mem_cons.1 hz with rfl | hz
    · exact h1
    · exact hR _ _ _ h1 (List.rel_of_pairwise_cons ih hz)

lemma rk_chain (hP : us.Pairwise fun u u' => ¬ SameBlock P u u') (hnd : us.Nodup) :
    ∀ p ∈ us.zip us.tail, rk us P p.1 < rk us P p.2 := by
  intro p hp
  have h1 : p.1 ∈ us := (List.of_mem_zip hp).1
  have h2 : p.2 ∈ us := List.mem_of_mem_tail (List.of_mem_zip hp).2
  refine rank_lt_rank (Finset.mem_image_of_mem _ (Finset.mem_univ _)) ?_
  rw [key_term us P hP _ h1, key_term us P hP _ h2]
  exact idxOf_zip us hnd p hp

end rank

/-! ## Parts (ii) and (iii) -/

lemma chain_iff {N : ℕ} (us : List (Fin N)) (A : Fin N → ℤ) :
    (∀ c ∈ chainC us, c.holds A) ↔ ∀ p ∈ us.zip us.tail, A p.1 < A p.2 := by
  simp only [chainC, List.forall_mem_map, ltC_holds]

lemma Z_eq (I : OrderInst ℚ[X]) (S : Finset (Fin I.n0 → ℤ)) (e : (Fin I.n0 → ℤ) → ℕ)
    (hS : S ⊆ I.assignments) (hw : ∀ A ∈ I.assignments, I.weight A = if A ∈ S then X ^ e A else 0) :
    I.Z = ∑ A ∈ S, (X : ℚ[X]) ^ e A := by
  unfold OrderInst.Z
  rw [Finset.sum_congr rfl hw, ← Finset.sum_filter]
  congr 1
  ext A
  simp only [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨hS h, h⟩⟩

lemma mem_box (n : ℕ) (A : Fin n → ℤ) :
    A ∈ Fintype.piFinset (fun _ : Fin n => Finset.Icc ((0 : ℕ) : ℤ) ((n - 1 : ℕ) : ℤ)) ↔
      ∀ v, 0 ≤ A v ∧ A v ≤ ((n - 1 : ℕ) : ℤ) := by
  simp [Fintype.mem_piFinset]

lemma rk_box {n : ℕ} (us : List (Fin n)) (P : Part n) :
    (fun v => (rk us P v : ℤ)) ∈
      Fintype.piFinset (fun _ : Fin n => Finset.Icc ((0 : ℕ) : ℤ) ((n - 1 : ℕ) : ℤ)) := by
  rw [mem_box]
  intro v
  have := rk_lt us P v
  omega

lemma fits_rk {n : ℕ} (us : List (Fin n)) (P : Part n) : Fits (fun v => (rk us P v : ℤ)) P :=
  fun u v => Nat.cast_inj.trans (rk_eq_iff us P u v)

theorem part2 (us : List (Fin Y.n)) (hnd : us.Nodup) :
    LeastRead (Y.inst2 us).Z {h | ∃ P, Y.SepTerm us P ∧ Y.cost P = h} := by
  classical
  set I := Y.inst2 us
  let S := I.assignments.filter fun A => ∀ p ∈ us.zip us.tail, A p.1 < A p.2
  rw [Z_eq I S (fun A => labCost Y (A : Fin Y.n → ℤ)) (Finset.filter_subset _ _) fun A hA => ?_]
  · refine leastRead_sum S _ _ fun k => ⟨?_, ?_⟩
    · rintro ⟨P, hP, rfl⟩
      refine ⟨_, Finset.mem_filter.2 ⟨rk_box us P, ?_⟩, (cost_of_fits Y _ P (fits_rk us P)).symm⟩
      intro p hp
      exact Nat.cast_lt.2 (rk_chain us P hP hnd p hp)
    · rintro ⟨A, hA, rfl⟩
      refine ⟨ofLab A, ?_, cost_ofLab Y A⟩
      have hpw := pairwise_of_zip (fun a b c (h1 : A a < A b) h2 => h1.trans h2) us
        (Finset.mem_filter.1 hA).2
      exact hpw.imp fun h h' => h.ne ((sameBlock_ofLab A _ _).1 h')
  · unfold OrderInst.weight
    have h1 := prod_ite_all (I.cmp) (fun c => c.holds A)
    rw [h1]
    have h2 : (I.further.map fun c => c.f fun x => A x).prod = X ^ labCost Y (A : Fin Y.n → ℤ) :=
      prod_edges Y (N := Y.n) id A
    rw [h2]
    have h3 : (∀ c ∈ I.cmp, c.holds A) ↔ A ∈ S := by
      rw [Finset.mem_filter]
      exact ⟨fun h => ⟨hA, (chain_iff (N := Y.n) us A).1 h⟩, fun h => (chain_iff (N := Y.n) us A).2 h.2⟩
    by_cases h : A ∈ S
    · rw [if_pos (h3.2 h), if_pos h, one_mul]
    · rw [if_neg (mt h3.1 h), if_neg h, zero_mul]

lemma weight3 (D : List (Fin Y.n × Fin Y.n)) (A : Fin Y.n → ℤ) :
    (Y.inst3 D).weight A = X ^ labCost Y A * if ∀ p ∈ D, A p.1 ≠ A p.2 then 1 else 0 := by
  simp only [OrderInst.weight, PGraph.inst3, List.map_nil, List.prod_nil, one_mul, List.map_append,
    List.prod_append]
  refine congrArg₂ (· * ·) (prod_edges Y (N := Y.n) id A) ?_
  rw [List.map_map]
  refine (congrArg List.prod (List.map_congr_left fun p _ => pairC_val p.1 p.2 A)).trans ?_
  convert prod_ite_all D (fun p => A p.1 ≠ A p.2) using 1
  split_ifs <;> simp_all

theorem part3 (D : List (Fin Y.n × Fin Y.n)) :
    LeastRead (Y.inst3 D).Z {h | ∃ P, Y.SepPairs D P ∧ Y.cost P = h} := by
  classical
  set I := Y.inst3 D
  let S := I.assignments.filter fun A => ∀ p ∈ D, A p.1 ≠ A p.2
  rw [Z_eq I S (fun A => labCost Y (A : Fin Y.n → ℤ)) (Finset.filter_subset _ _) fun A hA => ?_]
  · refine leastRead_sum S _ _ fun k => ⟨?_, ?_⟩
    · rintro ⟨P, hP, rfl⟩
      refine ⟨_, Finset.mem_filter.2 ⟨rk_box [] P, ?_⟩, (cost_of_fits Y _ P (fits_rk [] P)).symm⟩
      intro p hp h
      exact hP p hp ((fits_rk [] P _ _).1 h)
    · rintro ⟨A, hA, rfl⟩
      refine ⟨ofLab A, fun p hp h => ?_, cost_ofLab Y A⟩
      exact (Finset.mem_filter.1 hA).2 p hp ((sameBlock_ofLab A _ _).1 h)
  · refine (weight3 Y D A).trans ?_
    by_cases h : A ∈ S
    · rw [if_pos (Finset.mem_filter.1 h).2, if_pos h, mul_one]
    · rw [if_neg (fun h' => h (Finset.mem_filter.2 ⟨hA, h'⟩)), if_neg h, mul_zero]

/-! ## Graphs of labellings (part (iv)) -/

section graph

variable {n : ℕ} (G : SimpleGraph (Fin n))

/-- `G_a`: the edges of `G` whose ends have the same label. -/
def Ga {β : Type} (a : Fin n → β) : SimpleGraph (Fin n) where
  Adj u v := G.Adj u v ∧ a u = a v
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun v h => G.loopless.irrefl v h.1⟩

/-- `k(G_a)`. -/
noncomputable def kG {β : Type} (a : Fin n → β) : ℕ := Nat.card (Ga G a).ConnectedComponent

lemma Ga_comp {β γ : Type} (g : β → γ) (hg : Function.Injective g) (a : Fin n → β) :
    Ga G (fun v => g (a v)) = Ga G a := by
  ext u v; simp only [Ga, hg.eq_iff]

lemma kG_le {β : Type} (a : Fin n → β) : kG G a ≤ n := by
  unfold kG
  calc Nat.card (Ga G a).ConnectedComponent ≤ Nat.card (Fin n) :=
        Nat.card_le_card_of_surjective _ (fun c => c.exists_rep)
    _ = n := by simp

lemma const_walk {H : SimpleGraph (Fin n)} {β : Type} (σ : Fin n → β)
    (hσ : ∀ u v, H.Adj u v → σ u = σ v) {u v : Fin n} (p : H.Walk u v) : σ u = σ v := by
  induction p with
  | nil => rfl
  | cons h _ ih => exact (hσ _ _ h).trans ih

open Classical in
/-- The colourings constant on the components of `H` with colours in `T`: `|T|^{k(H)}`. -/
lemma card_colours (H : SimpleGraph (Fin n)) (T : Finset ℤ) :
    ((Fintype.piFinset fun _ : Fin n => T).filter fun σ : Fin n → ℤ => ∀ u v, H.Adj u v → σ u = σ v).card =
      T.card ^ Nat.card H.ConnectedComponent := by
  classical
  have himg : ((Fintype.piFinset fun _ : Fin n => T).filter fun σ : Fin n → ℤ => ∀ u v, H.Adj u v → σ u = σ v) =
      (Fintype.piFinset fun _ : H.ConnectedComponent => T).image
        (fun f v => f (H.connectedComponentMk v)) := by
    ext σ
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_image]
    constructor
    · rintro ⟨hT, hσ⟩
      refine ⟨SimpleGraph.ConnectedComponent.lift σ fun u v p _ => const_walk σ hσ p, fun c => ?_, rfl⟩
      induction c using SimpleGraph.ConnectedComponent.ind with
      | h v => exact hT v
    · rintro ⟨f, hf, rfl⟩
      exact ⟨fun v => hf _, fun u v h => by
        simp only [SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj h]⟩
  rw [himg, Finset.card_image_of_injective, Fintype.card_piFinset, Finset.prod_const,
    Finset.card_univ, Nat.card_eq_fintype_card]
  intro f f' h
  funext c
  induction c using SimpleGraph.ConnectedComponent.ind with
  | h v => exact congrFun h v

lemma reach_fwd {β : Type} (a : Fin n → β) {u v : Fin n} (w : (Ga G a).Walk u v) :
    ∀ S : Set (Fin n), (∀ x, a x = a u → x ∈ S) →
      ∃ (hu : u ∈ S) (hv : v ∈ S), (G.induce S).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
  induction w with
  | nil => intro S hS; exact ⟨hS _ rfl, hS _ rfl, SimpleGraph.Reachable.refl _⟩
  | @cons u c v h _ ih =>
    intro S hS
    obtain ⟨hc, hv, r⟩ := ih S fun x hx => hS x (hx.trans h.2.symm)
    refine ⟨hS _ rfl, hv, SimpleGraph.Reachable.trans ?_ r⟩
    exact SimpleGraph.Adj.reachable (show G.Adj u c from h.1)

lemma reach_bwd {β : Type} (a : Fin n → β) (S : Set (Fin n)) (b : β) (hS : ∀ z ∈ S, a z = b)
    {x y : S} (w : (G.induce S).Walk x y) : (Ga G a).Reachable x.1 y.1 := by
  induction w with
  | nil => rfl
  | @cons x z y h _ ih =>
    refine SimpleGraph.Reachable.trans ?_ ih
    have h' : G.Adj x.1 z.1 := h
    have hxz : a x.1 = a z.1 := (hS _ x.2).trans (hS _ z.2).symm
    exact SimpleGraph.Adj.reachable (show (Ga G a).Adj x.1 z.1 from ⟨h', hxz⟩)

lemma conn_iff {β : Type} [DecidableEq β] (a : Fin n → β) :
    (∀ p ∈ (ofLab a).parts, (G.induce (p : Set (Fin n))).Connected) ↔
      ∀ u v, a u = a v → (Ga G a).Reachable u v := by
  have hmem : ∀ p ∈ (ofLab a).parts, ∀ v0 ∈ p, ∀ w, w ∈ p ↔ a w = a v0 := by
    intro p hp v0 hv0 w
    rw [← (ofLab a).part_eq_of_mem hp hv0, ← sameBlock_iff_mem, sameBlock_ofLab]
  constructor
  · intro h u v huv
    have hp := (ofLab a).part_mem.2 (Finset.mem_univ v)
    have hv : v ∈ (ofLab a).part v := (ofLab a).mem_part_self.2 (Finset.mem_univ v)
    have hu : u ∈ (ofLab a).part v := (hmem _ hp v hv u).2 huv
    obtain ⟨w⟩ := (h _ hp).preconnected ⟨u, hu⟩ ⟨v, hv⟩
    exact reach_bwd G a _ (a v) (fun z hz => (hmem _ hp v hv z).1 hz) w
  · intro h p hp
    obtain ⟨v0, hv0⟩ := (ofLab a).nonempty_of_mem_parts hp
    rw [SimpleGraph.connected_iff]
    refine ⟨fun x y => ?_, ⟨⟨v0, hv0⟩⟩⟩
    have hx := (hmem p hp v0 hv0 x).1 x.2
    have hy := (hmem p hp v0 hv0 y).1 y.2
    obtain ⟨w⟩ := h x y (hx.trans hy.symm)
    obtain ⟨_, _, r⟩ := reach_fwd G a w p fun z hz => (hmem p hp v0 hv0 z).2 (hz.trans hx)
    exact r

/-- The label of a component. -/
noncomputable def iota {j : ℕ} (a : Fin n → Fin j) : (Ga G a).ConnectedComponent → Fin j :=
  SimpleGraph.ConnectedComponent.lift a fun _ _ p _ => const_walk (H := Ga G a) a (fun _ _ h => h.2) p

lemma kG_eq_iff {j : ℕ} (a : Fin n → Fin j) (ha : Function.Surjective a) :
    kG G a = j ↔ ∀ p ∈ (ofLab a).parts, (G.induce (p : Set (Fin n))).Connected := by
  have hs : Function.Surjective (iota G a) := fun y => by
    obtain ⟨v, rfl⟩ := ha y
    exact ⟨(Ga G a).connectedComponentMk v, rfl⟩
  have hinj : Function.Injective (iota G a) ↔ ∀ u v, a u = a v → (Ga G a).Reachable u v := by
    constructor
    · intro h u v huv
      exact SimpleGraph.ConnectedComponent.exact (h (show iota G a _ = iota G a _ from huv))
    · intro h c1 c2 hc
      induction c1 using SimpleGraph.ConnectedComponent.ind with
      | h u =>
        induction c2 using SimpleGraph.ConnectedComponent.ind with
        | h v => exact SimpleGraph.ConnectedComponent.sound (h u v hc)
  rw [conn_iff, ← hinj]
  unfold kG
  constructor
  · intro h
    exact (hs.bijective_of_nat_card_le (by rw [h, Nat.card_eq_fintype_card, Fintype.card_fin])).1
  · intro h
    rw [Nat.card_eq_of_bijective _ ⟨h, hs⟩, Nat.card_eq_fintype_card, Fintype.card_fin]

end graph

/-! ## Part (iv): summing out the colours -/

section four

variable (D : List (Fin Y.n × Fin Y.n)) (s q : ℕ)

/-- Labels and colours as one assignment. -/
def comb (a σ : Fin Y.n → ℤ) : Fin (2 * Y.n) → ℤ := fun k =>
  if h : (k : ℕ) < Y.n then a ⟨k, h⟩ else σ ⟨k - Y.n, by omega⟩

@[simp] lemma comb_la (a σ : Fin Y.n → ℤ) (v : Fin Y.n) : comb Y a σ (Y.la v) = a v := by
  simp [comb, PGraph.la]

@[simp] lemma comb_lσ (a σ : Fin Y.n → ℤ) (v : Fin Y.n) : comb Y a σ (Y.lσ v) = σ v := by
  simp [comb, PGraph.lσ]

/-- The domain of the labels. -/
def boxL : Finset (Fin Y.n → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc ((if q = 0 then 1 else 0 : ℕ) : ℤ) ((q - 1 : ℕ) : ℤ)

/-- The domain of the colours. -/
def boxC : Finset (Fin Y.n → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc ((1 : ℕ) : ℤ) ((s : ℕ) : ℤ)

lemma mem_assign4 (A : Fin (2 * Y.n) → ℤ) :
    A ∈ (Y.inst4 D s q).assignments ↔ ∀ k : Fin (2 * Y.n),
      A k ∈ Finset.Icc (((if (k : ℕ) < Y.n then (if q = 0 then 1 else 0) else 1 : ℕ)) : ℤ)
        ((if (k : ℕ) < Y.n then q - 1 else s : ℕ) : ℤ) :=
  Fintype.mem_piFinset

lemma sum_split (F : (Fin (2 * Y.n) → ℤ) → ℚ[X]) :
    ∑ A ∈ (Y.inst4 D s q).assignments, F A =
      ∑ a ∈ boxL Y q, ∑ σ ∈ boxC Y s, F (comb Y a σ) := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_nbij' (fun p => comb Y p.1 p.2) (fun A => (fun v => A (Y.la v), fun v => A (Y.lσ v)))
    ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨a, σ⟩ hp
    simp only [Finset.mem_product, boxL, boxC, Fintype.mem_piFinset] at hp
    refine (mem_assign4 Y D s q _).2 fun k => ?_
    by_cases hk : (k : ℕ) < Y.n
    · simpa [comb, hk] using hp.1 ⟨k, hk⟩
    · simpa [comb, hk] using hp.2 ⟨k - Y.n, by omega⟩
  · intro A hA
    replace hA := (mem_assign4 Y D s q A).1 hA
    simp only [Finset.mem_product, boxL, boxC, Fintype.mem_piFinset]
    refine ⟨fun v => ?_, fun v => ?_⟩
    · simpa [PGraph.la] using hA (Y.la v)
    · simpa [PGraph.lσ] using hA (Y.lσ v)
  · rintro ⟨a, σ⟩ _
    simp
  · intro A _
    funext k
    by_cases hk : (k : ℕ) < Y.n
    · simp only [comb, hk, dite_true]; congr 1
    · simp only [comb, hk, dite_false]; congr 1; ext; simp [PGraph.lσ]; omega

lemma edge4_val (e : Fin Y.n × Fin Y.n) (A : Fin (2 * Y.n) → ℤ) :
    (ocOfLt {Y.la e.1, Y.la e.2, Y.lσ e.1, Y.lσ e.2} fun lt =>
          if eqOn lt (Y.la e.1) (Y.la e.2) && !eqOn lt (Y.lσ e.1) (Y.lσ e.2) then (0 : ℚ[X])
          else if eqOn lt (Y.la e.1) (Y.la e.2) then Batch4.zpow (Y.κeq e.1 e.2)
          else Batch4.zpow (Y.κne e.1 e.2)).f (fun x => A x) =
      (if A (Y.la e.1) = A (Y.la e.2) → A (Y.lσ e.1) = A (Y.lσ e.2) then 1 else 0) *
        X ^ (if A (Y.la e.1) = A (Y.la e.2) then Y.κeq e.1 e.2 else Y.κne e.1 e.2) := by
  refine (ocOfLt_f (N := 2 * Y.n) _ _ A).trans ?_
  have h1 : Y.la e.1 ∈ ({Y.la e.1, Y.la e.2, Y.lσ e.1, Y.lσ e.2} : Finset _) := by simp
  have h2 : Y.la e.2 ∈ ({Y.la e.1, Y.la e.2, Y.lσ e.1, Y.lσ e.2} : Finset _) := by simp
  have h3 : Y.lσ e.1 ∈ ({Y.la e.1, Y.la e.2, Y.lσ e.1, Y.lσ e.2} : Finset _) := by simp
  have h4 : Y.lσ e.2 ∈ ({Y.la e.1, Y.la e.2, Y.lσ e.1, Y.lσ e.2} : Finset _) := by simp
  rw [eqOn_val _ _ h1 h2, eqOn_val _ _ h3 h4]
  by_cases ha : A (Y.la e.1) = A (Y.la e.2) <;> by_cases hs : A (Y.lσ e.1) = A (Y.lσ e.2) <;>
    simp [ha, hs, Batch4.zpow]

lemma prod_map_mul' {α : Type} (L : List α) (f g : α → ℚ[X]) :
    (L.map fun e => f e * g e).prod = (L.map f).prod * (L.map g).prod := by
  induction L with
  | nil => simp
  | cons e L ih => simp only [List.map_cons, List.prod_cons, ih]; ring

lemma weight4 (A : Fin (2 * Y.n) → ℤ) :
    (Y.inst4 D s q).weight A =
      ((if ∀ e ∈ Y.edges, A (Y.la e.1) = A (Y.la e.2) → A (Y.lσ e.1) = A (Y.lσ e.2) then 1 else 0) *
        X ^ labCost Y (fun v => A (Y.la v))) *
      (if ∀ p ∈ D, A (Y.la p.1) ≠ A (Y.la p.2) then 1 else 0) := by
  simp only [OrderInst.weight, PGraph.inst4, List.map_nil, List.prod_nil, one_mul, List.map_append,
    List.prod_append]
  refine congrArg₂ (· * ·) ?_ ?_
  · rw [List.map_map]
    refine (congrArg List.prod (List.map_congr_left fun e _ => edge4_val Y e A)).trans ?_
    rw [prod_map_mul', prod_X_pow]
    congr 1
    convert prod_ite_all Y.edges (fun e => A (Y.la e.1) = A (Y.la e.2) → A (Y.lσ e.1) = A (Y.lσ e.2))
      using 1
    split_ifs <;> simp_all
  · rw [List.map_map]
    refine (congrArg List.prod (List.map_congr_left fun p _ => pairC_val (Y.la p.1) (Y.la p.2) A)).trans ?_
    convert prod_ite_all D (fun p => A (Y.la p.1) ≠ A (Y.la p.2)) using 1
    split_ifs <;> simp_all

lemma sum_colours (a : Fin Y.n → ℤ) :
    ∑ σ ∈ boxC Y s, (if ∀ e ∈ Y.edges, a e.1 = a e.2 → σ e.1 = σ e.2 then (1 : ℚ[X]) else 0) =
      ((s ^ kG Y.G a : ℕ) : ℚ[X]) := by
  classical
  rw [Finset.sum_boole]
  congr 1
  have e : ∀ σ : Fin Y.n → ℤ, (∀ e ∈ Y.edges, a e.1 = a e.2 → σ e.1 = σ e.2) ↔
      ∀ u v, (Ga Y.G a).Adj u v → σ u = σ v := fun σ => by
    rw [PGraph.edges, Batch3.ConnCommon.forall_edgeList Y.G (fun u v => a u = a v → σ u = σ v)
      (fun u v h h' => (h h'.symm).symm)]
    exact ⟨fun h u v huv => h u v huv.1 huv.2, fun h u v huv h' => h u v ⟨huv, h'⟩⟩
  simp only [e]
  rw [boxC, card_colours, Int.card_Icc]
  simp [kG]

lemma Z4_eq : (Y.inst4 D s q).Z = ∑ a ∈ boxL Y q,
    ((s ^ kG Y.G a : ℕ) : ℚ[X]) * X ^ labCost Y a * (if ∀ p ∈ D, a p.1 ≠ a p.2 then 1 else 0) := by
  unfold OrderInst.Z
  refine (sum_split Y D s q _).trans (Finset.sum_congr rfl fun a _ => ?_)
  have : ∀ σ, (Y.inst4 D s q).weight (comb Y a σ) =
      (if ∀ e ∈ Y.edges, a e.1 = a e.2 → σ e.1 = σ e.2 then (1 : ℚ[X]) else 0) *
        (X ^ labCost Y a * (if ∀ p ∈ D, a p.1 ≠ a p.2 then 1 else 0)) := fun σ => by
    rw [weight4]; simp only [comb_la, comb_lσ]; ring
  simp only [this]
  rw [← Finset.sum_mul, sum_colours, mul_assoc]

/-- The weight of a labelling in part (iv) at the coefficient `z^h`. -/
noncomputable def fW (h : ℕ) (A : Fin Y.n → ℤ) : ℚ :=
  if (∀ p ∈ D, A p.1 ≠ A p.2) ∧ labCost Y A = h then (s : ℚ) ^ kG Y.G A else 0

lemma coeff_Z4 (h : ℕ) : (Y.inst4 D s q).Z.coeff h = ∑ a ∈ boxL Y q, fW Y D s h a := by
  rw [Z4_eq, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold fW
  rw [← Polynomial.C_eq_natCast, mul_assoc, Polynomial.coeff_C_mul]
  by_cases hp : ∀ p ∈ D, a p.1 ≠ a p.2
  · rw [if_pos hp, mul_one, coeff_X_pow]
    by_cases hc : labCost Y a = h
    · rw [if_pos hc.symm, if_pos ⟨hp, hc⟩, mul_one]; push_cast; rfl
    · rw [if_neg (Ne.symm hc), if_neg (fun h' => hc h'.2), mul_zero]
  · rw [if_neg hp, mul_zero, coeff_zero, mul_zero, if_neg (fun h' => hp h'.1)]

lemma boxL_eq : boxL Y q = Finset.univ.image fun (b : Fin Y.n → Fin q) v => ((b v : ℕ) : ℤ) := by
  ext A
  simp only [boxL, Fintype.mem_piFinset, Finset.mem_Icc, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · intro hA
    refine ⟨fun v => ⟨(A v).toNat, ?_⟩, ?_⟩
    · have := hA v; split_ifs at this <;> omega
    · funext v; have := hA v; simp only; split_ifs at this <;> omega
  · rintro ⟨b, rfl⟩ v
    have := (b v).isLt
    dsimp only
    split_ifs <;> omega

lemma sum_boxL (F : (Fin Y.n → ℤ) → ℚ) :
    ∑ a ∈ boxL Y q, F a = ∑ b : Fin Y.n → Fin q, F fun v => ((b v : ℕ) : ℤ) := by
  rw [boxL_eq, Finset.sum_image]
  intro b _ b' _ hb
  funext v
  exact Fin.ext (by simpa using congrFun hb v)

lemma fW_congr (h : ℕ) (A A' : Fin Y.n → ℤ) (hA : ∀ u v, A u = A v ↔ A' u = A' v) :
    fW Y D s h A = fW Y D s h A' := by
  have hG : Ga Y.G A = Ga Y.G A' := by ext u v; simp only [Ga, hA]
  have hL : labCost Y A = labCost Y A' := by
    unfold labCost; congr 1; exact List.map_congr_left fun e _ => by simp only [hA]
  unfold fW kG
  rw [hG, hL]
  simp only [ne_eq, hA]

lemma eq_iff_of_sameOrder {ι : Type} {b b' : ι → ℤ} (hb : SameOrderType b b') (x x' : ι) :
    b x = b x' ↔ b' x = b' x' := by
  rw [le_antisymm_iff, le_antisymm_iff, ← not_lt, ← not_lt, ← not_lt, ← not_lt, hb, hb]

/-- The weight `fW` as an order-invariant constraint on all labels. -/
noncomputable def W (h : ℕ) : OrderConstraint Y.n ℚ :=
  ⟨Finset.univ, fun b => fW Y D s h (fun v => b ⟨v, Finset.mem_univ v⟩), fun b b' hb =>
    fW_congr Y D s h _ _ fun u v => eq_iff_of_sameOrder hb _ _⟩

lemma boxZ_W (h : ℕ) :
    boxZ [W Y D s h] q = ∑ b : Fin Y.n → Fin q, fW Y D s h fun v => ((b v : ℕ) : ℤ) := by
  simp only [boxZ, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rfl

lemma surjZ_W (h j : ℕ) :
    surjZ [W Y D s h] j = ∑ b ∈ Finset.univ.filter (fun b : Fin Y.n → Fin j => Function.Surjective b),
      fW Y D s h fun v => ((b v : ℕ) : ℤ) := by
  simp only [surjZ, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rfl

theorem part4 (h j : ℕ) (hj : j ≤ Y.n) :
    ((j.factorial * Y.count4 D j h : ℕ) : ℚ) =
      ∑ s ∈ Finset.Icc 1 (Y.n + 1), nu Y.n j s *
        ∑ i ∈ Finset.range (j + 1),
          (-1 : ℚ) ^ (j - i) * (j.choose i : ℚ) * ((Y.inst4 D s i).Z.coeff h) := by
  classical
  set S := Finset.univ.filter (fun b : Fin Y.n → Fin j => Function.Surjective b)
  let cnd : (Fin Y.n → Fin j) → Prop := fun b =>
    (∀ p ∈ D, ((b p.1 : ℕ) : ℤ) ≠ ((b p.2 : ℕ) : ℤ)) ∧ labCost Y (fun v => ((b v : ℕ) : ℤ)) = h
  let c : (Fin Y.n → Fin j) → ℚ := fun b => if cnd b then 1 else 0
  let e : (Fin Y.n → Fin j) → ℕ := fun b => kG Y.G (fun v => ((b v : ℕ) : ℤ))
  have e2 : ∀ s : ℕ, ∑ i ∈ Finset.range (j + 1),
      (-1 : ℚ) ^ (j - i) * (j.choose i : ℚ) * ((Y.inst4 D s i).Z.coeff h) =
        ∑ b ∈ S, c b * (s : ℚ) ^ e b := fun s => by
    have e1 : ∀ i, (Y.inst4 D s i).Z.coeff h = boxZ [W Y D s h] i := fun i => by
      rw [coeff_Z4, sum_boxL, boxZ_W]
    simp only [e1]
    rw [← PaperII.Proofs.Surjections.surj_eq _ j hj, surjZ_W]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [fW, c, cnd, e]
    split_ifs <;> simp
  simp only [e2]
  rw [Batch3.ConnCommon.interp1 S c e Y.n j (fun b _ => kG_le _ _)]
  have e3 : ∀ b, (if e b = j then c b else 0) = if (e b = j ∧ cnd b) then (1 : ℚ) else 0 := fun b => by
    simp only [c]; split_ifs <;> simp_all
  rw [Finset.sum_congr rfl fun b _ => e3 b, Finset.sum_boole, Finset.filter_filter, PGraph.count4]
  norm_cast
  rw [← card_surj j (fun P => Y.cost P = h ∧
    (∀ p ∈ P.parts, (Y.G.induce (p : Set (Fin Y.n))).Connected) ∧ Y.SepPairs D P)]
  congr 1
  ext b
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine and_congr_right fun hs => ?_
  have hcast : Function.Injective (fun y : Fin j => ((y : ℕ) : ℤ)) := fun y y' h => Fin.ext (by simpa using h)
  have he : e b = kG Y.G b := by simp only [e, kG]; rw [Ga_comp Y.G _ hcast]
  rw [he, kG_eq_iff Y.G b hs]
  simp only [cnd, labCost_comp Y _ hcast, cost_ofLab, PGraph.SepPairs, sameBlock_ofLab]
  constructor
  · rintro ⟨hc, hconn, hp⟩; exact ⟨hconn, fun p hp' h' => hp p hp' (hcast h'), hc⟩
  · rintro ⟨hconn, hp, hc⟩; exact ⟨hc, hconn, fun p hp' h' => hp p hp' (by rw [h'])⟩

end four

/-! ## Side conditions -/

/-- The constraint values: `0`, `1` or `z^k` with `k ≤ K`. -/
def GoodVal (K : ℕ) (p : ℚ[X]) : Prop := p = 0 ∨ p = 1 ∨ ∃ k ≤ K, p = X ^ k

lemma GoodVal.deg {K : ℕ} {p : ℚ[X]} (h : GoodVal K p) : p.natDegree ≤ K := by
  rcases h with rfl | rfl | ⟨k, hk, rfl⟩
  · simp
  · simp
  · rw [natDegree_X_pow]; exact hk

lemma GoodVal.bits {K : ℕ} {p : ℚ[X]} (h : GoodVal K p) : polyBits p ≤ 2 * K + 3 := by
  rcases h with rfl | rfl | ⟨k, hk, rfl⟩
  · rw [polyBits_zero]; omega
  · rw [polyBits_one]; omega
  · rw [FasProof.polyBits_X_pow]; omega

lemma GoodVal.mono {K K' : ℕ} {p : ℚ[X]} (h : GoodVal K p) (hK : K ≤ K') : GoodVal K' p := by
  rcases h with h | h | ⟨k, hk, h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨k, hk.trans hK, h⟩)

lemma goodVal_edgeC (K : ℕ) {N : ℕ} (au av : Fin N) (e : Fin Y.n × Fin Y.n)
    (he : Y.κne e.1 e.2 ≤ K ∧ Y.κeq e.1 e.2 ≤ K) (a) : GoodVal K ((Y.edgeC au av e).f a) := by
  show GoodVal K (if _ then _ else _)
  split_ifs
  · exact Or.inr (Or.inr ⟨_, he.2, rfl⟩)
  · exact Or.inr (Or.inr ⟨_, he.1, rfl⟩)

lemma goodVal_pairC (K : ℕ) {N : ℕ} (u u' : Fin N) (a) :
    GoodVal K ((pairC u u' : OrderConstraint N ℚ[X]).f a) := by
  show GoodVal K (if _ then _ else _)
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)

lemma enc_gen (I : OrderInst ℚ[X]) (B N C : ℕ) (hN : 2 ≤ N) (hn : I.n0 ≤ N) (hlo : ∀ x, I.lo x ≤ N)
    (hhi : ∀ x, I.hi x ≤ N) (hm : I.m0 ≤ 2 * N ^ 2) (hr : I.r ≤ 2 * N ^ 2)
    (hc : ∀ c ∈ I.further, c.scope.card ≤ B ∧ ∀ a, GoodVal (N ^ C) (c.f a)) :
    OrderInst.encLenBy polyBits I ≤ N ^ (B + 6 + (C + 3 + 1) * (B + 3)) := by
  have h1 : 1 ≤ N ^ C := Nat.one_le_pow _ _ (by omega)
  have h3 : 2 * N ^ 2 ≤ N ^ 3 := by
    have : N ^ 3 = N ^ 2 * N := pow_succ _ _
    rw [this]; nlinarith
  have h8 : 8 ≤ N ^ 3 := (Nat.pow_le_pow_left hN 3).trans_eq' (by norm_num)
  have hM : N ^ (C + 3) = N ^ C * N ^ 3 := pow_add _ _ _
  have hM3 : N ^ 3 ≤ N ^ (C + 3) := Nat.pow_le_pow_right (by omega) (by omega)
  have hNN : N ≤ 2 * N ^ 2 := by nlinarith
  have hb : 2 * N ^ C + 3 ≤ N ^ (C + 3) := by rw [hM]; nlinarith
  refine (encLenBy_le_gen polyBits I B (N ^ (C + 3)) (by omega) (fun x => (hlo x).trans (by omega))
    (fun x => (hhi x).trans (by omega)) (by omega) (by omega) fun c hc' => ⟨(hc c hc').1,
      fun a _ => ((hc c hc').2 a).bits.trans hb⟩).trans ?_
  exact pow_bound N B (C + 3) hN

lemma good1 (C : ℕ) (hcost : Y.CostsOk C) :
    ∀ c ∈ Y.data1.C, c.scope.card ≤ 2 ∧ ∀ a, GoodVal (Y.n ^ C) (c.f a) := by
  intro c hc
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hc
  exact ⟨Finset.card_le_two, goodVal_edgeC Y _ _ _ e (hcost e he)⟩

lemma good3 (C : ℕ) (hcost : Y.CostsOk C) (D : List (Fin Y.n × Fin Y.n)) :
    ∀ c ∈ (Y.inst3 D).further, c.scope.card ≤ 2 ∧ ∀ a, GoodVal (Y.n ^ C) (c.f a) := by
  intro c hc
  rcases List.mem_append.1 hc with hc | hc
  · exact good1 Y C hcost c hc
  · obtain ⟨p, -, rfl⟩ := List.mem_map.1 hc
    exact ⟨Finset.card_le_two, goodVal_pairC _ _ _⟩

lemma good4 (C : ℕ) (hcost : Y.CostsOk C) (D : List (Fin Y.n × Fin Y.n)) (s i : ℕ) :
    ∀ c ∈ (Y.inst4 D s i).further, c.scope.card ≤ 4 ∧ ∀ a, GoodVal (Y.n ^ C) (c.f a) := by
  intro c hc
  rcases List.mem_append.1 hc with hc | hc
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hc
    refine ⟨Finset.card_le_four, fun a => ?_⟩
    show GoodVal _ (if _ then _ else _)
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨_, (hcost e he).2, rfl⟩)
    · exact Or.inr (Or.inr ⟨_, (hcost e he).1, rfl⟩)
  · obtain ⟨p, -, rfl⟩ := List.mem_map.1 hc
    exact ⟨Finset.card_le_two.trans (by norm_num), goodVal_pairC _ _ _⟩

lemma length_D (D : List (Fin Y.n × Fin Y.n)) (hD : D.Nodup) : D.length ≤ Y.n ^ 2 := by
  have := hD.length_le_card
  simpa [sq] using this

lemma m_le : Y.m ≤ Y.n ^ 2 := Batch3.ConnCommon.length_edgeList_le Y.G

lemma pow_mono_exp {N a b : ℕ} (hN : 1 ≤ N) (h : a ≤ b) : N ^ a ≤ N ^ b := Nat.pow_le_pow_right hN h

lemma n_le_pow (n C : ℕ) (hC : 1 ≤ C) : n ≤ n ^ C := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact Nat.le_self_pow (by omega) _

lemma r1 : (Y.data1.boxInst Y.data1.n).r = Y.m := by
  simp [OrderInst.r, OrderCspData.boxInst, PGraph.data1, PGraph.m]
lemma m01 : (Y.data1.boxInst Y.data1.n).m0 = 0 := by
  simp [OrderInst.m0, OrderCspData.boxInst, PGraph.data1]
lemma r2 (us : List (Fin Y.n)) : (Y.inst2 us).r = Y.m := by
  simp [OrderInst.r, PGraph.inst2, PGraph.m]
lemma m02 (us : List (Fin Y.n)) : (Y.inst2 us).m0 = us.length - 1 := by
  simp [OrderInst.m0, PGraph.inst2, chainC, List.length_zip, List.length_tail]
lemma r3 (D : List (Fin Y.n × Fin Y.n)) : (Y.inst3 D).r = Y.m + D.length := by
  simp [OrderInst.r, PGraph.inst3, PGraph.m]
lemma m03 (D : List (Fin Y.n × Fin Y.n)) : (Y.inst3 D).m0 = 0 := by
  simp [OrderInst.m0, PGraph.inst3]
lemma r4 (D : List (Fin Y.n × Fin Y.n)) (s i : ℕ) : (Y.inst4 D s i).r = Y.m + D.length := by
  simp [OrderInst.r, PGraph.inst4, PGraph.m]
lemma m04 (D : List (Fin Y.n × Fin Y.n)) (s i : ℕ) : (Y.inst4 D s i).m0 = 0 := by
  simp [OrderInst.m0, PGraph.inst4]

end PaperII.Batch4.PartProof

open PaperII.Batch4.PartProof in
/-- **cor:partitions**, reduction form. -/
theorem PaperII.Batch4.corPartitionsR : PaperII.Batch4.CorPartitionsR := by
  intro C hC
  refine ⟨10 + (C + 4) * 7, fun Y hcost => ?_⟩
  have hm := m_le Y
  have hgood1 := good1 Y C hcost
  have hmono : ∀ {p : Polynomial ℚ} {K : ℕ}, GoodVal (Y.n ^ C) p → Y.n ^ C ≤ K → GoodVal K p :=
    fun h hK => h.mono hK
  have hnC : Y.n ≤ Y.n ^ C := n_le_pow Y.n C hC
  have hpow1 : Y.n ^ C ≤ (Y.n + 1) ^ C := Nat.pow_le_pow_left (by omega) _
  have hsq1 : Y.n ^ 2 ≤ (Y.n + 1) ^ 2 := Nat.pow_le_pow_left (by omega) _
  have hexp : ∀ N : ℕ, 1 ≤ N → N ^ (2 + 6 + (C + 3 + 1) * (2 + 3)) ≤ N ^ (10 + (C + 4) * 7) :=
    fun N hN => Nat.pow_le_pow_right hN (by omega)
  refine ⟨⟨fun j h => part1 Y j h, fun g hg => (hgood1 g hg).1,
      fun c hc a _ => ((hgood1 c hc).2 a).deg, fun hn => ?_, rfl, rfl,
      by simp [PGraph.data1, PGraph.m]⟩,
    fun us hnd => ⟨part2 Y us hnd,
      ⟨fun x => (Nat.sub_le _ 1).trans hnC, fun c hc => (hgood1 c hc).1⟩,
      fun c hc a _ => ((hgood1 c hc).2 a).deg, fun hn => ?_, rfl, m02 Y us, r2 Y us⟩,
    fun D hD => ⟨part3 Y D,
      ⟨fun x => (Nat.sub_le _ 1).trans hnC, fun c hc => (good3 Y C hcost D c hc).1⟩,
      fun c hc a _ => ((good3 Y C hcost D c hc).2 a).deg, fun hn => ?_, rfl, m03 Y D, r3 Y D⟩,
    fun D hD => ⟨fun j h _ hjn => part4 Y D h j hjn, fun s i hs1 hs2 hi => ⟨⟨fun x => ?_,
      fun c hc => (good4 Y C hcost D s i c hc).1.trans le_rfl⟩, fun c hc a _ => ?_, fun hn => ?_,
      rfl, m04 Y D s i, r4 Y D s i⟩⟩⟩
  · -- (i) encoding
    refine (enc_gen (Y.data1.boxInst Y.data1.n) 2 (Y.n + 1) C (by omega) (by show Y.n ≤ _; omega)
      (fun x => by show (if Y.n = 0 then 1 else 0) ≤ Y.n + 1; split_ifs <;> omega)
      (fun x => by show Y.n - 1 ≤ Y.n + 1; omega) (by rw [m01]; omega)
      (by rw [r1]; nlinarith)
      (fun c hc => ⟨(hgood1 c hc).1, fun a => hmono ((hgood1 c hc).2 a) hpow1⟩)).trans
      (hexp _ (by omega))
  · -- (ii) encoding
    have hus : us.length ≤ Y.n := by simpa using hnd.length_le_card
    have hn2 : Y.n ≤ 2 * (Y.n + 1) ^ 2 := by nlinarith
    refine (enc_gen (Y.inst2 us) 2 (Y.n + 1) C (by omega) (by show Y.n ≤ _; omega)
      (fun x => by show 0 ≤ Y.n + 1; omega)
      (fun x => by show Y.n - 1 ≤ Y.n + 1; omega) (by rw [m02]; omega)
      (by rw [r2]; nlinarith)
      (fun c hc => ⟨(hgood1 c hc).1, fun a => hmono ((hgood1 c hc).2 a) hpow1⟩)).trans
      (hexp _ (by omega))
  · -- (iii) encoding
    have hDl := length_D Y D hD
    refine (enc_gen (Y.inst3 D) 2 (Y.n + 1) C (by omega) (by show Y.n ≤ _; omega)
      (fun x => by show 0 ≤ Y.n + 1; omega)
      (fun x => by show Y.n - 1 ≤ Y.n + 1; omega) (by rw [m03]; omega)
      (by rw [r3]; nlinarith)
      (fun c hc => ⟨(good3 Y C hcost D c hc).1,
        fun a => hmono ((good3 Y C hcost D c hc).2 a) hpow1⟩)).trans
      (hexp _ (by omega))
  · -- (iv) domains
    have hx : (x : ℕ) < 2 * Y.n := x.isLt
    have h2 := n_le_pow (2 * Y.n) C hC
    show (if (x : ℕ) < Y.n then i - 1 else s) ≤ (2 * Y.n) ^ C
    split_ifs <;> omega
  · -- (iv) degrees
    exact (((good4 Y C hcost D s i c hc).2 a).mono (Nat.pow_le_pow_left (show Y.n ≤ 2 * Y.n by omega) C)).deg
  · -- (iv) encoding
    have hDl := length_D Y D hD
    have hpow2 : Y.n ^ C ≤ (2 * Y.n) ^ C := Nat.pow_le_pow_left (by omega) _
    show _ ≤ (2 * Y.n) ^ _
    refine (enc_gen (Y.inst4 D s i) 4 (2 * Y.n) C (by omega) (by show 2 * Y.n ≤ _; omega)
      (fun x => by
        show (if (x : ℕ) < Y.n then (if i = 0 then 1 else 0) else 1) ≤ 2 * Y.n
        split_ifs <;> omega)
      (fun x => by show (if (x : ℕ) < Y.n then i - 1 else s) ≤ 2 * Y.n; split_ifs <;> omega)
      (by rw [m04]; omega) (by rw [r4]; nlinarith)
      (fun c hc => ⟨(good4 Y C hcost D s i c hc).1,
        fun a => hmono ((good4 Y C hcost D s i c hc).2 a) hpow2⟩)).trans
      (Nat.pow_le_pow_right (by omega) (by omega))

#print axioms PaperII.Batch4.corPartitionsR
