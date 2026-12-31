/-
Compressed trees (Paper II, Appendix A, `enc:def-exposure`), for `enc:exposure` (i): the least
subtree containing the terminals of a piece is convex and connected, a compressed tree has fewer
than twice as many vertices as its piece has terminals, and a vertex of a compressed tree has at
most three compressed edges to vertices above it. Does not depend on `TandonHyp`.
-/
import PaperII.Proofs.Enc6Exposure6

namespace PaperII.Batch6.ExpoSteiner

open PaperII.Batch6 Expo CentroidsProof ExpoBase Exposure6 SimpleGraph

open Classical

variable {n : ℕ} {F : Frame n} {T : SimpleGraph (Fin n)} {Be : ℕ}

/-! ### Walks inside vertex sets -/

lemma walk_sub {G : SimpleGraph (Fin n)} {S : Finset (Fin n)} {a b : Fin n}
    (w : (restr G S).Walk a b) (ha : a ∈ S) : ∀ z ∈ w.support, z ∈ S := by
  induction w with
  | nil => intro z hz; simp at hz; rw [hz]; exact ha
  | @cons a b c h p ih =>
    intro z hz
    rw [Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact ha
    · exact ih ((restr_adj _ _ _ _).mp h).2.2 z hz

lemma reach_of_support {G : SimpleGraph (Fin n)} (hle : G ≤ T) {S : Finset (Fin n)} {a b : Fin n}
    (w : G.Walk a b) (h : ∀ z ∈ w.support, z ∈ S) : (restr T S).Reachable a b := by
  induction w with
  | nil => exact Reachable.refl _
  | @cons a b c hab p ih =>
    simp only [Walk.support_cons, List.mem_cons, forall_eq_or_imp] at h
    refine Reachable.trans (Adj.reachable ?_) (ih h.2)
    rw [restr_adj]
    exact ⟨hle hab, h.1, h.2 b (Walk.start_mem_support p)⟩

/-! ### The least subtree containing the terminals -/

lemma mem_steiner {P : Finset (Fin n)} {v : Fin n} : v ∈ steiner F T Be P ↔ v ∈ P ∧
    ∃ t ∈ terminalsOf F T Be P, ∃ t' ∈ terminalsOf F T Be P,
      ∃ p : (restr T P).Walk t t', p.IsPath ∧ v ∈ p.support := by
  unfold steiner; rw [Finset.mem_filter]

lemma steiner_sub (P : Finset (Fin n)) : steiner F T Be P ⊆ P := Finset.filter_subset _ _

lemma path_in_steiner {P : Finset (Fin n)} {t t' : Fin n} (ht : t ∈ terminalsOf F T Be P)
    (ht' : t' ∈ terminalsOf F T Be P) (p : (restr T P).Walk t t') (hp : p.IsPath) :
    ∀ z ∈ p.support, z ∈ steiner F T Be P := fun z hz =>
  mem_steiner.mpr ⟨walk_sub p (Finset.mem_filter.mp ht).1 z hz, t, ht, t', ht', p, hp, hz⟩

lemma terminalsOf_sub_steiner (P : Finset (Fin n)) :
    terminalsOf F T Be P ⊆ steiner F T Be P := fun t ht =>
  path_in_steiner ht ht Walk.nil Walk.IsPath.nil t (Walk.start_mem_support _)

lemma compVerts_sub_steiner (P : Finset (Fin n)) : compVerts F T Be P ⊆ steiner F T Be P := by
  intro v hv
  unfold compVerts at hv
  rcases Finset.mem_union.mp hv with h | h
  · exact terminalsOf_sub_steiner P h
  · exact (Finset.mem_filter.mp h).1

lemma steiner_empty {P : Finset (Fin n)} (h : terminalsOf F T Be P = ∅) :
    steiner F T Be P = ∅ := by
  ext v; simp only [mem_steiner, h, Finset.notMem_empty, false_and, exists_false, and_false,
    Finset.notMem_empty, iff_false, not_false_eq_true]

lemma compVerts_empty {P : Finset (Fin n)} (h : terminalsOf F T Be P = ∅) :
    compVerts F T Be P = ∅ := by
  unfold compVerts; rw [h, steiner_empty h]; simp

variable (hh : H0 F T)
include hh

/-- A walk between terminals of a piece, as a path. -/
lemma terminal_path {P : Finset (Fin n)} (hP : IsPiece F T Be P) {t t' : Fin n}
    (ht : t ∈ terminalsOf F T Be P) (ht' : t' ∈ terminalsOf F T Be P) :
    ∃ p : (restr T P).Walk t t', p.IsPath := by
  obtain ⟨w⟩ := (piece_subtree hh hP).2 t (Finset.mem_filter.mp ht).1 t'
    (Finset.mem_filter.mp ht').1
  exact ⟨w.bypass, Walk.bypass_isPath w⟩

/-- **Convexity**: a path between two vertices of the least subtree containing the terminals
lies in it. -/
lemma steiner_conv {P : Finset (Fin n)} (hP : IsPiece F T Be P) {a b : Fin n}
    (ha : a ∈ steiner F T Be P) (hb : b ∈ steiner F T Be P) (q : (restr T P).Walk a b)
    (hq : q.IsPath) : ∀ z ∈ q.support, z ∈ steiner F T Be P := by
  obtain ⟨_, t1, ht1, t2, ht2, p1, hp1, ha1⟩ := mem_steiner.mp ha
  obtain ⟨_, t3, ht3, t4, ht4, p2, hp2, hb2⟩ := mem_steiner.mp hb
  obtain ⟨m, hm⟩ := terminal_path hh hP ht1 ht3
  let W1 := (p1.takeUntil a ha1).reverse
  let W3 := p2.takeUntil b hb2
  let W := W1.append (m.append W3)
  have hac : (restr T P).IsAcyclic := hh.tree.isAcyclic.anti (restr_le T P)
  have heq : q = W.bypass :=
    congrArg Subtype.val ((hac.subsingleton_path a b).elim ⟨q, hq⟩ ⟨W.bypass, Walk.bypass_isPath W⟩)
  intro z hz
  rw [heq] at hz
  have hz' := Walk.support_bypass_subset_support W hz
  rw [Walk.mem_support_append_iff, Walk.mem_support_append_iff] at hz'
  rcases hz' with hz' | hz' | hz'
  · rw [Walk.support_reverse, List.mem_reverse] at hz'
    exact path_in_steiner ht1 ht2 p1 hp1 z (Walk.support_takeUntil_subset_support _ _ hz')
  · exact path_in_steiner ht1 ht3 m hm z hz'
  · exact path_in_steiner ht3 ht4 p2 hp2 z (Walk.support_takeUntil_subset_support _ _ hz')

lemma steiner_subtree {P : Finset (Fin n)} (hP : IsPiece F T Be P)
    (hne : (terminalsOf F T Be P).Nonempty) : IsSubtree T (steiner F T Be P) := by
  obtain ⟨t0, ht0⟩ := hne
  have key : ∀ u ∈ steiner F T Be P, (restr T (steiner F T Be P)).Reachable t0 u := by
    intro u hu
    obtain ⟨_, t1, ht1, t2, ht2, p1, hp1, hu1⟩ := mem_steiner.mp hu
    obtain ⟨m, hm⟩ := terminal_path hh hP ht0 ht1
    have r1 := reach_of_support (restr_le T P) m (path_in_steiner ht0 ht1 m hm)
    have r2 := reach_of_support (restr_le T P) (p1.takeUntil u hu1) fun z hz =>
      path_in_steiner ht1 ht2 p1 hp1 z (Walk.support_takeUntil_subset_support _ _ hz)
    exact r1.trans r2
  exact ⟨⟨t0, terminalsOf_sub_steiner P ht0⟩, fun u hu v hv => (key u hu).symm.trans (key v hv)⟩

/-! ### Degrees in the least subtree -/

/-- Degrees counted in a vertex set. -/
noncomputable def degIn (S : Finset (Fin n)) (v : Fin n) : ℕ := (S.filter (T.Adj v)).card

omit hh in
lemma sum_degIn (S : Finset (Fin n)) :
    ∑ v ∈ S, degIn (T := T) S v = 2 * (ePairs T S).card := by
  let Dd := (S ×ˢ S).filter fun p => T.Adj p.1 p.2
  have h1 : Dd.card = ∑ v ∈ S, degIn (T := T) S v := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := S)]
    · apply Finset.sum_congr rfl
      intro v hv
      unfold degIn
      refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
      · intro p hp
        simp only [Dd, Finset.mem_filter, Finset.mem_product] at hp
        rw [← hp.2]; exact Finset.mem_filter.mpr ⟨hp.1.1.2, hp.1.2⟩
      · intro p hp q hq he
        simp only [Dd, Finset.mem_filter] at hp hq
        exact Prod.ext (hp.2.trans hq.2.symm) he
      · intro w hw
        rw [Finset.mem_filter] at hw
        exact ⟨(v, w), by simp [Dd, hv, hw.1, hw.2], rfl⟩
    · intro p hp
      simp only [Dd, Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_product] at hp
      exact hp.1.1
  have h2 : Dd = ePairs T S ∪ (ePairs T S).image Prod.swap := by
    ext ⟨a, b⟩
    simp only [Dd, ePairs, Finset.mem_filter, Finset.mem_product, Finset.mem_union,
      Finset.mem_image, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨ha, hb⟩, hab⟩
      rcases lt_or_gt_of_ne hab.ne with hlt | hlt
      · exact Or.inl ⟨⟨ha, hb⟩, hlt, hab⟩
      · exact Or.inr ⟨b, a, ⟨⟨hb, ha⟩, hlt, hab.symm⟩, rfl, rfl⟩
    · rintro (⟨⟨ha, hb⟩, _, hab⟩ | ⟨x, y, ⟨⟨hx, hy⟩, _, hxy⟩, rfl, rfl⟩)
      · exact ⟨⟨ha, hb⟩, hab⟩
      · exact ⟨⟨hy, hx⟩, hxy.symm⟩
  have h3 : Disjoint (ePairs T S) ((ePairs T S).image Prod.swap) := by
    rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    simp only [ePairs, Finset.mem_filter, Finset.mem_image, Prod.exists, Prod.swap_prod_mk,
      Prod.mk.injEq] at h1 h2
    obtain ⟨x, y, ⟨_, hxy, _⟩, rfl, rfl⟩ := h2
    exact lt_asymm hxy h1.2.1
  rw [← h1, h2, Finset.card_union_of_disjoint h3,
    Finset.card_image_of_injective _ Prod.swap_injective]
  ring

lemma degIn_two {P : Finset (Fin n)} {v : Fin n} (hv : v ∈ steiner F T Be P)
    (hvt : v ∉ terminalsOf F T Be P) : 2 ≤ degIn (T := T) (steiner F T Be P) v := by
  obtain ⟨_, t, ht, t', ht', p, hp, hvp⟩ := mem_steiner.mp hv
  obtain ⟨i, hi, hil⟩ := Walk.mem_support_iff_exists_getVert.mp hvp
  have hi0 : i ≠ 0 := by rintro rfl; rw [Walk.getVert_zero] at hi; exact hvt (hi ▸ ht)
  have hil' : i ≠ p.length := by rintro rfl; rw [Walk.getVert_length] at hi; exact hvt (hi ▸ ht')
  have hinj := hp.getVert_injOn
  have hab : p.getVert (i - 1) ≠ p.getVert (i + 1) := by
    intro he
    have := hinj (by simp only [Set.mem_setOf_eq]; omega) (by simp only [Set.mem_setOf_eq]; omega) he
    omega
  have ha : T.Adj v (p.getVert (i - 1)) := by
    have := p.adj_getVert_succ (i := i - 1) (by omega)
    rw [show i - 1 + 1 = i by omega, hi] at this
    exact ((restr_adj _ _ _ _).mp this).1.symm
  have hb : T.Adj v (p.getVert (i + 1)) := by
    have := p.adj_getVert_succ (i := i) (by omega)
    rw [hi] at this
    exact ((restr_adj _ _ _ _).mp this).1
  have hsub : ({p.getVert (i - 1), p.getVert (i + 1)} : Finset (Fin n)) ⊆
      (steiner F T Be P).filter (T.Adj v) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨path_in_steiner ht ht' p hp _ (Walk.getVert_mem_support _ _), ha⟩
    · exact Finset.mem_filter.mpr ⟨path_in_steiner ht ht' p hp _ (Walk.getVert_mem_support _ _), hb⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_pair hab] at this
  exact this

lemma degIn_one {P : Finset (Fin n)} (hP : IsPiece F T Be P) {t : Fin n}
    (ht : t ∈ terminalsOf F T Be P) (h2 : 2 ≤ (steiner F T Be P).card) :
    1 ≤ degIn (T := T) (steiner F T Be P) t := by
  have htS := terminalsOf_sub_steiner P ht
  obtain ⟨w, hw, hwt⟩ : ∃ w ∈ steiner F T Be P, w ≠ t := by
    by_contra hcon
    push Not at hcon
    have : steiner F T Be P ⊆ {t} := fun x hx => Finset.mem_singleton.mpr (hcon x hx)
    have := Finset.card_le_card this
    simp at this; omega
  obtain ⟨p⟩ := (steiner_subtree hh hP ⟨t, ht⟩).2 t htS w hw
  cases p with
  | nil => exact absurd rfl hwt
  | cons h _ =>
    have h' := (restr_adj _ _ _ _).mp h
    exact Finset.card_pos.mpr ⟨_, Finset.mem_filter.mpr ⟨h'.2.2, h'.1⟩⟩

/-- **A compressed tree has fewer than twice as many vertices as its piece has terminals.** -/
theorem compVerts_card (hdeg : ∀ v, (Finset.univ.filter (T.Adj v)).card ≤ 3) {P : Finset (Fin n)}
    (hP : IsPiece F T Be P) (hne : (terminalsOf F T Be P).Nonempty) :
    (compVerts F T Be P).card < 2 * (terminalsOf F T Be P).card := by
  set S := steiner F T Be P
  set A := terminalsOf F T Be P
  set C := S.filter fun v => (S.filter (T.Adj v)).card = 3
  have hAS : A ⊆ S := terminalsOf_sub_steiner P
  have hcv : compVerts F T Be P = A ∪ C := rfl
  have hτ := hne.card_pos
  by_cases hS : S.card ≤ 1
  · have : (compVerts F T Be P).card ≤ S.card := Finset.card_le_card (compVerts_sub_steiner P)
    omega
  push Not at hS
  have hcard : (compVerts F T Be P).card ≤ A.card + (C \ A).card := by
    rw [hcv, ← Finset.union_sdiff_self_eq_union]
    exact Finset.card_union_le _ _
  have hE : (ePairs T S).card + 1 = S.card := ePairs_card hh.tree.isAcyclic (steiner_subtree hh hP hne)
  have hsum := sum_degIn (T := T) S
  rw [← Finset.sum_sdiff hAS] at hsum
  have hA : A.card ≤ ∑ v ∈ A, degIn (T := T) S v := by
    have := Finset.card_nsmul_le_sum A (degIn (T := T) S) 1 fun t ht => degIn_one hh hP ht hS
    simpa using this
  have hB : 2 * (S \ A).card + (C \ A).card ≤ ∑ v ∈ S \ A, degIn (T := T) S v := by
    have h1 : ∑ v ∈ S \ A, (2 + if v ∈ C then 1 else 0) ≤ ∑ v ∈ S \ A, degIn (T := T) S v := by
      apply Finset.sum_le_sum
      intro v hv
      obtain ⟨hvS, hvA⟩ := Finset.mem_sdiff.mp hv
      split_ifs with hC
      · have := (Finset.mem_filter.mp hC).2
        unfold degIn; omega
      · have := degIn_two hh hvS hvA; omega
    have h2 : ∑ v ∈ S \ A, (2 + if v ∈ C then 1 else 0) = 2 * (S \ A).card + (C \ A).card := by
      have hf : (S \ A).filter (· ∈ C) = C \ A := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_sdiff, C]
        tauto
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Finset.sum_boole, Nat.cast_id, hf,
        mul_comm]
    omega
  have hSA : (S \ A).card + A.card = S.card := Finset.card_sdiff_add_card_eq_card hAS
  omega

/-! ### Compressed edges from a vertex -/

/-- Two compressed edges from `u` whose paths start with the same edge have the same other end. -/
lemma compEdge_second_inj (hdeg : ∀ v, (Finset.univ.filter (T.Adj v)).card ≤ 3)
    {P : Finset (Fin n)} (hP : IsPiece F T Be P) {u v v' : Fin n}
    (hu : u ∈ compVerts F T Be P) (hv : v ∈ compVerts F T Be P) (hv' : v' ∈ compVerts F T Be P)
    (p : (restr T P).Walk u v) (hp : p.IsPath) (hlen : 0 < p.length)
    (hin : ∀ z ∈ p.support, z ≠ u → z ≠ v → z ∉ compVerts F T Be P)
    (p' : (restr T P).Walk u v') (hp' : p'.IsPath) (hlen' : 0 < p'.length)
    (hin' : ∀ z ∈ p'.support, z ≠ u → z ≠ v' → z ∉ compVerts F T Be P)
    (h1 : p.getVert 1 = p'.getVert 1) (hle : p.length ≤ p'.length) : v = v' := by
  have huS := compVerts_sub_steiner P hu
  have hconv := steiner_conv hh hP huS (compVerts_sub_steiner P hv) p hp
  have hconv' := steiner_conv hh hP huS (compVerts_sub_steiner P hv') p' hp'
  have hinj := hp.getVert_injOn
  have hinj' := hp'.getVert_injOn
  have hadj : ∀ {w w' : Fin n} (q : (restr T P).Walk w w') (i : ℕ), i < q.length →
      T.Adj (q.getVert i) (q.getVert (i + 1)) := fun q i hi =>
    ((restr_adj _ _ _ _).mp (q.adj_getVert_succ hi)).1
  have claim : ∀ i, i + 1 ≤ p.length →
      p.getVert i = p'.getVert i ∧ p.getVert (i + 1) = p'.getVert (i + 1) := by
    intro i
    induction i with
    | zero => intro _; exact ⟨by rw [Walk.getVert_zero, Walk.getVert_zero], h1⟩
    | succ i ih =>
      intro hi
      obtain ⟨e0, e1⟩ := ih (by omega)
      refine ⟨e1, ?_⟩
      by_contra hb
      set z := p.getVert (i + 1)
      have hzu : z ≠ u := by
        intro he
        have := hinj (show i + 1 ∈ {j | j ≤ p.length} by simp only [Set.mem_setOf_eq]; omega)
          (show 0 ∈ {j | j ≤ p.length} by simp) (he.trans (Walk.getVert_zero p).symm)
        omega
      have hzv : z ≠ v := by
        intro he
        have := hinj (show i + 1 ∈ {j | j ≤ p.length} by simp only [Set.mem_setOf_eq]; omega)
          (show p.length ∈ {j | j ≤ p.length} by simp) (he.trans (Walk.getVert_length p).symm)
        omega
      have hzS := hconv z (Walk.getVert_mem_support _ _)
      have hzc := hin z (Walk.getVert_mem_support _ _) hzu hzv
      apply hzc
      unfold compVerts
      apply Finset.mem_union_right
      refine Finset.mem_filter.mpr ⟨hzS, le_antisymm ?_ ?_⟩
      · exact (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))).trans
          (hdeg z)
      · set a := p.getVert i
        set b := p.getVert (i + 2)
        set b' := p'.getVert (i + 2)
        have hab : a ≠ b := by
          intro he
          have := hinj (show i ∈ {j | j ≤ p.length} by simp only [Set.mem_setOf_eq]; omega)
            (show i + 2 ∈ {j | j ≤ p.length} by simp only [Set.mem_setOf_eq]; omega) he
          omega
        have hab' : a ≠ b' := by
          intro he
          rw [e0] at he
          have := hinj' (show i ∈ {j | j ≤ p'.length} by simp only [Set.mem_setOf_eq]; omega)
            (show i + 2 ∈ {j | j ≤ p'.length} by simp only [Set.mem_setOf_eq]; omega) he
          omega
        have hza : T.Adj z a := (hadj p i (by omega)).symm
        have hzb : T.Adj z b := hadj p (i + 1) (by omega)
        have hzb' : T.Adj z b' := by
          have := hadj p' (i + 1) (by omega)
          rw [← e1] at this; exact this
        have hsub : ({a, b, b'} : Finset (Fin n)) ⊆ (steiner F T Be P).filter (T.Adj z) := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact Finset.mem_filter.mpr ⟨hconv _ (Walk.getVert_mem_support _ _), hza⟩
          · exact Finset.mem_filter.mpr ⟨hconv _ (Walk.getVert_mem_support _ _), hzb⟩
          · exact Finset.mem_filter.mpr ⟨hconv' _ (Walk.getVert_mem_support _ _), hzb'⟩
        have := Finset.card_le_card hsub
        rwa [Finset.card_insert_of_notMem (by simp [hab, hab']), Finset.card_pair hb] at this
  obtain ⟨-, hvv⟩ := claim (p.length - 1) (by omega)
  rw [show p.length - 1 + 1 = p.length by omega, Walk.getVert_length] at hvv
  rcases hle.lt_or_eq with hlt | heq
  · exfalso
    have hz1 : p'.getVert p.length ≠ u := by
      intro he
      have := hinj' (show p.length ∈ {j | j ≤ p'.length} by simp only [Set.mem_setOf_eq]; omega)
        (show 0 ∈ {j | j ≤ p'.length} by simp) (he.trans (Walk.getVert_zero p').symm)
      omega
    have hz2 : p'.getVert p.length ≠ v' := by
      intro he
      have := hinj' (show p.length ∈ {j | j ≤ p'.length} by simp only [Set.mem_setOf_eq]; omega)
        (show p'.length ∈ {j | j ≤ p'.length} by simp) (he.trans (Walk.getVert_length p').symm)
      omega
    exact hin' _ (Walk.getVert_mem_support _ _) hz1 hz2 (hvv ▸ hv)
  · rw [hvv, heq, Walk.getVert_length]

end PaperII.Batch6.ExpoSteiner
