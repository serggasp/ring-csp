/-
Paper II, `thm:arc-sets`, reduction form: proof of `PaperII.Batch4.ThmArcSetsR`. Does not depend
on `TandonHyp`.

Informal proof (main.tex, tab:enc-directed): `H'` subdivides every arc `e` by a vertex `e`; a
variable `x_v` for every vertex of `H'`, the clauses `x_v ∨ x_v` for `v ∈ V(H)`, thm:directed with
`t = 0` on `H'`, lem:size-cost on `{x_e : e ∈ E}` with `θ = 1` and `N = n + m`. `D_φ` is `(V(H), A)`
with the arcs of `A` subdivided: same cycles, same reachability on `V(H)`.
-/
import PaperII.Proofs.DirSizeCost

namespace PaperII.Batch4.Proofs.ArcSets

open PaperII PaperII.Batch1 PaperII.Batch2 PaperII.Batch3 PaperII.Batch4 PaperII.Batch4.DirSC Finset

variable (Ad : ArcData)

/-- Vertex `v` of `H'`. -/
abbrev cv (v : Fin Ad.n) : Fin (Ad.n + Ad.m) := Fin.castAdd Ad.m v
/-- Subdivision vertex of the arc `e`. -/
abbrev ce (e : Fin Ad.m) : Fin (Ad.n + Ad.m) := Fin.natAdd Ad.n e

lemma cv_ne_ce (v : Fin Ad.n) (e : Fin Ad.m) : cv Ad v ≠ ce Ad e := by
  intro h; have := congrArg Fin.val h; simp at this; omega

lemma cv_inj {u v : Fin Ad.n} (h : cv Ad u = cv Ad v) : u = v := Fin.castAdd_injective _ _ h
lemma ce_inj {e f : Fin Ad.m} (h : ce Ad e = ce Ad f) : e = f := Fin.natAdd_injective _ _ h

lemma sdiv_adj (a b : Fin (Ad.n + Ad.m)) : Ad.sdiv.Adj a b ↔ ∃ e : Fin Ad.m,
    (a = cv Ad (Ad.E.get e).1 ∧ b = ce Ad e) ∨ (a = ce Ad e ∧ b = cv Ad (Ad.E.get e).2) := by
  show decide _ = true ↔ _
  simp

/-- The selected vertices: all vertices of `H` and the arcs of `A`. -/
def U (A : Finset (Fin Ad.m)) : Set (Fin (Ad.n + Ad.m)) :=
  {a | Fin.addCases (fun _ => true) (fun e => decide (e ∈ A)) a = true}

lemma cv_mem (A : Finset (Fin Ad.m)) (v : Fin Ad.n) : cv Ad v ∈ U Ad A := by
  simp [U, cv]

lemma ce_mem (A : Finset (Fin Ad.m)) (e : Fin Ad.m) : ce Ad e ∈ U Ad A ↔ e ∈ A := by
  simp [U, ce]

lemma sub_adj (A : Finset (Fin Ad.m)) (u v : Fin Ad.n) :
    adjIn (Ad.sub A) Set.univ u v ↔ ∃ e ∈ A, Ad.E.get e = (u, v) := by
  simp [adjIn, ArcData.sub]

/-- An arc of `(V(H), A)` is a path of length two in `H'[U]`. -/
lemma two_step (A : Finset (Fin Ad.m)) {u v : Fin Ad.n} (h : adjIn (Ad.sub A) Set.univ u v) :
    Relation.TransGen (adjIn Ad.sdiv (U Ad A)) (cv Ad u) (cv Ad v) := by
  obtain ⟨e, he, hE⟩ := (sub_adj Ad A u v).1 h
  refine Relation.TransGen.tail (b := ce Ad e) (Relation.TransGen.single ?_) ?_
  · refine ⟨cv_mem Ad A u, (ce_mem Ad A e).2 he, (sdiv_adj Ad _ _).2 ⟨e, Or.inl ⟨?_, rfl⟩⟩⟩
    rw [hE]
  · refine ⟨(ce_mem Ad A e).2 he, cv_mem Ad A v, (sdiv_adj Ad _ _).2 ⟨e, Or.inr ⟨rfl, ?_⟩⟩⟩
    rw [hE]

lemma reach_lift (A : Finset (Fin Ad.m)) {u v : Fin Ad.n}
    (h : ReachIn (Ad.sub A) Set.univ u v) : ReachIn Ad.sdiv (U Ad A) (cv Ad u) (cv Ad v) :=
  Relation.ReflTransGen.lift' (cv Ad) (fun _ _ hab => (two_step Ad A hab).to_reflTransGen) _ _ h

lemma trans_lift (A : Finset (Fin Ad.m)) {u v : Fin Ad.n}
    (h : Relation.TransGen (adjIn (Ad.sub A) Set.univ) u v) :
    Relation.TransGen (adjIn Ad.sdiv (U Ad A)) (cv Ad u) (cv Ad v) :=
  Relation.TransGen.lift' (cv Ad) (fun _ _ hab => two_step Ad A hab) _ _ h

/-- The arcs of `H'[U]`. -/
lemma adjIn_cases (A : Finset (Fin Ad.m)) {a b : Fin (Ad.n + Ad.m)}
    (h : adjIn Ad.sdiv (U Ad A) a b) : ∃ e ∈ A,
    (a = cv Ad (Ad.E.get e).1 ∧ b = ce Ad e) ∨ (a = ce Ad e ∧ b = cv Ad (Ad.E.get e).2) := by
  obtain ⟨ha, hb, hadj⟩ := h
  obtain ⟨e, he⟩ := (sdiv_adj Ad a b).1 hadj
  refine ⟨e, ?_, he⟩
  rcases he with ⟨-, rfl⟩ | ⟨rfl, -⟩
  · exact (ce_mem Ad A e).1 hb
  · exact (ce_mem Ad A e).1 ha

/-- Projection of paths of `H'[U]` from a vertex of `H`. -/
lemma reach_proj (A : Finset (Fin Ad.m)) (u : Fin Ad.n) (b : Fin (Ad.n + Ad.m))
    (h : ReachIn Ad.sdiv (U Ad A) (cv Ad u) b) :
    (∀ v, b = cv Ad v → ReachIn (Ad.sub A) Set.univ u v) ∧
      (∀ e, b = ce Ad e → e ∈ A ∧ ReachIn (Ad.sub A) Set.univ u (Ad.E.get e).1) := by
  induction h with
  | refl =>
    exact ⟨fun v hv => cv_inj Ad hv ▸ Relation.ReflTransGen.refl,
      fun e he => absurd he (cv_ne_ce Ad u e)⟩
  | tail _ hbc ih =>
    obtain ⟨e, he, hc | hc⟩ := adjIn_cases Ad A hbc
    · obtain ⟨rfl, rfl⟩ := hc
      refine ⟨fun v hv => absurd hv.symm (cv_ne_ce Ad v e), fun f hf => ?_⟩
      cases ce_inj Ad hf
      exact ⟨he, ih.1 _ rfl⟩
    · obtain ⟨rfl, rfl⟩ := hc
      refine ⟨fun v hv => ?_, fun f hf => absurd hf (cv_ne_ce Ad _ f)⟩
      cases cv_inj Ad hv
      exact (ih.2 e rfl).2.tail ((sub_adj Ad A _ _).2 ⟨e, he, rfl⟩)

lemma reach_iff (A : Finset (Fin Ad.m)) (u v : Fin Ad.n) :
    ReachIn Ad.sdiv (U Ad A) (cv Ad u) (cv Ad v) ↔ ReachIn (Ad.sub A) Set.univ u v :=
  ⟨fun h => (reach_proj Ad A u _ h).1 v rfl, reach_lift Ad A⟩

lemma trans_proj (A : Finset (Fin Ad.m)) (u : Fin Ad.n) (b : Fin (Ad.n + Ad.m))
    (h : Relation.TransGen (adjIn Ad.sdiv (U Ad A)) (cv Ad u) b) :
    (∀ v, b = cv Ad v → Relation.TransGen (adjIn (Ad.sub A) Set.univ) u v) ∧
      (∀ e, b = ce Ad e → e ∈ A ∧ ReachIn (Ad.sub A) Set.univ u (Ad.E.get e).1) := by
  induction h with
  | single hbc =>
    obtain ⟨e, he, hc | hc⟩ := adjIn_cases Ad A hbc
    · obtain ⟨h1, rfl⟩ := hc
      cases cv_inj Ad h1
      exact ⟨fun v hv => absurd hv.symm (cv_ne_ce Ad v e),
        fun f hf => by cases ce_inj Ad hf; exact ⟨he, Relation.ReflTransGen.refl⟩⟩
    · exact absurd hc.1 (cv_ne_ce Ad u e)
  | tail _ hbc ih =>
    obtain ⟨e, he, hc | hc⟩ := adjIn_cases Ad A hbc
    · obtain ⟨rfl, rfl⟩ := hc
      refine ⟨fun v hv => absurd hv.symm (cv_ne_ce Ad v e), fun f hf => ?_⟩
      cases ce_inj Ad hf
      exact ⟨he, (ih.1 _ rfl).to_reflTransGen⟩
    · obtain ⟨rfl, rfl⟩ := hc
      refine ⟨fun v hv => ?_, fun f hf => absurd hf (cv_ne_ce Ad _ f)⟩
      cases cv_inj Ad hv
      exact Relation.TransGen.tail' (ih.2 e rfl).2 ((sub_adj Ad A _ _).2 ⟨e, he, rfl⟩)

/-- Every vertex of `U` is a vertex of `H` or lies on an arc of `A` between two of them. -/
lemma U_cases (A : Finset (Fin Ad.m)) (a : Fin (Ad.n + Ad.m)) (ha : a ∈ U Ad A) :
    (∃ v, a = cv Ad v) ∨ ∃ e ∈ A, a = ce Ad e := by
  refine Fin.addCases (motive := fun a => a ∈ U Ad A → (∃ v, a = cv Ad v) ∨ ∃ e ∈ A, a = ce Ad e)
    (fun v _ => Or.inl ⟨v, rfl⟩) (fun e he => Or.inr ⟨e, (ce_mem Ad A e).1 he, rfl⟩) a ha

lemma mid_in (A : Finset (Fin Ad.m)) (e : Fin Ad.m) (he : e ∈ A) :
    adjIn Ad.sdiv (U Ad A) (cv Ad (Ad.E.get e).1) (ce Ad e) ∧
      adjIn Ad.sdiv (U Ad A) (ce Ad e) (cv Ad (Ad.E.get e).2) :=
  ⟨⟨cv_mem Ad A _, (ce_mem Ad A e).2 he, (sdiv_adj Ad _ _).2 ⟨e, Or.inl ⟨rfl, rfl⟩⟩⟩,
   ⟨(ce_mem Ad A e).2 he, cv_mem Ad A _, (sdiv_adj Ad _ _).2 ⟨e, Or.inr ⟨rfl, rfl⟩⟩⟩⟩

lemma acyclic_iff (A : Finset (Fin Ad.m)) :
    AcyclicOn Ad.sdiv (U Ad A) ↔ AcyclicOn (Ad.sub A) Set.univ := by
  constructor
  · intro h u hu
    exact h _ (trans_lift Ad A hu)
  · intro h a ha
    rcases U_cases Ad A a (by
      obtain ⟨b, hb, -⟩ := Relation.TransGen.head'_iff.1 ha
      exact hb.1) with ⟨v, rfl⟩ | ⟨e, he, rfl⟩
    · exact h v ((trans_proj Ad A v _ ha).1 v rfl)
    · -- rotate the cycle to start at the head of `e`
      obtain ⟨b, hb1, hb2⟩ := Relation.TransGen.head'_iff.1 ha
      obtain ⟨f, hf, hc | hc⟩ := adjIn_cases Ad A hb1
      · exact absurd hc.1.symm (cv_ne_ce Ad _ e)
      · obtain ⟨h1, rfl⟩ := hc
        exact h _ ((trans_proj Ad A _ _ (Relation.TransGen.tail' hb2 hb1)).1 _ rfl)

lemma nonempty_n : 0 < Ad.n := Nat.lt_of_le_of_lt (Nat.zero_le _) Ad.r.isLt

lemma strong_iff (A : Finset (Fin Ad.m)) :
    StrongOn Ad.sdiv (U Ad A) ↔ StrongOn (Ad.sub A) Set.univ := by
  constructor
  · rintro ⟨-, h⟩
    exact ⟨⟨Ad.r, trivial⟩, fun u _ v _ => (reach_iff Ad A u v).1 (h _ (cv_mem Ad A u) _ (cv_mem Ad A v))⟩
  · rintro ⟨-, h⟩
    refine ⟨⟨_, cv_mem Ad A Ad.r⟩, fun a ha b hb => ?_⟩
    -- every vertex of `U` reaches a vertex of `H` and is reached from one
    have out : ∀ a ∈ U Ad A, ∃ v, ReachIn Ad.sdiv (U Ad A) a (cv Ad v) := fun a ha => by
      rcases U_cases Ad A a ha with ⟨v, rfl⟩ | ⟨e, he, rfl⟩
      · exact ⟨v, Relation.ReflTransGen.refl⟩
      · exact ⟨_, Relation.ReflTransGen.single (mid_in Ad A e he).2⟩
    have inn : ∀ b ∈ U Ad A, ∃ v, ReachIn Ad.sdiv (U Ad A) (cv Ad v) b := fun b hb => by
      rcases U_cases Ad A b hb with ⟨v, rfl⟩ | ⟨e, he, rfl⟩
      · exact ⟨v, Relation.ReflTransGen.refl⟩
      · exact ⟨_, Relation.ReflTransGen.single (mid_in Ad A e he).1⟩
    obtain ⟨u, hu⟩ := out a ha
    obtain ⟨v, hv⟩ := inn b hb
    exact hu.trans ((reach_lift Ad A (h u trivial v trivial)).trans hv)

lemma rooted_iff (A : Finset (Fin Ad.m)) :
    RootedOn Ad.sdiv (U Ad A) (cv Ad Ad.r) ↔ RootedOn (Ad.sub A) Set.univ Ad.r := by
  constructor
  · rintro ⟨-, h⟩
    exact ⟨trivial, fun v _ => (reach_iff Ad A _ v).1 (h _ (cv_mem Ad A v))⟩
  · rintro ⟨-, h⟩
    refine ⟨cv_mem Ad A _, fun b hb => ?_⟩
    rcases U_cases Ad A b hb with ⟨v, rfl⟩ | ⟨e, he, rfl⟩
    · exact reach_lift Ad A (h v trivial)
    · exact (reach_lift Ad A (h _ trivial)).tail (mid_in Ad A e he).1

lemma sep_iff (A : Finset (Fin Ad.m)) :
    SeparatedOn Ad.sdiv (U Ad A) ↑(Ad.W.map (Fin.castAddEmb Ad.m)) ↑(Ad.T.map (Fin.castAddEmb Ad.m)) ↔
      SeparatedOn (Ad.sub A) Set.univ ↑Ad.W ↑Ad.T := by
  constructor
  · intro h w hw t ht hr
    refine h (cv Ad w) ⟨?_, cv_mem Ad A w⟩ (cv Ad t) ⟨?_, cv_mem Ad A t⟩ ((reach_iff Ad A w t).2 hr)
    · simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe]; exact ⟨w, hw.1, rfl⟩
    · simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe]; exact ⟨t, ht.1, rfl⟩
  · rintro h a ⟨ha, -⟩ b ⟨hb, -⟩ hr
    simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at ha hb
    obtain ⟨w, hw, rfl⟩ := ha
    obtain ⟨t, ht, rfl⟩ := hb
    exact h w ⟨hw, trivial⟩ t ⟨ht, trivial⟩ ((reach_iff Ad A w t).1 hr)

/-! ### The reading -/

/-- The assignment of `A`: `x_v = 1`, `x_e = 1[e ∈ A]`. -/
def ι (A : Finset (Fin Ad.m)) : Fin (Ad.n + Ad.m) → Bool :=
  fun a => Fin.addCases (fun _ => true) (fun e => decide (e ∈ A)) a

lemma ι_cv (A : Finset (Fin Ad.m)) (v : Fin Ad.n) : ι Ad A (cv Ad v) = true := by
  simp [ι, cv]

lemma ι_ce (A : Finset (Fin Ad.m)) (e : Fin Ad.m) : ι Ad A (ce Ad e) = decide (e ∈ A) := by
  simp [ι, ce]

lemma ι_inj : Function.Injective (ι Ad) := by
  intro A A' h
  ext e
  have := congrFun h (ce Ad e)
  rw [ι_ce, ι_ce] at this
  simpa using this

lemma W_ι (A : Finset (Fin Ad.m)) : Wset Ad.base (Fin.natAdd Ad.n) true (ι Ad A) = A := by
  ext e; simp only [Wset, Finset.mem_filter, Finset.mem_univ, true_and]
  exact (Eq.congr_left (ι_ce Ad A e)).trans (by simp)

lemma clauses_iff (φ : Fin (Ad.n + Ad.m) → Bool) :
    (∀ c ∈ Ad.base.D.clauses, c.holds φ) ↔ ∀ v, φ (cv Ad v) = true := by
  show (∀ c ∈ (List.finRange Ad.n).map (fun v =>
    (⟨Fin.castAdd Ad.m v, true, Fin.castAdd Ad.m v, true⟩ : Clause (Ad.n + Ad.m))), c.holds φ) ↔ _
  simp [Clause.holds]

lemma weight_ι (A : Finset (Fin Ad.m)) : Ad.base.D.weight (ι Ad A) = 1 := by
  have e := weight_nil Ad.base.D rfl (ι Ad A)
  rw [e]
  split_ifs with h1
  · rfl
  · exact absurd ((clauses_iff Ad _).2 fun v => ι_cv Ad A v) h1

lemma weight_off (φ : Fin (Ad.n + Ad.m) → Bool) (hφ : ∀ A, ι Ad A ≠ φ) : Ad.base.D.weight φ = 0 := by
  have e := weight_nil Ad.base.D rfl φ
  rw [e]
  split_ifs with h1
  · exfalso
    have hv := (clauses_iff Ad φ).1 h1
    apply hφ (univ.filter fun e => φ (ce Ad e) = true)
    funext a
    refine Fin.addCases (motive := fun a => ι Ad _ a = φ a) (fun v => ?_) (fun e => ?_) a
    · rw [ι_cv]; exact (hv v).symm
    · rw [ι_ce]; simp
  · rfl

lemma holds_iff (pr : ArcProp) (A : Finset (Fin Ad.m)) :
    Ad.base.holds (ArcData.dirProp pr) (Ad.base.sel (ι Ad A)) ↔ Ad.Holds pr A := by
  have hU : Ad.base.sel (ι Ad A) = U Ad A := rfl
  rw [hU]
  cases pr
  · exact acyclic_iff Ad A
  · exact strong_iff Ad A
  · exact rooted_iff Ad A
  · exact sep_iff Ad A

/-! ### `m_{H'} = 2m` -/

lemma arcList_length {k : ℕ} (H : Digraph (Fin k)) [DecidableRel H.Adj] :
    (arcList H).length = (univ.filter fun p : Fin k × Fin k => H.Adj p.1 p.2).card := by
  have hnd : (arcList H).Nodup :=
    (List.Nodup.product (List.nodup_finRange k) (List.nodup_finRange k)).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext p
  obtain ⟨a, b⟩ := p
  simp [arcList, List.mem_filter, List.pair_mem_product]

lemma mH_eq : Ad.base.mH = 2 * Ad.m := by
  show (arcList Ad.sdiv).length = _
  rw [arcList_length]
  let g : Fin Ad.m ⊕ Fin Ad.m → Fin (Ad.n + Ad.m) × Fin (Ad.n + Ad.m) := fun x => match x with
    | Sum.inl e => (cv Ad (Ad.E.get e).1, ce Ad e)
    | Sum.inr e => (ce Ad e, cv Ad (Ad.E.get e).2)
  have hg : Function.Injective g := by
    rintro (e | e) (f | f) h <;> simp only [g, Prod.mk.injEq] at h
    · rw [ce_inj Ad h.2]
    · exact absurd h.1 (cv_ne_ce Ad _ _)
    · exact absurd h.1.symm (cv_ne_ce Ad _ _)
    · rw [ce_inj Ad h.1]
  have : (univ.filter fun p : Fin (Ad.n + Ad.m) × Fin (Ad.n + Ad.m) => Ad.sdiv.Adj p.1 p.2) =
      univ.image g := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, sdiv_adj]
    constructor
    · rintro ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact ⟨Sum.inl e, rfl⟩
      · exact ⟨Sum.inr e, rfl⟩
    · rintro ⟨e | e, he⟩ <;> simp only [g, Prod.mk.injEq] at he <;> obtain ⟨rfl, rfl⟩ := he
      · exact ⟨e, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨e, Or.inr ⟨rfl, rfl⟩⟩
  rw [this, Finset.card_image_of_injective _ hg]
  simp; ring

/-- **thm:arc-sets**, reduction. -/
theorem thmArcSetsR : ThmArcSetsR := by
  intro C hC
  refine ⟨2 * C + 3 + 40, fun Ad hm hκ => ⟨fun pr s h => ?_, fun j j' hj => ?_⟩⟩
  · classical
    have hn := nonempty_n Ad
    have hκ' : ∀ e, Ad.κ e ≤ (Ad.n + Ad.m) ^ C := fun e =>
      (hκ e).trans (Nat.pow_le_pow_left (by omega) _)
    rw [show Ad.inst = fun j j' => scDir Ad.base (Fin.natAdd Ad.n) true Ad.κ j j' from rfl,
      scSum_scDir Ad.base (Fin.natAdd Ad.n) true Ad.κ (Ad.n + Ad.m) C
        (Wset_card_le _ _ _ _ (by simp [ArcData.m]))
        (Wset_cost_le _ _ _ _ _ C (by simp [ArcData.m]) hκ'), constantCoeff_sum0]
    unfold ArcData.count
    rw [ConnTools.card_filter_eq_sum]
    symm
    refine ConnTools.sum_eq_of_section (ι Ad) (ι_inj Ad) _ _ (fun φ hφ => ?_) (fun A => ?_)
    · rw [weight_off Ad φ hφ]; simp
    · rw [W_ι, weight_ι]
      have := holds_iff Ad pr A
      exact if_congr ⟨fun ⟨a, b, c⟩ => ⟨b, c, this.1 a⟩, fun ⟨b, c, d⟩ => ⟨this.2 d, b, c⟩⟩ rfl rfl
  · obtain ⟨hj1, hj2, hj3, hj4⟩ := hj
    have hn := nonempty_n Ad
    have hκ' : ∀ e, Ad.κ e ≤ (Ad.n + Ad.m) ^ C := fun e =>
      (hκ e).trans (Nat.pow_le_pow_left (by omega) _)
    have hS : (Ad.inst j j').S = 2 * Ad.n + 3 * Ad.m := by
      have := scDir_S Ad.base (Fin.natAdd Ad.n) true Ad.κ j j'
      rw [S_base0 Ad.base rfl] at this
      exact this.trans (by simp [ArcData.base, cd0, ArcData.m]; ring)
    refine ⟨⟨scDir_arity _ _ _ _ 1 le_rfl (arity_nil _ rfl 1) j j', ?_⟩, ?_, ?_, mH_eq Ad, ?_⟩
    · rw [hS]
      have hcl : Ad.base.D.clauses.length ≤ (2 * Ad.n + 3 * Ad.m) ^ 2 := by
        have : Ad.base.D.clauses.length = Ad.n := by simp [ArcData.base, cd0]
        rw [this]; nlinarith
      exact encLen_scDir0 Ad.base rfl _ true Ad.κ (Ad.n + Ad.m) C (2 * Ad.n + 3 * Ad.m) (by omega)
        (by simp [ArcData.m]) hκ' j j' hj2 hj4 (by omega) (by omega)
        (by simp [ArcData.base, cd0]; omega) (by simp [ArcData.base]; omega) hcl
    · simp [ArcData.inst, scDir, ArcData.base, cd0]
    · show ComponentRCSPInstance.m Ad.base.D = 0
      simp [ComponentRCSPInstance.m]
    · rw [hS]; omega

end PaperII.Batch4.Proofs.ArcSets

#print axioms PaperII.Batch4.Proofs.ArcSets.thmArcSetsR
