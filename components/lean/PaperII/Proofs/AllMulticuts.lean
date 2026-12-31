/-
Proof of `cor:all-multicuts`, reduction form (`PaperII.Batch4.CorAllMulticutsR`). Does not depend
on `TandonHyp`.

* `Z_eq_sum`, `weight_emb`, `coeff_Z`: the assignments of `𝓘_{q,y,w}` (for `q ≥ 1`) are the labels
  `a`, colours `σ` and sets `F = {e : x_e = 0}`, and
  `[z^h] Z(𝓘_{q,y,w}) = Σ_{κ(F) = h} w^{|F|} N_{E∖F}(q) y^{k(E∖F)}`, where `N_A(q)` counts the labels
  constant on `A`, increasing along `T` and different on the pairs of `D` (`NA`); the colourings
  constant on `A` are counted by `Proofs.Dense.MG.card_const_colourings`.
* `poly_NA`: `N_A(q) = P_A(q)` for `q ≥ 1` with `deg P_A ≤ n` and `[q^{k(A)}] P_A = 1/p'!` if `F`
  separates `D` and `T`, `0` otherwise. Proof: lem:surjections gives
  `N_A(q) = Σ_j C(q,j) S_j` with `S_j` the surjective labellings (`SA`); `S_j = 0` for `j > k(A)`
  (`SA_zero`), and `p'! S_{k(A)} = k(A)!` (`SA_top`, via the bijections of the components that
  increase along `T`, `card_sorted`).
* `identity`: interpolation in `w`, `y` (`ConnCommon.nu_pow`) and `q` (`interp_poly`).
* Side conditions: scopes `≤ 6`, domains `≤ n0`, degrees `≤ n^C`, and `encLen ≤ n0^{12 + 9(C+3)}`
  (`OrderEnc.encLenBy_le_gen` with `M = n0^{C+2}`).
-/
import PaperII.Proofs.SuccessiveOrderings
import PaperII.Proofs.Dense
import PaperII.Proofs.Surjections
import PaperII.Proofs.ConnCommon
import PaperII.Proofs.Tutte
import PaperII.Proofs.OrderCsp

namespace PaperII.Batch4.AllMulticutsProof

open PaperII PaperII.Batch1 PaperII.Batch2 Polynomial

/-! ## Sorted bijections -/

section sorted

/-- An injective tuple has exactly one sorting permutation. -/
lemma card_sort {p k : ℕ} (f : Fin p → Fin k) (hf : Function.Injective f) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin p) => StrictMono (f ∘ π)).card = 1 := by
  rw [Finset.card_eq_one]
  refine ⟨Tuple.sort f, ?_⟩
  ext π
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  have hs : StrictMono (f ∘ Tuple.sort f) :=
    (Tuple.monotone_sort f).strictMono_of_injective (hf.comp (Tuple.sort f).injective)
  constructor
  · intro hπ
    have hr : Set.range (f ∘ π) = Set.range (f ∘ Tuple.sort f) := by
      rw [Set.range_comp, Set.range_comp, π.range_eq_univ, (Tuple.sort f).range_eq_univ]
    have := (hπ.range_inj_of_wellFoundedLT hs).1 hr
    exact Equiv.ext fun i => hf (congrFun this i)
  · rintro rfl; exact hs

open Classical in
/-- `p!` times the number of bijections `C → [k]` increasing on an injective `p`-tuple is `k!`. -/
lemma card_sorted {C : Type} [Fintype C] {p k : ℕ} (τ : Fin p → C) (hτ : Function.Injective τ)
    (hC : Fintype.card C = k) :
    (Finset.univ.filter fun β : C ≃ Fin k => StrictMono (β ∘ τ)).card * p.factorial =
      k.factorial := by
  let ι : Fin p ↪ C := ⟨τ, hτ⟩
  have hk : Fintype.card (C ≃ Fin k) = k.factorial := by
    rw [Fintype.card_equiv (Fintype.equivFinOfCardEq hC), hC]
  have h1 : ∀ β : C ≃ Fin k,
      (Finset.univ.filter fun π : Equiv.Perm (Fin p) => StrictMono (β ∘ τ ∘ π)).card = 1 :=
    fun β => card_sort (β ∘ τ) (β.injective.comp hτ)
  have h2 : ∀ π : Equiv.Perm (Fin p),
      (Finset.univ.filter fun β : C ≃ Fin k => StrictMono (β ∘ τ ∘ π)).card =
        (Finset.univ.filter fun β : C ≃ Fin k => StrictMono (β ∘ τ)).card := by
    intro π
    let σ : Equiv.Perm C := π.viaFintypeEmbedding ι
    have hσ : ∀ i, σ (τ i) = τ (π i) := fun i => π.viaFintypeEmbedding_apply_image ι i
    let E : (C ≃ Fin k) ≃ (C ≃ Fin k) :=
      { toFun := fun β => σ.trans β
        invFun := fun β => σ.symm.trans β
        left_inv := fun β => by ext; simp
        right_inv := fun β => by ext; simp }
    have hE : ∀ β : C ≃ Fin k, (E β : C ≃ Fin k) ∘ τ = β ∘ τ ∘ π := fun β => by
      funext i
      show β (σ (τ i)) = β (τ (π i))
      rw [hσ]
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    exact Fintype.card_congr (E.subtypeEquiv fun β => by rw [hE])
  have key : (Finset.univ : Finset (C ≃ Fin k)).card =
      ∑ π : Equiv.Perm (Fin p),
        (Finset.univ.filter fun β : C ≃ Fin k => StrictMono (β ∘ τ ∘ π)).card := by
    rw [Finset.card_eq_sum_ones]
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [← Finset.card_filter, h1]
  rw [Finset.card_univ, hk] at key
  rw [key, Finset.sum_congr rfl fun π _ => h2 π, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, smul_eq_mul, mul_comm]

end sorted

/-! ## Chains of comparisons -/

lemma chainC_cons2 {N : ℕ} (u v : Fin N) (l : List (Fin N)) :
    chainC (u :: v :: l) = ltC u v :: chainC (v :: l) := by
  simp [chainC]

/-- The comparisons `a(u_1) < a(u_2) < ⋯` hold iff the values increase along the list. -/
lemma chain_iff {N : ℕ} (A : Fin N → ℤ) (us : List (Fin N)) :
    (∀ c ∈ chainC us, c.holds A) ↔ us.Pairwise fun u v => A u < A v := by
  induction us with
  | nil => simp [chainC]
  | cons u l ih =>
    cases l with
    | nil => simp [chainC]
    | cons v l =>
      rw [chainC_cons2, List.forall_mem_cons, ih, OrderEnc.ltC_holds]
      simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp]
      constructor
      · rintro ⟨huv, hv, hp⟩
        exact ⟨⟨huv, fun w hw => huv.trans (hv w hw)⟩, hv, hp⟩
      · rintro ⟨⟨huv, -⟩, hv, hp⟩
        exact ⟨huv, hv, hp⟩

lemma pairwise_iff_strictMono {α : Type} [LinearOrder α] {N : ℕ} (a : Fin N → α)
    (us : List (Fin N)) :
    (us.Pairwise fun u v => a u < a v) ↔ StrictMono fun i : Fin us.length => a (us.get i) := by
  rw [List.pairwise_iff_get]
  exact ⟨fun h i j hij => h i j hij, fun h i j hij => h hij⟩

/-! ## Label maps of a multigraph -/

section labels

variable {n : ℕ} (G : Multigraph n) (D : List (Fin n × Fin n)) (T : List (Fin n))

/-- `a` is constant on every edge of `A`. -/
def Compat {β : Type} (A : Finset (Fin G.m)) (a : Fin n → β) : Prop :=
  ∀ e ∈ A, a (G.edges.get e).1 = a (G.edges.get e).2

/-- The conditions on the labels: constant on `A`, increasing along `T`, different on the pairs. -/
def Good {q : ℕ} (A : Finset (Fin G.m)) (a : Fin n → Fin q) : Prop :=
  Compat G A a ∧ (T.Pairwise fun u v => a u < a v) ∧ ∀ p ∈ D, a p.1 ≠ a p.2

instance {β : Type} [DecidableEq β] (A : Finset (Fin G.m)) (a : Fin n → β) :
    Decidable (Compat G A a) := by
  unfold Compat; infer_instance

instance {q : ℕ} (A : Finset (Fin G.m)) (a : Fin n → Fin q) : Decidable (Good G D T A a) := by
  unfold Good; infer_instance

open Classical in
/-- `N_A(q)`. -/
noncomputable def NA (A : Finset (Fin G.m)) (q : ℕ) : ℕ :=
  (Finset.univ.filter fun a : Fin n → Fin q => Good G D T A a).card

open Classical in
/-- The surjective labellings. -/
noncomputable def SA (A : Finset (Fin G.m)) (j : ℕ) : ℕ :=
  (Finset.univ.filter fun a : Fin n → Fin j => Function.Surjective a ∧ Good G D T A a).card

/-- `F` separates `D` and `T` (with `A = E ∖ F`). -/
def Sep (A : Finset (Fin G.m)) : Prop :=
  (∀ p ∈ D, ¬ (G.spanning A).Reachable p.1 p.2) ∧
    T.Pairwise fun t t' => ¬ (G.spanning A).Reachable t t'

lemma compat_reach {β : Type} {A : Finset (Fin G.m)} {a : Fin n → β} (h : Compat G A a) {u v : Fin n}
    (huv : (G.spanning A).Reachable u v) : a u = a v := by
  obtain ⟨p⟩ := huv
  exact Proofs.Dense.eq_of_reachable _ a ((Proofs.Dense.MG.const_iff G A a).1 h) p

lemma compat_comp {β : Type} (A : Finset (Fin G.m)) (g : (G.spanning A).ConnectedComponent → β) :
    Compat G A (fun v => g ((G.spanning A).connectedComponentMk v)) := by
  refine (Proofs.Dense.MG.const_iff G A (fun v => g ((G.spanning A).connectedComponentMk v))).2
    fun u v h => ?_
  exact congrArg g (SimpleGraph.ConnectedComponent.sound h.reachable)

/-- The lift of a compatible map to the components. -/
noncomputable def liftC {β : Type} (A : Finset (Fin G.m)) (a : Fin n → β) (h : Compat G A a) :
    (G.spanning A).ConnectedComponent → β :=
  SimpleGraph.ConnectedComponent.lift a fun _ _ p _ =>
    Proofs.Dense.eq_of_reachable _ a ((Proofs.Dense.MG.const_iff G A a).1 h) p

lemma liftC_mk {β : Type} (A : Finset (Fin G.m)) (a : Fin n → β) (h : Compat G A a) (v : Fin n) :
    liftC G A a h ((G.spanning A).connectedComponentMk v) = a v := rfl

lemma not_good_of_not_sep {q : ℕ} (A : Finset (Fin G.m)) (hs : ¬ Sep G D T A)
    (a : Fin n → Fin q) : ¬ Good G D T A a := by
  rintro ⟨hc, hT, hD⟩
  apply hs
  refine ⟨fun p hp hr => hD p hp (compat_reach G hc hr), ?_⟩
  refine List.Pairwise.imp_of_mem ?_ hT
  intro u v _ _ huv hr
  rw [compat_reach G hc hr] at huv
  exact lt_irrefl _ huv

lemma SA_zero (A : Finset (Fin G.m)) (j : ℕ) (hj : G.k A < j) : SA G D T A j = 0 := by
  classical
  unfold SA
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro a - ⟨hsurj, hc, -⟩
  let _ := Fintype.ofFinite (G.spanning A).ConnectedComponent
  have hs : Function.Surjective (liftC G A a hc) := fun y => by
    obtain ⟨v, hv⟩ := hsurj y
    exact ⟨_, (liftC_mk G A a hc v).trans hv⟩
  have := Fintype.card_le_of_surjective _ hs
  rw [Fintype.card_fin, Fintype.card_eq_nat_card] at this
  unfold Multigraph.k kGraph at hj
  omega

lemma SA_top (A : Finset (Fin G.m)) (hs : Sep G D T A) :
    SA G D T A (G.k A) * T.length.factorial = (G.k A).factorial := by
  classical
  let _ := Fintype.ofFinite (G.spanning A).ConnectedComponent
  set Cc := (G.spanning A).ConnectedComponent
  have hC : Fintype.card Cc = G.k A := by
    rw [Fintype.card_eq_nat_card]; rfl
  let τ : Fin T.length → Cc := fun i => (G.spanning A).connectedComponentMk (T.get i)
  have hτ : Function.Injective τ := by
    intro i j hij
    by_contra hne
    have hr : (G.spanning A).Reachable (T.get i) (T.get j) :=
      SimpleGraph.ConnectedComponent.exact hij
    rcases lt_or_gt_of_ne hne with h | h
    · exact (List.pairwise_iff_get.1 hs.2 i j h) hr
    · exact (List.pairwise_iff_get.1 hs.2 j i h) hr.symm
  rw [← card_sorted τ hτ hC]
  congr 1
  unfold SA
  symm
  refine Finset.card_nbij (fun β v => β ((G.spanning A).connectedComponentMk v)) ?_ ?_ ?_
  · intro β hβ
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hβ ⊢
    refine ⟨fun y => ?_, compat_comp G A _, (pairwise_iff_strictMono _ T).2 hβ, fun p hp h => ?_⟩
    · obtain ⟨c, rfl⟩ := β.surjective y
      obtain ⟨v, rfl⟩ := c.exists_rep
      exact ⟨v, rfl⟩
    · exact hs.1 p hp (SimpleGraph.ConnectedComponent.exact (β.injective h))
  · intro β _ β' _ h
    refine Equiv.ext fun c => ?_
    obtain ⟨v, rfl⟩ := c.exists_rep
    exact congrFun h v
  · intro a ha
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha
    obtain ⟨hsurj, hc, hT, -⟩ := ha
    have hs' : Function.Surjective (liftC G A a hc) := fun y => by
      obtain ⟨v, hv⟩ := hsurj y
      exact ⟨_, (liftC_mk G A a hc v).trans hv⟩
    have hb : Function.Bijective (liftC G A a hc) := by
      refine ⟨?_, hs'⟩
      exact (Fintype.bijective_iff_surjective_and_card _).2 ⟨hs', by rw [hC, Fintype.card_fin]⟩ |>.1
    refine ⟨Equiv.ofBijective _ hb, ?_, ?_⟩
    · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      exact (pairwise_iff_strictMono _ T).1 hT
    · funext v; rfl

end labels

/-! ## `N_A(q)` is a polynomial in `q` -/

section poly

variable {n : ℕ} (G : Multigraph n) (D : List (Fin n × Fin n)) (T : List (Fin n))

open Classical in
/-- The constraints on the labels alone (for lem:surjections). -/
noncomputable def csA (A : Finset (Fin G.m)) : List (OrderConstraint n ℚ) :=
  (List.finRange G.m).map (fun e : Fin G.m => ocOfLt {(G.edges.get e).1, (G.edges.get e).2} fun lt =>
      if e ∈ A then (if eqOn lt (G.edges.get e).1 (G.edges.get e).2 then 1 else 0) else 1) ++
    (chainC T).map Proofs.OrderCsp.cmpCons ++ D.map fun p => pairC p.1 p.2

lemma prod_list_ite {α : Type} (l : List α) (P : α → Prop) [DecidablePred P] :
    (l.map fun x => if P x then (1 : ℚ) else 0).prod = if ∀ x ∈ l, P x then 1 else 0 :=
  Proofs.OrderCsp.prod_ite l P

open Classical in
lemma prod_csA {q : ℕ} (A : Finset (Fin G.m)) (a : Fin n → Fin q) :
    ((csA G D T A).map fun c => c.f fun x => ((a x : ℕ) : ℤ)).prod =
      if Good G D T A a then 1 else 0 := by
  set V : Fin n → ℤ := fun x => ((a x : ℕ) : ℤ)
  have h1 : ((List.finRange G.m).map (fun e : Fin G.m => ocOfLt (R := ℚ) {(G.edges.get e).1, (G.edges.get e).2}
      fun lt => if e ∈ A then (if eqOn lt (G.edges.get e).1 (G.edges.get e).2 then 1 else 0)
        else 1)).map (fun c => c.f fun x => V x) =
      (List.finRange G.m).map fun e : Fin G.m => if e ∈ A → a (G.edges.get e).1 = a (G.edges.get e).2
        then (1 : ℚ) else 0 := by
    rw [List.map_map]
    refine List.map_congr_left fun e _ => ?_
    simp only [Function.comp_apply]
    rw [OrderEnc.ocOfLt_f, SuccProof.eqOn_val _ _ (by simp) (by simp)]
    by_cases he : e ∈ A <;> simp [he, V, Fin.val_inj]
  have h2 : ((chainC T).map (Proofs.OrderCsp.cmpCons (R := ℚ))).map (fun c => c.f fun x => V x) =
      (chainC T).map fun c => if c.holds V then (1 : ℚ) else 0 := by
    rw [List.map_map]
    exact List.map_congr_left fun c _ => Proofs.OrderCsp.cmpCons_f c V
  have h3 : (D.map fun p => pairC (R := ℚ) p.1 p.2).map (fun c => c.f fun x => V x) =
      D.map fun p => if a p.1 ≠ a p.2 then (1 : ℚ) else 0 := by
    rw [List.map_map]
    refine List.map_congr_left fun p _ => ?_
    simp only [Function.comp_apply, pairC]
    rw [OrderEnc.ocOfLt_f, SuccProof.eqOn_val _ _ (by simp) (by simp)]
    by_cases hp : a p.1 = a p.2 <;> simp [hp, V, Fin.val_inj]
  unfold csA
  rw [List.map_append, List.map_append, List.prod_append, List.prod_append, h1, h2, h3,
    prod_list_ite, prod_list_ite, prod_list_ite]
  have iff1 : (∀ x ∈ List.finRange G.m, x ∈ A → a (G.edges.get x).1 = a (G.edges.get x).2) ↔
      Compat G A a := by simp [Compat]
  have iff2 : (∀ x ∈ chainC T, x.holds V) ↔ T.Pairwise fun u v => a u < a v := by
    rw [chain_iff]; simp [V]
  simp only [iff1, iff2, Good]
  by_cases c1 : Compat G A a <;> by_cases c2 : T.Pairwise (fun u v => a u < a v) <;>
    by_cases c3 : ∀ p ∈ D, a p.1 ≠ a p.2 <;> simp [c1, c2]

open Classical in
lemma boxZ_csA (A : Finset (Fin G.m)) (q : ℕ) : boxZ (csA G D T A) q = (NA G D T A q : ℚ) := by
  unfold boxZ NA
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [prod_csA]; split_ifs <;> simp

open Classical in
lemma surjZ_csA (A : Finset (Fin G.m)) (j : ℕ) : surjZ (csA G D T A) j = (SA G D T A j : ℚ) := by
  unfold surjZ SA
  rw [Finset.card_filter, Nat.cast_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [prod_csA]; by_cases h1 : Function.Surjective a <;> by_cases h2 : Good G D T A a <;> simp [h1, h2]

lemma k_zero (h : n = 0) (A : Finset (Fin G.m)) : G.k A = 0 := by
  have := Proofs.Dense.MG.k_univ_le G A
  have := Batch2.TutteProof.k_le G A
  omega

open Classical in
lemma poly_NA (A : Finset (Fin G.m)) : ∃ P : ℚ[X], P.natDegree ≤ n ∧
    (∀ q : ℕ, 1 ≤ q → (NA G D T A q : ℚ) = P.eval (q : ℚ)) ∧
    P.coeff (G.k A) = if Sep G D T A then 1 / (T.length.factorial : ℚ) else 0 := by
  classical
  by_cases hs : Sep G D T A
  swap
  · refine ⟨0, by simp, fun q _ => ?_, by simp [hs]⟩
    unfold NA
    rw [Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun a _ => not_good_of_not_sep G D T A hs a)]
    simp
  rw [if_pos hs]
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have hT : T = [] := by cases T with | nil => rfl | cons t _ => exact t.elim0
    have hD : D = [] := by cases D with | nil => rfl | cons p _ => exact p.1.elim0
    subst hT hD
    refine ⟨1, by simp, fun q _ => ?_, ?_⟩
    · unfold NA
      rw [Finset.card_eq_one.2 ⟨fun x => x.elim0, ?_⟩]
      · simp
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine ⟨fun _ => funext fun x => x.elim0, fun _ => ⟨fun e _ => (G.edges.get e).1.elim0, by simp,
        by simp⟩⟩
    · rw [k_zero G rfl A]; simp
  · obtain ⟨hbox, -⟩ := lemSurjections ℚ n hn (csA G D T A)
    let P : ℚ[X] := ∑ j ∈ Finset.range (n + 1),
      C ((SA G D T A j : ℚ) / (j.factorial : ℚ)) * descPochhammer ℚ j
    have hk := Batch2.TutteProof.k_le G A
    refine ⟨P, ?_, fun q _ => ?_, ?_⟩
    · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
      refine (natDegree_C_mul_le _ _).trans ?_
      rw [descPochhammer_natDegree]
      exact Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    · rw [← boxZ_csA, hbox q, Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [eval_mul, eval_C, descPochhammer_eval_eq_descFactorial, surjZ_csA,
        Nat.descFactorial_eq_factorial_mul_choose]
      have : (j.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos j).ne'
      push_cast
      field_simp
    · rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single (G.k A)]
      · rw [coeff_C_mul]
        have hm := monic_descPochhammer ℚ (G.k A)
        have hc : (descPochhammer ℚ (G.k A)).coeff (G.k A) = 1 := by
          have := hm.leadingCoeff
          rwa [Polynomial.leadingCoeff, descPochhammer_natDegree] at this
        rw [hc, mul_one]
        have h1 := SA_top G D T A hs
        have hf : (T.length.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
        have hf2 : ((G.k A).factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
        rw [div_eq_div_iff hf2 hf, one_mul]
        exact_mod_cast h1
      · intro j _ hj
        rcases lt_or_gt_of_ne hj with h | h
        · rw [coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt
            (by rw [descPochhammer_natDegree]; exact h), mul_zero]
        · rw [SA_zero G D T A j h]; simp
      · intro h; exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le hk)) h

/-- Interpolation in `q` with the coefficients `ν`. -/
lemma interp_poly (P : ℚ[X]) (N c : ℕ) (hP : P.natDegree ≤ N) :
    ∑ q ∈ Finset.Icc 1 (N + 1), nu N c q * P.eval (q : ℚ) = P.coeff c := by
  have e : ∀ q : ℕ, P.eval (q : ℚ) = ∑ i ∈ Finset.range (N + 1), P.coeff i * (q : ℚ) ^ i :=
    fun q => eval_eq_sum_range' (Nat.lt_succ_of_le hP) _
  simp_rw [e]
  have hi := Batch3.ConnCommon.interp1 (Finset.range (N + 1)) P.coeff id N c
    (fun x hx => Nat.lt_succ_iff.1 (Finset.mem_range.1 hx))
  simp only [id] at hi
  rw [hi]
  simp only [Finset.sum_ite_eq', Finset.mem_range]
  split_ifs with h
  · rfl
  · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm

end poly

/-! ## The partition function of `𝓘_{q,y,w}` -/

section inst

variable (X : MGraph) (D : List (Fin X.n × Fin X.n)) (T : List (Fin X.n))

lemma idx (i : Fin (2 * X.n + X.G.m + 1)) :
    (∃ v, i = X.ma v) ∨ (∃ v, i = X.mσ v) ∨ (∃ e, i = X.mx e) ∨ i = X.mbot := by
  have hi := i.isLt
  by_cases h1 : (i : ℕ) < X.n
  · exact Or.inl ⟨⟨i, h1⟩, Fin.ext rfl⟩
  by_cases h2 : (i : ℕ) < 2 * X.n
  · exact Or.inr (Or.inl ⟨⟨i - X.n, by omega⟩, Fin.ext (by simp [MGraph.mσ]; omega)⟩)
  by_cases h3 : (i : ℕ) < 2 * X.n + X.G.m
  · exact Or.inr (Or.inr (Or.inl ⟨⟨i - 2 * X.n, by omega⟩, Fin.ext (by simp [MGraph.mx]; omega)⟩))
  · exact Or.inr (Or.inr (Or.inr (Fin.ext (by simp [MGraph.mbot]; omega))))

variable {q y w : ℕ}

lemma lo_ma (v : Fin X.n) : (X.inst D T q y w).lo (X.ma v) = if q = 0 then 1 else 0 := by
  simp [MGraph.inst, MGraph.ma]
lemma hi_ma (v : Fin X.n) : (X.inst D T q y w).hi (X.ma v) = q - 1 := by
  simp [MGraph.inst, MGraph.ma]
lemma lo_ms (v : Fin X.n) : (X.inst D T q y w).lo (X.mσ v) = 1 := by
  have := v.isLt
  simp only [MGraph.inst, MGraph.mσ]; split_ifs <;> omega
lemma hi_ms (v : Fin X.n) : (X.inst D T q y w).hi (X.mσ v) = y := by
  have := v.isLt
  simp only [MGraph.inst, MGraph.mσ]; split_ifs <;> omega
lemma lo_mx (e : Fin X.G.m) : (X.inst D T q y w).lo (X.mx e) = 0 := by
  have := e.isLt
  simp only [MGraph.inst, MGraph.mx]; split_ifs <;> omega
lemma hi_mx (e : Fin X.G.m) : (X.inst D T q y w).hi (X.mx e) = 1 := by
  have := e.isLt
  simp only [MGraph.inst, MGraph.mx]; split_ifs <;> omega
lemma lo_mbot : (X.inst D T q y w).lo X.mbot = 0 := by
  simp only [MGraph.inst, MGraph.mbot]; split_ifs <;> omega
lemma hi_mbot : (X.inst D T q y w).hi X.mbot = 0 := by
  simp only [MGraph.inst, MGraph.mbot]; split_ifs <;> omega

open Classical in
/-- The assignment of `𝓘_{q,y,w}` given by labels, colours and the set `F = {e : x_e = 0}`. -/
noncomputable def emb (a : Fin X.n → Fin q) (σ : Fin X.n → Fin y) (F : Finset (Fin X.G.m)) :
    Fin (2 * X.n + X.G.m + 1) → ℤ := fun i =>
  if h : (i : ℕ) < X.n then ((a ⟨i, h⟩ : ℕ) : ℤ)
  else if h2 : (i : ℕ) < 2 * X.n then ((σ ⟨i - X.n, by omega⟩ : ℕ) : ℤ) + 1
  else if h3 : (i : ℕ) < 2 * X.n + X.G.m then (if (⟨i - 2 * X.n, by omega⟩ : Fin X.G.m) ∈ F then 0 else 1)
  else 0

variable (a : Fin X.n → Fin q) (σ : Fin X.n → Fin y) (F : Finset (Fin X.G.m))

lemma emb_ma (v : Fin X.n) : emb X a σ F (X.ma v) = ((a v : ℕ) : ℤ) := by
  simp [emb, MGraph.ma]
lemma emb_ms (v : Fin X.n) : emb X a σ F (X.mσ v) = ((σ v : ℕ) : ℤ) + 1 := by
  have h1 : ¬ ((X.mσ v : ℕ) < X.n) := by simp [MGraph.mσ]
  have h2 : (X.mσ v : ℕ) < 2 * X.n := by simp [MGraph.mσ]; omega
  simp only [emb, h1, h2, dif_neg, dif_pos, not_false_eq_true]
  congr 3; ext; simp [MGraph.mσ]
open Classical in
lemma emb_mx (e : Fin X.G.m) : emb X a σ F (X.mx e) = if e ∈ F then 0 else 1 := by
  have h1 : ¬ ((X.mx e : ℕ) < X.n) := by simp [MGraph.mx]; omega
  have h2 : ¬ ((X.mx e : ℕ) < 2 * X.n) := by simp [MGraph.mx]
  have h3 : (X.mx e : ℕ) < 2 * X.n + X.G.m := by simp [MGraph.mx]
  simp only [emb, h1, h2, h3, dif_neg, dif_pos, not_false_eq_true]
  have : (⟨(X.mx e : ℕ) - 2 * X.n, by omega⟩ : Fin X.G.m) = e := by ext; simp [MGraph.mx]
  rw [this]
lemma emb_mbot : emb X a σ F X.mbot = 0 := by
  have h1 : ¬ ((X.mbot : ℕ) < X.n) := by simp [MGraph.mbot]; omega
  have h2 : ¬ ((X.mbot : ℕ) < 2 * X.n) := by simp [MGraph.mbot]
  have h3 : ¬ ((X.mbot : ℕ) < 2 * X.n + X.G.m) := by simp [MGraph.mbot]
  simp only [emb, h1, h2, h3, dif_neg, not_false_eq_true]

end inst

section weight

variable (X : MGraph) (D : List (Fin X.n × Fin X.n)) (T : List (Fin X.n)) {q y w : ℕ}
  (a : Fin X.n → Fin q) (σ : Fin X.n → Fin y) (F : Finset (Fin X.G.m))

lemma prod_ite_R {α : Type} (l : List α) (P : α → Prop) [DecidablePred P] :
    (l.map fun x => if P x then (1 : ℚ[X]) else 0).prod = if ∀ x ∈ l, P x then 1 else 0 :=
  Proofs.OrderCsp.prod_ite l P

lemma edge_val (e : Fin X.G.m) :
    ((ocOfLt {X.ma (X.G.edges.get e).1, X.ma (X.G.edges.get e).2, X.mσ (X.G.edges.get e).1,
        X.mσ (X.G.edges.get e).2, X.mx e, X.mbot} fun lt =>
          if lt X.mbot (X.mx e) then
            (if eqOn lt (X.ma (X.G.edges.get e).1) (X.ma (X.G.edges.get e).2) &&
              eqOn lt (X.mσ (X.G.edges.get e).1) (X.mσ (X.G.edges.get e).2) then 1 else 0)
          else Polynomial.C (w : ℚ) * zpow (X.κ e)).f fun x => emb X a σ F x.1) =
      if e ∈ F then Polynomial.C (w : ℚ) * Polynomial.X ^ (X.κ e)
      else if a (X.G.edges.get e).1 = a (X.G.edges.get e).2 ∧
        σ (X.G.edges.get e).1 = σ (X.G.edges.get e).2 then 1 else 0 := by
  rw [OrderEnc.ocOfLt_f, SuccProof.lt_val _ _ (by simp) (by simp),
    SuccProof.eqOn_val _ _ (by simp) (by simp), SuccProof.eqOn_val _ _ (by simp) (by simp)]
  rw [emb_mbot, emb_mx, emb_ma, emb_ma, emb_ms, emb_ms]
  by_cases he : e ∈ F
  · simp [he, zpow]
  · simp [he, Fin.val_inj]

lemma weight_emb :
    (X.inst D T q y w).weight (emb X a σ F) =
      Polynomial.C ((w : ℚ) ^ F.card) * Polynomial.X ^ (costOf X.κ F) *
        ((if Good X.G D T Fᶜ a then 1 else 0) * (if Compat X.G Fᶜ σ then 1 else 0)) := by
  unfold OrderInst.weight
  have hc : ∀ V : Fin (X.inst D T q y w).n0 → ℤ, V = emb X a σ F →
      ((X.inst D T q y w).cmp.map fun c => if c.holds V then (1 : ℚ[X]) else 0).prod =
      if T.Pairwise (fun u v => a u < a v) then 1 else 0 := by
    intro V hV
    rw [prod_ite_R]
    refine if_congr ?_ rfl rfl
    subst hV
    show (∀ c ∈ chainC (T.map X.ma), c.holds (emb X a σ F)) ↔ _
    rw [chain_iff, List.pairwise_map]
    simp only [emb_ma, Nat.cast_lt, Fin.val_fin_lt]
  have hf : ((X.inst D T q y w).further.map fun c => c.f fun x => emb X a σ F x.1).prod =
      (∏ e, if e ∈ F then Polynomial.C (w : ℚ) * Polynomial.X ^ (X.κ e)
        else if a (X.G.edges.get e).1 = a (X.G.edges.get e).2 ∧
          σ (X.G.edges.get e).1 = σ (X.G.edges.get e).2 then 1 else 0) *
      (D.map fun p => if a p.1 ≠ a p.2 then (1 : ℚ[X]) else 0).prod := by
    show (((List.finRange X.G.m).map (fun e : Fin X.G.m =>
        let u := (X.G.edges.get e).1
        let v := (X.G.edges.get e).2
        ocOfLt {X.ma u, X.ma v, X.mσ u, X.mσ v, X.mx e, X.mbot} fun lt =>
          if lt X.mbot (X.mx e) then
            (if eqOn lt (X.ma u) (X.ma v) && eqOn lt (X.mσ u) (X.mσ v) then 1 else 0)
          else Polynomial.C (w : ℚ) * zpow (X.κ e)) ++
      D.map fun p : Fin X.n × Fin X.n => pairC (R := ℚ[X]) (X.ma p.1) (X.ma p.2)).map
        fun c : OrderConstraint (2 * X.n + X.G.m + 1) ℚ[X] => c.f fun x => emb X a σ F x.1).prod = _
    rw [List.map_append, List.prod_append, List.map_map, List.map_map]
    congr 1
    · rw [Fin.prod_univ_def]
      congr 1
      exact List.map_congr_left fun e _ => edge_val X a σ F e
    · congr 1
      refine List.map_congr_left fun p _ => ?_
      simp only [Function.comp_apply, pairC]
      rw [OrderEnc.ocOfLt_f, SuccProof.eqOn_val _ _ (by simp) (by simp), emb_ma, emb_ma]
      by_cases hp : a p.1 = a p.2 <;> simp [hp, Fin.val_inj]
  rw [hc _ rfl, hf, prod_ite_R, Finset.prod_ite, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum,
    Finset.prod_boole]
  have hF : Finset.univ.filter (· ∈ F) = F := by ext; simp
  rw [hF]
  have hP2 : (∀ e ∈ Finset.univ.filter (· ∉ F), a (X.G.edges.get e).1 = a (X.G.edges.get e).2 ∧
      σ (X.G.edges.get e).1 = σ (X.G.edges.get e).2) ↔ Compat X.G Fᶜ a ∧ Compat X.G Fᶜ σ := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Compat, Finset.mem_compl]
    exact ⟨fun h => ⟨fun e he => (h e he).1, fun e he => (h e he).2⟩,
      fun h e he => ⟨h.1 e he, h.2 e he⟩⟩
  unfold costOf
  by_cases hall : (T.Pairwise fun u v => a u < a v) ∧
      (∀ e ∈ Finset.univ.filter (· ∉ F), a (X.G.edges.get e).1 = a (X.G.edges.get e).2 ∧
        σ (X.G.edges.get e).1 = σ (X.G.edges.get e).2) ∧ ∀ p ∈ D, a p.1 ≠ a p.2
  · obtain ⟨h1, h2, h3⟩ := hall
    rw [if_pos h1, if_pos h2, if_pos h3, if_pos ⟨(hP2.1 h2).1, h1, h3⟩, if_pos (hP2.1 h2).2]
    simp
  · have hr : (if Good X.G D T Fᶜ a then (1 : ℚ[X]) else 0) *
        (if Compat X.G Fᶜ σ then 1 else 0) = 0 := by
      by_cases hg : Good X.G D T Fᶜ a
      · by_cases hs : Compat X.G Fᶜ σ
        · exact absurd ⟨hg.2.1, hP2.2 ⟨hg.1, hs⟩, hg.2.2⟩ hall
        · rw [if_neg hs, mul_zero]
      · rw [if_neg hg, zero_mul]
    rw [hr, mul_zero]
    by_cases h1 : T.Pairwise fun u v => a u < a v
    · by_cases h2 : ∀ e ∈ Finset.univ.filter (· ∉ F), a (X.G.edges.get e).1 = a (X.G.edges.get e).2 ∧
          σ (X.G.edges.get e).1 = σ (X.G.edges.get e).2
      · have h3 : ¬ ∀ p ∈ D, a p.1 ≠ a p.2 := fun h3 => hall ⟨h1, h2, h3⟩
        rw [if_neg h3]; simp
      · rw [if_neg h2]; simp
    · rw [if_neg h1]; simp

end weight

section Zsum

variable (X : MGraph) (D : List (Fin X.n × Fin X.n)) (T : List (Fin X.n)) {q y w : ℕ}

lemma mem_assign (v : Fin (X.inst D T q y w).n0 → ℤ) :
    v ∈ (X.inst D T q y w).assignments ↔
      ∀ x, ((X.inst D T q y w).lo x : ℤ) ≤ v x ∧ v x ≤ (X.inst D T q y w).hi x := by
  simp [OrderInst.assignments, Fintype.mem_piFinset, Finset.mem_Icc]

open Classical in
lemma Z_eq_sum (hq : 1 ≤ q) :
    (X.inst D T q y w).Z = ∑ p : (Fin X.n → Fin q) × (Fin X.n → Fin y) × Finset (Fin X.G.m),
      (X.inst D T q y w).weight (emb X p.1 p.2.1 p.2.2) := by
  have hq0 : q ≠ 0 := by omega
  unfold OrderInst.Z
  refine Finset.sum_bij' (fun v hv => (fun u => ⟨(v (X.ma u)).toNat, by
      have := ((mem_assign X D T v).1 hv) (X.ma u)
      rw [lo_ma, hi_ma, if_neg hq0] at this; omega⟩,
    fun u => ⟨(v (X.mσ u)).toNat - 1, by
      have := ((mem_assign X D T v).1 hv) (X.mσ u)
      rw [lo_ms, hi_ms] at this; omega⟩,
    Finset.univ.filter fun e => v (X.mx e) = 0))
    (fun p _ => emb X p.1 p.2.1 p.2.2) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_ ?_
  · rintro ⟨a, σ, F⟩ -
    refine (mem_assign X D T (emb X a σ F)).2 fun x => ?_
    rcases idx X x with ⟨u, rfl⟩ | ⟨u, rfl⟩ | ⟨e, rfl⟩ | rfl
    · rw [lo_ma, hi_ma, if_neg hq0, emb_ma]; have := (a u).isLt; omega
    · rw [lo_ms, hi_ms, emb_ms]; have := (σ u).isLt; omega
    · rw [lo_mx, hi_mx, emb_mx]; split_ifs <;> omega
    · rw [lo_mbot, hi_mbot, emb_mbot]; omega
  · intro v hv
    funext x
    have hx := (mem_assign X D T v).1 hv
    rcases idx X x with ⟨u, rfl⟩ | ⟨u, rfl⟩ | ⟨e, rfl⟩ | rfl
    · have := hx (X.ma u); rw [lo_ma, hi_ma, if_neg hq0] at this
      rw [emb_ma]; simp only; omega
    · have := hx (X.mσ u); rw [lo_ms, hi_ms] at this
      rw [emb_ms]; simp only; omega
    · have := hx (X.mx e); rw [lo_mx, hi_mx] at this
      rw [emb_mx]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs <;> omega
    · have := hx X.mbot; rw [lo_mbot, hi_mbot] at this
      rw [emb_mbot]; omega
  · rintro ⟨a, σ, F⟩ -
    simp only [Prod.mk.injEq]
    refine ⟨funext fun u => Fin.ext ?_, funext fun u => Fin.ext ?_, ?_⟩
    · simp [emb_ma]
    · simp [emb_ms]
    · ext e; rw [Finset.mem_filter, emb_mx]; split_ifs with h <;> simp [h]
  · intro v hv
    congr 1
    funext x
    have hx := (mem_assign X D T v).1 hv
    rcases idx X x with ⟨u, rfl⟩ | ⟨u, rfl⟩ | ⟨e, rfl⟩ | rfl
    · have := hx (X.ma u); rw [lo_ma, hi_ma, if_neg hq0] at this
      rw [emb_ma]; simp only; omega
    · have := hx (X.mσ u); rw [lo_ms, hi_ms] at this
      rw [emb_ms]; simp only; omega
    · have := hx (X.mx e); rw [lo_mx, hi_mx] at this
      rw [emb_mx]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs <;> omega
    · have := hx X.mbot; rw [lo_mbot, hi_mbot] at this
      rw [emb_mbot]; omega

lemma coeff_Z (hq : 1 ≤ q) (h : ℕ) :
    (X.inst D T q y w).Z.coeff h = ∑ F : Finset (Fin X.G.m),
      if costOf X.κ F = h then
        (w : ℚ) ^ F.card * (NA X.G D T Fᶜ q : ℚ) * (y : ℚ) ^ (X.G.k Fᶜ) else 0 := by
  classical
  rw [Z_eq_sum X D T hq, Polynomial.finsetSum_coeff]
  have e1 : ∀ p : (Fin X.n → Fin q) × (Fin X.n → Fin y) × Finset (Fin X.G.m),
      ((X.inst D T q y w).weight (emb X p.1 p.2.1 p.2.2)).coeff h =
        if costOf X.κ p.2.2 = h then (w : ℚ) ^ p.2.2.card *
          ((if Good X.G D T p.2.2ᶜ p.1 then 1 else 0) * (if Compat X.G p.2.2ᶜ p.2.1 then 1 else 0))
        else 0 := by
    rintro ⟨a, σ, F⟩
    rw [weight_emb]
    have : Polynomial.C ((w : ℚ) ^ F.card) * Polynomial.X ^ (costOf X.κ F) *
        ((if Good X.G D T Fᶜ a then (1 : ℚ[X]) else 0) * (if Compat X.G Fᶜ σ then 1 else 0)) =
        Polynomial.C ((w : ℚ) ^ F.card *
          ((if Good X.G D T Fᶜ a then 1 else 0) * (if Compat X.G Fᶜ σ then 1 else 0))) *
          Polynomial.X ^ (costOf X.κ F) := by
      split_ifs <;> simp [mul_comm]
    rw [this, Polynomial.coeff_C_mul_X_pow]
    simp only [eq_comm]
  simp_rw [e1]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm (s := (Finset.univ : Finset (Fin X.n → Fin y)))
    (t := (Finset.univ : Finset (Finset (Fin X.G.m))))]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun F _ => ?_
  by_cases hc : costOf X.κ F = h
  · simp only [hc, if_true]
    simp_rw [← Finset.mul_sum]
    rw [mul_assoc]
    congr 1
    refine (show _ = (∑ a : Fin X.n → Fin q, if Good X.G D T Fᶜ a then (1 : ℚ) else 0) *
      ∑ σ : Fin X.n → Fin y, if Compat X.G Fᶜ σ then (1 : ℚ) else 0 from by
        rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]).trans ?_
    congr 1
    · rw [Finset.sum_boole]
      unfold NA
      congr 2
    · rw [Finset.sum_boole]
      have := Proofs.Dense.MG.card_const_colourings X.G Fᶜ y
      rw [← Nat.cast_pow, ← this]
      unfold Compat
      congr 2
  · simp [hc]

end Zsum

/-! ## The identity -/

lemma sum_swap4 {α β γ δ : Type} (s : Finset α) (t : Finset β) (u : Finset γ) (r : Finset δ)
    (f : α → β → γ → δ → ℚ) :
    ∑ a ∈ s, ∑ b ∈ t, ∑ c ∈ u, ∑ d ∈ r, f a b c d = ∑ d ∈ r, ∑ a ∈ s, ∑ b ∈ t, ∑ c ∈ u, f a b c d := by
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_comm (s := u) (t := r)]
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm (s := t) (t := r)]
  rw [Finset.sum_comm]

lemma prod3 {α β γ : Type} (s : Finset α) (t : Finset β) (u : Finset γ) (A : α → ℚ) (B : β → ℚ)
    (C : γ → ℚ) :
    ∑ a ∈ s, ∑ b ∈ t, ∑ c ∈ u, A a * B b * C c = (∑ a ∈ s, A a) * (∑ b ∈ t, B b) * ∑ c ∈ u, C c := by
  simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_comm

theorem identity (X : MGraph) (D : List (Fin X.n × Fin X.n)) (T : List (Fin X.n)) (s h c' : ℕ) :
    (X.count D T s h c' : ℚ) =
      (T.length.factorial : ℚ) *
        ∑ q ∈ Finset.Icc 1 (X.n + 1), ∑ y ∈ Finset.Icc 1 (X.n + 1), ∑ w ∈ Finset.Icc 1 (X.G.m + 1),
          nu X.n c' q * nu X.n c' y * nu X.G.m s w * (X.inst D T q y w).Z.coeff h := by
  classical
  choose P hPdeg hPeval hPcoeff using fun A => poly_NA X.G D T A
  have step1 : ∀ q ∈ Finset.Icc 1 (X.n + 1), ∀ y w : ℕ,
      nu X.n c' q * nu X.n c' y * nu X.G.m s w * (X.inst D T q y w).Z.coeff h =
        ∑ F : Finset (Fin X.G.m), (if costOf X.κ F = h then
          (nu X.n c' q * (P Fᶜ).eval (q : ℚ)) * (nu X.n c' y * (y : ℚ) ^ (X.G.k Fᶜ)) *
            (nu X.G.m s w * (w : ℚ) ^ F.card) else 0) := by
    intro q hq y w
    have hq1 : 1 ≤ q := (Finset.mem_Icc.1 hq).1
    rw [coeff_Z X D T hq1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun F _ => ?_
    rw [hPeval _ q hq1]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun q hq => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun w _ => step1 q hq y w]
  rw [sum_swap4]
  have step2 : ∀ F : Finset (Fin X.G.m),
      ∑ q ∈ Finset.Icc 1 (X.n + 1), ∑ y ∈ Finset.Icc 1 (X.n + 1), ∑ w ∈ Finset.Icc 1 (X.G.m + 1),
        (if costOf X.κ F = h then
          (nu X.n c' q * (P Fᶜ).eval (q : ℚ)) * (nu X.n c' y * (y : ℚ) ^ (X.G.k Fᶜ)) *
            (nu X.G.m s w * (w : ℚ) ^ F.card) else 0) =
        if costOf X.κ F = h then
          (P Fᶜ).coeff c' * (if c' = X.G.k Fᶜ then 1 else 0) * (if s = F.card then 1 else 0)
        else 0 := by
    intro F
    by_cases hc : costOf X.κ F = h
    · simp only [hc, if_true]
      rw [prod3, interp_poly _ _ _ (hPdeg _),
        Batch3.ConnCommon.nu_pow X.n c' (X.G.k Fᶜ) (Batch2.TutteProof.k_le X.G _),
        Batch3.ConnCommon.nu_pow X.G.m s F.card ((Finset.card_le_univ F).trans (Fintype.card_fin _).le)]
    · simp [hc]
  rw [Finset.sum_congr rfl fun F _ => step2 F]
  unfold MGraph.count
  rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun F _ => ?_
  have hf : (T.length.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  by_cases hc : costOf X.κ F = h
  · by_cases hk : c' = X.G.k Fᶜ
    · by_cases hs : s = F.card
      · subst hk hs
        clear step1 step2 hPdeg hPeval
        rw [hPcoeff]
        have hiff : (F.card = F.card ∧ costOf X.κ F = h ∧ X.G.k Fᶜ = X.G.k Fᶜ ∧
            (∀ p ∈ D, ¬ X.Joined F p.1 p.2) ∧ T.Pairwise fun t t' => ¬ X.Joined F t t') ↔
            Sep X.G D T Fᶜ := by
          unfold Sep MGraph.Joined; tauto
        by_cases hS : Sep X.G D T Fᶜ
        · rw [if_pos hS, if_pos (hiff.2 hS), if_pos hc, if_pos rfl, if_pos rfl]
          field_simp
          simp
        · rw [if_neg hS, if_neg (mt hiff.1 hS)]
          simp
      · simp [hc, hk, hs, Ne.symm hs]
    · simp [hc, hk, Ne.symm hk]
  · simp [hc]

/-! ## Side conditions -/

section side

lemma polyBits_CX (w k : ℕ) (hw : 1 ≤ w) :
    polyBits (Polynomial.C (w : ℚ) * Polynomial.X ^ k) ≤ 2 * k + w + 2 := by
  have hw0 : (w : ℚ) ≠ 0 := by exact_mod_cast (show w ≠ 0 by omega)
  unfold polyBits
  rw [natDegree_C_mul_X_pow k _ hw0, Finset.sum_range_succ]
  have h1 : ∀ i ∈ Finset.range k, ratBits ((Polynomial.C (w : ℚ) * Polynomial.X ^ k).coeff i) = 2 := by
    intro i hi
    rw [coeff_C_mul_X_pow, if_neg (by have := Finset.mem_range.1 hi; omega), OrderEnc.ratBits_zero]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, smul_eq_mul, coeff_C_mul_X_pow,
    if_pos rfl]
  have : ratBits (w : ℚ) ≤ w + 2 := by
    simp only [ratBits, intBits, Rat.num_natCast, Rat.den_natCast, Int.natAbs_natCast, Nat.size_one]
    have := OrderEnc.size_le_self w
    omega
  omega

variable (X : MGraph) (D : List (Fin X.n × Fin X.n)) (T : List (Fin X.n)) {q y w : ℕ}

lemma mem_further (c : OrderConstraint (2 * X.n + X.G.m + 1) ℚ[X])
    (hc : c ∈ (X.inst D T q y w).further) :
    (∃ e : Fin X.G.m, c = ocOfLt {X.ma (X.G.edges.get e).1, X.ma (X.G.edges.get e).2,
        X.mσ (X.G.edges.get e).1, X.mσ (X.G.edges.get e).2, X.mx e, X.mbot} fun lt =>
          if lt X.mbot (X.mx e) then
            (if eqOn lt (X.ma (X.G.edges.get e).1) (X.ma (X.G.edges.get e).2) &&
              eqOn lt (X.mσ (X.G.edges.get e).1) (X.mσ (X.G.edges.get e).2) then 1 else 0)
          else Polynomial.C (w : ℚ) * zpow (X.κ e)) ∨
      ∃ p ∈ D, c = pairC (X.ma p.1) (X.ma p.2) := by
  rcases List.mem_append.1 hc with h | h
  · obtain ⟨e, -, he⟩ := List.mem_map.1 h
    exact Or.inl ⟨e, he.symm⟩
  · obtain ⟨p, hp, he⟩ := List.mem_map.1 h
    exact Or.inr ⟨p, hp, he.symm⟩

lemma val_cases (c : OrderConstraint (2 * X.n + X.G.m + 1) ℚ[X])
    (hc : c ∈ (X.inst D T q y w).further) (a : ↥c.scope → ℤ) :
    c.f a = 0 ∨ c.f a = 1 ∨ ∃ e : Fin X.G.m, c.f a = Polynomial.C (w : ℚ) * Polynomial.X ^ (X.κ e) := by
  rcases mem_further X D T c hc with ⟨e, rfl⟩ | ⟨p, -, rfl⟩
  · dsimp only [ocOfLt]
    split_ifs
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨e, rfl⟩)
  · simp only [pairC, ocOfLt]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)

lemma scope_le (c : OrderConstraint (2 * X.n + X.G.m + 1) ℚ[X])
    (hc : c ∈ (X.inst D T q y w).further) : c.scope.card ≤ 6 := by
  rcases mem_further X D T c hc with ⟨e, rfl⟩ | ⟨p, -, rfl⟩
  · exact Finset.card_le_six
  · exact (Finset.card_le_two).trans (by norm_num)

lemma hi_le (hq : q ≤ X.n + 1) (hy : y ≤ X.n + 1) (x : Fin (2 * X.n + X.G.m + 1)) :
    (X.inst D T q y w).hi x ≤ 2 * X.n + X.G.m + 1 := by
  rcases idx X x with ⟨u, rfl⟩ | ⟨u, rfl⟩ | ⟨e, rfl⟩ | rfl
  · rw [hi_ma]; omega
  · rw [hi_ms]; omega
  · rw [hi_mx]; omega
  · rw [hi_mbot]; omega

lemma lo_le (hq : 1 ≤ q) (x : Fin (2 * X.n + X.G.m + 1)) : (X.inst D T q y w).lo x ≤ 1 := by
  rcases idx X x with ⟨u, rfl⟩ | ⟨u, rfl⟩ | ⟨e, rfl⟩ | rfl
  · rw [lo_ma]; split_ifs <;> omega
  · rw [lo_ms]
  · rw [lo_mx]; omega
  · rw [lo_mbot]; omega

lemma len_further : (X.inst D T q y w).further.length = X.G.m + D.length := by
  unfold MGraph.inst
  erw [List.length_append, List.length_map, List.length_map, List.length_finRange]

lemma length_chainC {N : ℕ} (us : List (Fin N)) : (chainC us).length = us.length - 1 := by
  simp [chainC, List.length_zip, List.length_tail]

end side

theorem corAllMulticutsR : CorAllMulticutsR := by
  intro C hC
  refine ⟨12 + (C + 3) * 9, fun X D T hκ hD hT => ⟨identity X D T, ?_⟩⟩
  intro q y w hq1 hqn hy1 hyn hw1 hwm
  set N := 2 * X.n + X.G.m + 1 with hN
  have hn0 : (X.inst D T q y w).n0 = N := rfl
  have hNC : N ≤ N ^ C := Nat.le_self_pow (by omega) N
  have hTl : T.length ≤ X.n := by
    have := hT.length_le_card; simpa using this
  have hDl : D.length ≤ X.n * X.n := by
    have := hD.length_le_card; simpa using this
  have hκN : ∀ e, X.κ e ≤ N ^ C := fun e =>
    (hκ e).trans (Nat.pow_le_pow_left (by omega) C)
  refine ⟨⟨fun x => ?_, fun c hc => scope_le X D T c hc⟩, ?_, fun hn => ?_, rfl, ?_, by omega, ?_⟩
  · exact (hi_le X D T hqn hyn x).trans hNC
  · intro c hc a _
    rcases val_cases X D T c hc a with h | h | ⟨e, h⟩ <;> rw [h]
    · simp
    · simp
    · exact (natDegree_C_mul_X_pow_le _ _).trans (hκN e)
  · have hN3 : 3 ≤ N := by omega
    set M := N ^ (C + 2) with hM
    have hNM : N ≤ M := Nat.le_self_pow (by omega) N
    have hN2 : N ^ 2 ≤ M := Nat.pow_le_pow_right (by omega) (by omega)
    have hNCM : 3 * N ^ C ≤ M := by
      rw [hM, pow_add]
      have : 3 ≤ N ^ 2 := by nlinarith
      nlinarith [Nat.one_le_pow C N (by omega)]
    have hsq : X.n * X.n + X.G.m ≤ N ^ 2 := by rw [hN]; nlinarith
    have hb := OrderEnc.encLenBy_le_gen polyBits (X.inst D T q y w) 6 M hNM
      (fun x => (lo_le X D T hq1 x).trans (by omega))
      (fun x => (hi_le X D T hqn hyn x).trans hNM)
      (by show (chainC (T.map X.ma)).length ≤ M; rw [length_chainC, List.length_map]; omega)
      (by
        show (X.inst D T q y w).further.length ≤ M
        rw [len_further]
        omega)
      (fun c hc => ⟨scope_le X D T c hc, fun a _ => by
        rcases val_cases X D T c hc a with h | h | ⟨e, h⟩ <;> rw [h]
        · rw [OrderEnc.polyBits_zero]; omega
        · rw [OrderEnc.polyBits_one]; omega
        · refine (polyBits_CX w (X.κ e) hw1).trans ?_
          have := hκN e
          omega⟩)
    rw [hn0]
    exact hb.trans (OrderEnc.pow_bound N 6 (C + 2) (by omega))
  · show (chainC (T.map X.ma)).length = T.length - 1
    rw [length_chainC, List.length_map]
  · exact len_further X D T

end PaperII.Batch4.AllMulticutsProof

#print axioms PaperII.Batch4.AllMulticutsProof.corAllMulticutsR
