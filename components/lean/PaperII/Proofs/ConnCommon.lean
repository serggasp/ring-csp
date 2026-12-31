/-
Common lemmas for the batch-3 reductions of section `sec:connected-applications` (proofs of
`cor:connected-sets`, `thm:steiner-forest`, `cor:steiner-forest-edges`, `cor:connected-partitions`).

* `kInd_eq_one_iff`: `k(G[U]) = 1` iff `G[U]` is connected.
* `finsetEquiv`: Boolean assignments of `Fin n` are subsets of `Fin n`.
* `nu_pow`, `interp1`: interpolation with the coefficients `ν` (one variable).
* `le_pow_of_le_mul`: `K S^a ≤ S^{a+K}` for `S ≥ 2` (encoding bounds).
* `edgeList` facts.
-/
import PaperII.Proofs.ComponentsCsp
import PaperII.Proofs.SizeCost
import PaperII.Spec.Batch3

namespace PaperII.Batch3.ConnCommon

open PaperII PaperII.Batch1 PaperII.Batch2

lemma kInd_eq_one_iff {V : Type} [Finite V] (G : SimpleGraph V) (U : Set V) :
    kInd G U = 1 ↔ (G.induce U).Connected := by
  unfold kInd
  rw [Nat.card_eq_one_iff_unique, SimpleGraph.connected_iff,
    ← SimpleGraph.subsingleton_connectedComponent_iff]
  constructor
  · rintro ⟨h1, ⟨c⟩⟩
    obtain ⟨v, -⟩ := c.nonempty_supp
    exact ⟨h1, ⟨v⟩⟩
  · rintro ⟨h1, ⟨v⟩⟩
    exact ⟨h1, ⟨(G.induce U).connectedComponentMk v⟩⟩

lemma kInd_le_card {V : Type} [Fintype V] (G : SimpleGraph V) (U : Set V) :
    kInd G U ≤ Fintype.card V := by
  unfold kInd
  calc Nat.card (G.induce U).ConnectedComponent ≤ Nat.card (↥U) :=
        Nat.card_le_card_of_surjective _ (fun c => c.exists_rep)
    _ ≤ Nat.card V := Nat.card_le_card_of_injective _ Subtype.val_injective
    _ = Fintype.card V := Nat.card_eq_fintype_card

/-- Boolean assignments of `Fin n` are the subsets of `Fin n`. -/
def finsetEquiv (n : ℕ) : Finset (Fin n) ≃ (Fin n → Bool) where
  toFun U x := decide (x ∈ U)
  invFun φ := Finset.univ.filter fun x => φ x = true
  left_inv U := by ext; simp
  right_inv φ := by funext x; simp

lemma sum_bool {n : ℕ} {M : Type*} [AddCommMonoid M] (f : (Fin n → Bool) → M) :
    ∑ φ, f φ = ∑ U : Finset (Fin n), f (fun x => decide (x ∈ U)) :=
  ((finsetEquiv n).sum_comp f).symm

lemma filter_decide {n : ℕ} (U : Finset (Fin n)) :
    (Finset.univ.filter fun v : Fin n => decide (v ∈ U) = true) = U := by
  ext; simp

lemma setOf_decide {n : ℕ} (U : Finset (Fin n)) :
    {v : Fin n | decide (v ∈ U) = true} = (U : Set (Fin n)) := by
  ext; simp

/-- `Σ_{j ∈ [D+1]} ν_{i,j} j^e = 1[i = e]` for `e ≤ D` (any `i`). -/
lemma nu_pow (D i e : ℕ) (he : e ≤ D) :
    ∑ j ∈ Finset.Icc 1 (D + 1), nu D i j * (j : ℚ) ^ e = if i = e then 1 else 0 := by
  by_cases hi : i ≤ D
  · exact SizeCostProof.nu_sum D i e hi he
  · have h0 : ∀ j, nu D i j = 0 := fun j => by
      unfold nu; split_ifs with h
      · omega
      · rfl
    simp only [h0, zero_mul, Finset.sum_const_zero]
    split_ifs with h
    · omega
    · rfl

/-- Interpolation in one variable. -/
lemma interp1 {ι : Type*} (s : Finset ι) (c : ι → ℚ) (e : ι → ℕ) (D i : ℕ)
    (he : ∀ x ∈ s, e x ≤ D) :
    ∑ j ∈ Finset.Icc 1 (D + 1), nu D i j * ∑ x ∈ s, c x * (j : ℚ) ^ e x =
      ∑ x ∈ s, if e x = i then c x else 0 := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx => ?_
  have : ∀ j : ℕ, nu D i j * (c x * (j : ℚ) ^ e x) = c x * (nu D i j * (j : ℚ) ^ e x) :=
    fun _ => by ring
  simp_rw [this, ← Finset.mul_sum, nu_pow D i (e x) (he x hx)]
  by_cases h : e x = i
  · simp [h]
  · simp [h, Ne.symm h]

/-- Interpolation in two variables. -/
lemma interp2 {ι : Type*} (s : Finset ι) (c : ι → ℚ) (e d : ι → ℕ) (D i j : ℕ)
    (he : ∀ x ∈ s, e x ≤ D) (hd : ∀ x ∈ s, d x ≤ D) :
    ∑ j2 ∈ Finset.Icc 1 (D + 1), ∑ j3 ∈ Finset.Icc 1 (D + 1),
      nu D i j2 * nu D j j3 * ∑ x ∈ s, c x * ((j2 : ℚ) ^ e x * (j3 : ℚ) ^ d x) =
      ∑ x ∈ s, if e x = i ∧ d x = j then c x else 0 := by
  have h1 : ∀ j2 : ℕ, ∑ j3 ∈ Finset.Icc 1 (D + 1),
      nu D i j2 * nu D j j3 * ∑ x ∈ s, c x * ((j2 : ℚ) ^ e x * (j3 : ℚ) ^ d x) =
      nu D i j2 * ∑ x ∈ s, (if d x = j then c x else 0) * (j2 : ℚ) ^ e x := by
    intro j2
    have : ∀ j3 : ℕ, nu D i j2 * nu D j j3 * ∑ x ∈ s, c x * ((j2 : ℚ) ^ e x * (j3 : ℚ) ^ d x) =
        nu D i j2 * (nu D j j3 * ∑ x ∈ s, (c x * (j2 : ℚ) ^ e x) * (j3 : ℚ) ^ d x) := by
      intro j3; rw [mul_assoc]; congr 2
      exact Finset.sum_congr rfl fun x _ => by ring
    simp_rw [this, ← Finset.mul_sum]
    rw [interp1 s _ d D j hd]
    congr 1
    exact Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
  simp_rw [h1]
  rw [interp1 s _ e D i he]
  exact Finset.sum_congr rfl fun x _ => by
    by_cases h1 : e x = i <;> by_cases h2 : d x = j <;> simp [h1, h2]

lemma le_pow_of_le_mul {x K S a : ℕ} (hS : 2 ≤ S) (hx : x ≤ K * S ^ a) : x ≤ S ^ (a + K) := by
  have hK : K ≤ S ^ K :=
    (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hS K)
  calc x ≤ K * S ^ a := hx
    _ ≤ S ^ K * S ^ a := Nat.mul_le_mul_right _ hK
    _ = S ^ (a + K) := by rw [pow_add, mul_comm]

lemma size_le_self (x : ℕ) : Nat.size x ≤ x := Nat.size_le.2 Nat.lt_two_pow_self

lemma pow_le_pow_of_le {a b : ℕ} (k : ℕ) (h : a ≤ b) : a ^ k ≤ b ^ k := Nat.pow_le_pow_left h k

lemma mem_edgeList {k : ℕ} (G : SimpleGraph (Fin k)) [DecidableRel G.Adj] (e : Fin k × Fin k) :
    e ∈ edgeList G ↔ e.1 < e.2 ∧ G.Adj e.1 e.2 :=
  ComponentsProof.mem_edgeList G e

lemma length_edgeList {k : ℕ} (G : SimpleGraph (Fin k)) [DecidableRel G.Adj] :
    (edgeList G).length = G.edgeSet.ncard :=
  ComponentsProof.length_edgeList G

lemma length_edgeList_le {k : ℕ} (G : SimpleGraph (Fin k)) [DecidableRel G.Adj] :
    (edgeList G).length ≤ k ^ 2 :=
  ComponentsProof.length_edgeList_le G

/-- `∀ e ∈ edgeList G, P e.1 e.2` for a symmetric `P` is `∀ u v, G.Adj u v → P u v`. -/
lemma forall_edgeList {k : ℕ} (G : SimpleGraph (Fin k)) [DecidableRel G.Adj]
    (P : Fin k → Fin k → Prop) (hP : ∀ u v, P u v → P v u) :
    (∀ e ∈ edgeList G, P e.1 e.2) ↔ ∀ u v, G.Adj u v → P u v := by
  constructor
  · intro h u v huv
    rcases lt_trichotomy u v with hl | rfl | hl
    · exact h (u, v) ((mem_edgeList G _).2 ⟨hl, huv⟩)
    · exact (huv.ne rfl).elim
    · exact hP _ _ (h (v, u) ((mem_edgeList G _).2 ⟨hl, huv.symm⟩))
  · intro h e he
    exact h _ _ ((mem_edgeList G e).1 he).2

lemma countP_le_length {α : Type*} (l : List α) (p : α → Bool) : l.countP p ≤ l.length :=
  List.countP_le_length

lemma famLen_le {n : ℕ} (𝓕 : List (Finset (Fin n))) :
    (𝓕.map fun F => F.card * (Nat.size n + 1) + 1).sum ≤ 𝓕.length * (n * (n + 1) + 1) := by
  have h := List.sum_le_length_nsmul (𝓕.map fun F => F.card * (Nat.size n + 1) + 1)
    (n * (n + 1) + 1) (by
      intro x hx
      obtain ⟨F, -, rfl⟩ := List.mem_map.1 hx
      have h1 : F.card ≤ n := (Finset.card_le_univ F).trans (by simp)
      have h2 := size_le_self n
      have := Nat.mul_le_mul h1 (Nat.add_le_add_right h2 1)
      omega)
  simpa using h

/-- **Generic encoding bound** for the data of lem:vertex-encoding: given a polynomial bound on the
constraint tables, at most `S²` clauses, `t, |V| ≤ S` and costs `≤ S^C`, the encoding has length
`≤ S^{a + C + 3 + K + 23}`. -/
lemma encLen_le {t : ℕ} (A : VEData t) (K a C : ℕ) (hS : 2 ≤ A.S)
    (hcons : (A.Dk.D.I.cons.map boolConsLen).sum + (A.Dk.Ck.map boolConsLen).sum ≤ K * A.S ^ a)
    (hcl : A.Dk.D.clauses.length ≤ A.S ^ 2) (ht : t ≤ A.S) (hnV : A.nV ≤ A.S)
    (hκ : ∀ v, A.κ v ≤ A.S ^ C) :
    A.encLen ≤ A.S ^ (a + C + 3 + (K + 23)) := by
  set S := A.S with hSdef
  set E := a + C + 3
  have hS1 : 0 < S := by omega
  have hpow : ∀ k, k ≤ E → S ^ k ≤ S ^ E := fun k hk => Nat.pow_le_pow_right hS1 hk
  have hnX : A.Dk.D.I.nX ≤ S := by
    simp only [hSdef, VEData.S, ComponentRCSPInstance.S]; omega
  have hn : A.Dk.D.n ≤ S := by
    simp only [hSdef, VEData.S, ComponentRCSPInstance.S]; omega
  have hFl : A.F.length ≤ S := by simp only [hSdef, VEData.S]; omega
  have hsz : Nat.size A.Dk.D.I.nX ≤ S := (size_le_self _).trans hnX
  -- the graphs
  have hgr : ∑ i, (A.Dk.D.nv i + A.Dk.D.nv i ^ 2 + A.Dk.D.nv i * (Nat.size A.Dk.D.I.nX + 1))
      ≤ 4 * S ^ 2 := by
    have : ∀ i, A.Dk.D.nv i + A.Dk.D.nv i ^ 2 + A.Dk.D.nv i * (Nat.size A.Dk.D.I.nX + 1) ≤
        A.Dk.D.nv i * (2 * S + 2) := by
      intro i
      have hi : A.Dk.D.nv i ≤ S := by
        refine le_trans ?_ hn
        exact Finset.single_le_sum (f := A.Dk.D.nv) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have : A.Dk.D.nv i ^ 2 ≤ A.Dk.D.nv i * S := by rw [sq]; exact Nat.mul_le_mul_left _ hi
      have : A.Dk.D.nv i * (Nat.size A.Dk.D.I.nX + 1) ≤ A.Dk.D.nv i * (S + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      nlinarith
    calc _ ≤ ∑ i, A.Dk.D.nv i * (2 * S + 2) := Finset.sum_le_sum fun i _ => this i
      _ = A.Dk.D.n * (2 * S + 2) := by rw [← Finset.sum_mul]; rfl
      _ ≤ S * (2 * S + 2) := Nat.mul_le_mul_right _ hn
      _ ≤ 4 * S ^ 2 := by nlinarith
  have hfam := famLen_le A.F
  have hfam' : (A.F.map fun F => F.card * (Nat.size A.nV + 1) + 1).sum ≤ 3 * S ^ 3 := by
    refine hfam.trans ?_
    have : A.F.length * (A.nV * (A.nV + 1) + 1) ≤ S * (S * (S + 1) + 1) :=
      Nat.mul_le_mul hFl (by nlinarith)
    nlinarith
  have hκs : ∑ v, Nat.size (A.κ v) ≤ S * S ^ C := by
    calc ∑ v, Nat.size (A.κ v) ≤ ∑ _v : Fin A.nV, S ^ C :=
          Finset.sum_le_sum fun v _ => (size_le_self _).trans (hκ v)
      _ = A.nV * S ^ C := by simp
      _ ≤ S * S ^ C := Nat.mul_le_mul_right _ hnV
  have hcl' : A.Dk.D.clauses.length * (2 * Nat.size A.Dk.D.I.nX + 4) ≤ 6 * S ^ 3 := by
    have := Nat.mul_le_mul hcl (show 2 * Nat.size A.Dk.D.I.nX + 4 ≤ 6 * S by omega)
    nlinarith
  have hvx : A.nV * (Nat.size A.Dk.D.I.nX + 1) ≤ 2 * S ^ 2 := by
    have := Nat.mul_le_mul hnV (show Nat.size A.Dk.D.I.nX + 1 ≤ 2 * S by omega)
    nlinarith
  have hunf : A.encLen = t + A.Dk.D.I.nX + (A.Dk.D.I.cons.map boolConsLen).sum +
      A.Dk.D.clauses.length * (2 * Nat.size A.Dk.D.I.nX + 4) +
      (∑ i, (A.Dk.D.nv i + A.Dk.D.nv i ^ 2 + A.Dk.D.nv i * (Nat.size A.Dk.D.I.nX + 1))) +
      (A.Dk.Ck.map boolConsLen).sum + A.nV * (Nat.size A.Dk.D.I.nX + 1) + 1 +
      (A.F.map fun F => F.card * (Nat.size A.nV + 1) + 1).sum + ∑ v, Nat.size (A.κ v) := by
    simp only [VEData.encLen, ComponentRCSPInstanceK.encLen, ComponentRCSPInstance.encLen]
  have e1 : S ≤ S ^ E := by simpa using hpow 1 (by omega)
  have e2 := hpow 2 (by omega)
  have e3 := hpow 3 (by omega)
  have ea : S ^ a ≤ S ^ E := hpow a (by omega)
  have eC : S * S ^ C ≤ S ^ E := by rw [← pow_succ']; exact hpow _ (by omega)
  have e0 : 1 ≤ S ^ E := Nat.one_le_pow _ _ hS1
  refine le_pow_of_le_mul hS ?_
  rw [hunf]
  have : K * S ^ a ≤ K * S ^ E := Nat.mul_le_mul_left _ ea
  nlinarith

open PaperII.VEWide

lemma wconsLen_empty {t} (W : WVEData t) (s : Finset (Fin W.nX)) (g : (s → Bool) → ℚ) :
    W.wconsLen ⟨s, ∅, fun b _ => g b⟩ = s.card * (Nat.size W.nX + 1) + ∑ b, ratBits (g b) := by
  unfold WVEData.wconsLen
  simp only [Finset.card_empty, zero_mul, add_zero]
  congr 1
  rw [Fintype.sum_prod_type]
  simp
lemma encLen_ofVE {t} (A : VEData t) : (ofVE A).encLen = A.encLen := by
  have hl : ∀ l : List (BoolConstraint A.Dk.D.I.nX ℚ),
      ((l.map fun c => (⟨c.scope, ∅, fun b _ => c.f b⟩ :
        WCons (ofVE A).nX (ofVE A).na (ofVE A).adom)).map (ofVE A).wconsLen).sum =
        (l.map boolConsLen).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons c l ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      exact congrArg (· + (l.map boolConsLen).sum) (wconsLen_empty (ofVE A) c.scope c.f)
  have hw : ((ofVE A).wide.map (ofVE A).wconsLen).sum =
      (A.Dk.D.I.cons.map boolConsLen).sum + (A.Dk.Ck.map boolConsLen).sum := by
    rw [← hl, ← hl, ← List.sum_append, ← List.map_append, ← List.map_append]; rfl
  have h0 : (∑ y, Nat.size ((ofVE A).adom y)) = 0 := Finset.sum_eq_zero (fun y _ => y.elim0)
  unfold WVEData.encLen
  rw [hw, h0]
  simp only [VEData.encLen, ComponentRCSPInstanceK.encLen, ComponentRCSPInstance.encLen]
  have hk : (∑ v, Nat.size ((ofVE A).κ v)) = ∑ v, Nat.size (A.κ v) := rfl
  dsimp only [ofVE] at hk ⊢
  omega

lemma cwidth_empty {t : ℕ} (W : WVEData t) (s : Finset (Fin W.nX)) (g : (s → Bool) → ℚ) :
    W.cwidth ⟨s, ∅, fun b _ => g b⟩ = s.card := by
  simp [WVEData.cwidth]

lemma L_ofVE {t : ℕ} (A : VEData t) :
    (ofVE A).L = ((A.Dk.D.I.cons ++ A.Dk.Ck).map fun c => (c.scope.card : ℝ)).sum := by
  have hl : ∀ l : List (BoolConstraint A.Dk.D.I.nX ℚ),
      ((l.map fun c => (⟨c.scope, ∅, fun b _ => c.f b⟩ :
        WCons (ofVE A).nX (ofVE A).na (ofVE A).adom)).map (ofVE A).cwidth).sum =
        (l.map fun c => (c.scope.card : ℝ)).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons c l ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      exact congrArg (· + _) (cwidth_empty (ofVE A) c.scope c.f)
  exact hl _

lemma Bw_ofVE_le {t : ℕ} (A : VEData t) (B : ℕ)
    (hB : ∀ c ∈ A.Dk.D.I.cons ++ A.Dk.Ck, c.scope.card ≤ B) : (ofVE A).Bw ≤ B := by
  have hl : ∀ l : List (BoolConstraint A.Dk.D.I.nX ℚ), (∀ c ∈ l, c.scope.card ≤ B) →
      ((l.map fun c => (⟨c.scope, ∅, fun b _ => c.f b⟩ :
        WCons (ofVE A).nX (ofVE A).na (ofVE A).adom)).map (ofVE A).cwidth).foldr max 0 ≤ B := by
    intro l hl
    induction l with
    | nil => simp
    | cons c l ih =>
      simp only [List.map_cons, List.foldr_cons]
      refine max_le ?_ (ih fun d hd => hl d (List.mem_cons_of_mem _ hd))
      rw [show (ofVE A).cwidth ⟨c.scope, ∅, fun b _ => c.f b⟩ = c.scope.card from
        cwidth_empty (ofVE A) c.scope c.f]
      exact_mod_cast hl c List.mem_cons_self
  exact hl _ hB

lemma S_ofVE {t : ℕ} (A : VEData t) : (ofVE A).S = A.Dk.D.n + A.Dk.D.I.nX + A.F.length := rfl

lemma ofVE_ok {t : ℕ} (A : VEData t) (C c : ℕ) (ht : 1 ≤ t) (hX : (ofVE A).XVeeExact)
    (hinj : Function.Injective A.xV) (hκ : ∀ v, A.κ v ≤ (ofVE A).S ^ C)
    (henc : A.encLen ≤ A.S ^ c) : (ofVE A).Ok C c := by
  refine ⟨ht, hX, hinj, fun _ _ _ _ _ y => y.elim0, fun y => y.elim0, hκ, ?_⟩
  rw [encLen_ofVE]
  have hL : (A.Dk.D.I.totalWidth : ℝ) ≤ (ofVE A).L := by
    rw [L_ofVE, List.map_append, List.sum_append]
    have h1 : (A.Dk.D.I.totalWidth : ℝ) = (A.Dk.D.I.cons.map fun c => (c.scope.card : ℝ)).sum := by
      unfold BoolInst.totalWidth; push_cast; rw [List.map_map]; rfl
    have h2 : 0 ≤ (A.Dk.Ck.map fun c => (c.scope.card : ℝ)).sum :=
      List.sum_nonneg fun x hx => by
        obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx; positivity
    linarith
  have hS : (A.S : ℝ) ≤ (ofVE A).S + (ofVE A).L + 1 := by
    have : A.S = (ofVE A).S + A.Dk.D.I.totalWidth := by
      rw [S_ofVE]; simp only [VEData.S, ComponentRCSPInstance.S]; ring
    rw [this]; push_cast; linarith
  calc (A.encLen : ℝ) ≤ (A.S : ℝ) ^ c := by exact_mod_cast henc
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hS c

/-- A bound on the binary length of a Boolean constraint from a bound on the bits of its values. -/
lemma boolConsLen_le {nX : ℕ} (c : BoolConstraint nX ℚ) (R : ℕ) (hR : ∀ b, ratBits (c.f b) ≤ R) :
    boolConsLen c ≤ c.scope.card * (Nat.size nX + 1) + 2 ^ c.scope.card * R := by
  unfold boolConsLen
  have := Finset.sum_le_card_nsmul (Finset.univ : Finset (c.scope → Bool))
    (fun b => ratBits (c.f b)) R (fun b _ => hR b)
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
    smul_eq_mul] at this
  omega

lemma ratBits_one : ratBits (1 : ℚ) = 3 := by simp [ratBits, intBits]

lemma ratBits_zero : ratBits (0 : ℚ) = 2 := by simp [ratBits, intBits]

lemma ratBits_nat_le (z : ℕ) : ratBits (z : ℚ) ≤ z + 2 := by
  rw [SizeCostProof.ratBits_natCast]; have := size_le_self z; omega

end PaperII.Batch3.ConnCommon
