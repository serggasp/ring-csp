/-
Proof of `lem:vertex-encoding` (iii), reduction form (`PaperII.Batch5.LemVertexEncodingIIIR`).
Does not depend on `TandonHyp`.
-/
import PaperII.Proofs.SizeCost
import PaperII.Proofs.Components
import PaperII.Proofs.Clauses
import PaperII.Spec.Batch5

namespace PaperII.Batch5.VertexEncProof

open PaperII PaperII.Batch1 PaperII.Batch2 PaperII.VEWide PaperII.Batch5.CW PaperII.Batch5.VE3

variable {t : ℕ} (A : WVEData t)

lemma nV_le_nX (hinj : Function.Injective A.xV) : A.nV ≤ A.nX := by
  simpa using Fintype.card_le_of_injective _ hinj

lemma nV_le_S (hinj : Function.Injective A.xV) : A.nV ≤ A.S := by
  have := nV_le_nX A hinj; unfold WVEData.S; omega

/-! ## Structural facts about `scW` -/

section struct

variable (j j' : ℕ)

lemma scW_S : (scW A j j').S = A.S := by
  show A.n + (A.nX + A.F.length) = A.n + A.nX + A.F.length
  omega

/-- The constraints on the variables `x'_F`. -/
def l2 : List (WCons (A.nX + A.F.length) A.na A.adom) :=
  (List.finRange A.F.length).map (fun f =>
      ⟨{Fin.natAdd A.nX f}, ∅, fun b _ => if b ⟨_, Finset.mem_singleton_self _⟩ then -1 else 1⟩)

/-- The constraints of lem:size-cost on the variables `x_v`. -/
def l3 : List (WCons (A.nX + A.F.length) A.na A.adom) :=
  (List.finRange A.nV).map fun v =>
      ⟨{Fin.castAdd A.F.length (A.xV v)}, ∅, fun b _ =>
        if b ⟨_, Finset.mem_singleton_self _⟩ = A.θ then (j : ℚ) * (j' : ℚ) ^ A.κ v else 1⟩

/-- Width of a constraint on the variables of `scW`. -/
noncomputable def cw' (c : WCons (A.nX + A.F.length) A.na A.adom) : ℝ :=
  c.bscope.card + ∑ y ∈ c.ascope, Real.logb 2 (A.adom y)

lemma map_cwidth : (scW A j j').wide.map (scW A j j').cwidth =
    A.wide.map A.cwidth ++ List.replicate A.F.length 1 ++ List.replicate A.nV 1 := by
  show (A.wide.map (liftWC A.F.length) ++ l2 A ++ l3 A j j').map (cw' A) = _
  rw [List.map_append, List.map_append, List.map_map]
  congr 1
  · congr 1
    · refine List.map_congr_left fun c _ => ?_
      show ((c.bscope.map (Fin.castAddEmb A.F.length)).card : ℝ) + _ = _
      rw [Finset.card_map]
      rfl
    · unfold l2
      rw [List.map_map, List.map_congr_left (g := fun _ => (1 : ℝ)), List.map_const',
        List.length_finRange]
      intro f _
      simp [cw']
  · unfold l3
    rw [List.map_map, List.map_congr_left (g := fun _ => (1 : ℝ)), List.map_const',
      List.length_finRange]
    intro v _
    simp [cw']

lemma L_eq : (scW A j j').L = A.L + A.F.length + A.nV := by
  unfold WComponentRCSPInstance.L
  rw [map_cwidth]
  simp [List.sum_append, WVEData.L, add_assoc]

lemma le_foldr_max (l : List ℝ) : ∀ x ∈ l, x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact le_max_left _ _
    · exact (ih x hx).trans (le_max_right _ _)

lemma foldr_max_le (l : List ℝ) (M : ℝ) (hM : 0 ≤ M) (h : ∀ x ∈ l, x ≤ M) : l.foldr max 0 ≤ M := by
  induction l with
  | nil => simpa using hM
  | cons a l ih =>
    exact max_le (h a (by simp)) (ih fun x hx => h x (by simp [hx]))

lemma Bw_le : (scW A j j').Bw ≤ max A.Bw 1 := by
  unfold WComponentRCSPInstance.Bw
  rw [map_cwidth]
  refine foldr_max_le _ _ (le_trans zero_le_one (le_max_right _ _)) fun x hx => ?_
  simp only [List.mem_append, List.mem_replicate] at hx
  rcases hx with (hx | ⟨-, rfl⟩) | ⟨-, rfl⟩
  · exact (le_foldr_max _ x hx).trans (le_max_left _ _)
  · exact le_max_right _ _
  · exact le_max_right _ _

lemma length_filter_mem {n : ℕ} (F : Finset (Fin n)) :
    ((List.finRange n).filter fun u => u ∈ F).length = F.card := by
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
  congr 1
  ext u
  simp

lemma clauses_len : (scW A j j').clauses.length = A.clauses.length + (A.F.map Finset.card).sum := by
  show (A.clauses.map (liftCl A.F.length) ++ _).length = _
  rw [List.length_append, List.length_map, List.length_flatMap]
  congr 1
  simp only [List.length_map, length_filter_mem]
  conv_rhs => rw [← List.ofFn_get A.F, List.map_ofFn, List.ofFn_eq_map]
  rfl

lemma m_eq : (scW A j j').m = A.m := rfl

lemma cval_lift (c : WCons A.nX A.na A.adom) (φ : Fin (A.nX + A.F.length) → Bool)
    (b : (y : Fin A.na) → Fin (A.adom y)) :
    (scW A j j').cval (liftWC A.F.length c) φ b = A.cval c (fun x => φ (Fin.castAdd _ x)) b := rfl

lemma filter_len (y : Fin A.na) :
    ((A.wide.map (liftWC A.F.length) ++ l2 A ++ l3 A j j').filter
        fun c => decide (y ∈ c.ascope)).length =
      (A.wide.filter fun c => decide (y ∈ c.ascope)).length := by
  rw [List.filter_append, List.filter_append, List.filter_map]
  simp only [List.length_append, List.length_map]
  have h1 : ∀ (l : List (WCons (A.nX + A.F.length) A.na A.adom)), (∀ c ∈ l, c.ascope = ∅) →
      (l.filter fun c => decide (y ∈ c.ascope)).length = 0 := by
    intro l hl
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro c hc; simp [hl c hc]
  rw [h1 _ (by simp [l2]), h1 _ (by simp [l3])]
  rfl

theorem determined (hD : A.Determined) : (scW A j j').Determined := by
  intro φ b b' hb hb' y hy
  refine hD (fun x => φ (Fin.castAdd _ x)) b b' (fun c hc => ?_) (fun c hc => ?_) y
    (le_of_le_of_eq hy (filter_len A j j' y))
  · exact hb _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hc)))
  · exact hb' _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hc)))

theorem auxUsed (hU : A.AuxUsed) : (scW A j j').AuxUsed := by
  intro y
  obtain ⟨c, hc, hy⟩ := hU y
  exact ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hc)), hy⟩

theorem xVeeExact (hX : A.XVeeExact) (hF : ∅ ∉ A.F) : (scW A j j').XVeeExact := by
  intro x
  induction x using Fin.addCases with
  | left x0 =>
    rcases hX x0 with ⟨i, v, hv⟩ | ⟨c, hc, hcx⟩
    · exact Or.inl ⟨i, v, by show Fin.castAdd _ (A.var i v) = _; rw [hv]⟩
    · refine Or.inr ⟨liftCl A.F.length c, List.mem_append_left _ (List.mem_map_of_mem hc), ?_⟩
      rcases hcx with h | h
      · exact Or.inl (by show Fin.castAdd _ c.x = _; rw [h])
      · exact Or.inr (by show Fin.castAdd _ c.x' = _; rw [h])
  | right f =>
    have hne : (A.F.get f).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h; exact hF (h ▸ List.get_mem A.F f)
    obtain ⟨u, hu⟩ := hne
    refine Or.inr ⟨⟨Fin.natAdd A.nX f, false, Fin.castAdd A.F.length (A.xV u), !A.θ⟩,
      List.mem_append_right _ (List.mem_flatMap.2 ⟨f, List.mem_finRange f, List.mem_map.2
        ⟨u, List.mem_filter.2 ⟨List.mem_finRange u, by simpa using hu⟩, rfl⟩⟩), Or.inl rfl⟩

end struct

/-! ## The identity -/

section ident

variable (j j' : ℕ)

/-- The new clauses `¬x'_F ∨ ¬x_u` (resp. `¬x'_F ∨ x_u`). -/
def newCl : List (Clause (A.nX + A.F.length)) :=
  (List.finRange A.F.length).flatMap fun f =>
    ((List.finRange A.nV).filter fun u => u ∈ A.F.get f).map fun u =>
      ⟨Fin.natAdd A.nX f, false, Fin.castAdd A.F.length (A.xV u), !A.θ⟩

/-- The factor of `x'_F` after the clauses: `-1[U ∩ F = ∅]` at `1`, `1` at `0`. -/
def gF (φ : Fin A.nX → Bool) (f : Fin A.F.length) (bb : Bool) : ℚ :=
  if bb then (if ∀ u ∈ A.F.get f, φ (A.xV u) ≠ A.θ then -1 else 0) else 1

lemma holds_new (φ : Fin A.nX → Bool) (ψ : Fin A.F.length → Bool) :
    (∀ c ∈ newCl A, c.holds (Fin.append φ ψ)) ↔
      ∀ f, ψ f = true → ∀ u ∈ A.F.get f, φ (A.xV u) ≠ A.θ := by
  unfold newCl
  simp only [List.mem_flatMap, List.mem_finRange, List.mem_map, List.mem_filter, true_and,
    decide_eq_true_eq]
  constructor
  · intro H f hf u hu
    have := H _ ⟨f, u, hu, rfl⟩
    simp only [Clause.holds, Fin.append_right, Fin.append_left, hf] at this
    rcases this with h | h
    · exact absurd h (by decide)
    · rw [h]; cases A.θ <;> decide
  · rintro H c ⟨f, u, hu, rfl⟩
    simp only [Clause.holds, Fin.append_right, Fin.append_left]
    cases hψ : ψ f
    · exact Or.inl rfl
    · right
      have := H f hψ u hu
      cases h1 : φ (A.xV u) <;> cases h2 : A.θ <;> simp_all

lemma holds_lift (φ : Fin A.nX → Bool) (ψ : Fin A.F.length → Bool) :
    (∀ c ∈ A.clauses.map (liftCl A.F.length), c.holds (Fin.append φ ψ)) ↔
      ∀ c ∈ A.clauses, c.holds φ := by
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine forall₂_congr fun c _ => ?_
  simp [liftCl, Clause.holds]

lemma prod_boole_mul (φ : Fin A.nX → Bool) (ψ : Fin A.F.length → Bool) :
    (if ∀ f, ψ f = true → ∀ u ∈ A.F.get f, φ (A.xV u) ≠ A.θ then (1 : ℚ) else 0) *
      ∏ f, (if ψ f then (-1 : ℚ) else 1) = ∏ f, gF A φ f (ψ f) := by
  have hb : (if ∀ f, ψ f = true → ∀ u ∈ A.F.get f, φ (A.xV u) ≠ A.θ then (1 : ℚ) else 0) =
      ∏ f, (if ψ f = true → ∀ u ∈ A.F.get f, φ (A.xV u) ≠ A.θ then (1 : ℚ) else 0) := by
    rw [Finset.prod_boole]; simp
  rw [hb, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun f _ => ?_
  unfold gF
  cases ψ f <;> simp; split_ifs <;> simp

lemma weight_split (φ : Fin A.nX → Bool) (ψ : Fin A.F.length → Bool)
    (b : (y : Fin A.na) → Fin (A.adom y)) :
    (scW A j j').weight (Fin.append φ ψ) b =
      A.weight φ b * (∏ f, gF A φ f (ψ f)) *
        ∏ v, (if φ (A.xV v) = A.θ then (j : ℚ) * (j' : ℚ) ^ A.κ v else 1) := by
  show (if ∀ c ∈ A.clauses.map (liftCl A.F.length) ++ newCl A, c.holds (Fin.append φ ψ)
      then (1 : ℚ) else 0) * ((A.wide.map (liftWC A.F.length) ++ l2 A ++ l3 A j j').map
        fun c => c.f (fun x => Fin.append φ ψ x) (fun y => b y)).prod = _
  rw [if_congr (List.forall_mem_append.trans (and_congr (holds_lift A φ ψ) (holds_new A φ ψ)))
    rfl rfl, ← prod_boole_mul]
  rw [List.map_append, List.map_append, List.prod_append, List.prod_append, List.map_map]
  have e1 : (A.wide.map ((fun c => c.f (fun x => Fin.append φ ψ x) (fun y => b y)) ∘
      liftWC A.F.length)) = A.wide.map fun c => A.cval c φ b := by
    refine List.map_congr_left fun c _ => ?_
    simp only [Function.comp_def, liftWC, WVEData.cval]
    congr 1
    funext x
    simp
  have e2 : ((l2 A).map fun c => c.f (fun x => Fin.append φ ψ x) (fun y => b y)).prod =
      ∏ f, (if ψ f then (-1 : ℚ) else 1) := by
    unfold l2
    rw [List.map_map, Fin.prod_univ_def]
    congr 1
    refine List.map_congr_left fun f _ => ?_
    simp
  have e3 : ((l3 A j j').map fun c => c.f (fun x => Fin.append φ ψ x) (fun y => b y)).prod =
      ∏ v, (if φ (A.xV v) = A.θ then (j : ℚ) * (j' : ℚ) ^ A.κ v else 1) := by
    unfold l3
    rw [List.map_map, Fin.prod_univ_def]
    congr 1
    refine List.map_congr_left fun v _ => ?_
    simp
  rw [e1, e2, e3]
  unfold WVEData.weight
  by_cases h1 : ∀ c ∈ A.clauses, c.holds φ <;>
    by_cases h2 : ∀ f, ψ f = true → ∀ u ∈ A.F.get f, φ (A.xV u) ≠ A.θ
  · rw [if_pos ⟨h1, h2⟩, if_pos h1, if_pos h2]; ring
  · rw [if_neg (fun h => h2 h.2), if_neg h2]; ring
  · rw [if_neg (fun h => h1 h.1), if_neg h1]; ring
  · rw [if_neg (fun h => h1 h.1), if_neg h1]; ring

lemma sum_gF (φ : Fin A.nX → Bool) :
    ∑ ψ : Fin A.F.length → Bool, ∏ f, gF A φ f (ψ f) =
      if ∀ F ∈ A.F, (A.U φ ∩ F).Nonempty then 1 else 0 := by
  rw [← Fintype.prod_sum]
  have e : ∀ f : Fin A.F.length, ∑ bb : Bool, gF A φ f bb =
      if (A.U φ ∩ A.F.get f).Nonempty then 1 else 0 := by
    intro f
    rw [Fintype.sum_bool]
    unfold gF
    have hE : (∀ u ∈ A.F.get f, φ (A.xV u) ≠ A.θ) ↔ ¬ (A.U φ ∩ A.F.get f).Nonempty := by
      simp only [Finset.Nonempty, WVEData.U, Finset.mem_inter, Finset.mem_filter,
        Finset.mem_univ, true_and, not_exists, not_and]
      exact ⟨fun H x hx hm => H x hm hx, fun H u hu hφ => H u hφ hu⟩
    by_cases h : (A.U φ ∩ A.F.get f).Nonempty
    · rw [if_pos h, if_neg (fun h' => (hE.1 h') h)]; simp
    · rw [if_neg h, if_pos (hE.2 h)]; simp
  rw [Finset.prod_congr rfl fun f _ => e f, Finset.prod_boole]
  congr 1
  apply propext
  constructor
  · intro H F hF
    obtain ⟨f, rfl⟩ := List.mem_iff_get.1 hF
    exact H f (Finset.mem_univ _)
  · intro H f _
    exact H _ (List.get_mem _ _)

lemma prodV (φ : Fin A.nX → Bool) :
    ∏ v, (if φ (A.xV v) = A.θ then (j : ℚ) * (j' : ℚ) ^ A.κ v else 1) =
      (j : ℚ) ^ (A.U φ).card * (j' : ℚ) ^ costOf A.κ (A.U φ) := by
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.prod_pow_eq_pow_sum]
  rfl

/-- The coefficient of `φ` in `P(scW)` (without the powers of `j`, `j'`). -/
noncomputable def cF (φ : Fin A.nX → Bool) : ℚ :=
  (∑ b : (y : Fin A.na) → Fin (A.adom y), A.weight φ b) *
    if ∀ F ∈ A.F, (A.U φ ∩ F).Nonempty then 1 else 0

lemma kSel_append (φ : Fin A.nX → Bool) (ψ : Fin A.F.length → Bool) (i : Fin t) :
    (scW A j j').kSel (Fin.append φ ψ) i = A.kSel φ i := by
  show kInd (A.G i) {v | Fin.append φ ψ (Fin.castAdd _ (A.var i v)) = true} = _
  simp only [Fin.append_left]
  rfl

lemma inner (φ : Fin A.nX → Bool) :
    ∑ ψ : Fin A.F.length → Bool, ∑ b : (y : Fin A.na) → Fin (A.adom y),
      MvPolynomial.C (A.weight φ b * (∏ f, gF A φ f (ψ f)) *
        ((j : ℚ) ^ (A.U φ).card * (j' : ℚ) ^ costOf A.κ (A.U φ))) *
        ∏ i, MvPolynomial.X i ^ A.kSel φ i =
    MvPolynomial.C (cF A φ * ((j : ℚ) ^ (A.U φ).card * (j' : ℚ) ^ costOf A.κ (A.U φ))) *
      ∏ i, (MvPolynomial.X i : MvPolynomial (Fin t) ℚ) ^ A.kSel φ i := by
  simp_rw [← Finset.sum_mul, ← map_sum]
  congr 2
  unfold cF
  rw [← sum_gF, Finset.sum_mul_sum, Finset.sum_mul, Finset.sum_comm]
  refine Finset.sum_congr rfl fun ψ _ => ?_
  rw [Finset.sum_mul]

lemma P_scW : (scW A j j').P = ∑ φ : Fin A.nX → Bool,
    MvPolynomial.C (cF A φ * ((j : ℚ) ^ (A.U φ).card * (j' : ℚ) ^ costOf A.κ (A.U φ))) *
      ∏ i, MvPolynomial.X i ^ A.kSel φ i := by
  unfold WComponentRCSPInstance.P
  refine ((Fin.appendEquiv A.nX A.F.length).sum_comp _).symm.trans ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun φ _ => ?_
  have key : ∀ (ψ : Fin A.F.length → Bool) (b : (y : Fin A.na) → Fin (A.adom y)),
      MvPolynomial.C ((scW A j j').weight (Fin.append φ ψ) b) *
        ∏ i, MvPolynomial.X i ^ (scW A j j').kSel (Fin.append φ ψ) i =
      MvPolynomial.C (A.weight φ b * (∏ f, gF A φ f (ψ f)) *
        ((j : ℚ) ^ (A.U φ).card * (j' : ℚ) ^ costOf A.κ (A.U φ))) *
        ∏ i, MvPolynomial.X i ^ A.kSel φ i := by
    intro ψ b
    rw [weight_split, prodV]
    simp only [kSel_append]
  exact (Finset.sum_congr rfl fun ψ _ => Finset.sum_congr rfl fun b _ => key ψ b).trans
    (inner A j j' φ)

end ident

lemma kSel_le' (φ : Fin A.nX → Bool) (i : Fin t) : A.kSel φ i ≤ A.nv i :=
  ComponentsProof.kSel_le (comp A).D0 φ i

lemma card_U_le (hinj : Function.Injective A.xV) (φ : Fin A.nX → Bool) : (A.U φ).card ≤ A.S :=
  (Finset.card_le_univ _).trans (by simpa using nV_le_S A hinj)

lemma cost_U_le (C : ℕ) (hinj : Function.Injective A.xV) (hκ : ∀ v, A.κ v ≤ A.S ^ C)
    (φ : Fin A.nX → Bool) : costOf A.κ (A.U φ) ≤ A.S ^ (C + 1) := by
  unfold costOf
  calc ∑ v ∈ A.U φ, A.κ v ≤ ∑ _v ∈ A.U φ, A.S ^ C := Finset.sum_le_sum fun v _ => hκ v
    _ = (A.U φ).card * A.S ^ C := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ A.S * A.S ^ C := Nat.mul_le_mul_right _ (card_U_le A hinj φ)
    _ = A.S ^ (C + 1) := by ring

/-- The interpolation in `j, j'` for an arbitrary coefficient `c φ` and degree bound `N`. -/
lemma rhs_gen (N C : ℕ) (hU : ∀ φ, (A.U φ).card ≤ N) (hK : ∀ φ, costOf A.κ (A.U φ) ≤ N ^ (C + 1))
    (c : (Fin A.nX → Bool) → ℚ) (s h : ℤ) :
    ∑ j ∈ Finset.Icc 1 (N + 1), ∑ j' ∈ Finset.Icc 1 (N ^ (C + 1) + 1),
      MvPolynomial.C (gamma N C s h j j') * ∑ φ : Fin A.nX → Bool,
        MvPolynomial.C (c φ * ((j : ℚ) ^ (A.U φ).card * (j' : ℚ) ^ costOf A.κ (A.U φ))) *
          ∏ i, (MvPolynomial.X i : MvPolynomial (Fin t) ℚ) ^ A.kSel φ i =
    ∑ φ : Fin A.nX → Bool, MvPolynomial.C (c φ *
      (if ((A.U φ).card : ℤ) = s ∧ (costOf A.κ (A.U φ) : ℤ) = h then 1 else 0)) *
      ∏ i, MvPolynomial.X i ^ A.kSel φ i := by
  simp_rw [Finset.mul_sum]
  refine Eq.trans (Finset.sum_congr rfl fun j _ => Finset.sum_comm) ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [← SizeCostProof.gamma_sum N C s h _ _ (hU φ) (hK φ)]
  simp_rw [Finset.mul_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
  rw [← mul_assoc, ← map_mul]
  congr 2
  ring

lemma rhs_eq (C : ℕ) (hinj : Function.Injective A.xV) (hκ : ∀ v, A.κ v ≤ A.S ^ C) (s h : ℤ) :
    ∑ j ∈ Finset.Icc 1 (A.S + 1), ∑ j' ∈ Finset.Icc 1 (A.S ^ (C + 1) + 1),
      MvPolynomial.C (gamma A.S C s h j j') * (scW A j j').P =
    ∑ φ : Fin A.nX → Bool, MvPolynomial.C (cF A φ *
      (if ((A.U φ).card : ℤ) = s ∧ (costOf A.κ (A.U φ) : ℤ) = h then 1 else 0)) *
      ∏ i, MvPolynomial.X i ^ A.kSel φ i := by
  simp_rw [P_scW]
  exact rhs_gen A A.S C (card_U_le A hinj) (cost_U_le A C hinj hκ) (cF A) s h

open Classical in
/-- The left side for an arbitrary weight `w φ`. -/
lemma lhs_gen (w : (Fin A.nX → Bool) → ℚ) (s h : ℤ) :
    ∑ a ∈ Fintype.piFinset (fun i => Finset.range (A.nv i + 1)),
      MvPolynomial.C (∑ φ ∈ Finset.univ.filter (fun φ : Fin A.nX → Bool =>
        ((A.U φ).card : ℤ) = s ∧ (costOf A.κ (A.U φ) : ℤ) = h ∧
          (∀ i, (A.kSel φ i : ℤ) = (fun i => (a i : ℤ)) i) ∧ ∀ F ∈ A.F, (A.U φ ∩ F).Nonempty),
        w φ) * ∏ i, MvPolynomial.X i ^ a i =
    ∑ φ : Fin A.nX → Bool, MvPolynomial.C ((w φ * if ∀ F ∈ A.F, (A.U φ ∩ F).Nonempty then 1 else 0) *
      (if ((A.U φ).card : ℤ) = s ∧ (costOf A.κ (A.U φ) : ℤ) = h then 1 else 0)) *
      ∏ i, MvPolynomial.X i ^ A.kSel φ i := by
  simp_rw [Finset.sum_filter, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [Finset.sum_eq_single (A.kSel φ)]
  · by_cases h1 : ((A.U φ).card : ℤ) = s ∧ (costOf A.κ (A.U φ) : ℤ) = h <;>
      by_cases h2 : ∀ F ∈ A.F, (A.U φ ∩ F).Nonempty
    · rw [if_pos ⟨h1.1, h1.2, fun i => rfl, h2⟩, if_pos h1, if_pos h2]; simp
    · rw [if_neg (fun H => h2 H.2.2.2), if_pos h1, if_neg h2]; simp
    · rw [if_neg (fun H => h1 ⟨H.1, H.2.1⟩), if_neg h1]; simp
    · rw [if_neg (fun H => h1 ⟨H.1, H.2.1⟩), if_neg h1]; simp
  · intro a _ ha
    rw [if_neg]
    · simp
    · intro H
      exact ha (funext fun i => by exact_mod_cast (H.2.2.1 i).symm)
  · intro h0
    exact absurd (Fintype.mem_piFinset.2 fun i => Finset.mem_range.2
      (Nat.lt_succ_of_le (kSel_le' A φ i))) h0

lemma lhs_eq (s h : ℤ) :
    ∑ a ∈ Fintype.piFinset (fun i => Finset.range (A.nv i + 1)),
      MvPolynomial.C (A.Phi s h (fun i => (a i : ℤ))) * ∏ i, MvPolynomial.X i ^ a i =
    ∑ φ : Fin A.nX → Bool, MvPolynomial.C (cF A φ *
      (if ((A.U φ).card : ℤ) = s ∧ (costOf A.κ (A.U φ) : ℤ) = h then 1 else 0)) *
      ∏ i, MvPolynomial.X i ^ A.kSel φ i :=
  lhs_gen A (fun φ => ∑ b : (y : Fin A.na) → Fin (A.adom y), A.weight φ b) s h


/-! ## lem:vertex-encoding (i), (ii): `Batch2.LemVertexEncodingR` -/

section veR

variable (B : VEData t)

/-- The data of (i), (ii) seen as data of (iii) without wide constraints (only the fields that the
constructions above read). -/
def toW : WVEData t :=
  ⟨B.Dk.D.I.nX, 0, Fin.elim0, [], B.Dk.D.clauses, B.Dk.D.nv, B.Dk.D.G, B.Dk.D.dec, B.Dk.D.var,
    B.nV, B.xV, B.θ, B.F, B.κ⟩

variable (j j' : ℕ)

/-- The new clauses (`newCl`) for the data of (i), (ii). -/
def newClK : List (Clause (B.Dk.D.I.nX + B.F.length)) :=
  (List.finRange B.F.length).flatMap fun f =>
    ((List.finRange B.nV).filter fun u => u ∈ B.F.get f).map fun u =>
      ⟨Fin.natAdd B.Dk.D.I.nX f, false, Fin.castAdd B.F.length (B.xV u), !B.θ⟩

lemma holds_newK (φ : Fin B.Dk.D.I.nX → Bool) (ψ : Fin B.F.length → Bool) :
    (∀ c ∈ newClK B, c.holds (Fin.append φ ψ)) ↔
      ∀ f, ψ f = true → ∀ u ∈ B.F.get f, φ (B.xV u) ≠ B.θ := holds_new (toW B) φ ψ

lemma holds_liftK (φ : Fin B.Dk.D.I.nX → Bool) (ψ : Fin B.F.length → Bool) :
    (∀ c ∈ B.Dk.D.clauses.map (liftCl B.F.length), c.holds (Fin.append φ ψ)) ↔
      ∀ c ∈ B.Dk.D.clauses, c.holds φ := holds_lift (toW B) φ ψ

lemma prod_boole_mulK (φ : Fin B.Dk.D.I.nX → Bool) (ψ : Fin B.F.length → Bool) :
    (if ∀ f, ψ f = true → ∀ u ∈ B.F.get f, φ (B.xV u) ≠ B.θ then (1 : ℚ) else 0) *
      ∏ f, (if ψ f then (-1 : ℚ) else 1) = ∏ f, gF (toW B) φ f (ψ f) := prod_boole_mul (toW B) φ ψ

lemma weightK_split (φ : Fin B.Dk.D.I.nX → Bool) (ψ : Fin B.F.length → Bool) :
    (B.scData j j').weight (Fin.append φ ψ) =
      B.Dk.weight φ * (∏ f, gF (toW B) φ f (ψ f)) *
        ∏ v, (if φ (B.xV v) = B.θ then (j : ℚ) * (j' : ℚ) ^ B.κ v else 1) := by
  show ((if ∀ c ∈ B.Dk.D.clauses.map (liftCl B.F.length) ++ newClK B,
      c.holds (Fin.append φ ψ) then (1 : ℚ) else 0) *
      ((B.Dk.D.I.cons.map (liftC B.F.length) ++
          (List.finRange B.F.length).map (fun f => unaryC (Fin.natAdd B.Dk.D.I.nX f) (-1) 1) ++
          (List.finRange B.nV).map fun v =>
            (⟨{Fin.castAdd B.F.length (B.xV v)}, fun b =>
              if b ⟨_, Finset.mem_singleton_self _⟩ = B.θ then (j : ℚ) * (j' : ℚ) ^ B.κ v
              else 1⟩ : BoolConstraint (B.Dk.D.I.nX + B.F.length) ℚ)).map
        fun c => c.f fun x => Fin.append φ ψ x).prod) *
      ((B.Dk.Ck.map (liftC B.F.length)).map fun c => c.f fun x => Fin.append φ ψ x).prod = _
  rw [if_congr (List.forall_mem_append.trans (and_congr (holds_liftK B φ ψ)
    (holds_newK B φ ψ))) rfl rfl, ← prod_boole_mulK]
  rw [List.map_append, List.map_append, List.prod_append, List.prod_append]
  have hl : ∀ c : BoolConstraint B.Dk.D.I.nX ℚ,
      (liftC B.F.length c).f (fun x => Fin.append φ ψ x) = c.f fun x => φ x := by
    intro c
    simp only [liftC]
    congr 1
    funext x
    simp
  have e1 : ((B.Dk.D.I.cons.map (liftC B.F.length)).map fun c => c.f fun x => Fin.append φ ψ x) =
      B.Dk.D.I.cons.map fun c => c.f fun x => φ x := by
    rw [List.map_map]; exact List.map_congr_left fun c _ => hl c
  have e1' : ((B.Dk.Ck.map (liftC B.F.length)).map fun c => c.f fun x => Fin.append φ ψ x) =
      B.Dk.Ck.map fun c => c.f fun x => φ x := by
    rw [List.map_map]; exact List.map_congr_left fun c _ => hl c
  have e2 : (((List.finRange B.F.length).map (fun f => unaryC (Fin.natAdd B.Dk.D.I.nX f) (-1) 1)).map
      fun c => c.f fun x => Fin.append φ ψ x).prod = ∏ f, (if ψ f then (-1 : ℚ) else 1) := by
    rw [List.map_map, Fin.prod_univ_def]
    congr 1
    refine List.map_congr_left fun f _ => ?_
    simp [unaryC]
  have e3 : (((List.finRange B.nV).map fun v =>
            (⟨{Fin.castAdd B.F.length (B.xV v)}, fun b =>
              if b ⟨_, Finset.mem_singleton_self _⟩ = B.θ then (j : ℚ) * (j' : ℚ) ^ B.κ v
              else 1⟩ : BoolConstraint (B.Dk.D.I.nX + B.F.length) ℚ)).map
        fun c => c.f fun x => Fin.append φ ψ x).prod =
      ∏ v, (if φ (B.xV v) = B.θ then (j : ℚ) * (j' : ℚ) ^ B.κ v else 1) := by
    rw [List.map_map, Fin.prod_univ_def]
    congr 1
    refine List.map_congr_left fun v _ => ?_
    simp
  rw [e1, e1', e2, e3]
  unfold ComponentRCSPInstanceK.weight ComponentRCSPInstance.weight BoolInst.weight
  by_cases h1 : ∀ c ∈ B.Dk.D.clauses, c.holds φ <;>
    by_cases h2 : ∀ f, ψ f = true → ∀ u ∈ B.F.get f, φ (B.xV u) ≠ B.θ
  · rw [if_pos ⟨h1, h2⟩, if_pos h1, if_pos h2]; ring
  · rw [if_neg (fun h => h2 h.2), if_neg h2]; ring
  · rw [if_neg (fun h => h1 h.1), if_neg h1]; ring
  · rw [if_neg (fun h => h1 h.1), if_neg h1]; ring

lemma kSelK_append (φ : Fin B.Dk.D.I.nX → Bool) (ψ : Fin B.F.length → Bool) (i : Fin t) :
    (B.scData j j').D.kSel (Fin.append φ ψ) i = B.Dk.D.kSel φ i := by
  show kInd (B.Dk.D.G i) {v | Fin.append φ ψ (Fin.castAdd _ (B.Dk.D.var i v)) = true} = _
  simp only [Fin.append_left]
  rfl

lemma innerK (φ : Fin B.Dk.D.I.nX → Bool) :
    ∑ ψ : Fin B.F.length → Bool,
      MvPolynomial.C (B.Dk.weight φ * (∏ f, gF (toW B) φ f (ψ f)) *
        ((j : ℚ) ^ (B.U φ).card * (j' : ℚ) ^ costOf B.κ (B.U φ))) *
        ∏ i, MvPolynomial.X i ^ B.Dk.D.kSel φ i =
    MvPolynomial.C ((B.Dk.weight φ * if ∀ F ∈ B.F, (B.U φ ∩ F).Nonempty then 1 else 0) *
      ((j : ℚ) ^ (B.U φ).card * (j' : ℚ) ^ costOf B.κ (B.U φ))) *
      ∏ i, (MvPolynomial.X i : MvPolynomial (Fin t) ℚ) ^ B.Dk.D.kSel φ i := by
  simp_rw [← Finset.sum_mul, ← map_sum]
  congr 2
  have hg : ∑ ψ : Fin B.F.length → Bool, ∏ f, gF (toW B) φ f (ψ f) =
      if ∀ F ∈ B.F, (B.U φ ∩ F).Nonempty then 1 else 0 := sum_gF (toW B) φ
  rw [← hg, Finset.mul_sum, Finset.sum_mul]

lemma P_scData : (B.scData j j').P = ∑ φ : Fin B.Dk.D.I.nX → Bool,
    MvPolynomial.C ((B.Dk.weight φ * if ∀ F ∈ B.F, (B.U φ ∩ F).Nonempty then 1 else 0) *
      ((j : ℚ) ^ (B.U φ).card * (j' : ℚ) ^ costOf B.κ (B.U φ))) *
      ∏ i, MvPolynomial.X i ^ B.Dk.D.kSel φ i := by
  unfold ComponentRCSPInstanceK.P
  refine ((Fin.appendEquiv B.Dk.D.I.nX B.F.length).sum_comp _).symm.trans ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun φ _ => ?_
  have key : ∀ (ψ : Fin B.F.length → Bool),
      MvPolynomial.C ((B.scData j j').weight (Fin.append φ ψ)) *
        ∏ i, MvPolynomial.X i ^ (B.scData j j').D.kSel (Fin.append φ ψ) i =
      MvPolynomial.C (B.Dk.weight φ * (∏ f, gF (toW B) φ f (ψ f)) *
        ((j : ℚ) ^ (B.U φ).card * (j' : ℚ) ^ costOf B.κ (B.U φ))) *
        ∏ i, MvPolynomial.X i ^ B.Dk.D.kSel φ i := by
    intro ψ
    have hv : ∏ v, (if φ (B.xV v) = B.θ then (j : ℚ) * (j' : ℚ) ^ B.κ v else 1) =
        (j : ℚ) ^ (B.U φ).card * (j' : ℚ) ^ costOf B.κ (B.U φ) := prodV (toW B) j j' φ
    rw [weightK_split, hv]
    simp only [kSelK_append]
  exact (Finset.sum_congr rfl fun ψ _ => key ψ).trans (innerK B j j' φ)

lemma nV_le_SK (hinj : Function.Injective B.xV) : B.nV ≤ B.S := by
  have h0 : B.nV ≤ B.Dk.D.I.nX := nV_le_nX (toW B) hinj
  have : B.Dk.D.I.nX ≤ B.S := by
    unfold VEData.S ComponentRCSPInstance.S; omega
  show B.nV ≤ B.S
  omega

lemma card_U_leK (hinj : Function.Injective B.xV) (φ : Fin B.Dk.D.I.nX → Bool) :
    (B.U φ).card ≤ B.S :=
  (Finset.card_le_univ _).trans (by simpa using nV_le_SK B hinj)

lemma cost_U_leK (C : ℕ) (hinj : Function.Injective B.xV) (hκ : ∀ v, B.κ v ≤ B.S ^ C)
    (φ : Fin B.Dk.D.I.nX → Bool) : costOf B.κ (B.U φ) ≤ B.S ^ (C + 1) := by
  unfold costOf
  calc ∑ v ∈ B.U φ, B.κ v ≤ ∑ _v ∈ B.U φ, B.S ^ C := Finset.sum_le_sum fun v _ => hκ v
    _ = (B.U φ).card * B.S ^ C := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ B.S * B.S ^ C := Nat.mul_le_mul_right _ (card_U_leK B hinj φ)
    _ = B.S ^ (C + 1) := by ring

theorem identK (C : ℕ) (hinj : Function.Injective B.xV) (hκ : ∀ v, B.κ v ≤ B.S ^ C) (s h : ℤ) :
    ∑ a ∈ Fintype.piFinset (fun i => Finset.range (B.Dk.D.nv i + 1)),
        MvPolynomial.C (B.Phi s h (fun i => (a i : ℤ))) * ∏ i, MvPolynomial.X i ^ a i =
      ∑ j ∈ Finset.Icc 1 (B.S + 1), ∑ j' ∈ Finset.Icc 1 (B.S ^ (C + 1) + 1),
        MvPolynomial.C (gamma B.S C s h j j') * (B.scData j j').P := by
  simp_rw [P_scData]
  exact (lhs_gen (toW B) B.Dk.weight s h).trans
    (rhs_gen (toW B) B.S C (card_U_leK B hinj) (cost_U_leK B C hinj hκ) _ s h).symm

lemma arityK (Bd : ℕ) (hB1 : 1 ≤ Bd) (hA : B.Dk.D.Arity Bd) : (B.scData j j').D.Arity Bd := by
  intro c hc
  rcases List.mem_append.1 hc with hc | hc
  · rcases List.mem_append.1 hc with hc | hc
    · obtain ⟨c0, hc0, rfl⟩ := List.mem_map.1 hc
      exact (Finset.card_map _).trans_le (hA c0 hc0)
    · obtain ⟨f, -, rfl⟩ := List.mem_map.1 hc
      exact (Finset.card_singleton _).trans_le hB1
  · obtain ⟨v, -, rfl⟩ := List.mem_map.1 hc
    exact (Finset.card_singleton _).trans_le hB1

lemma totalWidthK : (B.scData j j').D.I.totalWidth = B.Dk.D.I.totalWidth + B.F.length + B.nV := by
  show ((B.Dk.D.I.cons.map (liftC B.F.length) ++
      (List.finRange B.F.length).map (fun f => unaryC (Fin.natAdd B.Dk.D.I.nX f) (-1) 1) ++
      (List.finRange B.nV).map fun v =>
        (⟨{Fin.castAdd B.F.length (B.xV v)}, fun b =>
          if b ⟨_, Finset.mem_singleton_self _⟩ = B.θ then (j : ℚ) * (j' : ℚ) ^ B.κ v
          else 1⟩ : BoolConstraint (B.Dk.D.I.nX + B.F.length) ℚ)).map
    fun c => c.scope.card).sum = _
  simp [List.map_map, Function.comp_def, unaryC, liftC, List.sum_append]
  unfold BoolInst.totalWidth
  ring

lemma S_leK (hinj : Function.Injective B.xV) : (B.scData j j').D.S ≤ 3 * B.S := by
  have h1 := nV_le_SK B hinj
  have h2 := totalWidthK B j j'
  show B.Dk.D.I.nX + B.F.length + (B.scData j j').D.I.totalWidth + B.Dk.D.n ≤ _
  unfold VEData.S ComponentRCSPInstance.S at *
  omega

lemma zeroOneK (k : ℕ) (hk : B.Dk.ZeroOne k) : (B.scData j j').ZeroOne k := by
  intro c hc
  obtain ⟨c0, hc0, rfl⟩ := List.mem_map.1 hc
  refine ⟨?_, fun b => hk c0 hc0 |>.2 _⟩
  exact (Finset.card_map _).trans_le (hk c0 hc0).1

open Proofs.Clauses in
lemma big_card (h2 : B.Dk.ZeroOne 2) :
    ∀ δ ∈ big B.Dk (cnfOf B.Dk.Ck), δ.card = 0 := by
  intro δ hδ
  have hδ' := List.mem_filter.1 hδ
  have hG : δ ∈ cnfOf B.Dk.Ck := by
    have := hδ'.1
    simp only [ds, Finset.mem_toList, Finset.mem_filter] at this
    exact this.1
  have := isKCNF_cnfOf 2 B.Dk.Ck (fun c hc => (h2 c hc).1) δ hG
  have h3 := hδ'.2
  simp only [decide_eq_true_eq] at h3
  omega

open Proofs.Clauses in
lemma k2_S (h2 : B.Dk.ZeroOne 2) : B.k2.S = B.S := by
  show (leafData B.Dk (cnfOf B.Dk.Ck)).S + B.F.length = B.Dk.D.S + B.F.length
  have hw := leaf_totalWidth B.Dk (cnfOf B.Dk.Ck)
  have h0 : ((big B.Dk (cnfOf B.Dk.Ck)).map fun δ => (δ.image Prod.fst).card).sum = 0 := by
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨δ, hδ, rfl⟩ := List.mem_map.1 hx
    rw [Finset.card_eq_zero.2 (Finset.card_eq_zero.1 (big_card B h2 δ hδ) ▸ Finset.image_empty _)]
  rw [h0, add_zero] at hw
  unfold ComponentRCSPInstance.S
  rw [hw]
  rfl

open Proofs.Clauses in
lemma k2_arity (Bd : ℕ) (hA : B.Dk.D.Arity Bd) (h2 : B.Dk.ZeroOne 2) : B.k2.Dk.D.Arity Bd := by
  intro c hc
  rcases List.mem_append.1 hc with hc | hc
  · exact hA c hc
  · obtain ⟨δ, hδ, rfl⟩ := List.mem_map.1 hc
    have h0 : δ = ∅ := Finset.card_eq_zero.1 (big_card B h2 δ hδ)
    show (δ.image Prod.fst).card ≤ Bd
    rw [h0, Finset.image_empty, Finset.card_empty]
    exact Nat.zero_le _

open Proofs.Clauses in
lemma k2_weight (h2 : B.Dk.ZeroOne 2) (φ : Fin B.Dk.D.I.nX → Bool) :
    B.k2.Dk.weight φ = B.Dk.weight φ := by
  show (leafData B.Dk (cnfOf B.Dk.Ck)).weight φ * ([] : List ℚ).prod = _
  rw [List.prod_nil, mul_one, leaf_weight]
  unfold ComponentRCSPInstanceK.weight
  rw [prod_zeroOne B.Dk.Ck (fun c hc => (h2 c hc).2) φ]
  congr 1
  exact if_congr (sat_cnfOf B.Dk.Ck φ) rfl rfl

lemma k2_Phi (h2 : B.Dk.ZeroOne 2) (s h : ℤ) (a : Fin t → ℤ) : B.k2.Phi s h a = B.Phi s h a := by
  unfold VEData.Phi
  exact Finset.sum_congr rfl fun φ _ => k2_weight B h2 φ

end veR


end PaperII.Batch5.VertexEncProof

namespace PaperII.Batch5

open VertexEncProof in
/-- **lem:vertex-encoding (iii)**, reduction form. -/
theorem lemVertexEncodingIIIR : PaperII.Batch5.LemVertexEncodingIIIR := by
  intro C _ t A hinj hκ
  refine ⟨fun s h => (lhs_eq A s h).trans (rhs_eq A C hinj hκ s h).symm, fun j j' =>
    ⟨scW_S A j j', ?_, Bw_le A j j', clauses_len A j j', m_eq A j j', determined A j j',
      auxUsed A j j', xVeeExact A j j'⟩⟩
  rw [L_eq]
  have h1 := nV_le_S A hinj
  have h2 : A.F.length ≤ A.S := by unfold VEWide.WVEData.S; omega
  have h1' : (A.nV : ℝ) ≤ A.S := by exact_mod_cast h1
  have h2' : (A.F.length : ℝ) ≤ A.S := by exact_mod_cast h2
  linarith

end PaperII.Batch5

#print axioms PaperII.Batch5.lemVertexEncodingIIIR

namespace PaperII.Batch2

open Batch5.VertexEncProof in
/-- **lem:vertex-encoding (i), (ii)**, reduction form. -/
theorem lemVertexEncodingR : PaperII.Batch2.LemVertexEncodingR := by
  intro Bd C hB _ t A hA hinj hκ
  refine ⟨fun s h => identK A C hinj hκ s h, fun j j' => ⟨arityK A j j' Bd hB hA, S_leK A j j' hinj,
    clauses_len (toW A) j j', rfl, List.length_map _, fun k hk => zeroOneK A j j' k hk⟩,
    fun h2 => ⟨rfl, k2_S A h2, k2_arity A Bd hA h2, fun s h a => k2_Phi A h2 s h a⟩⟩

end PaperII.Batch2

#print axioms PaperII.Batch2.lemVertexEncodingR
