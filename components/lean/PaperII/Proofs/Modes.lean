/-
Paper II, `cor:modes`, reduction form: proof of `PaperII.Batch4.CorModesR`. Does not depend on
`TandonHyp`.

Informal proof (technical report; main.tex, tab:enc-directed): the assignments of nonzero weight
are the selections (`x_{e,μ} = 1[σ(e) = μ]`, `y_{e,j} = 1[σ(e) ≤ j]`, the bits, `z_i = 1`), with
weight `wt(σ)`; `D_φ` is `H` on the selected pairs, whose arcs are the active precedences. (a) is
`P_Π` of thm:directed (i) refined by lem:size-cost. (b): by the proof of thm:directed (i),
`F_h(q) = (-1)^n Σ_σ wt(σ) Ω̄_{D_σ}(q)`; with `Ω̄(q) = Σ_j C(q, j) N_j` the alternating sum is
`N_n(D_σ)`, the number of linear orders compatible with `σ`.
-/
import PaperII.Proofs.DirSizeCost
import PaperII.Proofs.DirectedScalar

namespace PaperII.Batch4.Proofs.Modes

open PaperII PaperII.Batch1 PaperII.Batch2 PaperII.Batch3 PaperII.Batch4 PaperII.Batch4.DirSC Finset
open PaperII.Proofs.Reciprocity (cnt Valid rel src_nonempty acyclic_mono cnt_succ blocks_true
  adjIn_coe)

/-! ### Linear extensions of acyclic graphs -/

section ext

variable {V : Type} [Fintype V] (D : Digraph V)

lemma strict_of_valid {U : Finset V} {j : ℕ} {a : U → Fin j} (ha : ∀ u v : U, D.Adj u v → a u < a v)
    {u v : V} (h : Relation.TransGen (adjIn D (↑U : Set V)) u v) :
    ∃ hu : u ∈ U, ∃ hv : v ∈ U, a ⟨u, hu⟩ < a ⟨v, hv⟩ := by
  induction h with
  | single hab =>
    obtain ⟨h1, h2, h3⟩ := (adjIn_coe D).1 hab
    exact ⟨h1, h2, ha ⟨_, h1⟩ ⟨_, h2⟩ h3⟩
  | tail _ hbc ih =>
    obtain ⟨hu, hb, hlt⟩ := ih
    obtain ⟨h1, h2, h3⟩ := (adjIn_coe D).1 hbc
    exact ⟨hu, h2, hlt.trans (ha ⟨_, h1⟩ ⟨_, h2⟩ h3)⟩

lemma acyclic_of_strict {U : Finset V} {j : ℕ} (a : U → Fin j)
    (ha : ∀ u v : U, D.Adj u v → a u < a v) : AcyclicOn D (↑U : Set V) := by
  intro u hu
  obtain ⟨h1, h2, hlt⟩ := strict_of_valid D ha hu
  exact lt_irrefl _ hlt

theorem cnt_pos (U : Finset V) (h : AcyclicOn D (↑U : Set V)) : 0 < cnt D true U U.card := by
  classical
  induction hU : U.card generalizing U with
  | zero =>
    rw [Finset.card_eq_zero] at hU
    subst hU
    unfold cnt
    refine Finset.card_pos.2 ⟨fun x => absurd x.2 (Finset.notMem_empty _), ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun y => y.elim0, fun u => absurd u.2 (Finset.notMem_empty _)⟩
  | succ k ih =>
    have hne : U.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨v, hv⟩ := src_nonempty D h hne
    have hB : {v} ∈ PaperII.Proofs.Reciprocity.blocks D true U := by
      rw [blocks_true]
      simp only [Finset.mem_erase, Finset.mem_powerset, Finset.singleton_subset_iff]
      exact ⟨Finset.singleton_ne_empty v, hv⟩
    rw [cnt_succ]
    have hvU : v ∈ U := (Finset.mem_filter.1 hv).1
    have hc : (U \ {v}).card = k := by
      rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.2 hvU)]; simp [hU]
    have := ih (U \ {v}) (acyclic_mono D Finset.sdiff_subset h) hc
    exact lt_of_lt_of_le this (Finset.single_le_sum (f := fun B => cnt D true (U \ B) k)
      (fun _ _ => Nat.zero_le _) hB)

end ext

/-! ### Selected pairs and compatible orders -/

variable (Md : ModeData)

/-- The selected pairs `(e, σ(e))` (flat indices). -/
def Usel (σ : Md.Sel) : Finset (Fin Md.N) := univ.image fun e => Md.flat ⟨e, σ.1 e⟩

lemma active_iff (σ : Md.Sel) (p : Σ e : Fin Md.n, Fin (Md.km e)) :
    σ.1 p.1 = p.2 ↔ (⟨p.1, σ.1 p.1⟩ : Σ e : Fin Md.n, Fin (Md.km e)) = p := by
  obtain ⟨e, μ⟩ := p
  simp

lemma flat_inj {p p' : Σ e : Fin Md.n, Fin (Md.km e)} (h : Md.flat p = Md.flat p') : p = p' :=
  finSigmaFinEquiv.injective h

lemma mem_Usel (σ : Md.Sel) (p : Σ e : Fin Md.n, Fin (Md.km e)) :
    Md.flat p ∈ Usel Md σ ↔ σ.1 p.1 = p.2 := by
  rw [active_iff]
  simp only [Usel, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨e, he⟩
    have := flat_inj Md he
    subst this; rfl
  · intro h; exact ⟨p.1, by rw [h]⟩

lemma flat_symm (u : Fin Md.N) : Md.flat (finSigmaFinEquiv.symm u) = u :=
  finSigmaFinEquiv.apply_symm_apply u

lemma Usel_rep (σ : Md.Sel) {u : Fin Md.N} (hu : u ∈ Usel Md σ) :
    u = Md.flat ⟨(finSigmaFinEquiv.symm u).1, σ.1 (finSigmaFinEquiv.symm u).1⟩ := by
  have h := (mem_Usel Md σ (finSigmaFinEquiv.symm u)).1 (by rw [flat_symm]; exact hu)
  rw [(active_iff Md σ _).1 h, flat_symm]

lemma card_Usel (σ : Md.Sel) : (Usel Md σ).card = Md.n := by
  rw [Usel, Finset.card_image_of_injective]
  · simp
  · intro e e' h
    have := flat_inj Md h
    exact (Sigma.mk.inj_iff.1 this).1

lemma prec_adj (u v : Fin Md.N) : Md.prec.Adj u v ↔
    ∃ pr ∈ Md.A, Md.flat pr.1 = u ∧ Md.flat pr.2 = v := by
  show decide _ = true ↔ _
  simp [Prod.ext_iff]

/-! ### The encoding of selections -/

/-- The assignment of a selection. -/
def enc (σ : Md.Sel) : Fin (Md.N + Md.b + Md.N + Md.Rs.length) → Bool :=
  Fin.addCases (Fin.addCases (Md.atoms σ)
    (fun i => decide (σ.1 (finSigmaFinEquiv.symm i).1 ≤ (finSigmaFinEquiv.symm i).2)))
    (fun _ => true)

lemma symm_flat (p : Σ e : Fin Md.n, Fin (Md.km e)) : finSigmaFinEquiv.symm (Md.flat p) = p :=
  finSigmaFinEquiv.symm_apply_apply p

lemma enc_vx (σ : Md.Sel) (i : Fin Md.N) : enc Md σ (Md.vx i) =
    decide (σ.1 (finSigmaFinEquiv.symm i).1 = (finSigmaFinEquiv.symm i).2) := by
  simp [enc, ModeData.vx, ModeData.atoms]

lemma enc_px (σ : Md.Sel) (e : Fin Md.n) (μ : Fin (Md.km e)) :
    enc Md σ (Md.px e μ) = decide (σ.1 e = μ) := by
  rw [ModeData.px, enc_vx, symm_flat]

lemma enc_py (σ : Md.Sel) (e : Fin Md.n) (μ : Fin (Md.km e)) :
    enc Md σ (Md.py e μ) = decide (σ.1 e ≤ μ) := by
  simp only [enc, ModeData.py, ModeData.vy, Fin.addCases_left, Fin.addCases_right]
  rw [symm_flat]

lemma enc_vz (σ : Md.Sel) (i : Fin Md.Rs.length) : enc Md σ (Md.vz i) = true := by
  simp [enc, ModeData.vz]

/-- The atoms read off an assignment. -/
def atomsOf (φ : Fin (Md.N + Md.b + Md.N + Md.Rs.length) → Bool) : Fin (Md.N + Md.b) → Bool :=
  fun a => φ (Fin.castAdd Md.Rs.length (Fin.castAdd Md.N a))

lemma atomsOf_enc (σ : Md.Sel) : atomsOf Md (enc Md σ) = Md.atoms σ := by
  funext a; simp [atomsOf, enc]


section mem
variable {Md}

lemma mem1 {e : Fin Md.n} {μ μ' : Fin (Md.km e)} (h : μ < μ') :
    (⟨Md.px e μ, false, Md.px e μ', false⟩ : Clause _) ∈ Md.clauses := by
  simp only [ModeData.clauses, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and,
    List.mem_map, List.mem_filter]
  exact Or.inl (Or.inl ⟨e, Or.inl ⟨μ, μ', by simpa using h, rfl⟩⟩)

lemma mem2 (e : Fin Md.n) (j : Fin (Md.km e)) :
    (⟨Md.px e j, false, Md.py e j, true⟩ : Clause _) ∈ Md.clauses := by
  simp only [ModeData.clauses, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and]
  exact Or.inl (Or.inl ⟨e, Or.inr ⟨j, by simp⟩⟩)

lemma mem3 (e : Fin Md.n) (j : Fin (Md.km e)) (hj : (j : ℕ) ≠ 0) :
    (⟨Md.py e (ModeData.pred j), false, Md.py e j, true⟩ : Clause _) ∈ Md.clauses := by
  simp only [ModeData.clauses, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and]
  exact Or.inl (Or.inl ⟨e, Or.inr ⟨j, by simp [hj]⟩⟩)

lemma mem4 (e : Fin Md.n) (j : Fin (Md.km e)) (hj : (j : ℕ) = 0) :
    (⟨Md.py e j, false, Md.px e j, true⟩ : Clause _) ∈ Md.clauses := by
  simp only [ModeData.clauses, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and]
  exact Or.inl (Or.inl ⟨e, Or.inr ⟨j, by simp [hj]⟩⟩)

lemma mem5 (e : Fin Md.n) (j : Fin (Md.km e)) (hj : (j : ℕ) + 1 = Md.km e) :
    (⟨Md.py e j, true, Md.py e j, true⟩ : Clause _) ∈ Md.clauses := by
  simp only [ModeData.clauses, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and]
  exact Or.inl (Or.inl ⟨e, Or.inr ⟨j, by simp [hj]⟩⟩)

lemma memZ (i : Fin Md.Rs.length) :
    (⟨Md.vz i, true, Md.vz i, true⟩ : Clause _) ∈ Md.clauses := by
  simp only [ModeData.clauses, List.mem_append, List.mem_map, List.mem_finRange, true_and]
  exact Or.inr ⟨i, rfl⟩

lemma memK {cl : Clause (Md.N + Md.b)} (h : cl ∈ Md.K) :
    liftCl Md.Rs.length (liftCl Md.N cl) ∈ Md.clauses := by
  simp only [ModeData.clauses, List.mem_append, List.mem_map]
  exact Or.inl (Or.inr ⟨cl, h, rfl⟩)

lemma memC (e : Fin Md.n) (j : Fin (Md.km e)) (hj : (j : ℕ) ≠ 0) :
    bcOf {Md.py e (ModeData.pred j), Md.py e j, Md.px e j} (fun φ =>
        if φ (Md.py e j) && !φ (Md.py e (ModeData.pred j)) && !φ (Md.px e j) then 0 else 1) ∈
      Md.cons := by
  simp only [ModeData.cons, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and,
    List.mem_map, List.mem_filter]
  exact Or.inl ⟨e, j, by simpa using hj, rfl⟩

lemma memR {R : BoolConstraint (Md.N + Md.b) ℚ} (h : R ∈ Md.Rs) :
    liftC Md.Rs.length (liftC Md.N R) ∈ Md.cons := by
  simp only [ModeData.cons, List.mem_append, List.mem_map]
  exact Or.inr ⟨R, h, rfl⟩

end mem


section eval
variable {Md}
variable (φ : Fin (Md.N + Md.b + Md.N + Md.Rs.length) → Bool)

lemma memC_val (e : Fin Md.n) (j : Fin (Md.km e)) :
    (bcOf {Md.py e (ModeData.pred j), Md.py e j, Md.px e j} (fun φ =>
        if φ (Md.py e j) && !φ (Md.py e (ModeData.pred j)) && !φ (Md.px e j) then 0 else 1)).f
      (fun x => φ x) =
      if φ (Md.py e j) && !φ (Md.py e (ModeData.pred j)) && !φ (Md.px e j) then 0 else 1 := by
  simp [bcOf]

lemma liftCl_holds (cl : Clause (Md.N + Md.b)) :
    (liftCl Md.Rs.length (liftCl Md.N cl)).holds φ ↔ cl.holds (atomsOf Md φ) := Iff.rfl

lemma liftC_val (R : BoolConstraint (Md.N + Md.b) ℚ) :
    (liftC Md.Rs.length (liftC Md.N R)).f (fun x => φ x) = R.f (fun x => atomsOf Md φ x) := rfl

end eval


section decode
variable {Md}
variable {φ : Fin (Md.N + Md.b + Md.N + Md.Rs.length) → Bool}

lemma decode_event (hk : ∀ e, 1 ≤ Md.km e) (hcl : ∀ c ∈ Md.clauses, c.holds φ)
    (hc : ∀ c ∈ Md.cons, c.f (fun x => φ x) ≠ 0) (e : Fin Md.n) :
    ∃ j0 : Fin (Md.km e), (∀ μ, φ (Md.px e μ) = true ↔ μ = j0) ∧
      (∀ j, φ (Md.py e j) = true ↔ j0 ≤ j) := by
  classical
  set T := univ.filter fun j : Fin (Md.km e) => φ (Md.py e j) = true with hT
  have hne : T.Nonempty := by
    have hke := hk e
    let jl : Fin (Md.km e) := ⟨Md.km e - 1, by omega⟩
    refine ⟨jl, ?_⟩
    have := hcl _ (mem5 e jl (by simp [jl]; omega))
    simp only [Clause.holds, or_self] at this
    simpa [hT] using this
  set j0 := T.min' hne
  have hy0 : φ (Md.py e j0) = true := by
    have := T.min'_mem hne; simpa [hT] using this
  have hmin : ∀ j, φ (Md.py e j) = true → j0 ≤ j := fun j hj =>
    T.min'_le j (by simpa [hT] using hj)
  have hup : ∀ (d : ℕ) (j : Fin (Md.km e)), (j : ℕ) = j0 + d → φ (Md.py e j) = true := by
    intro d
    induction d with
    | zero => intro j hj; rwa [show j = j0 from Fin.ext (by simpa using hj)]
    | succ d ih =>
      intro j hj
      have hj0 : (j : ℕ) ≠ 0 := by omega
      have hp := ih (ModeData.pred j) (by simp [ModeData.pred]; omega)
      have := hcl _ (mem3 e j hj0)
      simp only [Clause.holds, hp] at this
      simpa using this
  have hx0 : φ (Md.px e j0) = true := by
    by_cases h0 : (j0 : ℕ) = 0
    · have := hcl _ (mem4 e j0 h0)
      simp only [Clause.holds, hy0] at this
      simpa using this
    · have hpred : φ (Md.py e (ModeData.pred j0)) = false := by
        by_contra h
        have := hmin _ (by simpa using h)
        rw [Fin.le_def] at this; simp [ModeData.pred] at this; omega
      have := hc _ (memC e j0 h0)
      rw [memC_val] at this
      by_contra hx
      simp [hy0, hpred, hx] at this
  refine ⟨j0, fun μ => ⟨fun hμ => ?_, fun h => h ▸ hx0⟩, fun j => ⟨hmin j, fun h => ?_⟩⟩
  · by_contra hne'
    rcases lt_or_gt_of_ne hne' with hlt | hlt
    · have := hcl _ (mem1 hlt)
      simp [Clause.holds, hμ, hx0] at this
    · have := hcl _ (mem1 hlt)
      simp [Clause.holds, hμ, hx0] at this
  · exact hup (j - j0) j (by rw [Fin.le_def] at h; omega)

lemma decode (hk : ∀ e, 1 ≤ Md.km e) (hcl : ∀ c ∈ Md.clauses, c.holds φ)
    (hc : ∀ c ∈ Md.cons, c.f (fun x => φ x) ≠ 0) : ∃ σ : Md.Sel, enc Md σ = φ := by
  choose j0 hx hy using decode_event hk hcl hc
  refine ⟨(j0, fun i => φ (Fin.castAdd Md.Rs.length (Fin.castAdd Md.N (Fin.natAdd Md.N i)))), ?_⟩
  funext x
  refine Fin.addCases (fun x => ?_) (fun z => ?_) x
  · refine Fin.addCases (fun x => ?_) (fun y => ?_) x
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) x
      · have h1 := enc_vx Md (j0, fun i => φ (Fin.castAdd Md.Rs.length (Fin.castAdd Md.N
          (Fin.natAdd Md.N i)))) i
        simp only [ModeData.vx] at h1
        rw [h1]
        have h2 := hx (finSigmaFinEquiv.symm i).1 (finSigmaFinEquiv.symm i).2
        have h3 : Md.px (finSigmaFinEquiv.symm i).1 (finSigmaFinEquiv.symm i).2 =
            Fin.castAdd Md.Rs.length (Fin.castAdd Md.N (Fin.castAdd Md.b i)) := by
          simp [ModeData.px, ModeData.vx, ModeData.flat]
        rw [h3] at h2
        by_cases h : φ (Fin.castAdd Md.Rs.length (Fin.castAdd Md.N (Fin.castAdd Md.b i))) = true
        · rw [h]; simpa using (h2.1 h).symm
        · rw [Bool.not_eq_true] at h; rw [h]
          simp only [decide_eq_false_iff_not]
          intro h'; exact absurd (h2.2 h'.symm) (by simp [h])
      · simp [enc, ModeData.atoms]
    · have h1 := enc_py Md (j0, fun i => φ (Fin.castAdd Md.Rs.length (Fin.castAdd Md.N
          (Fin.natAdd Md.N i)))) (finSigmaFinEquiv.symm y).1 (finSigmaFinEquiv.symm y).2
      have h3 : Md.py (finSigmaFinEquiv.symm y).1 (finSigmaFinEquiv.symm y).2 =
          Fin.castAdd Md.Rs.length (Fin.natAdd (Md.N + Md.b) y) := by
        simp [ModeData.py, ModeData.vy, ModeData.flat]
      rw [h3] at h1
      rw [h1]
      have h2 := hy (finSigmaFinEquiv.symm y).1 (finSigmaFinEquiv.symm y).2
      rw [h3] at h2
      by_cases h : φ (Fin.castAdd Md.Rs.length (Fin.natAdd (Md.N + Md.b) y)) = true
      · rw [h]; simpa using h2.1 h
      · rw [Bool.not_eq_true] at h; rw [h]
        simp only [decide_eq_false_iff_not]
        intro h'; exact absurd (h2.2 h') (by simp [h])
  · have := hcl _ (memZ z)
    simp only [Clause.holds, or_self] at this
    simp only [enc, Fin.addCases_right]
    exact this.symm

end decode


section encode
variable {Md}

lemma enc_clauses (σ : Md.Sel) :
    (∀ c ∈ Md.clauses, c.holds (enc Md σ)) ↔ ∀ cl ∈ Md.K, cl.holds (Md.atoms σ) := by
  constructor
  · intro h cl hcl
    have := h _ (memK hcl)
    rwa [liftCl_holds, atomsOf_enc] at this
  · intro h c hc
    simp only [ModeData.clauses, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and,
      List.mem_map, List.mem_filter] at hc
    rcases hc with ((⟨e, ⟨μ, μ', hμ, rfl⟩ | ⟨j, hj⟩⟩ | ⟨cl, hcl, rfl⟩) | ⟨i, rfl⟩)
    · simp only [decide_eq_true_eq] at hμ
      simp only [Clause.holds, enc_px]
      by_cases h1 : σ.1 e = μ
      · right; simp only [decide_eq_false_iff_not]; rintro rfl; exact lt_irrefl _ (h1 ▸ hμ)
      · left; simpa using h1
    · simp only [List.mem_append, List.mem_cons, List.mem_ite_nil_right, List.not_mem_nil,
        or_false] at hj
      rcases hj with ((rfl | ⟨hj0, rfl⟩) | ⟨hj0, rfl⟩) | ⟨hj0, rfl⟩
      · simp only [Clause.holds, enc_px, enc_py]
        by_cases h1 : σ.1 e = j
        · right; simp [h1]
        · left; simpa using h1
      · simp only [Clause.holds, enc_py]
        by_cases h1 : σ.1 e ≤ j
        · right; simpa using h1
        · left; simp only [decide_eq_false_iff_not]; intro h2
          exact h1 (le_trans h2 (by rw [Fin.le_def]; simp [ModeData.pred]))
      · simp only [Clause.holds, enc_py, enc_px]
        by_cases h1 : σ.1 e ≤ j
        · right; simp only [decide_eq_true_eq]
          exact Fin.ext (by rw [Fin.le_def] at h1; omega)
        · left; simpa using h1
      · simp only [Clause.holds, enc_py, or_self, decide_eq_true_eq]
        rw [Fin.le_def]; have := (σ.1 e).isLt; omega
    · rw [liftCl_holds, atomsOf_enc]; exact h cl hcl
    · simp [Clause.holds, enc_vz]

lemma enc_cons (σ : Md.Sel) :
    (Md.cons.map fun c => c.f fun x => enc Md σ x).prod =
      (Md.Rs.map fun R => R.f fun x => Md.atoms σ x).prod := by
  unfold ModeData.cons
  rw [List.map_append, List.prod_append, List.map_map]
  have h1 : ∀ c ∈ ((List.finRange Md.n).flatMap fun e =>
      ((List.finRange (Md.km e)).filter fun j : Fin (Md.km e) => (j : ℕ) ≠ 0).map fun j =>
        bcOf {Md.py e (ModeData.pred j), Md.py e j, Md.px e j} fun φ =>
          if φ (Md.py e j) && !φ (Md.py e (ModeData.pred j)) && !φ (Md.px e j) then 0 else 1),
      c.f (fun x => enc Md σ x) = 1 := by
    intro c hc
    simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
      List.mem_filter] at hc
    obtain ⟨e, j, hj, rfl⟩ := hc
    simp only [decide_eq_true_eq] at hj
    rw [memC_val, enc_py, enc_py, enc_px]
    by_cases h1 : σ.1 e ≤ j
    · by_cases h2 : σ.1 e ≤ ModeData.pred j
      · simp [h2]
      · have : σ.1 e = j := by
          rw [Fin.le_def] at h1 h2; simp [ModeData.pred] at h2; exact Fin.ext (by omega)
        simp [this]
    · simp [h1]
  rw [List.prod_eq_one (by
    intro x hx
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
    exact h1 c hc), one_mul]
  congr 1
  refine List.map_congr_left fun R _ => ?_
  simp only [Function.comp_apply, liftC_val, atomsOf_enc]

lemma weight_enc (r : Fin Md.N) (σ : Md.Sel) : (Md.base r).D.weight (enc Md σ) = Md.wt σ := by
  unfold ComponentRCSPInstance.weight BoolInst.weight ModeData.wt
  have e1 := enc_cons σ
  have e2 := enc_clauses σ
  show (if ∀ c ∈ Md.clauses, c.holds (enc Md σ) then (1 : ℚ) else 0) *
    (Md.cons.map fun c => c.f fun x => enc Md σ x).prod = _
  rw [e1]
  congr 1
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (e2.1 h1) h2
  · exact absurd (e2.2 h2) h1
  · rfl

lemma enc_inj : Function.Injective (enc Md) := by
  intro σ σ' h
  have h1 : ∀ e, σ.1 e = σ'.1 e := by
    intro e
    have := congrFun h (Md.px e (σ.1 e))
    rw [enc_px, enc_px] at this
    exact ((by simpa using this) : σ'.1 e = σ.1 e).symm
  have h2 : ∀ i, σ.2 i = σ'.2 i := by
    intro i
    have := congrFun h (Fin.castAdd Md.Rs.length (Fin.castAdd Md.N (Fin.natAdd Md.N i)))
    simpa [enc, ModeData.atoms] using this
  exact Prod.ext (funext h1) (funext h2)

end encode


/-! ### Compatible orders, (a) and (b) -/

/-- The order of a valid map on the selected pairs. -/
def toOrd (σ : Md.Sel) (a : Usel Md σ → Fin Md.n) : Fin Md.n → Fin Md.n :=
  fun e => a ⟨Md.flat ⟨e, σ.1 e⟩, (mem_Usel Md σ _).2 rfl⟩

/-- The map on the selected pairs of an order. -/
def ofOrd (σ : Md.Sel) (π : Fin Md.n → Fin Md.n) : Usel Md σ → Fin Md.n :=
  fun u => π (finSigmaFinEquiv.symm u.1).1

lemma ofOrd_flat (σ : Md.Sel) (π : Fin Md.n → Fin Md.n) (p : Σ e : Fin Md.n, Fin (Md.km e))
    (hp : Md.flat p ∈ Usel Md σ) : ofOrd Md σ π ⟨Md.flat p, hp⟩ = π p.1 := by
  simp [ofOrd, symm_flat]

lemma toOrd_ofOrd (σ : Md.Sel) (π : Fin Md.n → Fin Md.n) : toOrd Md σ (ofOrd Md σ π) = π := by
  funext e; simp [toOrd, ofOrd_flat]

lemma ofOrd_toOrd (σ : Md.Sel) (a : Usel Md σ → Fin Md.n) : ofOrd Md σ (toOrd Md σ a) = a := by
  funext u
  simp only [ofOrd, toOrd]
  congr 1
  exact Subtype.ext (Usel_rep Md σ u.2).symm

lemma valid_iff (σ : Md.Sel) (π : Fin Md.n → Fin Md.n) :
    Valid Md.prec true (Usel Md σ) (ofOrd Md σ π) ↔ Md.Compatible σ π := by
  constructor
  · rintro ⟨hs, ha⟩
    have hsurj : Function.Surjective π := by
      intro k
      obtain ⟨u, hu⟩ := hs k
      exact ⟨_, hu⟩
    refine ⟨⟨Finite.injective_iff_surjective.2 hsurj, hsurj⟩, fun pr hpr h1 h2 => ?_⟩
    have hu := (mem_Usel Md σ pr.1).2 h1
    have hv := (mem_Usel Md σ pr.2).2 h2
    have := ha ⟨_, hu⟩ ⟨_, hv⟩ ((prec_adj Md _ _).2 ⟨pr, hpr, rfl, rfl⟩)
    simp only [rel, ofOrd_flat] at this
    exact this
  · rintro ⟨hb, hc⟩
    refine ⟨fun k => ?_, fun u v huv => ?_⟩
    · obtain ⟨e, he⟩ := hb.2 k
      exact ⟨⟨_, (mem_Usel Md σ ⟨e, σ.1 e⟩).2 rfl⟩, by rw [ofOrd_flat]; exact he⟩
    · obtain ⟨pr, hpr, h1, h2⟩ := (prec_adj Md _ _).1 huv
      obtain ⟨u, hu⟩ := u
      obtain ⟨v, hv⟩ := v
      simp only at h1 h2
      subst h1 h2
      simp only [rel, ofOrd_flat]
      exact hc pr hpr ((mem_Usel Md σ _).1 hu) ((mem_Usel Md σ _).1 hv)

theorem cnt_eq_numOrders (σ : Md.Sel) : cnt Md.prec true (Usel Md σ) Md.n = Md.numOrders σ := by
  classical
  unfold cnt ModeData.numOrders
  refine Finset.card_bij' (fun a _ => toOrd Md σ a) (fun π _ => ofOrd Md σ π) ?_ ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    rw [← valid_iff, ofOrd_toOrd]; exact ha
  · intro π hπ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
    exact (valid_iff Md σ π).2 hπ
  · intro a _; exact ofOrd_toOrd Md σ a
  · intro π _; exact toOrd_ofOrd Md σ π

theorem acyclic_iff (σ : Md.Sel) :
    AcyclicOn Md.prec (↑(Usel Md σ) : Set (Fin Md.N)) ↔ ∃ π, Md.Compatible σ π := by
  classical
  constructor
  · intro h
    have := cnt_pos Md.prec (Usel Md σ) h
    rw [card_Usel, cnt_eq_numOrders] at this
    obtain ⟨π, hπ⟩ := Finset.card_pos.1 this
    exact ⟨π, (Finset.mem_filter.1 hπ).2⟩
  · rintro ⟨π, hπ⟩
    exact acyclic_of_strict Md.prec (ofOrd Md σ π) ((valid_iff Md σ π).2 hπ).2


section partA
open PaperII.Batch4.DirSC

variable {Md}

lemma weight_ne_zero (r : Fin Md.N) (hk : ∀ e, 1 ≤ Md.km e)
    {φ : Fin (Md.N + Md.b + Md.N + Md.Rs.length) → Bool} (hw : (Md.base r).D.weight φ ≠ 0) :
    ∃ σ, enc Md σ = φ := by
  classical
  unfold ComponentRCSPInstance.weight BoolInst.weight at hw
  rw [mul_ne_zero_iff] at hw
  obtain ⟨h1, h2⟩ := hw
  refine decode hk (fun c hc => ?_) (fun c hc h0 => ?_)
  · split_ifs at h1 with hh
    · exact hh c hc
    · exact absurd rfl h1
  · exact h2 (List.prod_eq_zero (List.mem_map.2 ⟨c, hc, h0⟩))

lemma Wset_enc (r : Fin Md.N) (σ : Md.Sel) :
    Wset (Md.base r) Md.vx true (enc Md σ) = Usel Md σ := by
  ext i
  simp only [Wset, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [enc_vx, ← flat_symm Md i, mem_Usel, flat_symm]
  simp

lemma sel_enc (r : Fin Md.N) (σ : Md.Sel) :
    (Md.base r).sel (enc Md σ) = (↑(Usel Md σ) : Set (Fin Md.N)) := by
  refine Set.ext fun (i : Fin Md.N) => ?_
  show enc Md σ (Md.vx i) = true ↔ i ∈ Usel Md σ
  rw [enc_vx, ← flat_symm Md i, mem_Usel, flat_symm]
  simp

lemma cost_Usel (σ : Md.Sel) :
    ∑ i ∈ Usel Md σ, Md.κ (finSigmaFinEquiv.symm i) = Md.cost σ := by
  rw [Usel, Finset.sum_image]
  · simp [ModeData.cost, symm_flat]
  · intro e _ e' _ h
    exact (Sigma.mk.inj_iff.1 (flat_inj Md h)).1

theorem partA (C : ℕ) (r : Fin Md.N) (hk : ∀ e, 1 ≤ Md.km e) (hκ : ∀ p, Md.κ p ≤ Md.N ^ C)
    (h : ℤ) : Md.sumA h =
      MvPolynomial.constantCoeff (scSum Md.N C Md.n h (Md.inst r) .acyclic) := by
  classical
  have hκ' : ∀ i : Fin Md.N, Md.κ (finSigmaFinEquiv.symm i) ≤ Md.N ^ C := fun i => hκ _
  rw [show Md.inst r = fun j j' => scDir (Md.base r) Md.vx true
      (fun i => Md.κ (finSigmaFinEquiv.symm i)) j j' from rfl,
    scSum_scDir (Md.base r) Md.vx true _ Md.N C
      (Wset_card_le _ _ _ Md.N le_rfl) (Wset_cost_le _ _ _ _ Md.N C le_rfl hκ'),
    constantCoeff_sum0]
  unfold ModeData.sumA
  rw [Finset.sum_filter]
  refine Fintype.sum_of_injective (enc Md) enc_inj _ _ (fun φ hφ => ?_) (fun σ => ?_)
  · by_contra hne
    have hw : (Md.base r).D.weight φ ≠ 0 := by
      intro h0; apply hne; simp [h0]
    obtain ⟨σ, rfl⟩ := weight_ne_zero r hk hw
    exact hφ ⟨σ, rfl⟩
  · rw [Wset_enc r σ, sel_enc, card_Usel, cost_Usel, weight_enc]
    simp only [DirData.holds]
    exact if_congr ⟨fun ⟨a, b⟩ => ⟨(acyclic_iff Md σ).2 b, trivial, a⟩,
      fun ⟨a, _, b⟩ => ⟨b, (acyclic_iff Md σ).1 a⟩⟩ rfl rfl

end partA


section partB
open PaperII.Batch4.DirSC PaperII.Batch2.DirectedScalar
lemma alt_choose (n j : ℕ) (hj : j ≤ n) :
    ∑ i ∈ range (n + 1), (-1 : ℚ) ^ (n - i) * (n.choose i : ℚ) * (i.choose j : ℚ) =
      if j = n then 1 else 0 := by
  rw [← Finset.sum_range_add_sum_Ico _ (show j ≤ n + 1 by omega)]
  rw [Finset.sum_eq_zero (s := range j) (fun i hi => by
    rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.1 hi)]; simp), zero_add,
    Finset.sum_Ico_eq_sum_range]
  have e : ∀ k ∈ range (n + 1 - j), (-1 : ℚ) ^ (n - (j + k)) * (n.choose (j + k) : ℚ) *
      ((j + k).choose j : ℚ) = (n.choose j : ℚ) * (1 ^ k * (-1) ^ ((n - j) - k) * ((n - j).choose k : ℚ)) := by
    intro k hk
    have h1 : n.choose (j + k) * (j + k).choose j = n.choose j * (n - j).choose k := by
      rw [Nat.choose_mul (by omega)]; congr 2; omega
    have h2 : n - (j + k) = n - j - k := by omega
    rw [h2, mul_assoc, ← Nat.cast_mul, h1, Nat.cast_mul]; ring
  rw [Finset.sum_congr rfl e, ← Finset.mul_sum, show n + 1 - j = (n - j) + 1 by omega,
    ← add_pow]
  norm_num
  by_cases h : j = n
  · subst h; simp
  · simp [h, zero_pow (show n - j ≠ 0 by omega)]

lemma binom_inv (n : ℕ) (c : ℕ → ℚ) :
    ∑ i ∈ range (n + 1), (-1 : ℚ) ^ (n - i) * (n.choose i : ℚ) *
      ∑ j ∈ range (n + 1), (i.choose j : ℚ) * c j = c n := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have : ∀ j ∈ range (n + 1), ∑ i ∈ range (n + 1), (-1 : ℚ) ^ (n - i) * (n.choose i : ℚ) *
      ((i.choose j : ℚ) * c j) = (if j = n then 1 else 0) * c j := by
    intro j hj
    rw [← alt_choose n j (by simpa [Nat.lt_succ_iff] using hj), Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [Finset.sum_congr rfl this]
  simp

variable {Md}

lemma selU_enc (r : Fin Md.N) (σ : Md.Sel) : selU (Md.base r) (enc Md σ) = Usel Md σ := by
  exact Wset_enc r σ

lemma Z_inst (r : Fin Md.N) (j j' q : ℕ) :
    (Dir.inst (Md.inst r j j') .acyclic (fun i => i.elim0) 0 q).Z =
      ∑ φ, ((-1 : ℚ) ^ (selU (Md.base r) φ).card *
        (cntAll Md.prec true (selU (Md.base r) φ) q : ℚ)) *
        ((Md.base r).D.weight φ * ((j : ℚ) ^ (Wset (Md.base r) Md.vx true φ).card *
          (j' : ℚ) ^ (∑ i ∈ Wset (Md.base r) Md.vx true φ, Md.κ (finSigmaFinEquiv.symm i)))) := by
  rw [PaperII.Batch2.DirectedProof.Z_phi]
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [g_acyc]
  simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  exact congrArg₂ (· * ·) rfl (scDir_weight (Md.base r) Md.vx true _ j j' φ)

theorem Fh_eq (C : ℕ) (r : Fin Md.N) (hk : ∀ e, 1 ≤ Md.km e) (hκ : ∀ p, Md.κ p ≤ Md.N ^ C)
    (h : ℤ) (q : ℕ) : Md.Fh C r h q = ∑ σ : Md.Sel,
      if (Md.cost σ : ℤ) = h then Md.wt σ * ((-1 : ℚ) ^ Md.n *
        (cntAll Md.prec true (Usel Md σ) q : ℚ)) else 0 := by
  classical
  have hκ' : ∀ i : Fin Md.N, Md.κ (finSigmaFinEquiv.symm i) ≤ Md.N ^ C := fun i => hκ _
  unfold ModeData.Fh
  simp_rw [Z_inst, Finset.mul_sum]
  rw [Finset.sum_congr rfl fun j _ => Finset.sum_comm, Finset.sum_comm]
  have key : ∀ φ : Fin (Md.N + Md.b + Md.N + Md.Rs.length) → Bool,
      ∑ j ∈ Finset.Icc 1 (Md.N + 1), ∑ j' ∈ Finset.Icc 1 (Md.N ^ (C + 1) + 1),
        gamma Md.N C Md.n h j j' * (((-1 : ℚ) ^ (selU (Md.base r) φ).card *
          (cntAll Md.prec true (selU (Md.base r) φ) q : ℚ)) *
          ((Md.base r).D.weight φ * ((j : ℚ) ^ (Wset (Md.base r) Md.vx true φ).card *
            (j' : ℚ) ^ (∑ i ∈ Wset (Md.base r) Md.vx true φ, Md.κ (finSigmaFinEquiv.symm i))))) =
      ((-1 : ℚ) ^ (selU (Md.base r) φ).card *
          (cntAll Md.prec true (selU (Md.base r) φ) q : ℚ)) * (Md.base r).D.weight φ *
        (if ((Wset (Md.base r) Md.vx true φ).card : ℤ) = Md.n ∧
          ((∑ i ∈ Wset (Md.base r) Md.vx true φ, Md.κ (finSigmaFinEquiv.symm i) : ℕ) : ℤ) = h
          then 1 else 0) := by
    intro φ
    rw [← SizeCostProof.gamma_sum Md.N C Md.n h _ _
      (Wset_card_le (Md.base r) Md.vx true Md.N le_rfl φ)
      (Wset_cost_le (Md.base r) Md.vx true _ Md.N C le_rfl hκ' φ), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j' _ => by ring
  refine Eq.trans (Fintype.sum_congr _ _ key) ?_
  symm
  refine Fintype.sum_of_injective (enc Md) enc_inj _ _ (fun φ hφ => ?_) (fun σ => ?_)
  · have hw : (Md.base r).D.weight φ = 0 := by
      by_contra hw
      obtain ⟨σ, rfl⟩ := weight_ne_zero r hk hw
      exact hφ ⟨σ, rfl⟩
    rw [hw]; ring
  · rw [Wset_enc r σ, selU_enc, card_Usel, cost_Usel, weight_enc]
    by_cases hc : (Md.cost σ : ℤ) = h
    · simp only [hc, and_true, ite_true, Nat.cast_inj]
      ring_nf
      have hc' : (Usel Md σ).card = Md.n := card_Usel Md σ
      congr 2
      exact hc'.symm
    · simp [hc]

lemma alt_cntAll (σ : Md.Sel) :
    ∑ i ∈ Finset.range (Md.n + 1), (-1 : ℚ) ^ (Md.n - i) * (Md.n.choose i : ℚ) *
      (cntAll Md.prec true (Usel Md σ) i : ℚ) = Md.numOrders σ := by
  simp_rw [cntAll_eq, card_Usel]
  rw [binom_inv, cnt_eq_numOrders]

theorem partB (C : ℕ) (r : Fin Md.N) (hk : ∀ e, 1 ≤ Md.km e) (hκ : ∀ p, Md.κ p ≤ Md.N ^ C)
    (h : ℤ) : Md.sumB h = (-1 : ℚ) ^ Md.n * ∑ i ∈ Finset.range (Md.n + 1),
      (-1 : ℚ) ^ (Md.n - i) * (Md.n.choose i : ℚ) * Md.Fh C r h i := by
  classical
  unfold ModeData.sumB
  rw [Finset.sum_filter]
  simp_rw [Fh_eq C r hk hκ, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases hc : (Md.cost σ : ℤ) = h
  · simp only [hc, ite_true]
    have e : ∀ i ∈ Finset.range (Md.n + 1), (-1 : ℚ) ^ Md.n * ((-1) ^ (Md.n - i) *
        (Md.n.choose i : ℚ) * (Md.wt σ * ((-1) ^ Md.n * (cntAll Md.prec true (Usel Md σ) i : ℚ)))) =
        ((-1 : ℚ) ^ Md.n * (-1) ^ Md.n) * (Md.wt σ * ((-1) ^ (Md.n - i) * (Md.n.choose i : ℚ) *
          (cntAll Md.prec true (Usel Md σ) i : ℚ))) := fun i _ => by ring
    rw [Finset.sum_congr rfl e, ← mul_pow, show ((-1 : ℚ) * -1) = 1 by norm_num, one_pow]
    simp_rw [one_mul]
    rw [← Finset.mul_sum, alt_cntAll]
  · simp [hc]

end partB


/-! ### Arity, size and encoding of the instances; the theorem -/

section bounds
variable (Md : ModeData)

lemma length_flatMap_le {α β : Type*} (l : List α) (f : α → List β) (g : α → ℕ)
    (h : ∀ a ∈ l, (f a).length ≤ g a) : (l.flatMap f).length ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]
    have := h a (List.mem_cons_self ..)
    have := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    omega

lemma sum_km (m : ℕ) : ((List.finRange Md.n).map fun e => m * Md.km e).sum = m * Md.N := by
  rw [← Fin.sum_univ_def, ← Finset.mul_sum]

lemma km_le (e : Fin Md.n) : Md.km e ≤ Md.N :=
  Finset.single_le_sum (f := Md.km) (fun _ _ => Nat.zero_le _) (Finset.mem_univ e)

/-- The structural constraints. -/
def scons : List (BoolConstraint (Md.N + Md.b + Md.N + Md.Rs.length) ℚ) :=
  (List.finRange Md.n).flatMap fun e =>
    ((List.finRange (Md.km e)).filter fun j : Fin (Md.km e) => (j : ℕ) ≠ 0).map fun j =>
      bcOf {Md.py e (ModeData.pred j), Md.py e j, Md.px e j} fun φ =>
        if φ (Md.py e j) && !φ (Md.py e (ModeData.pred j)) && !φ (Md.px e j) then 0 else 1

lemma cons_eq : Md.cons = scons Md ++ Md.Rs.map fun R => liftC Md.Rs.length (liftC Md.N R) := rfl

lemma scons_length : (scons Md).length ≤ Md.N := by
  refine (length_flatMap_le _ _ (fun e => 1 * Md.km e) fun e _ => ?_).trans (by rw [sum_km]; omega)
  rw [List.length_map]
  exact (List.length_filter_le _ _).trans (by simp)

lemma scons_card {c} (hc : c ∈ scons Md) : c.scope.card ≤ 3 := by
  simp only [scons, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map] at hc
  obtain ⟨e, j, -, rfl⟩ := hc
  exact Finset.card_le_three

lemma ratBits_01 (P : Prop) [Decidable P] : ratBits (if P then (0 : ℚ) else 1) ≤ 3 := by
  split_ifs <;> decide

lemma scons_len {c} (hc : c ∈ scons Md) :
    boolConsLen c ≤ 3 * (Nat.size (Md.N + Md.b + Md.N + Md.Rs.length) + 1) + 24 := by
  have h3 := scons_card Md hc
  simp only [scons, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map] at hc
  obtain ⟨e, j, -, rfl⟩ := hc
  unfold boolConsLen
  set s := ({Md.py e (ModeData.pred j), Md.py e j, Md.px e j} :
    Finset (Fin (Md.N + Md.b + Md.N + Md.Rs.length)))
  have h2 : ∑ b : (bcOf s fun φ => if φ (Md.py e j) && !φ (Md.py e (ModeData.pred j)) &&
      !φ (Md.px e j) then (0 : ℚ) else 1).scope → Bool,
      ratBits ((bcOf s fun φ => if φ (Md.py e j) && !φ (Md.py e (ModeData.pred j)) &&
        !φ (Md.px e j) then (0 : ℚ) else 1).f b) ≤ 8 * 3 := by
    refine (Finset.sum_le_card_nsmul _ _ 3 fun b _ => ratBits_01 _).trans ?_
    rw [smul_eq_mul, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
    refine Nat.mul_le_mul_right _ ?_
    exact (Nat.pow_le_pow_right (by norm_num) h3).trans (by norm_num)
  have : (bcOf s fun φ => if φ (Md.py e j) && !φ (Md.py e (ModeData.pred j)) &&
      !φ (Md.px e j) then (0 : ℚ) else 1).scope.card *
      (Nat.size (Md.N + Md.b + Md.N + Md.Rs.length) + 1) ≤
      3 * (Nat.size (Md.N + Md.b + Md.N + Md.Rs.length) + 1) := Nat.mul_le_mul_right _ h3
  omega

lemma sum_const_fin (k m : ℕ) : ((List.finRange k).map fun _ => m).sum = k * m := by
  simp

lemma clauses_length : Md.clauses.length ≤ (Md.N + 4) * Md.N + Md.K.length + Md.Rs.length := by
  unfold ModeData.clauses
  simp only [List.length_append, List.length_map, List.length_finRange]
  refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right
    (length_flatMap_le _ _ (fun e => (Md.N + 4) * Md.km e) fun e _ => ?_) _) _) ?_
  · rw [List.length_append]
    have h1 := length_flatMap_le (List.finRange (Md.km e)) (fun μ =>
        ((List.finRange (Md.km e)).filter (μ < ·)).map
          fun μ' => (⟨Md.px e μ, false, Md.px e μ', false⟩ : Clause _)) (fun _ => Md.km e)
        fun μ _ => by rw [List.length_map]; exact (List.length_filter_le _ _).trans (by simp)
    have h2 := length_flatMap_le (List.finRange (Md.km e)) (fun j : Fin (Md.km e) =>
      [(⟨Md.px e j, false, Md.py e j, true⟩ : Clause _)] ++
      (if (j : ℕ) ≠ 0 then [⟨Md.py e (ModeData.pred j), false, Md.py e j, true⟩] else []) ++
      (if (j : ℕ) = 0 then [⟨Md.py e j, false, Md.px e j, true⟩] else []) ++
      (if (j : ℕ) + 1 = Md.km e then [⟨Md.py e j, true, Md.py e j, true⟩] else []))
      (fun _ => 4) fun j _ => by
        simp only [List.length_append, List.length_singleton]
        split_ifs <;> simp
    rw [sum_const_fin] at h1 h2
    have := Nat.mul_le_mul_right (Md.km e) (km_le Md e)
    rw [add_mul]
    omega
  · rw [sum_km]

lemma K_length_le : Md.K.length ≤ Md.rkLen := by
  unfold ModeData.rkLen
  have : Md.K.length ≤ Md.K.length * (2 * Nat.size (Md.N + Md.b) + 4) :=
    Nat.le_mul_of_pos_right _ (by omega)
  omega

lemma Rs_len_le : (Md.Rs.map boolConsLen).sum ≤ Md.rkLen := by
  unfold ModeData.rkLen; omega

lemma totalWidth_le (B : ℕ) (hB : ∀ R ∈ Md.Rs, R.scope.card ≤ B) :
    (BoolInst.totalWidth ⟨Md.N + Md.b + Md.N + Md.Rs.length, Md.cons⟩) ≤
      3 * Md.N + B * Md.Rs.length := by
  unfold BoolInst.totalWidth
  simp only
  rw [cons_eq, List.map_append, List.sum_append, List.map_map]
  have h1 := ConnTools.sum_map_le (scons Md) (fun c => c.scope.card) 3 fun c hc => scons_card Md hc
  have h2 := ConnTools.sum_map_le Md.Rs ((fun c : BoolConstraint _ ℚ => c.scope.card) ∘
    fun R => liftC Md.Rs.length (liftC Md.N R)) B fun R hR => by
      simp only [Function.comp_apply, ComponentsCspProof.Csp.card_liftC]; exact hB R hR
  have h3 := scons_length Md
  have := Nat.mul_le_mul_right 3 h3
  refine le_trans (add_le_add h1 h2) ?_
  rw [mul_comm Md.Rs.length B]
  omega

lemma S_base (r : Fin Md.N) : (Md.base r).S = (Md.N + Md.b + Md.N + Md.Rs.length) +
    BoolInst.totalWidth (⟨Md.N + Md.b + Md.N + Md.Rs.length, Md.cons⟩ : BoolInst ℚ) + Md.N := by
  simp [DirData.S, ComponentRCSPInstance.S, ModeData.base, cd0, ComponentRCSPInstance.n]

lemma arity_base (r : Fin Md.N) (B : ℕ) (hB : ∀ R ∈ Md.Rs, R.scope.card ≤ B) :
    (Md.base r).D.Arity (max B 3) := by
  intro c hc
  change c ∈ Md.cons at hc
  rw [cons_eq] at hc
  rcases List.mem_append.1 hc with hc | hc
  · exact (scons_card Md hc).trans (le_max_right _ _)
  · obtain ⟨R, hR, rfl⟩ := List.mem_map.1 hc
    exact (Finset.card_map _).trans_le ((Finset.card_map _).trans_le
      ((hB R hR).trans (le_max_left _ _)))

lemma cons_len_le (T : ℕ) (hX : Md.N + Md.b + Md.N + Md.Rs.length ≤ T) :
    (Md.cons.map boolConsLen).sum ≤ Md.N * (3 * (T + 1) + 24) + Md.rkLen * ((T + 1) * (T + 1)) := by
  rw [cons_eq, List.map_append, List.sum_append, List.map_map]
  have hs : ∀ x, x ≤ T → Nat.size x + 1 ≤ T + 1 := fun x hx =>
    Nat.succ_le_succ ((ConnTools.size_le_self x).trans hx)
  have h1 := ConnTools.sum_map_le (scons Md) boolConsLen _ fun c hc => scons_len Md hc
  have h1' : (scons Md).length * (3 * (Nat.size (Md.N + Md.b + Md.N + Md.Rs.length) + 1) + 24) ≤
      Md.N * (3 * (T + 1) + 24) :=
    Nat.mul_le_mul (scons_length Md) (by have := hs _ hX; omega)
  have h2 : ((Md.Rs.map (boolConsLen ∘ fun R => liftC Md.Rs.length (liftC Md.N R)))).sum ≤
      ((Md.Rs.map boolConsLen).sum) * ((T + 1) * (T + 1)) := by
    rw [← List.sum_map_mul_right]
    refine List.sum_le_sum fun R _ => ?_
    simp only [Function.comp_apply]
    refine (ComponentsCspProof.Csp.boolConsLen_liftC _ _).trans ?_
    rw [← mul_assoc]
    exact Nat.mul_le_mul ((ComponentsCspProof.Csp.boolConsLen_liftC _ _).trans
      (Nat.mul_le_mul_left _ (hs _ (le_trans (Nat.le_add_right _ _) hX)))) (hs _ hX)
  have h3 := Nat.mul_le_mul_right ((T + 1) * (T + 1)) (Rs_len_le Md)
  have h3' : (Md.Rs.map boolConsLen).sum * ((T + 1) * (T + 1)) ≤
      Md.rkLen * ((T + 1) * (T + 1)) := h3
  exact add_le_add (h1.trans h1') (h2.trans h3')

lemma encLen_base_le (r : Fin Md.N) (T c₀ : ℕ) (hT : 2 ≤ T)
    (hX : Md.N + Md.b + Md.N + Md.Rs.length ≤ T) (hrk : Md.rkLen ≤ T ^ c₀) :
    (Md.base r).encLen ≤ 100 * T ^ (c₀ + 3) := by
  have e : (Md.base r).encLen = 0 + (Md.N + Md.b + Md.N + Md.Rs.length) +
      (Md.cons.map boolConsLen).sum +
      Md.clauses.length * (2 * Nat.size (Md.N + Md.b + Md.N + Md.Rs.length) + 4) + 0 +
      Md.N + Md.N ^ 2 + Md.N * (Nat.size (Md.N + Md.b + Md.N + Md.Rs.length) + 1) +
      Nat.size Md.N + 2 * Md.N := by
    simp [DirData.encLen, ComponentRCSPInstance.encLen, ModeData.base, cd0]
  rw [e]
  set X := Md.N + Md.b + Md.N + Md.Rs.length with hXdef
  set P := T ^ (c₀ + 3) with hP
  set Q := T ^ c₀ with hQ
  have hN : Md.N ≤ T := by omega
  have hr : Md.Rs.length ≤ T := by omega
  have sX := (ConnTools.size_le_self X).trans hX
  have sN := (ConnTools.size_le_self Md.N).trans hN
  have hT1 : 1 ≤ T := by omega
  have hQ1 : 1 ≤ Q := Nat.one_le_pow _ _ (by omega)
  have p3 : T * T * T ≤ P := by
    rw [hP, show T * T * T = T ^ 3 by ring]; exact Nat.pow_le_pow_right hT1 (by omega)
  have q2 : Q * (T * T) ≤ P := by
    rw [hP, hQ, show T ^ c₀ * (T * T) = T ^ (c₀ + 2) by ring]
    exact Nat.pow_le_pow_right hT1 (by omega)
  have p2 : T * T ≤ T * T * T := Nat.le_mul_of_pos_right _ hT1
  have p1 : T ≤ T * T := Nat.le_mul_of_pos_right _ hT1
  have q1 : Q * T ≤ Q * (T * T) := Nat.mul_le_mul_left _ p1
  have q0 : Q ≤ Q * T := Nat.le_mul_of_pos_right _ hT1
  -- constraints
  have E2 := cons_len_le Md T hX
  have E2a : Md.N * (3 * (T + 1) + 24) ≤ 3 * (T * T) + 27 * T := by
    calc Md.N * (3 * (T + 1) + 24) ≤ T * (3 * (T + 1) + 24) := Nat.mul_le_mul_right _ hN
      _ = 3 * (T * T) + 27 * T := by ring
  have E2b : Md.rkLen * ((T + 1) * (T + 1)) ≤ 4 * (Q * (T * T)) := by
    calc Md.rkLen * ((T + 1) * (T + 1)) ≤ Q * ((2 * T) * (2 * T)) :=
          Nat.mul_le_mul hrk (Nat.mul_le_mul (by omega) (by omega))
      _ = 4 * (Q * (T * T)) := by ring
  -- clauses
  have hcl := clauses_length Md
  have hK := (K_length_le Md).trans hrk
  have E4 : Md.clauses.length * (2 * Nat.size X + 4) ≤
      ((T + 4) * T + Q + T) * (4 * T) := by
    refine Nat.mul_le_mul ?_ (by omega)
    have : (Md.N + 4) * Md.N ≤ (T + 4) * T := Nat.mul_le_mul (by omega) hN
    omega
  have E4a : ((T + 4) * T + Q + T) * (4 * T) ≤ 12 * (T * T * T) + 4 * (Q * T) + 4 * (T * T) := by
    have : (T + 4) * T * (4 * T) ≤ 3 * T * T * (4 * T) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    calc ((T + 4) * T + Q + T) * (4 * T) = (T + 4) * T * (4 * T) + 4 * (Q * T) + 4 * (T * T) := by
          ring
      _ ≤ 3 * T * T * (4 * T) + 4 * (Q * T) + 4 * (T * T) := by omega
      _ = 12 * (T * T * T) + 4 * (Q * T) + 4 * (T * T) := by ring
  have E5 : Md.N ^ 2 ≤ T * T := by rw [sq]; exact Nat.mul_le_mul hN hN
  have E6 : Md.N * (Nat.size X + 1) ≤ T * T + T := by
    calc Md.N * (Nat.size X + 1) ≤ T * (T + 1) := Nat.mul_le_mul hN (by omega)
      _ = T * T + T := by ring
  linarith

end bounds

open PaperII.Batch4.DirSC in
/-- **cor:modes**, reduction. -/
theorem corModesR : CorModesR := by
  intro B C c₀ hB hC
  refine ⟨(c₀ + 3) * (2 * C + 3 + (100 + 16)), fun Md r hn hk hBR hκ hrk =>
    ⟨fun h => partA C r hk hκ h, fun h => partB C r hk hκ h, fun j j' hj => ?_⟩⟩
  obtain ⟨-, hj2, -, hj4⟩ := hj
  have hκ' : ∀ i : Fin Md.N, Md.κ (finSigmaFinEquiv.symm i) ≤ Md.N ^ C := fun i => hκ _
  have hN1 : 1 ≤ Md.N := (hk ⟨0, hn⟩).trans (km_le Md _)
  have hSi : (Md.inst r j j').S = (Md.base r).S + Md.N :=
    scDir_S (Md.base r) Md.vx true (fun i => Md.κ (finSigmaFinEquiv.symm i)) j j'
  have hSb := S_base Md r
  have hW := totalWidth_le Md B hBR
  set T := (Md.inst r j j').S with hT
  have hX : Md.N + Md.b + Md.N + Md.Rs.length ≤ T := by omega
  have hT2 : 2 ≤ T := by omega
  have hT1 : 1 ≤ T := by omega
  refine ⟨⟨scDir_arity (Md.base r) Md.vx true _ (max B 3) (le_max_of_le_right (by norm_num))
    (arity_base Md r B hBR) j j', ?_⟩, ?_⟩
  · have hrk' : Md.rkLen ≤ T ^ c₀ := hrk.trans (Nat.pow_le_pow_left (by omega) _)
    have hE := encLen_base_le Md r T c₀ hT2 hX hrk'
    have hP1 : T ≤ T ^ (c₀ + 3) := by
      calc T = T ^ 1 := (pow_one T).symm
        _ ≤ T ^ (c₀ + 3) := Nat.pow_le_pow_right hT1 (by omega)
    have hE' : (Md.base r).encLen ≤ 100 * (T ^ (c₀ + 3)) ^ 2 := by
      refine hE.trans (Nat.mul_le_mul_left _ ?_)
      rw [sq]; exact Nat.le_mul_of_pos_right _ (by positivity)
    have := encLen_scDir_gen (Md.base r) Md.vx true (fun i => Md.κ (finSigmaFinEquiv.symm i))
      Md.N C (T ^ (c₀ + 3)) 100 hN1 le_rfl hκ' j j' hj2 hj4 (by omega) (by omega)
      (show Md.N + Md.b + Md.N + Md.Rs.length ≤ T ^ (c₀ + 3) by omega) hE'
    rw [← pow_mul] at this
    exact this
  · rw [hSi, hSb]
    have : B * Md.Rs.length + Md.Rs.length = (B + 1) * Md.Rs.length := by ring
    omega


end PaperII.Batch4.Proofs.Modes

#print axioms PaperII.Batch4.Proofs.Modes.corModesR
