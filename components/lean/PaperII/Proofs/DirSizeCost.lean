/-
Common lemmas for the batch-4 directed reductions (cor:dfvs, thm:strong-sets, cor:rooted-sets,
cor:directed-counts, cor:directed-multiway-cuts, thm:arc-sets): lem:size-cost added to data of
thm:directed (`Batch4.scDir`) and read off by `Batch4.scSum`.

* `scDir_PPi`: `P_Π` of `𝓘[j,j']` is `P_Π` with the weight multiplied by `j^{|W_φ|} j'^{κ(W_φ)}`.
* `scSum_scDir`: the post-processing of lem:size-cost (`gamma_sum`) keeps exactly the `φ` with
  `|W_φ| = s` and `κ(W_φ) = h`.
* `constantCoeff_scSum`: the case `t = 0`.
* encoding, arity and `S` of `scDir`.
-/
import PaperII.Proofs.ConnCommon
import PaperII.Proofs.ConnTools
import PaperII.Spec.Batch4

namespace PaperII.Batch4.DirSC

open PaperII PaperII.Batch1 PaperII.Batch2 PaperII.Batch3 PaperII.Batch4 Finset

section scDir

variable {t : ℕ} (Dd : DirData t) {k : ℕ} (w : Fin k → Fin Dd.D.I.nX) (θ : Bool) (κ : Fin k → ℕ)

/-- `W_φ`: the indices `i` with `φ(w i) = θ`. -/
def Wset (φ : Fin Dd.D.I.nX → Bool) : Finset (Fin k) := univ.filter fun i => φ (w i) = θ

lemma prod_finRange_ite (φ : Fin Dd.D.I.nX → Bool) (a b : ℕ) :
    (((List.finRange k).map fun i =>
        if φ (w i) = θ then (a : ℚ) * (b : ℚ) ^ κ i else 1).prod) =
      (a : ℚ) ^ (Wset Dd w θ φ).card * (b : ℚ) ^ (∑ i ∈ Wset Dd w θ φ, κ i) := by
  rw [← Fin.prod_univ_def]
  rw [← Finset.prod_filter, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum]
  rfl

lemma scDir_weight (j j' : ℕ) (φ : Fin Dd.D.I.nX → Bool) :
    (scDir Dd w θ κ j j').D.weight φ =
      Dd.D.weight φ * ((j : ℚ) ^ (Wset Dd w θ φ).card * (j' : ℚ) ^ (∑ i ∈ Wset Dd w θ φ, κ i)) := by
  unfold ComponentRCSPInstance.weight BoolInst.weight
  rw [← prod_finRange_ite]
  simp only [scDir, List.map_append, List.prod_append, List.map_map]
  rw [mul_assoc]
  rfl

lemma scDir_PPi (j j' : ℕ) (pr : DirProp) : (scDir Dd w θ κ j j').PPi pr =
    ∑ φ : Fin Dd.D.I.nX → Bool, MvPolynomial.C
      ((by classical exact if Dd.holds pr (Dd.sel φ) then Dd.D.weight φ else 0) *
        ((j : ℚ) ^ (Wset Dd w θ φ).card * (j' : ℚ) ^ (∑ i ∈ Wset Dd w θ φ, κ i))) *
      ∏ i, MvPolynomial.X i ^ Dd.D.kSel φ i := by
  classical
  unfold DirData.PPi
  refine Finset.sum_congr rfl fun φ _ => ?_
  have hh : (scDir Dd w θ κ j j').holds pr ((scDir Dd w θ κ j j').sel φ) ↔
      Dd.holds pr (Dd.sel φ) := by cases pr <;> exact Iff.rfl
  have hk : ∀ i, (scDir Dd w θ κ j j').D.kSel φ i = Dd.D.kSel φ i := fun i => rfl
  simp only [hk]
  congr 2
  by_cases h : Dd.holds pr (Dd.sel φ)
  · rw [if_pos (hh.2 h), if_pos h]; exact scDir_weight Dd w θ κ j j' φ
  · rw [if_neg (mt hh.1 h), if_neg h, zero_mul]

/-- **lem:size-cost read off `P_Π`**: with `|W_φ| ≤ N` and `κ(W_φ) ≤ N^{C+1}` for all `φ`. -/
theorem scSum_scDir (N C : ℕ) (hW : ∀ φ, (Wset Dd w θ φ).card ≤ N)
    (hc : ∀ φ, ∑ i ∈ Wset Dd w θ φ, κ i ≤ N ^ (C + 1)) (s h : ℤ) (pr : DirProp) :
    scSum N C s h (fun j j' => scDir Dd w θ κ j j') pr =
      ∑ φ : Fin Dd.D.I.nX → Bool, MvPolynomial.C
        ((by classical exact if Dd.holds pr (Dd.sel φ) ∧ ((Wset Dd w θ φ).card : ℤ) = s ∧
            ((∑ i ∈ Wset Dd w θ φ, κ i : ℕ) : ℤ) = h then Dd.D.weight φ else 0)) *
        ∏ i, MvPolynomial.X i ^ Dd.D.kSel φ i := by
  classical
  unfold scSum
  simp_rw [scDir_PPi, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun j _ => Finset.sum_comm).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun φ _ => ?_
  simp_rw [← mul_assoc, ← MvPolynomial.C_mul, ← Finset.sum_mul, ← map_sum]
  congr 2
  have key := SizeCostProof.gamma_sum N C s h _ _ (hW φ) (hc φ)
  rw [Finset.sum_comm]
  have e : ∀ j j' : ℕ, gamma N C s h j j' * ((if Dd.holds pr (Dd.sel φ) then Dd.D.weight φ else 0) *
      (j : ℚ) ^ (Wset Dd w θ φ).card * (j' : ℚ) ^ (∑ i ∈ Wset Dd w θ φ, κ i)) =
      (if Dd.holds pr (Dd.sel φ) then Dd.D.weight φ else 0) *
        (gamma N C s h j j' * ((j : ℚ) ^ (Wset Dd w θ φ).card *
          (j' : ℚ) ^ (∑ i ∈ Wset Dd w θ φ, κ i))) := fun _ _ => by ring
  simp_rw [e, ← Finset.mul_sum, key]
  by_cases h1 : Dd.holds pr (Dd.sel φ) <;>
    by_cases h2 : ((Wset Dd w θ φ).card : ℤ) = s ∧ ((∑ i ∈ Wset Dd w θ φ, κ i : ℕ) : ℤ) = h <;>
    simp [h1, h2]

/-- The constant coefficient for `t = 0`. -/
lemma constantCoeff_sum0 {n : ℕ} (a : (Fin n → Bool) → ℚ) (e : (Fin n → Bool) → Fin 0 → ℕ) :
    MvPolynomial.constantCoeff (∑ φ : Fin n → Bool, MvPolynomial.C (a φ) *
      ∏ i : Fin 0, (MvPolynomial.X i : MvPolynomial (Fin 0) ℚ) ^ e φ i) = ∑ φ, a φ := by
  simp

/-- The bounds of lem:size-cost from `k ≤ N` and `κ ≤ N^C`. -/
lemma Wset_card_le (N : ℕ) (hk : k ≤ N) (φ : Fin Dd.D.I.nX → Bool) : (Wset Dd w θ φ).card ≤ N :=
  (Finset.card_le_univ _).trans (by simpa using hk)

lemma Wset_cost_le (N C : ℕ) (hk : k ≤ N) (hκ : ∀ i, κ i ≤ N ^ C) (φ : Fin Dd.D.I.nX → Bool) :
    ∑ i ∈ Wset Dd w θ φ, κ i ≤ N ^ (C + 1) := by
  calc ∑ i ∈ Wset Dd w θ φ, κ i ≤ ∑ _i ∈ Wset Dd w θ φ, N ^ C := Finset.sum_le_sum fun i _ => hκ i
    _ = (Wset Dd w θ φ).card * N ^ C := by simp
    _ ≤ N * N ^ C := Nat.mul_le_mul_right _ (Wset_card_le Dd w θ N hk φ)
    _ = N ^ (C + 1) := by ring

/-! ### Size, arity and encoding of `scDir` -/

lemma scDir_S (j j' : ℕ) : (scDir Dd w θ κ j j').S = Dd.S + k := by
  unfold DirData.S ComponentRCSPInstance.S BoolInst.totalWidth
  simp only [scDir, List.map_append, List.sum_append, List.map_map]
  have : ((List.finRange k).map ((fun c : BoolConstraint Dd.D.I.nX ℚ => c.scope.card) ∘
      fun i => (⟨{w i}, fun b => if b ⟨w i, Finset.mem_singleton_self _⟩ = θ then
        (j : ℚ) * (j' : ℚ) ^ κ i else 1⟩ : BoolConstraint Dd.D.I.nX ℚ))).sum = k := by
    simp [Function.comp_def]
  rw [this]
  simp only [ComponentRCSPInstance.n]
  omega

lemma scDir_arity (B : ℕ) (hB : 1 ≤ B) (h : Dd.D.Arity B) (j j' : ℕ) :
    (scDir Dd w θ κ j j').D.Arity B := by
  intro c hc
  rcases List.mem_append.1 hc with hc | hc
  · exact h c hc
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hc
    show ({w i} : Finset _).card ≤ B
    rw [Finset.card_singleton]; exact hB

lemma ratBits_jj (N C : ℕ) (j j' e : ℕ) (hj : j ≤ N + 1) (hj' : j' ≤ N ^ (C + 1) + 1)
    (he : e ≤ N ^ C) : ratBits ((j : ℚ) * (j' : ℚ) ^ e) ≤ (N + 1) + (N ^ (C + 1) + 1) * N ^ C + 3 := by
  have hc : (j : ℚ) * (j' : ℚ) ^ e = ((j * j' ^ e : ℕ) : ℚ) := by push_cast; ring
  rw [hc, SizeCostProof.ratBits_natCast]
  have h1 : j < 2 ^ (N + 1) := lt_of_le_of_lt hj Nat.lt_two_pow_self
  have h2 : j' ^ e ≤ 2 ^ ((N ^ (C + 1) + 1) * N ^ C) := by
    calc j' ^ e ≤ (2 ^ j') ^ e := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ = 2 ^ (j' * e) := by rw [← pow_mul]
      _ ≤ 2 ^ ((N ^ (C + 1) + 1) * N ^ C) :=
          Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul hj' he)
  have h3 : j * j' ^ e < 2 ^ ((N + 1) + (N ^ (C + 1) + 1) * N ^ C) := by
    rw [pow_add]; exact Nat.mul_lt_mul_of_lt_of_le h1 h2 (by positivity)
  have := Nat.size_le.2 h3
  omega

/-- `R ≤ 7 N^{2C+1}` for the bits of the values of lem:size-cost. -/
lemma R_le (N C : ℕ) (hN : 1 ≤ N) : (N + 1) + (N ^ (C + 1) + 1) * N ^ C + 3 ≤ 7 * N ^ (2 * C + 1) := by
  have a : N ≤ N ^ (2 * C + 1) := by
    calc N = N ^ 1 := (pow_one N).symm
      _ ≤ N ^ (2 * C + 1) := Nat.pow_le_pow_right hN (by omega)
  have b : N ^ C ≤ N ^ (2 * C + 1) := Nat.pow_le_pow_right hN (by omega)
  have c : N ^ (C + 1) * N ^ C = N ^ (2 * C + 1) := by rw [← pow_add]; ring_nf
  have d : 1 ≤ N ^ (2 * C + 1) := Nat.one_le_pow _ _ hN
  nlinarith

lemma scDir_encLen (j j' : ℕ) : (scDir Dd w θ κ j j').encLen = Dd.encLen +
    ((List.finRange k).map fun i => boolConsLen (⟨{w i}, fun b =>
      if b ⟨w i, Finset.mem_singleton_self _⟩ = θ then (j : ℚ) * (j' : ℚ) ^ κ i else 1⟩ :
        BoolConstraint Dd.D.I.nX ℚ)).sum := by
  unfold DirData.encLen ComponentRCSPInstance.encLen
  simp only [scDir, List.map_append, List.sum_append, List.map_map]
  simp only [Function.comp_def]
  omega

lemma scDir_encLen_le (N C : ℕ) (hN : 1 ≤ N) (hk : k ≤ N) (hκ : ∀ i, κ i ≤ N ^ C) (j j' : ℕ)
    (hj : j ≤ N + 1) (hj' : j' ≤ N ^ (C + 1) + 1) :
    (scDir Dd w θ κ j j').encLen ≤ Dd.encLen + N * (Dd.D.I.nX + 1 + 14 * N ^ (2 * C + 1)) := by
  rw [scDir_encLen]
  have hR := R_le N C hN
  have := ConnTools.sum_map_le (List.finRange k) (fun i => boolConsLen (⟨{w i}, fun b =>
      if b ⟨w i, Finset.mem_singleton_self _⟩ = θ then (j : ℚ) * (j' : ℚ) ^ κ i else 1⟩ :
        BoolConstraint Dd.D.I.nX ℚ)) (Dd.D.I.nX + 1 + 14 * N ^ (2 * C + 1)) (by
    intro i _
    refine (ConnTools.boolConsLen_le _ 1 ((N + 1) + (N ^ (C + 1) + 1) * N ^ C + 3) (by simp) ?_).trans ?_
    · intro b
      dsimp only
      split_ifs
      · exact ratBits_jj N C j j' (κ i) hj hj' (hκ i)
      · rw [ConnTools.ratBits_one]; omega
    · omega)
  simp only [List.length_finRange] at this
  have h2 : k * (Dd.D.I.nX + 1 + 14 * N ^ (2 * C + 1)) ≤ N * (Dd.D.I.nX + 1 + 14 * N ^ (2 * C + 1)) :=
    Nat.mul_le_mul_right _ hk
  omega

end scDir

/-! ### Encoding of data with `t = 0` and no constraints -/

lemma encLen_base0 (Dd : DirData 0) (hc : Dd.D.I.cons = []) : Dd.encLen =
    Dd.D.I.nX + Dd.D.clauses.length * (2 * Nat.size Dd.D.I.nX + 4) +
      Dd.nH + Dd.nH ^ 2 + Dd.nH * (Nat.size Dd.D.I.nX + 1) + Nat.size Dd.nH + 2 * Dd.nH := by
  unfold DirData.encLen ComponentRCSPInstance.encLen
  rw [hc]
  simp

/-- The generic encoding bound for `scDir` of data with `t = 0` and no constraints, with
`|X|, n_H, N ≤ S`, at most `S²` clauses: `≤ S^{2C+3+40}`. -/
theorem encLen_scDir0 (Dd : DirData 0) (hc : Dd.D.I.cons = []) {k : ℕ}
    (w : Fin k → Fin Dd.D.I.nX) (θ : Bool) (κ : Fin k → ℕ) (N C S : ℕ) (hN : 1 ≤ N)
    (hk : k ≤ N) (hκ : ∀ i, κ i ≤ N ^ C) (j j' : ℕ) (hj : j ≤ N + 1) (hj' : j' ≤ N ^ (C + 1) + 1)
    (hS : 2 ≤ S) (hNS : N ≤ S) (hX : Dd.D.I.nX ≤ S) (hH : Dd.nH ≤ S)
    (hcl : Dd.D.clauses.length ≤ S ^ 2) :
    (scDir Dd w θ κ j j').encLen ≤ S ^ (2 * C + 3 + 40) := by
  refine ConnTools.absorb hS ?_
  refine (scDir_encLen_le Dd w θ κ N C hN hk hκ j j' hj hj').trans ?_
  rw [encLen_base0 Dd hc]
  have s1 := ConnTools.size_le_self Dd.D.I.nX
  have s2 := ConnTools.size_le_self Dd.nH
  set P := S ^ (2 * C + 1) with hP
  have hS1 : 1 ≤ S := by omega
  have hNP : N ^ (2 * C + 1) ≤ P := Nat.pow_le_pow_left hNS _
  have hSP : S ≤ P := by
    calc S = S ^ 1 := (pow_one S).symm
      _ ≤ P := Nat.pow_le_pow_right hS1 (by omega)
  have hS2 : S ^ (2 * C + 3) = S ^ 2 * P := by rw [hP, ← pow_add]; ring_nf
  have hSq : S ^ 2 = S * S := by ring
  rw [hS2]
  have hP1 : 1 ≤ P := le_trans hS1 hSP
  have e1 : Dd.D.clauses.length * (2 * Nat.size Dd.D.I.nX + 4) ≤ S ^ 2 * (2 * S + 4) :=
    Nat.mul_le_mul hcl (by omega)
  have e2 : Dd.nH ^ 2 ≤ S ^ 2 := Nat.pow_le_pow_left hH 2
  have e3 : Dd.nH * (Nat.size Dd.D.I.nX + 1) ≤ S * (S + 1) := Nat.mul_le_mul hH (by omega)
  have e4 : N * (Dd.D.I.nX + 1 + 14 * N ^ (2 * C + 1)) ≤ S * (S + 1 + 14 * P) :=
    Nat.mul_le_mul hNS (by omega)
  rw [hSq] at e1 e2 ⊢
  have hSP' : S ≤ S * P := Nat.le_mul_of_pos_right S hP1
  have hPP : P ≤ S * P := Nat.le_mul_of_pos_left P hS1
  have hQ : S * P ≤ S * S * P := by rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ hS1
  have f1 : S * S * (2 * S + 4) ≤ 6 * (S * S * P) := by
    calc S * S * (2 * S + 4) ≤ S * S * (6 * P) := Nat.mul_le_mul_left _ (by omega)
      _ = 6 * (S * S * P) := by ring
  have f2 : S * (S + 1 + 14 * P) ≤ 16 * (S * S * P) := by
    calc S * (S + 1 + 14 * P) ≤ S * (16 * (S * P)) := Nat.mul_le_mul_left _ (by omega)
      _ = 16 * (S * S * P) := by ring
  have f3 : S * (S + 1) ≤ 2 * (S * S * P) := by
    calc S * (S + 1) ≤ S * (2 * (S * P)) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * (S * S * P) := by ring
  have f4 : S * S ≤ S * S * P := Nat.le_mul_of_pos_right _ hP1
  omega

/-- The general encoding bound for `scDir`: from `encLen ≤ K S²` for the data. -/
theorem encLen_scDir_gen {t : ℕ} (Dd : DirData t) {k : ℕ}
    (w : Fin k → Fin Dd.D.I.nX) (θ : Bool) (κ : Fin k → ℕ) (N C S K : ℕ) (hN : 1 ≤ N)
    (hk : k ≤ N) (hκ : ∀ i, κ i ≤ N ^ C) (j j' : ℕ) (hj : j ≤ N + 1) (hj' : j' ≤ N ^ (C + 1) + 1)
    (hS : 2 ≤ S) (hNS : N ≤ S) (hX : Dd.D.I.nX ≤ S) (hE : Dd.encLen ≤ K * S ^ 2) :
    (scDir Dd w θ κ j j').encLen ≤ S ^ (2 * C + 3 + (K + 16)) := by
  refine ConnTools.absorb hS ?_
  refine (scDir_encLen_le Dd w θ κ N C hN hk hκ j j' hj hj').trans ?_
  set P := S ^ (2 * C + 1) with hP
  have hS1 : 1 ≤ S := by omega
  have hNP : N ^ (2 * C + 1) ≤ P := Nat.pow_le_pow_left hNS _
  have hSP : S ≤ P := by
    calc S = S ^ 1 := (pow_one S).symm
      _ ≤ P := Nat.pow_le_pow_right hS1 (by omega)
  have hS2 : S ^ (2 * C + 3) = S * S * P := by rw [hP]; ring
  rw [hS2]
  have hP1 : 1 ≤ P := le_trans hS1 hSP
  have e4 : N * (Dd.D.I.nX + 1 + 14 * N ^ (2 * C + 1)) ≤ S * (S + 1 + 14 * P) :=
    Nat.mul_le_mul hNS (by omega)
  have hSP' : S ≤ S * P := Nat.le_mul_of_pos_right S hP1
  have hPP : P ≤ S * P := Nat.le_mul_of_pos_left P hS1
  have f2 : S * (S + 1 + 14 * P) ≤ 16 * (S * S * P) := by
    calc S * (S + 1 + 14 * P) ≤ S * (16 * (S * P)) := Nat.mul_le_mul_left _ (by omega)
      _ = 16 * (S * S * P) := by ring
  have f4 : K * S ^ 2 ≤ K * (S * S * P) := by
    rw [sq]; exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hP1)
  have : K * (S * S * P) + 16 * (S * S * P) = (K + 16) * (S * S * P) := by ring
  omega

lemma weight_nil {t : ℕ} (D : ComponentRCSPInstance t) (h : D.I.cons = []) (φ : Fin D.I.nX → Bool) :
    D.weight φ = if ∀ c ∈ D.clauses, c.holds φ then 1 else 0 := by
  unfold ComponentRCSPInstance.weight BoolInst.weight
  rw [h]; simp

lemma S_base0 (Dd : DirData 0) (h : Dd.D.I.cons = []) : Dd.S = Dd.D.I.nX + Dd.nH := by
  unfold DirData.S ComponentRCSPInstance.S BoolInst.totalWidth
  rw [h]; simp [ComponentRCSPInstance.n]

lemma arity_nil {t : ℕ} (D : ComponentRCSPInstance t) (h : D.I.cons = []) (B : ℕ) : D.Arity B := by
  intro c hc; rw [h] at hc; exact (List.not_mem_nil hc).elim

end PaperII.Batch4.DirSC
