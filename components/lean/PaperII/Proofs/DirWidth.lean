/-
Proof of `cor:directed-width`, reduction form (`PaperII.Batch5.CorDirectedWidthR`).
Does not depend on `TandonHyp`.
-/
import PaperII.Proofs.CompWidth
import PaperII.Proofs.DirectedScalar

namespace PaperII.Batch5.DirWidthProof

open PaperII PaperII.Batch1 PaperII.Batch2 PaperII.Batch2.Comp PaperII.Batch2.ComponentsProof
  PaperII.Batch2.DirectedProof PaperII.VEWide PaperII.Batch5.CW PaperII.Batch5.DW

section copies

variable {t : ℕ} (Dd : DirData t) (pr : DirProp) (q : Fin t → ℕ) (p qq : ℕ)

/-- `Z_split` of `Directed.lean` for an arbitrary summand. -/
theorem sum_split (F : (Fin (Dir.n0 Dd) → ℤ) → ℚ) :
    ∑ a ∈ (Dir.inst Dd pr q p qq).assignments, F a =
    ∑ b ∈ (Comp.inst Dd.D q).assignments, ∑ e ∈ extBox Dd pr p qq, F (comb Dd b e) := by
  rw [← Finset.sum_product']
  symm
  have hNb := hN Dd
  refine Finset.sum_nbij' (fun x => comb Dd x.1 x.2) (fun a => (split1 Dd a, split2 Dd a))
    ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨b, e⟩ hbe
    rw [Finset.mem_product] at hbe
    obtain ⟨hb1, he⟩ := hbe
    dsimp only at hb1 he ⊢
    replace hb1 := (box_iff Dd.D q b).1 hb1
    unfold extBox at he
    refine (mem_dir Dd pr q p qq _).2 ?_
    intro k
    unfold comb
    by_cases hk : (k : ℕ) < base Dd.D
    · rw [if_pos hk, if_pos hk, dif_pos hk]
      exact hb1 _
    · rw [if_neg hk, if_neg hk, dif_neg hk]
      by_cases hk2 : (k : ℕ) < base Dd.D + (4 * Dd.nH + 3)
      · rw [dif_pos hk2]
        exact Finset.mem_Icc.1 (Fintype.mem_piFinset.1 he ⟨k - base Dd.D, by omega⟩)
      · rw [dif_neg hk2, extLo_pad _ _ _ _ _ (by omega), extHi_pad _ _ _ _ _ (by omega)]
        simp
  · intro a ha
    replace ha := (mem_dir Dd pr q p qq a).1 ha
    rw [Finset.mem_product]
    constructor
    · refine (box_iff Dd.D q _).2 ?_
      intro k
      unfold split1; dsimp only
      by_cases hk : (k : ℕ) < base Dd.D
      · rw [dif_pos hk]
        have := ha ⟨k, by omega⟩
        simp only [if_pos hk] at this
        exact this
      · rw [dif_neg hk, lo_pad _ _ _ (by omega), hi_pad _ _ _ (by omega)]
        simp
    · unfold extBox split2
      refine Fintype.mem_piFinset.2 fun o => Finset.mem_Icc.2 ?_
      have := ha ⟨base Dd.D + o, by omega⟩
      simp only [show ¬ (base Dd.D + (o : ℕ) < base Dd.D) by omega, if_false,
        Nat.add_sub_cancel_left] at this
      exact this
  · rintro ⟨b, e⟩ hbe
    rw [Finset.mem_product] at hbe
    obtain ⟨hb1, -⟩ := hbe
    dsimp only at hb1 ⊢
    replace hb1 := (box_iff Dd.D q b).1 hb1
    ext1
    · funext k
      unfold split1 comb; dsimp only
      by_cases hk : (k : ℕ) < base Dd.D
      · rw [dif_pos hk, dif_pos hk]; rfl
      · rw [dif_neg hk]
        have := hb1 k
        rw [lo_pad _ _ _ (by omega), hi_pad _ _ _ (by omega)] at this
        push_cast at this
        omega
    · funext o
      unfold split2 comb; dsimp only
      rw [dif_neg (by simp), dif_pos (by simp)]
      congr 1; ext; simp
  · intro a ha
    replace ha := (mem_dir Dd pr q p qq a).1 ha
    funext k
    dsimp only
    unfold comb split1 split2
    by_cases hk : (k : ℕ) < base Dd.D
    · rw [dif_pos hk, dif_pos hk]
    · rw [dif_neg hk]
      by_cases hk2 : (k : ℕ) < base Dd.D + (4 * Dd.nH + 3)
      · rw [dif_pos hk2]
        congr 1; ext; simp; omega
      · rw [dif_neg hk2]
        have := ha k
        rw [if_neg hk, if_neg hk, extLo_pad _ _ _ _ _ (by omega),
          extHi_pad _ _ _ _ _ (by omega)] at this
        push_cast at this
        omega


/-- `inst_encLen_le` of `Directed.lean` with the hypothesis on the encoding of the data relative to
`n0 + 1` instead of `S`. -/
theorem inst_encLen_le' (B c : ℕ) (hB : Dd.D.Arity B) (hEnc : Dd.encLen ≤ (Dir.n0 Dd + 1) ^ c)
    (hq : ∀ i, 1 ≤ q i ∧ q i ≤ Dd.D.nv i + 1) (hp : p ≤ Dd.nH) (hqq : qq ≤ Dd.nH + 2) :
    (Dir.inst Dd pr q p qq).encLen ≤ (Dir.n0 Dd) ^ (2 * (B + c + 13)) := by
  obtain ⟨E, hEdef⟩ : ∃ E, E = ComponentRCSPInstance.encLen Dd.D := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = Dir.n0 Dd + 1 := ⟨_, rfl⟩
  have hH1 := one_le_nH Dd
  have hN7 : 7 ≤ Dir.n0 Dd := by have h3 := n0_eq Dd; omega
  have hA3 : 3 ≤ A := by omega
  have hSn : Dd.S ≤ Dir.n0 Dd := by have h3 := n0_eq Dd; unfold DirData.S at *; omega
  rw [← hA] at hEnc
  have hEc : E ≤ A ^ c := by
    have : ComponentRCSPInstance.encLen Dd.D ≤ Dd.encLen := by unfold DirData.encLen; omega
    omega
  have hHc : Dd.nH ^ 2 ≤ A ^ c := by
    have : Dd.nH ^ 2 ≤ Dd.encLen := by unfold DirData.encLen; omega
    omega
  have hHle : Dd.nH ≤ Dd.nH ^ 2 := by nlinarith
  have hmH := length_arcList Dd
  have hsize : Nat.size (Dir.n0 Dd) ≤ Dir.n0 Dd := Nat.size_le.2 Nat.lt_two_pow_self
  have T2 : (∑ x : Fin (Dir.n0 Dd), (Nat.size ((Dir.inst Dd pr q p qq).lo x) + Nat.size ((Dir.inst Dd pr q p qq).hi x))) ≤ 2 * A ^ 2 := by
    calc (∑ x : Fin (Dir.n0 Dd), (Nat.size ((Dir.inst Dd pr q p qq).lo x) + Nat.size ((Dir.inst Dd pr q p qq).hi x)))
        ≤ ∑ _x : Fin (Dir.n0 Dd), 2 * A := Finset.sum_le_sum fun x _ => by
          have h1 := Nat.size_le_size (inst_lo_le Dd pr q p qq hq hp hqq x)
          have h2 := Nat.size_le_size (inst_hi_le Dd pr q p qq hq hp hqq x)
          omega
      _ ≤ 2 * A ^ 2 := by simp [hA]; nlinarith
  have T3 : (Dir.inst Dd pr q p qq).m0 * (Nat.size (Dir.n0 Dd) + 2) ≤ 14 * A ^ (c + 1) := by
    have h0 := inst_m0_le Dd pr q p qq
    have h1 := m_le Dd.D
    have h2 := sum_sq_le Dd.D
    have h3 := clauses_le Dd.D
    calc (Dir.inst Dd pr q p qq).m0 * (Nat.size (Dir.n0 Dd) + 2) ≤ (7 * A ^ c) * (2 * A) :=
          Nat.mul_le_mul (by omega) (by omega)
      _ = 14 * A ^ (c + 1) := by ring
  have hper : ∀ cc ∈ (Dir.inst Dd pr q p qq).further, cc.scope.card * (Nat.size (Dir.inst Dd pr q p qq).n0 + 1) +
      ∑ a ∈ Fintype.piFinset (fun x : ↥cc.scope => Finset.Icc ((Dir.inst Dd pr q p qq).lo x : ℤ) ((Dir.inst Dd pr q p qq).hi x)),
        ratBits (cc.f a) ≤ 2 * A ^ (B + 9) + A ^ (B + c + 8) := by
    intro cc hcc
    have hcard' : cc.scope.card ≤ B + 8 :=
      (inst_scope_le Dd pr q p qq B hB cc hcc).trans (max_le (by omega) (by omega))
    have hval := inst_value_le Dd pr q p qq cc hcc
    have hbox := inst_box_card_le Dd pr q p qq hq hp hqq cc.scope
    have hs : Nat.size (Dir.n0 Dd) + 1 ≤ A := by omega
    have hB8 : B + 8 ≤ A ^ (B + 8) := lt_two_pow_le _ _ (by omega)
    have hpow : (Dir.n0 Dd + 1) ^ cc.scope.card ≤ A ^ (B + 8) := by
      rw [← hA]; exact Nat.pow_le_pow_right (by omega) hcard'
    have e1 : cc.scope.card * (Nat.size (Dir.n0 Dd) + 1) ≤ A ^ (B + 9) :=
      calc cc.scope.card * (Nat.size (Dir.n0 Dd) + 1) ≤ A ^ (B + 8) * A :=
            Nat.mul_le_mul (hcard'.trans hB8) hs
        _ = A ^ (B + 9) := by ring
    have e2 : ∑ a ∈ Fintype.piFinset (fun x : ↥cc.scope => Finset.Icc ((Dir.inst Dd pr q p qq).lo x : ℤ) ((Dir.inst Dd pr q p qq).hi x)),
        ratBits (cc.f a) ≤ A ^ (B + 9) + A ^ (B + c + 8) :=
      calc _ ≤ ∑ _a ∈ Fintype.piFinset (fun x : ↥cc.scope => Finset.Icc ((Dir.inst Dd pr q p qq).lo x : ℤ) ((Dir.inst Dd pr q p qq).hi x)),
            (E + 3) := Finset.sum_le_sum fun a _ => (hval a).trans (by omega)
        _ = (Fintype.piFinset (fun x : ↥cc.scope => Finset.Icc ((Dir.inst Dd pr q p qq).lo x : ℤ)
            ((Dir.inst Dd pr q p qq).hi x))).card * (E + 3) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ A ^ (B + 8) * (A ^ c + A) := Nat.mul_le_mul (hbox.trans hpow) (by omega)
        _ = A ^ (B + 9) + A ^ (B + c + 8) := by ring
    exact add_le_add e1 e2 |>.trans (by omega)
  have T4 := sum_map_le _ _ _ hper
  have hr : (Dir.inst Dd pr q p qq).further.length ≤ A := by
    have := inst_r_le Dd pr q p qq
    show (Dir.inst Dd pr q p qq).r ≤ A
    omega
  have T4' : ((Dir.inst Dd pr q p qq).further.map fun (cc : OrderConstraint (Dir.inst Dd pr q p qq).n0 ℚ) => cc.scope.card *
      (Nat.size (Dir.inst Dd pr q p qq).n0 + 1) + ∑ a ∈ Fintype.piFinset (fun x : ↥cc.scope => Finset.Icc ((Dir.inst Dd pr q p qq).lo x : ℤ)
        ((Dir.inst Dd pr q p qq).hi x)), ratBits (cc.f a)).sum ≤ 2 * A ^ (B + 10) + A ^ (B + c + 9) :=
    T4.trans (by
      calc (Dir.inst Dd pr q p qq).further.length * (2 * A ^ (B + 9) + A ^ (B + c + 8))
          ≤ A * (2 * A ^ (B + 9) + A ^ (B + c + 8)) := Nat.mul_le_mul_right _ hr
        _ = 2 * A ^ (B + 10) + A ^ (B + c + 9) := by ring)
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = A ^ (B + c + 10) := ⟨_, rfl⟩
  have hA1 : 1 ≤ A := by omega
  have z1 : A ≤ Z := by
    rw [hZ]
    calc A = A ^ 1 := (pow_one A).symm
      _ ≤ _ := Nat.pow_le_pow_right hA1 (by omega)
  have z2 : A ^ 2 ≤ Z := by rw [hZ]; exact Nat.pow_le_pow_right hA1 (by omega)
  have z3 : A ^ (c + 1) ≤ Z := by rw [hZ]; exact Nat.pow_le_pow_right hA1 (by omega)
  have z4 : A ^ (B + 10) ≤ Z := by rw [hZ]; exact Nat.pow_le_pow_right hA1 (by omega)
  have z5 : A ^ (B + c + 9) ≤ Z := by rw [hZ]; exact Nat.pow_le_pow_right hA1 (by omega)
  have hsum : (Dir.inst Dd pr q p qq).encLen ≤ 20 * Z := by
    unfold OrderInst.encLen
    have h0 : (Dir.inst Dd pr q p qq).n0 ≤ A := by rw [hA]; exact Nat.le_succ _
    have hT3 : (Dir.inst Dd pr q p qq).m0 * (Nat.size (Dir.inst Dd pr q p qq).n0 + 2) ≤ 14 * A ^ (c + 1) := T3
    have hT2 : (∑ x : Fin (Dir.inst Dd pr q p qq).n0, (Nat.size ((Dir.inst Dd pr q p qq).lo x) + Nat.size ((Dir.inst Dd pr q p qq).hi x))) ≤ 2 * A ^ 2 := T2
    omega
  have h27 : 20 ≤ A ^ 3 := by
    calc 20 ≤ 3 ^ 3 := by norm_num
      _ ≤ A ^ 3 := Nat.pow_le_pow_left hA3 3
  calc (Dir.inst Dd pr q p qq).encLen ≤ 20 * Z := hsum
    _ ≤ A ^ 3 * Z := Nat.mul_le_mul_right _ h27
    _ = A ^ (B + c + 13) := by rw [hZ, ← pow_add]; ring_nf
    _ ≤ (Dir.n0 Dd ^ 2) ^ (B + c + 13) := Nat.pow_le_pow_left (by nlinarith) _
    _ = Dir.n0 Dd ^ (2 * (B + c + 13)) := by rw [← pow_mul]


end copies

open CompWidthProof

variable {t : ℕ} (A : WDirData t)

/-- The Boolean assignment read off an assignment of the instances of thm:directed. -/
def phiD (a : Fin (Dir.n0 A.toDir) → ℤ) : Fin A.toDir.D.I.nX → Bool :=
  fun x => decide (a (ixX A.toDir.D (hbD A.toDir) x) = 1)

lemma phiD_comb (b : Fin (Comp.n0 A.toDir.D) → ℤ) (e : Fin (4 * A.toDir.nH + 3) → ℤ) :
    phiD A (comb A.toDir b e) = phiOf A.toDir.D b := by
  funext x
  unfold phiD phiOf
  have hx : (x : ℕ) < base A.toDir.D := by have := x.isLt; unfold base; omega
  congr 2
  unfold comb
  split
  · rfl
  · exact absurd hx ‹_›

lemma wideWeight_eq (pr : DirProp) (q : Fin t → ℕ) (p qq : ℕ)
    (a : Fin (A.inst pr q p qq).ord.n0 → ℤ) (b : (y : Fin (A.inst pr q p qq).na) →
      Fin ((A.inst pr q p qq).adom y)) :
    (A.inst pr q p qq).wideWeight a b = (A.C.wide.map fun c => A.C.cval c (phiD A a) b).prod := by
  unfold WideInst.wideWeight WDirData.inst
  simp only [List.map_map]
  rfl

theorem Z_wide (pr : DirProp) (q : Fin t → ℕ) (p qq : ℕ) : (A.inst pr q p qq).Z =
    ∑ φ : Fin A.toDir.D.I.nX → Bool, gfun A.toDir pr p qq φ *
      (G A.C φ * (A.toDir.D.weight φ * ∏ i, (q i : ℚ) ^ A.toDir.D.kSel φ i)) := by
  have h1 : (A.inst pr q p qq).Z = ∑ a ∈ (Dir.inst A.toDir pr q p qq).assignments,
      (Dir.inst A.toDir pr q p qq).weight a * G A.C (phiD A a) := by
    unfold WideInst.Z G
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [wideWeight_eq]
    rfl
  rw [h1]
  refine (sum_split A.toDir pr q p qq _).trans ?_
  have e1 : ∀ b ∈ (Comp.inst A.toDir.D q).assignments,
      ∑ e ∈ extBox A.toDir pr p qq, (Dir.inst A.toDir pr q p qq).weight (comb A.toDir b e) *
        G A.C (phiD A (comb A.toDir b e)) =
      (Comp.inst A.toDir.D q).weight b * (gfun A.toDir pr p qq (phiOf A.toDir.D b) *
        G A.C (phiOf A.toDir.D b)) := by
    intro b hb1
    have e0 : ∑ e ∈ extBox A.toDir pr p qq, (Dir.inst A.toDir pr q p qq).weight (comb A.toDir b e) *
        G A.C (phiD A (comb A.toDir b e)) = ∑ e ∈ extBox A.toDir pr p qq,
          (Comp.inst A.toDir.D q).weight b * DirectedProof.EW A.toDir pr (comb A.toDir b e) *
            G A.C (phiOf A.toDir.D b) :=
      Finset.sum_congr rfl fun e _ => congrArg₂ (· * ·) (weight_comb A.toDir pr q p qq b e)
        (congrArg _ (phiD_comb A b e))
    rw [e0, ← Finset.sum_mul, ← Finset.mul_sum, mul_assoc]
    by_cases hw : (Comp.inst A.toDir.D q).weight b = 0
    · rw [hw, zero_mul, zero_mul]
    · obtain ⟨-, h2⟩ := back A.toDir.D q b hb1 hw
      congr 2
      conv_lhs => rw [← h2]
      exact sum_asm A.toDir pr q p qq _ _
  rw [Finset.sum_congr rfl e1]
  exact (Z_weighted A.toDir.D q (fun φ => gfun A.toDir pr p qq φ * G A.C φ)).trans
    (Finset.sum_congr rfl fun φ _ => by ring)

lemma dirScalar_all (pr : DirProp) : DirScalar pr := by
  cases pr
  exacts [DirectedScalar.dirScalar_acyclic, DirectedScalar.dirScalar_cyclic,
    DirectedScalar.dirScalar_strong, DirectedScalar.dirScalar_rooted,
    DirectedScalar.dirScalar_separated]

lemma post_wide (pr : DirProp) :
    Dir.post A.toDir pr (fun q p qq => (A.inst pr q p qq).Z) =
      mvInterp A.toDir.D.nv (fun q => ∑ φ : Fin A.toDir.D.I.nX → Bool,
        Lfun A.toDir pr (fun p qq => gfun A.toDir pr p qq φ) *
          (G A.C φ * (A.toDir.D.weight φ * ∏ i, (q i : ℚ) ^ A.toDir.D.kSel φ i))) := by
  simp_rw [Z_wide]
  cases pr <;> simp only [Dir.post, Lfun]
  · simp_rw [swap1]
  · simp_rw [swap2]
  · simp_rw [swap2, neg_mul, Finset.sum_neg_distrib]
  · simp_rw [swap1]
  · simp_rw [swap1]

theorem identity (pr : DirProp) :
    A.PPi pr = Dir.post A.toDir pr (fun q p qq => (A.inst pr q p qq).Z) := by
  classical
  rw [post_wide]
  have e : (fun q : Fin t → ℕ => ∑ φ : Fin A.toDir.D.I.nX → Bool,
        Lfun A.toDir pr (fun p qq => gfun A.toDir pr p qq φ) *
          (G A.C φ * (A.toDir.D.weight φ * ∏ i, (q i : ℚ) ^ A.toDir.D.kSel φ i))) =
      fun q => ∑ φ : Fin A.toDir.D.I.nX → Bool,
        (Lfun A.toDir pr (fun p qq => gfun A.toDir pr p qq φ) * G A.C φ) *
          (A.toDir.D.weight φ * ∏ i, (q i : ℚ) ^ A.toDir.D.kSel φ i) := by
    funext q
    exact Finset.sum_congr rfl fun φ _ => by ring
  rw [e, lin_interp]
  unfold WDirData.PPi
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [dirScalar_all pr t A.toDir φ, ← Finset.sum_mul, ← map_sum]
  congr 2
  unfold G
  split_ifs with h
  · rw [one_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [ComponentRCSPInstance.weight, BoolInst.weight, WDirData.toDir, WComponentRCSPInstance.D0,
      WComponentRCSPInstance.weight, List.map_nil, List.prod_nil, mul_one]
    rw [mul_comm]
    congr 2
  · simp

/-! ## Sizes and widths -/

lemma S_eq : A.toDir.S = A.S := by
  show A.C.D0.S + A.nH = _
  rw [S_D0]
  unfold WComponentRCSPInstance.S WDirData.S
  omega

lemma encDd_le (hN : A.C.clauses.Nodup) : A.toDir.encLen ≤ (Dir.n0 A.toDir + 1) ^ 6 := by
  have hn0 : Dir.n0 A.toDir = base A.toDir.D + (4 * A.nH + 3) + A.toDir.S := rfl
  have hS := S_eq A
  have hb : base A.toDir.D = 2 * A.C.nX + 1 + t + 2 * A.C.n := rfl
  have hSS : A.S = A.C.n + A.nH + A.C.nX := rfl
  set M := Dir.n0 A.toDir + 1 with hM
  have h0 := encD0_le A.C hN M (by omega) (by omega) (by show A.C.n ≤ M; omega)
  have hH : A.nH ≤ M := by omega
  have hX : Nat.size A.C.nX + 1 ≤ M := by
    have : Nat.size A.C.nX ≤ A.C.nX := Nat.size_le.2 Nat.lt_two_pow_self
    omega
  have hsH : Nat.size A.nH ≤ A.nH := Nat.size_le.2 Nat.lt_two_pow_self
  have hE : A.toDir.encLen = ComponentRCSPInstance.encLen A.C.D0 + A.nH + A.nH ^ 2 +
      A.nH * (Nat.size A.C.nX + 1) + Nat.size A.nH + 2 * A.nH := rfl
  have e1 : A.nH ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left hH 2
  have e2 : A.nH * (Nat.size A.C.nX + 1) ≤ M * M := Nat.mul_le_mul hH hX
  have hM3 : 3 ≤ M := by omega
  have f1 : M ≤ M ^ 3 := by nlinarith
  have f2 : M ^ 2 ≤ M ^ 3 := by nlinarith
  have f3 : M * M = M ^ 2 := by ring
  have f4 : 27 ≤ M ^ 3 := by
    calc 27 = 3 ^ 3 := by norm_num
      _ ≤ M ^ 3 := Nat.pow_le_pow_left hM3 3
  have f5 : M ^ 3 * M ^ 3 = M ^ 6 := by ring
  have f6 : 19 * M ^ 3 ≤ M ^ 3 * M ^ 3 := Nat.mul_le_mul_right _ (by omega)
  omega

section inst

variable (pr : DirProp) (q : Fin t → ℕ) (p qq : ℕ)

lemma cwidth_wideOf (c : WCons A.C.nX A.C.na A.C.adom) :
    (A.inst pr q p qq).cwidth (A.C.wideOf (Dir.base_le A.toDir (Nat.le_add_right _ _)) c) =
      A.C.cwidth c := by
  show ((c.bscope.image (ixX A.C.D0 (Dir.base_le A.toDir (Nat.le_add_right _ _)))).card : ℝ) +
    ∑ y ∈ c.ascope, Real.logb 2 (A.C.adom y) = _
  unfold WComponentRCSPInstance.cwidth
  congr 1
  exact_mod_cast Finset.card_image_of_injective c.bscope (ixX_inj A.C _)

lemma map_cwidth :
    (A.inst pr q p qq).wide.map (A.inst pr q p qq).cwidth = A.C.wide.map A.C.cwidth := by
  refine Eq.trans (List.map_map (f := A.C.wideOf (Dir.base_le A.toDir (Nat.le_add_right _ _)))
    (g := (A.inst pr q p qq).cwidth) (l := A.C.wide)) ?_
  exact List.map_congr_left fun c _ => cwidth_wideOf A pr q p qq c

lemma filter_len (y : Fin A.C.na) :
    ((A.C.wide.map (A.C.wideOf (Dir.base_le A.toDir (Nat.le_add_right
        (base A.toDir.D + (4 * A.toDir.nH + 3)) A.toDir.S)))).filter
        fun c => decide (y ∈ c.ascope)).length =
      (A.C.wide.filter fun c => decide (y ∈ c.ascope)).length := by
  rw [List.filter_map, List.length_map]
  rfl

theorem wellFormed : (A.inst pr q p qq).WellFormed := by
  intro c hc x hx
  obtain ⟨c0, -, rfl⟩ := List.mem_map.1 hc
  obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hx
  have hy : (y : ℕ) < base A.toDir.D := by
    have : (y : ℕ) < A.C.nX := y.isLt
    show (y : ℕ) < 2 * A.C.nX + 1 + t + 2 * A.C.n
    omega
  constructor
  · show (if (y : ℕ) < base A.toDir.D then baseLo A.toDir.D q y else _) = 0
    rw [if_pos hy]; exact lo_X A.toDir.D q y
  · show (if (y : ℕ) < base A.toDir.D then baseHi A.toDir.D q y else _) = 1
    rw [if_pos hy]; exact hi_X A.toDir.D q y

theorem determined (hD : A.C.Determined) : (A.inst pr q p qq).Determined := by
  intro a _ b b' hb hb' y hy
  refine hD (phiD A a) b b' (fun c hc => ?_) (fun c hc => ?_) y
    (le_of_le_of_eq hy (filter_len A y))
  · exact hb _ (List.mem_map.2 ⟨c, hc, rfl⟩)
  · exact hb' _ (List.mem_map.2 ⟨c, hc, rfl⟩)

theorem auxUsed (hU : A.C.AuxUsed) : ∀ y, ∃ c ∈ (A.inst pr q p qq).wide, y ∈ c.ascope := by
  intro y
  obtain ⟨c, hc, hy⟩ := hU y
  exact ⟨_, List.mem_map.2 ⟨c, hc, rfl⟩, hy⟩

end inst

end PaperII.Batch5.DirWidthProof

namespace PaperII.Batch5

open PaperII.Batch2 PaperII.Batch2.ComponentsProof PaperII.Batch2.DirectedProof
  CompWidthProof DirWidthProof in
/-- **cor:directed-width**, reduction form. -/
theorem corDirectedWidthR : PaperII.Batch5.CorDirectedWidthR := by
  refine ⟨2 * (1 + 6 + 13), fun t A hN pr => ⟨identity A pr, fun q p qq hq hp hqq => ?_, ?_⟩⟩
  · refine ⟨wellFormed A pr q p qq, determined A pr q p qq, auxUsed A pr q p qq,
      ⟨fun x => ?_, fun cc hcc => ?_⟩, ?_, ?_, inst_m0_le A.toDir pr q p qq, ?_, ?_, ?_⟩
    · rw [pow_one]; exact inst_hi_le A.toDir pr q p qq hq hp hqq x
    · exact (inst_scope_le A.toDir pr q p qq 1 (arity_D0 A.C) cc hcc).trans (by norm_num)
    · exact inst_encLen_le' A.toDir pr q p qq 1 6 (arity_D0 A.C) (encDd_le A hN) hq hp hqq
    · show Comp.base A.toDir.D + (4 * A.nH + 3) + A.toDir.S = _
      rw [S_eq]
    · exact (inst_r_le A.toDir pr q p qq).trans (by rw [S_eq])
    · unfold WideInst.totalWidth; rw [DirWidthProof.map_cwidth]; rfl
    · unfold TW.Bw; rw [DirWidthProof.map_cwidth]; rfl
  · rw [← S_eq]; exact dirGrid A.toDir

end PaperII.Batch5

#print axioms PaperII.Batch5.corDirectedWidthR
