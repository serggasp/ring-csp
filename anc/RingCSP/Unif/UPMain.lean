module

public import RingCSP.Unif.UPEmRuns
public import RingCSP.Unif.UPEmSpace
public import RingCSP.Unif.UPLam
public import RingCSP.Unif.UPNodeSize
public import RingCSP.Unif.UNHeight
public import RingCSP.Unif.USem
public import RingCSP.Unif.UEmitLeaf

@[expose] public section

namespace RingCSP.Unif

open RingCSPSpec RingCSPSpecUniform RingCSP.Rcsp RingCSP.Alg Groundwork

/-- Indices of an instruction below `U`. -/
private def UPMain_ok {O : Type} (U : ℕ) : OInstr O → Prop
  | .zero => True
  | .one => True
  | .neg i => i < U
  | .add i j => i < U ∧ j < U
  | .mul i j => i < U ∧ j < U
  | .eval _ => True

private theorem UPMain_ok_mono {O : Type} {U U' : ℕ} (h : U ≤ U') :
    ∀ i : OInstr O, UPMain_ok U i → UPMain_ok U' i
  | .zero, _ => trivial
  | .one, _ => trivial
  | .neg _, hi => by simp only [UPMain_ok] at *; omega
  | .add _ _, hi => by simp only [UPMain_ok] at *; omega
  | .mul _ _, hi => by simp only [UPMain_ok] at *; omega
  | .eval _, _ => trivial

private theorem UPMain_horner {O : Type} (one : ℕ) : ∀ (bs : List Bool) (cur b : ℕ), one < b →
    cur < b → ∀ i ∈ hornerSteps (O := O) one bs cur b,
      UPMain_ok (b + (hornerSteps (O := O) one bs cur b).length) i
  | [], _, _, _, _ => by simp [hornerSteps]
  | x :: bs, cur, b, h1, h2 => by
    cases x
    · have ih := UPMain_horner (O := O) one bs b (b + 1) (by omega) (by omega)
      simp only [hornerSteps, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.length_cons]
      rintro i (rfl | hi)
      · simp only [UPMain_ok]; omega
      · exact UPMain_ok_mono (by omega) _ (ih i hi)
    · have ih := UPMain_horner (O := O) one bs (b + 1) (b + 2) (by omega) (by omega)
      simp only [hornerSteps, ↓reduceIte, List.mem_cons, List.length_cons]
      rintro i (rfl | rfl | hi)
      · simp only [UPMain_ok]; omega
      · simp only [UPMain_ok]; omega
      · exact UPMain_ok_mono (by omega) _ (ih i hi)

private theorem UPMain_emitNat {O : Type} (k b : ℕ) :
    ∀ i ∈ emitNat (O := O) k b, UPMain_ok (b + (emitNat (O := O) k b).length) i := by
  unfold emitNat
  split_ifs
  · simp [UPMain_ok]
  · have ih := UPMain_horner (O := O) b (Nat.bits k).reverse.tail b (b + 1) (by omega) (by omega)
    simp only [List.mem_cons, List.length_cons]
    rintro i (rfl | hi)
    · trivial
    · exact UPMain_ok_mono (by omega) _ (ih i hi)

private theorem UPMain_emitConst {O : Type} (z : ℤ) (b : ℕ) :
    ∀ i ∈ emitConst (O := O) z b, UPMain_ok (b + (emitConst (O := O) z b).length) i := by
  unfold emitConst
  split_ifs
  · exact UPMain_emitNat _ _
  · have ih := UPMain_emitNat (O := O) z.natAbs b
    have hne : (emitNat (O := O) z.natAbs b).length ≥ 1 := by
      unfold emitNat; split_ifs <;> simp
    simp only [List.mem_append, List.mem_singleton, List.length_append, List.length_singleton]
    rintro i (hi | rfl)
    · exact UPMain_ok_mono (by omega) _ (ih i hi)
    · simp only [UPMain_ok]; omega

private theorem UPMain_fold {O : Type} (E : ℕ → ℕ → List (OInstr O)) (isMul : Bool) (b : ℕ)
    (hE : ∀ k b', (∀ i ∈ E k b', UPMain_ok (b' + (E k b').length) i) ∧ E k b' ≠ []) :
    ∀ (l : List ℕ) (st : List (OInstr O) × Option ℕ),
      (∀ i ∈ st.1, UPMain_ok (b + st.1.length) i) → (∀ a, st.2 = some a → a < b + st.1.length) →
      (∀ i ∈ (l.foldl (combStep E isMul b) st).1,
        UPMain_ok (b + (l.foldl (combStep E isMul b) st).1.length) i) ∧
      (∀ a, (l.foldl (combStep E isMul b) st).2 = some a →
        a < b + (l.foldl (combStep E isMul b) st).1.length)
  | [], st, h1, h2 => ⟨h1, h2⟩
  | k :: l, ⟨Q, o⟩, h1, h2 => by
    dsimp only at h1 h2
    rw [List.foldl_cons]
    apply UPMain_fold E isMul b hE l
    · obtain ⟨hE1, hE2⟩ := hE k (b + Q.length)
      have hpos : 0 < (E k (b + Q.length)).length := List.length_pos_of_ne_nil hE2
      cases o with
      | none =>
        simp only [combStep, List.mem_append, List.length_append]
        rintro i (hi | hi)
        · exact UPMain_ok_mono (by omega) _ (h1 i hi)
        · exact UPMain_ok_mono (by omega) _ (hE1 i hi)
      | some a =>
        have ha := h2 a rfl
        simp only [combStep, List.mem_append, List.length_append, List.mem_singleton,
          List.length_singleton]
        rintro i ((hi | hi) | rfl)
        · exact UPMain_ok_mono (by omega) _ (h1 i hi)
        · exact UPMain_ok_mono (by omega) _ (hE1 i hi)
        · cases isMul <;> simp only [UPMain_ok, ↓reduceIte, Bool.false_eq_true, ↓reduceIte] <;> omega
    · obtain ⟨-, hE2⟩ := hE k (b + Q.length)
      have hpos : 0 < (E k (b + Q.length)).length := List.length_pos_of_ne_nil hE2
      cases o with
      | none =>
        simp only [combStep, List.length_append, Option.some.injEq]
        intro a ha; omega
      | some a =>
        simp only [combStep, List.length_append, Option.some.injEq, List.length_singleton]
        intro a ha; omega

private theorem UPMain_combine {O : Type} (E : ℕ → ℕ → List (OInstr O)) (isMul : Bool) (a b : ℕ)
    (hE : ∀ k b', (∀ i ∈ E k b', UPMain_ok (b' + (E k b').length) i) ∧ E k b' ≠ []) :
    ∀ i ∈ combine E isMul a b, UPMain_ok (b + (combine E isMul a b).length) i := by
  have h := (UPMain_fold E isMul b hE (List.range a) ([], none) (by simp) (by simp)).1
  unfold combine
  split
  · cases isMul <;> simp [UPMain_ok]
  · exact h

private theorem UPMain_emitF {Node O : Type} (T : UTree Node O) (f : ℕ) :
    ∀ (n : Node) (b : ℕ), ∀ i ∈ T.emitF f n b, UPMain_ok (b + (T.emitF f n b).length) i := by
  induction f with
  | zero =>
    intro n b
    rcases h : T.kind n <;> simp only [UTree.emitF, h]
    · simp [UPMain_ok]
    · simp [UPMain_ok]
    · exact UPMain_emitConst _ _
    · simp [UPMain_ok]
    · simp [UPMain_ok]
  | succ f ih =>
    intro n b
    rcases h : T.kind n <;> simp only [UTree.emitF, h]
    · exact UPMain_combine _ _ _ _ (fun k b' => ⟨ih _ b', emitF_ne_nil T f _ b'⟩)
    · exact UPMain_combine _ _ _ _ (fun k b' => ⟨ih _ b', emitF_ne_nil T f _ b'⟩)
    · exact UPMain_emitConst _ _
    · simp [UPMain_ok]
    · exact ih _ _

private theorem UPMain_nsize_le (x : ℕ) : Nat.size x ≤ x :=
  Nat.size_le.mpr Nat.lt_two_pow_self

private theorem UPMain_size_list {α : Type} [HasSize α] (l : List α) :
    size l = (l.map fun x => size x + 1).sum + 1 := rfl

private theorem UPMain_size_nat (n : ℕ) : size n = n.size + 1 := rfl

private theorem UPMain_len_le_size {α : Type} [HasSize α] (l : List α) : l.length ≤ size l := by
  rw [UPMain_size_list]
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; omega

private theorem UPMain_weight (U Q : ℕ) (i : OInstr UO) (hi : UPMain_ok U i)
    (hq : ∀ q, i = .eval q → size q ≤ Q) :
    ((onats i).map fun x => size x + 1).sum ≤ Q + 3 * U + 12 := by
  have h2 := UPMain_nsize_le 2
  have h3 := UPMain_nsize_le 3
  have h4 := UPMain_nsize_le 4
  have h5 := UPMain_nsize_le 5
  cases i with
  | zero => simp [onats]
  | one => simp [onats]
  | neg a =>
    have := UPMain_nsize_le a
    simp only [UPMain_ok] at hi
    simp only [onats, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, UPMain_size_nat]
    omega
  | add a b =>
    have := UPMain_nsize_le a
    have := UPMain_nsize_le b
    simp only [UPMain_ok] at hi
    simp only [onats, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, UPMain_size_nat]
    omega
  | mul a b =>
    have := UPMain_nsize_le a
    have := UPMain_nsize_le b
    simp only [UPMain_ok] at hi
    simp only [onats, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, UPMain_size_nat]
    omega
  | eval q =>
    have hQ := hq q rfl
    have hs : size q = size q.1 + size q.2 := rfl
    rw [UPMain_size_list] at hs
    simp only [onats, List.map_cons, List.sum_cons, UPMain_size_nat] at hs ⊢
    omega

private theorem UPMain_size_out (U Q : ℕ) (P : List (OInstr UO)) (hP : ∀ i ∈ P, UPMain_ok U i)
    (hq : ∀ q, OInstr.eval q ∈ P → size q ≤ Q) :
    size (P.flatMap onats) ≤ P.length * (Q + 3 * U + 12) + 1 := by
  induction P with
  | nil => simp
  | cons i P ih =>
    have h1 := UPMain_weight U Q i (hP i List.mem_cons_self)
      (fun q hqi => hq q (by rw [← hqi]; exact List.mem_cons_self))
    have h2 := ih (fun j hj => hP j (List.mem_cons_of_mem _ hj))
      (fun q hqP => hq q (List.mem_cons_of_mem _ hqP))
    rw [UPMain_size_list] at h2 ⊢
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.length_cons] at h2 ⊢
    nlinarith

private theorem UPMain_height_top (x0 : ℕ) (sd : SData) :
    UNode.height (top x0 sd) ≤ 8 * size (top x0 sd) + 2 := by
  unfold top
  split
  · simp [UNode.height]
  · rename_i j _
    have h1 : size (UNode.root (ksU x0 j) sd) = size (ksRep (ksU x0 j)) + size sd.rep + 5 := rfl
    have h2 := UPMain_len_le_size (ksRep (ksU x0 j))
    have h3 : (ksRep (ksU x0 j)).length = (ksU x0 j).length := by simp [ksRep]
    simp only [UNode.height]
    omega

private theorem UPMain_ev_size (c1 : ℕ) (n : UNode) (hk : (uTree c1).kind n = .eval) :
    size ((uTree c1).ev n) ≤ size n := by
  cases n with
  | ev q => show size q ≤ size q + 1 + 1; omega
  | znf _ ctx => cases ctx <;> simp [uTree, UNode.kind] at hk
  | ampSum _ _ ctx => cases ctx <;> simp [uTree, UNode.kind] at hk
  | bfProd _ ctx => cases ctx <;> simp [uTree, UNode.kind] at hk
  | root ks _ =>
    simp only [uTree, UNode.kind] at hk
    split_ifs at hk
  | sigma ks _ _ ctx =>
    simp only [uTree, UNode.kind] at hk
    split_ifs at hk
  | _ => simp [uTree, UNode.kind] at hk

private theorem UPMain_descLen_pos (S : Shape) : 1 ≤ descLen S := by
  simp [descLen, encNats, shapeNats, encNat]
  omega

private theorem UPMain_quad (Z : ℕ) (hZ : 1 ≤ Z) :
    (8 * Z + 4) * (9 * Z + 16) + Z * (Z + 3 * Z + 12) + 1 + 2 * Z + 8 ≤ 400 * Z ^ 2 ∧
      2 * Z + Z + 1 ≤ 400 * Z ^ 2 := by
  constructor <;> nlinarith

private theorem UPMain_final (a d Λ D h ns so uw len : ℕ) (hΛ : 1 ≤ Λ) (hD : 1 ≤ D)
    (hh : h ≤ 8 * (a * (D + Λ + 1) ^ d) + 2) (hns : ns ≤ a * (D + Λ + 1) ^ d + Λ + 2)
    (hso : so ≤ len * (a * (D + Λ + 1) ^ d + 3 * len + 12) + 1) (huw : uw ≤ Λ) (hlen : len ≤ Λ) :
    2 * uw + a * (Λ + 1) ^ d + 1 ≤ (Λ * (D + 1)) ^ (400 * (a + 1) ^ 2 * (2 ^ d) ^ 2 + 2 * d + 2) ∧
    (h + 2) * (a * (D + Λ + 1) ^ d + 4 * ns + 8) + so + 2 * (a * (Λ + 1) ^ d) + 8 ≤
      (Λ * (D + 1)) ^ (400 * (a + 1) ^ 2 * (2 ^ d) ^ 2 + 2 * d + 2) := by
  set X := Λ * (D + 1) with hX
  set Z := (a + 1) * (2 * X) ^ d * X with hZ
  set S0 := a * (D + Λ + 1) ^ d with hS0
  set C := 400 * (a + 1) ^ 2 * (2 ^ d) ^ 2 with hC
  have hX2 : 2 ≤ X := by rw [hX]; nlinarith
  have hΛX : Λ ≤ X := by rw [hX]; nlinarith
  have hDX : D + Λ + 1 ≤ 2 * X := by rw [hX]; nlinarith
  have hp1 : 1 ≤ (a + 1) * (2 * X) ^ d := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hXZ : X ≤ Z := by rw [hZ]; nlinarith
  have hS0Z : S0 ≤ Z := by
    have : (D + Λ + 1) ^ d ≤ (2 * X) ^ d := Nat.pow_le_pow_left hDX d
    calc S0 ≤ (a + 1) * (2 * X) ^ d := Nat.mul_le_mul (by omega) this
      _ ≤ Z := by rw [hZ]; nlinarith
  have hN0 : a * (Λ + 1) ^ d ≤ S0 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) d)
  have hZ1 : 1 ≤ Z := by omega
  have hkey : 400 * Z ^ 2 ≤ X ^ (C + 2 * d + 2) := by
    have e1 : 400 * Z ^ 2 = C * X ^ (2 * d + 2) := by rw [hZ, hC]; ring_nf
    have e2 : C < X ^ C := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hX2 C)
    rw [e1, show C + 2 * d + 2 = C + (2 * d + 2) by ring, pow_add X C (2 * d + 2)]
    exact Nat.mul_le_mul_right _ e2.le
  have hlenZ : len ≤ Z := by omega
  have hso' : so ≤ Z * (Z + 3 * Z + 12) + 1 :=
    hso.trans (by have := Nat.mul_le_mul hlenZ (show S0 + 3 * len + 12 ≤ Z + 3 * Z + 12 by omega); omega)
  have hprod : (h + 2) * (S0 + 4 * ns + 8) ≤ (8 * Z + 4) * (9 * Z + 16) :=
    Nat.mul_le_mul (by nlinarith) (by omega)
  obtain ⟨hq, hq2⟩ := UPMain_quad Z hZ1
  constructor
  · omega
  · omega

/-- Horner steps never emit `eval`. -/
private theorem UPMain_L_horner {O : Type} (one : ℕ) (q : O) :
    ∀ (bs : List Bool) (cur b : ℕ), OInstr.eval q ∉ hornerSteps (O := O) one bs cur b
  | [], _, _ => by simp [hornerSteps]
  | x :: bs, cur, b => by
    have ih := UPMain_L_horner one q bs
    cases x
    · simpa [hornerSteps] using ih _ _
    · simpa [hornerSteps] using ih _ _

/-- A constant emits no `eval`. -/
private theorem UPMain_L_const {O : Type} (z : ℤ) (b : ℕ) (q : O) :
    OInstr.eval q ∉ emitConst (O := O) z b := by
  intro h
  unfold emitConst emitNat at h
  split_ifs at h <;> simp at h
  all_goals exact UPMain_L_horner _ q _ _ _ h

/-- The membership of an `eval` in a fold of `combStep`. -/
private theorem UPMain_L_fold {O : Type} (E : ℕ → ℕ → List (OInstr O)) (isMul : Bool) (b : ℕ)
    (q : O) : ∀ (l : List ℕ) (st : List (OInstr O) × Option ℕ),
    OInstr.eval q ∈ (l.foldl (combStep E isMul b) st).1 →
      OInstr.eval q ∈ st.1 ∨ ∃ k ∈ l, ∃ b', OInstr.eval q ∈ E k b'
  | [], st, h => Or.inl h
  | k :: l, st, h => by
    rw [List.foldl_cons] at h
    rcases UPMain_L_fold E isMul b q l _ h with h1 | ⟨k', hk', b', h2⟩
    · obtain ⟨Q, o⟩ := st
      cases o
      · dsimp only [combStep] at h1
        rcases List.mem_append.mp h1 with h1 | h1
        · exact Or.inl h1
        · exact Or.inr ⟨k, List.mem_cons_self, _, h1⟩
      · dsimp only [combStep] at h1
        rcases List.mem_append.mp h1 with h1 | h1
        · rcases List.mem_append.mp h1 with h1 | h1
          · exact Or.inl h1
          · exact Or.inr ⟨k, List.mem_cons_self, _, h1⟩
        · rw [List.mem_singleton] at h1
          cases isMul <;> simp at h1
    · exact Or.inr ⟨k', List.mem_cons_of_mem _ hk', b', h2⟩

/-- A sum or product emits an `eval` only through a child. -/
private theorem UPMain_L_combine {O : Type} (E : ℕ → ℕ → List (OInstr O)) (isMul : Bool)
    (a b : ℕ) (q : O) (h : OInstr.eval q ∈ combine E isMul a b) :
    ∃ k < a, ∃ b', OInstr.eval q ∈ E k b' := by
  unfold combine at h
  split at h
  · cases isMul <;> simp at h
  · rcases UPMain_L_fold E isMul b q (List.range a) ([], none) h with h1 | ⟨k, hk, b', h2⟩
    · simp at h1
    · exact ⟨k, List.mem_range.mp hk, b', h2⟩

private theorem UPMain_evalE {Node O : Type} (T : UTree Node O) (root : Node)
    (hh : ∀ n, T.HeightOK n) (f : ℕ) (n : Node)
    (hn : T.ReachE root n) (b : ℕ) (q : O) (hq : OInstr.eval q ∈ T.emitF f n b) :
    ∃ n', T.ReachE root n' ∧ T.kind n' = .eval ∧ T.ev n' = q := by
  induction f generalizing n b with
  | zero =>
    simp only [UTree.emitF] at hq
    split at hq
    · exact absurd hq (UPMain_L_const _ _ _)
    · simp at hq
      exact ⟨n, hn, by assumption, hq.symm⟩
    · simp at hq
    · simp at hq
  | succ f ih =>
    simp only [UTree.emitF] at hq
    split at hq
    · obtain ⟨k, hk, b', h2⟩ := UPMain_L_combine _ _ _ _ _ hq
      rename_i heq
      have hnl : ¬ T.IsLeaf n := by simp [UTree.IsLeaf, heq]
      exact ih (T.child n k) (UTree.ReachE.step k hn hnl (by simp [heq]) hk) b' h2
    · obtain ⟨k, hk, b', h2⟩ := UPMain_L_combine _ _ _ _ _ hq
      rename_i heq
      have hnl : ¬ T.IsLeaf n := by simp [UTree.IsLeaf, heq]
      exact ih (T.child n k) (UTree.ReachE.step k hn hnl (by simp [heq]) hk) b' h2
    · exact absurd hq (UPMain_L_const _ _ _)
    · simp at hq
      rename_i heq
      exact ⟨n, hn, heq, hq.symm⟩
    · rename_i heq
      have hpos : 0 < T.arity n := (hh n).2 heq
      exact ih (T.child n (T.argminIdx n)) (UTree.ReachE.choose hn heq hpos) b hq

/-- **P16.** -/
theorem emitter_main (c1 : ℕ) (hc1 : C1OK c1) (cp : ℕ) :
    ∃ x0 : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ e' : ℕ, ∀ S : Shape, S.Reduced →
      ((progU c1 x0 (sdata S)).length : ℝ) ≤ TsqU c S ∧
      ∃ t Sz : ℕ, t ≤ (⌈TsqU c S⌉₊ * (descLen S + 1)) ^ e' ∧
        Sz ≤ (⌈TsqU c S⌉₊ * (descLen S + 1)) ^ e' ∧
        ((uTree c1).emitM (needU cp) onats).Runs (top x0 (sdata S)) t Sz
          (encNats ((progU c1 x0 (sdata S)).flatMap onats)) := by
  obtain ⟨x0, c, hc, hlam⟩ := lam_path c1 hc1
  obtain ⟨a, d, hnode⟩ := node_size c1 cp x0
  refine ⟨x0, c, hc, 400 * (a + 1) ^ 2 * (2 ^ d) ^ 2 + 2 * d + 2, fun S hS => ?_⟩
  obtain ⟨hw, hlen, hl⟩ := hlam S hS
  refine ⟨hlen, ?_⟩
  have hTpos : 0 < TsqU c S := by unfold TsqU; positivity
  have hΛ : 1 ≤ ⌈TsqU c S⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hTpos).ne'
  have hTΛ : TsqU c S ≤ (⌈TsqU c S⌉₊ : ℝ) := Nat.le_ceil _
  have hwN : uwz c1 (top x0 (sdata S)) ≤ ⌈TsqU c S⌉₊ := by exact_mod_cast hw.trans hTΛ
  have hlenN : (progU c1 x0 (sdata S)).length ≤ ⌈TsqU c S⌉₊ := by exact_mod_cast hlen.trans hTΛ
  have hlamN : ∀ n, (uTree c1).ReachE (top x0 (sdata S)) n → ∀ ks fr ctx, n = .znf ks (fr :: ctx) →
      ampOKU ks fr = true → 2 ^ lamFr fr ≤ ⌈TsqU c S⌉₊ := by
    intro n hn ks fr ctx h1 h2
    have := (hl n hn ks fr ctx h1 h2).trans hTΛ
    exact_mod_cast this
  have hns := hnode S hS _ hlamN
  have hD := UPMain_descLen_pos S
  generalize ⌈TsqU c S⌉₊ = Λ at hΛ hwN hlenN hns ⊢
  set root := top x0 (sdata S) with hroot
  set S0 := a * (descLen S + Λ + 1) ^ d with hS0
  set N0 := a * (Λ + 1) ^ d with hN0
  have hh : ∀ m, (uTree c1).Reach root m → (uTree c1).HeightOK m := fun m _ => uTree_heightOK c1 m
  have hprog : progU c1 x0 (sdata S) = (uTree c1).emitF ((uTree c1).height root) root 0 := rfl
  have hlenU : (uTree c1).ulen ((uTree c1).height root) root = (progU c1 x0 (sdata S)).length := by
    rw [hprog, emitF_length]
  have hpow : 1 ≤ 2 ^ S0 := Nat.one_le_two_pow
  have hsz := emitM_size_le (uTree c1) (needU cp) onats root hh N0 (fun m hm => (hns m hm).2.1) S0
    (2 ^ S0 + Λ) (fun m hm => (hns m hm).1) (fun m hm => (hns m hm).2.2.trans (by omega))
    (by rw [hlenU]; omega)
  have hrun := emitM_runs (uTree c1) (needU cp) onats root hh N0 (fun m hm => (hns m hm).2.1) _ hsz
  refine ⟨_, _, ?_, ?_, hrun⟩
  · have := (UPMain_final a d Λ (descLen S) 0 0 0 (uwz c1 root) 0 hΛ hD (by omega) (by omega)
      (by omega) hwN (by omega)).1
    exact this
  · -- the bounds on the pieces
    have hheight : (uTree c1).height root ≤ 8 * S0 + 2 := by
      have h1 : UNode.height root ≤ 8 * size root + 2 := UPMain_height_top x0 (sdata S)
      have h2 := (hns root UTree.ReachE.refl).1
      show UNode.height root ≤ _
      omega
    have hnsB : Nat.size (2 ^ S0 + Λ + 1) ≤ S0 + Λ + 2 := by
      apply Nat.size_le.mpr
      have h1 : Λ + 2 < 2 ^ (Λ + 2) := Nat.lt_two_pow_self
      rw [show S0 + Λ + 2 = S0 + (Λ + 2) by omega, pow_add]
      generalize 2 ^ S0 = P at hpow ⊢
      generalize 2 ^ (Λ + 2) = R at h1 ⊢
      nlinarith
    have hout : size (((uTree c1).emitF ((uTree c1).height root) root 0).flatMap onats) ≤
        (progU c1 x0 (sdata S)).length * (S0 + 3 * (progU c1 x0 (sdata S)).length + 12) + 1 := by
      rw [hprog]
      apply UPMain_size_out
      · intro i hi
        have := UPMain_emitF (uTree c1) _ root 0 i hi
        simpa using this
      · intro q hq
        obtain ⟨n', hn', hk, hev⟩ :=
          UPMain_evalE (uTree c1) root (uTree_heightOK c1) _ root UTree.ReachE.refl 0 q hq
        rw [← hev]
        exact (UPMain_ev_size c1 n' hk).trans (hns n' hn').1
    have := (UPMain_final a d Λ (descLen S) ((uTree c1).height root) (Nat.size (2 ^ S0 + Λ + 1))
      (size (((uTree c1).emitF ((uTree c1).height root) root 0).flatMap onats)) 0
      (progU c1 x0 (sdata S)).length hΛ hD hheight hnsB hout (by omega) hlenN).2
    exact this

/- Old proof of `emitter_main` (before the ReachE revision), for porting:

theorem emitter_main (c1 : ℕ) (hc1 : C1OK c1) (cp : ℕ) :
    ∃ x0 : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ e' : ℕ, ∀ S : Shape, S.Reduced →
      ((progU c1 x0 (sdata S)).length : ℝ) ≤ TsqU c S ∧
      ∃ t Sz : ℕ, t ≤ (⌈TsqU c S⌉₊ * (descLen S + 1)) ^ e' ∧
        Sz ≤ (⌈TsqU c S⌉₊ * (descLen S + 1)) ^ e' ∧
        ((uTree c1).emitM (needU cp) onats).Runs (top x0 (sdata S)) t Sz
          (encNats ((progU c1 x0 (sdata S)).flatMap onats)) := by
  obtain ⟨x0, c, hc, hlam⟩ := lam_path c1 hc1
  obtain ⟨a, d, hnode⟩ := node_size c1 cp x0
  refine ⟨x0, c, hc, 400 * (a + 1) ^ 2 * (2 ^ d) ^ 2 + 2 * d + 2, fun S hS => ?_⟩
  obtain ⟨hw, hlen, hl⟩ := hlam S hS
  refine ⟨hlen, ?_⟩
  have hTpos : 0 < TsqU c S := by unfold TsqU; positivity
  have hΛ : 1 ≤ ⌈TsqU c S⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hTpos).ne'
  have hTΛ : TsqU c S ≤ (⌈TsqU c S⌉₊ : ℝ) := Nat.le_ceil _
  have hwN : uwz c1 (top x0 (sdata S)) ≤ ⌈TsqU c S⌉₊ := by exact_mod_cast hw.trans hTΛ
  have hlenN : (progU c1 x0 (sdata S)).length ≤ ⌈TsqU c S⌉₊ := by exact_mod_cast hlen.trans hTΛ
  have hlamN : ∀ n, (uTree c1).Reach (top x0 (sdata S)) n → ∀ ks fr ctx, n = .znf ks (fr :: ctx) →
      ampOKU ks fr = true → 2 ^ lamFr fr ≤ ⌈TsqU c S⌉₊ := by
    intro n hn ks fr ctx h1 h2
    have := (hl n hn ks fr ctx h1 h2).trans hTΛ
    exact_mod_cast this
  have hns := hnode S hS _ hlamN
  have hD := UPMain_descLen_pos S
  generalize ⌈TsqU c S⌉₊ = Λ at hΛ hwN hlenN hns ⊢
  set root := top x0 (sdata S) with hroot
  set S0 := a * (descLen S + Λ + 1) ^ d with hS0
  set N0 := a * (Λ + 1) ^ d with hN0
  have hh : ∀ m, (uTree c1).Reach root m → (uTree c1).HeightOK m := fun m _ => uTree_heightOK c1 m
  have hprog : progU c1 x0 (sdata S) = (uTree c1).emitF ((uTree c1).height root) root 0 := rfl
  have hlenU : (uTree c1).ulen ((uTree c1).height root) root = (progU c1 x0 (sdata S)).length := by
    rw [hprog, emitF_length]
  have hpow : 1 ≤ 2 ^ S0 := Nat.one_le_two_pow
  have hsz := emitM_size_le (uTree c1) (needU cp) onats root hh N0 (fun m hm => (hns m hm).2.1) S0
    (2 ^ S0 + Λ) (fun m hm => (hns m hm).1) (fun m hm => (hns m hm).2.2.trans (by omega))
    (by rw [hlenU]; omega)
  have hrun := emitM_runs (uTree c1) (needU cp) onats root hh N0 (fun m hm => (hns m hm).2.1) _ hsz
  refine ⟨_, _, ?_, ?_, hrun⟩
  · have := (UPMain_final a d Λ (descLen S) 0 0 0 (uwz c1 root) 0 hΛ hD (by omega) (by omega)
      (by omega) hwN (by omega)).1
    exact this
  · -- the bounds on the pieces
    have hheight : (uTree c1).height root ≤ 8 * S0 + 2 := by
      have h1 : UNode.height root ≤ 8 * size root + 2 := UPMain_height_top x0 (sdata S)
      have h2 := (hns root UTree.Reach.refl).1
      show UNode.height root ≤ _
      omega
    have hnsB : Nat.size (2 ^ S0 + Λ + 1) ≤ S0 + Λ + 2 := by
      apply Nat.size_le.mpr
      have h1 : Λ + 2 < 2 ^ (Λ + 2) := Nat.lt_two_pow_self
      rw [show S0 + Λ + 2 = S0 + (Λ + 2) by omega, pow_add]
      generalize 2 ^ S0 = P at hpow ⊢
      generalize 2 ^ (Λ + 2) = R at h1 ⊢
      nlinarith
    have hout : size (((uTree c1).emitF ((uTree c1).height root) root 0).flatMap onats) ≤
        (progU c1 x0 (sdata S)).length * (S0 + 3 * (progU c1 x0 (sdata S)).length + 12) + 1 := by
      rw [hprog]
      apply UPMain_size_out
      · intro i hi
        have := UPMain_emitF (uTree c1) _ root 0 i hi
        simpa using this
      · intro q hq
        obtain ⟨n', hn', hk, hev⟩ :=
          emitF_eval_mem (uTree c1) root hh _ root UTree.Reach.refl 0 q hq
        rw [← hev]
        exact (UPMain_ev_size c1 n' hk).trans (hns n' hn').1
    have := (UPMain_final a d Λ (descLen S) ((uTree c1).height root) (Nat.size (2 ^ S0 + Λ + 1))
      (size (((uTree c1).emitF ((uTree c1).height root) root 0).flatMap onats)) 0
      (progU c1 x0 (sdata S)).length hΛ hD hheight hnsB hout (by omega) hlenN).2
    exact this
-/

end RingCSP.Unif
