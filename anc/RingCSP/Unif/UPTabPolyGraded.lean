module

public import RingCSP.Unif.UPDefs
public import RingCSP.Unif.UPTabDefs
public import ToTuring.Lib.Nat2
public import ToTuring.Lib.List2
public import ToTuring.Lib.List3
public import ToTuring.Lib.Unary
public import ToTuring.Lib.Int
public import RingCSP.Unif.UPTabPolyBase
public import RingCSP.Unif.UPTabPolyComb
public import RingCSP.Unif.UPTabPolyVec

@[expose] public section

namespace RingCSP.Unif

open RingCSP.Rcsp RingCSP.Rcsp.Pc Groundwork Groundwork.PolyT

variable {β : Type} [Enc β]

variable {M D Di : β → ℕ} {PT : β → PartT}

/-- **P10l.** -/
@[fun_prop] theorem polyT_gmulQ {W : β → ℕ} {a b : β → List (List ℕ)} (hM : PolyT M) (hD : PolyT D) (hDi : PolyT Di) (hPT : PolyT PT)
    (hW : PolyT W) (ha : PolyT a) (hb : PolyT b) :
    PolyT fun x => gmulQ (opsMD (M x) (D x) (Di x)) (PT x) (W x) (a x) (b x) := by
  unfold gmulQ
  refine PolyT.map ?_ (polyT_rangeQ hPT (by fun_prop))
  refine polyT_md_vsumN (by fun_prop) (by fun_prop) (by fun_prop) (Unary.of_length (by fun_prop)) ?_
  refine PolyT.map ?_ (polyT_rangeQ (by fun_prop) (by fun_prop))
  fun_prop

/-- **P10l.** -/
@[fun_prop] theorem polyT_goneQ {W : β → ℕ} (hM : PolyT M) (hD : PolyT D) (hDi : PolyT Di) (hPT : PolyT PT) (hW : PolyT W) :
    PolyT fun x => goneQ (opsMD (M x) (D x) (Di x)) (PT x) (W x) := by
  unfold goneQ
  refine PolyT.map ?_ (polyT_rangeQ hPT (by fun_prop))
  fun_prop

/-- **P10l.** -/
@[fun_prop] theorem polyT_phiPQ {W n : β → ℕ} (hM : PolyT M) (hD : PolyT D) (hDi : PolyT Di) (hPT : PolyT PT) (hW : PolyT W) (hn : PolyT n) :
    PolyT fun x => phiPQ (opsMD (M x) (D x) (Di x)) (PT x) (W x) (n x) := by
  unfold phiPQ
  refine PolyT.map ?_ (polyT_rangeQ hPT (by fun_prop))
  fun_prop

/-! ### Size bounds for `phiMonoQ` -/

private abbrev UPTabPolyGraded_bnd (V : ℕ) (v : List ℕ) : Prop := ∀ e ∈ v, e ≤ V

private theorem UPTabPolyGraded_zipWith (M U V : ℕ) : ∀ (a b : List ℕ), UPTabPolyGraded_bnd U a →
    UPTabPolyGraded_bnd V b → UPTabPolyGraded_bnd (U + V) (List.zipWith (fun a b => (a + b) % M) a b)
  | [], _, _, _ => by simp [UPTabPolyGraded_bnd]
  | _ :: _, [], _, _ => by simp [UPTabPolyGraded_bnd]
  | x :: a, y :: b, ha, hb => by
    intro e he
    simp only [List.zipWith_cons_cons, List.mem_cons] at he
    rcases he with rfl | he
    · have := ha x (by simp); have := hb y (by simp)
      exact (Nat.mod_le _ _).trans (by omega)
    · exact UPTabPolyGraded_zipWith M U V a b (fun e h => ha e (by simp [h]))
        (fun e h => hb e (by simp [h])) e he

private theorem UPTabPolyGraded_sum (M D Di V : ℕ) : ∀ l : List ℕ, UPTabPolyGraded_bnd V l →
    (opsMD M D Di).sum l ≤ l.length * V
  | [], _ => by simp [ROps.sum, opsMD, modOps]
  | x :: l, h => by
    have h1 := UPTabPolyGraded_sum M D Di V l (fun e he => h e (by simp [he]))
    have h2 := h x (by simp)
    have : (opsMD M D Di).sum (x :: l) = (x + (opsMD M D Di).sum l) % M := by
      simp [ROps.sum, opsMD, modOps]
    rw [this, List.length_cons, Nat.succ_mul]
    exact (Nat.mod_le _ _).trans (by omega)

private theorem UPTabPolyGraded_get (M D Di V : ℕ) (v : List ℕ) (hv : UPTabPolyGraded_bnd V v) (i : ℕ) :
    (opsMD M D Di).get v i ≤ V := by
  simp only [ROps.get, List.getD_eq_getElem?_getD]
  cases h : v[i]? with
  | none => simp [opsMD, modOps]
  | some e => exact hv e (List.mem_of_getElem? h)

private theorem UPTabPolyGraded_getD (V : ℕ) (a : List (List ℕ)) (ha : ∀ v ∈ a, UPTabPolyGraded_bnd V v)
    (i : ℕ) : UPTabPolyGraded_bnd V (a.getD i []) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : a[i]? with
  | none => simp [UPTabPolyGraded_bnd]
  | some e => exact ha e (List.mem_of_getElem? h)

private theorem UPTabPolyGraded_ptlen (PT : PartT) (E : ℕ) : (PT.getD E []).length ≤ len PT := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : PT[E]? with
  | none => simp
  | some e => exact (length_le_len e).trans (len_le_of_mem (List.mem_of_getElem? h))

private theorem UPTabPolyGraded_vmul (M D Di : ℕ) (PT : PartT) (E1 E2 Va Vb : ℕ) (a b : List ℕ)
    (ha : UPTabPolyGraded_bnd Va a) (hb : UPTabPolyGraded_bnd Vb b) :
    UPTabPolyGraded_bnd (len PT * len PT * (Va * Vb)) (vmulQ (opsMD M D Di) PT E1 E2 a b) := by
  intro e he
  simp only [vmulQ, List.mem_map] at he
  obtain ⟨κ, -, rfl⟩ := he
  refine (UPTabPolyGraded_sum M D Di (Va * Vb) _ ?_).trans ?_
  · intro e he
    simp only [List.mem_flatMap, List.mem_map] at he
    obtain ⟨i, -, j, -, rfl⟩ := he
    split
    · exact (Nat.mod_le _ _).trans (Nat.mul_le_mul (UPTabPolyGraded_get M D Di Va a ha i)
        (UPTabPolyGraded_get M D Di Vb b hb j))
    · simp [opsMD, modOps]
  · simp only [List.length_flatMap, List.length_map, List.length_range, List.map_const',
      List.sum_replicate, smul_eq_mul]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (UPTabPolyGraded_ptlen PT E1) (UPTabPolyGraded_ptlen PT E2))

private theorem UPTabPolyGraded_vsumN (M D Di U n : ℕ) : ∀ l : List (List ℕ),
    (∀ v ∈ l, UPTabPolyGraded_bnd U v) →
    UPTabPolyGraded_bnd (l.length * U) ((opsMD M D Di).vsumN n l) ∧ ((opsMD M D Di).vsumN n l).length ≤ n
  | [], _ => by
    refine ⟨fun e he => ?_, by simp [ROps.vsumN]⟩
    simp only [ROps.vsumN, List.foldr_nil, List.mem_replicate] at he
    simp [he.2, opsMD, modOps]
  | v :: l, h => by
    obtain ⟨h1, h2⟩ := UPTabPolyGraded_vsumN M D Di U n l (fun w hw => h w (by simp [hw]))
    have e : (opsMD M D Di).vsumN n (v :: l) =
        List.zipWith (fun a b => (a + b) % M) v ((opsMD M D Di).vsumN n l) := by
      simp [ROps.vsumN, ROps.vadd, opsMD, modOps]
    rw [e, List.length_cons, Nat.succ_mul, Nat.add_comm _ U]
    refine ⟨UPTabPolyGraded_zipWith M U _ v _ (h v (by simp)) h1, ?_⟩
    rw [List.length_zipWith]; omega

private theorem UPTabPolyGraded_gmul (M D Di : ℕ) (PT : PartT) (W Va Vb : ℕ) (a b : List (List ℕ))
    (ha : ∀ v ∈ a, UPTabPolyGraded_bnd Va v) (hb : ∀ v ∈ b, UPTabPolyGraded_bnd Vb v) :
    (gmulQ (opsMD M D Di) PT W a b).length ≤ len PT ∧
    ∀ v ∈ gmulQ (opsMD M D Di) PT W a b, v.length ≤ len PT ∧
      UPTabPolyGraded_bnd (len PT * (len PT * len PT * (Va * Vb))) v := by
  refine ⟨?_, fun v hv => ?_⟩
  · simp only [gmulQ, rangeQ, List.length_map, List.length_range]
    exact (Nat.min_le_right _ _).trans (length_le_len PT)
  · simp only [gmulQ, List.mem_map] at hv
    obtain ⟨w, -, rfl⟩ := hv
    obtain ⟨h1, h2⟩ := UPTabPolyGraded_vsumN M D Di (len PT * len PT * (Va * Vb)) (PT.getD w []).length
      ((rangeQ PT (w + 1)).map fun w1 =>
        vmulQ (opsMD M D Di) PT w1 (w - w1) (a.getD w1 []) (b.getD (w - w1) []))
      (by
        intro v hv
        simp only [List.mem_map] at hv
        obtain ⟨w1, -, rfl⟩ := hv
        exact UPTabPolyGraded_vmul M D Di PT _ _ Va Vb _ _ (UPTabPolyGraded_getD Va a ha _)
          (UPTabPolyGraded_getD Vb b hb _))
    refine ⟨h2.trans (UPTabPolyGraded_ptlen PT w), fun e he => (h1 e he).trans ?_⟩
    simp only [rangeQ, List.length_map, List.length_range]
    exact Nat.mul_le_mul_right _ ((Nat.min_le_right _ _).trans (length_le_len PT))

private theorem UPTabPolyGraded_phiP (M D Di : ℕ) (PT : PartT) (W n : ℕ) :
    ∀ v ∈ phiPQ (opsMD M D Di) PT W n, UPTabPolyGraded_bnd ((M + 1) * 2 ^ len PT) v := by
  intro v hv
  simp only [phiPQ, List.mem_map] at hv
  obtain ⟨w, -, rfl⟩ := hv
  intro e he
  split at he
  · simp only [ROps.vscale, basisVQ, List.map_map, List.mem_map, Function.comp] at he
    obtain ⟨ν, -, rfl⟩ := he
    have hs : (opsMD M D Di).sgn (n - 1) ≤ M + 1 := by
      unfold ROps.sgn; split
      · simp only [opsMD, modOps]; exact (Nat.mod_le _ _).trans (by omega)
      · simp only [opsMD, modOps]; exact (Nat.mod_le _ _).trans (by omega)
    have hc : (opsMD M D Di).nat (chooseQ PT n w) ≤ 2 ^ len PT := by
      simp only [opsMD, modOps, chooseQ]
      exact (Nat.mod_le _ _).trans ((Nat.choose_le_two_pow _ _).trans
        (Nat.pow_le_pow_right (by omega) ((Nat.min_le_right _ _).trans (length_le_len PT))))
    have h1 : ((if ν = [w] then (opsMD M D Di).one else (opsMD M D Di).zero)) ≤ 1 := by
      split
      · simp only [opsMD, modOps]; exact Nat.mod_le _ _
      · simp [opsMD, modOps]
    simp only [opsMD, modOps] at hs hc h1 ⊢
    refine (Nat.mod_le _ _).trans ((Nat.mul_le_mul_right _ (Nat.mod_le _ _)).trans ?_)
    calc _ ≤ ((M + 1) * 2 ^ len PT) * 1 := Nat.mul_le_mul (Nat.mul_le_mul hs hc) h1
      _ = _ := by ring
  · simp only [zeroVQ, List.mem_map] at he
    obtain ⟨_, -, rfl⟩ := he
    simp [opsMD, modOps]

private theorem UPTabPolyGraded_gone (M D Di : ℕ) (PT : PartT) (W : ℕ) :
    (goneQ (opsMD M D Di) PT W).length ≤ len PT ∧
    ∀ v ∈ goneQ (opsMD M D Di) PT W, v.length ≤ len PT ∧ UPTabPolyGraded_bnd 1 v := by
  refine ⟨?_, fun v hv => ?_⟩
  · simp only [goneQ, rangeQ, List.length_map, List.length_range]
    exact (Nat.min_le_right _ _).trans (length_le_len PT)
  · simp only [goneQ, List.mem_map] at hv
    obtain ⟨w, -, rfl⟩ := hv
    split
    · refine ⟨?_, ?_⟩
      · have : len PT ≥ 2 := by
          cases PT with
          | nil => simp [len_nil]
          | cons a l => rw [len_cons]; omega
        simp; omega
      · intro e he
        simp only [List.mem_singleton] at he
        subst he; simp only [opsMD, modOps]; exact Nat.mod_le _ _
    · refine ⟨by simpa [zeroVQ] using UPTabPolyGraded_ptlen PT w, ?_⟩
      intro e he
      simp only [zeroVQ, List.mem_map] at he
      obtain ⟨_, -, rfl⟩ := he
      simp [opsMD, modOps]

private theorem UPTabPolyGraded_inv (M D Di : ℕ) (PT : PartT) (W : ℕ) : ∀ (r : List ℕ) (k : ℕ)
    (acc : List (List ℕ)), (acc.length ≤ len PT ∧ ∀ v ∈ acc, v.length ≤ len PT ∧
      UPTabPolyGraded_bnd ((len PT ^ 3 * ((M + 1) * 2 ^ len PT)) ^ k) v) →
    let res := r.foldl (fun acc n => gmulQ (opsMD M D Di) PT W acc (phiPQ (opsMD M D Di) PT W n)) acc
    res.length ≤ len PT ∧ ∀ v ∈ res, v.length ≤ len PT ∧
      UPTabPolyGraded_bnd ((len PT ^ 3 * ((M + 1) * 2 ^ len PT)) ^ (k + r.length)) v
  | [], k, acc, h => by simpa using h
  | n :: r, k, acc, h => by
    intro res
    have hg := UPTabPolyGraded_gmul M D Di PT W _ _ acc (phiPQ (opsMD M D Di) PT W n)
      (fun v hv => (h.2 v hv).2) (UPTabPolyGraded_phiP M D Di PT W n)
    have := UPTabPolyGraded_inv M D Di PT W r (k + 1) _ ⟨hg.1, fun v hv => ⟨(hg.2 v hv).1, by
      have h3 := (hg.2 v hv).2
      intro e he
      refine (h3 e he).trans (le_of_eq ?_)
      ring⟩⟩
    simp only [List.length_cons] at this ⊢
    rwa [show k + (r.length + 1) = k + 1 + r.length by omega]

private theorem UPTabPolyGraded_lenl {γ : Type} [Enc γ] (l : List γ) (B N : ℕ) (hB : ∀ a ∈ l, len a ≤ B)
    (hN : l.length ≤ N) : len l ≤ N * (B + 2) + 2 := by
  rw [len_list]
  have : (l.map fun a => len a + 2).sum ≤ (l.map fun a => len a + 2).length • (B + 2) :=
    List.sum_le_length_nsmul _ _ (by
      intro y hy
      simp only [List.mem_map] at hy
      obtain ⟨a, ha, rfl⟩ := hy
      have := hB a ha; omega)
  simp only [List.length_map, smul_eq_mul] at this
  have := Nat.mul_le_mul_right (B + 2) hN
  omega

private theorem UPTabPolyGraded_C (P M k : ℕ) :
    Nat.size ((P ^ 3 * ((M + 1) * 2 ^ P)) ^ k) ≤ (4 * P + Nat.size M) * k + 1 := by
  rw [Nat.size_le]
  have h1 : P ^ 3 ≤ 2 ^ (3 * P) := by
    rw [pow_mul']; exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le 3
  have h2 : M + 1 ≤ 2 ^ Nat.size M := Nat.lt_size_self M
  have h3 : P ^ 3 * ((M + 1) * 2 ^ P) ≤ 2 ^ (4 * P + Nat.size M) := by
    calc _ ≤ 2 ^ (3 * P) * (2 ^ Nat.size M * 2 ^ P) := by gcongr
      _ = _ := by rw [← pow_add, ← pow_add]; ring_nf
  calc _ ≤ (2 ^ (4 * P + Nat.size M)) ^ k := Nat.pow_le_pow_left h3 k
    _ = 2 ^ ((4 * P + Nat.size M) * k) := by rw [← pow_mul]
    _ < _ := Nat.pow_lt_pow_right (by omega) (by omega)

/-- **P10l.** -/
@[fun_prop] theorem polyT_phiMonoQ {W : β → ℕ} {μ : β → List ℕ} (hM : PolyT M) (hD : PolyT D) (hDi : PolyT Di) (hPT : PolyT PT) (hW : PolyT W)
    (hμ : PolyT μ) : PolyT fun x => phiMonoQ (opsMD (M x) (D x) (Di x)) (PT x) (W x) (μ x) := by
  unfold phiMonoQ
  obtain ⟨tP, htP, -, hlP⟩ := PolyT.len_bound hPT
  obtain ⟨tM, htM, -, hlM⟩ := PolyT.len_bound hM
  obtain ⟨tμ, htμ, -, hlμ⟩ := PolyT.len_bound hμ
  refine PolyT.foldl (g := fun x acc n => gmulQ (opsMD (M x) (D x) (Di x)) (PT x) (W x) acc
    (phiPQ (opsMD (M x) (D x) (Di x)) (PT x) (W x) n)) hμ (polyT_goneQ hM hD hDi hPT hW) (by fun_prop)
    ⟨fun n => tP n * (tP n * (3 * ((4 * tP n + tM n) * tμ n + 1) + 2 + 2) + 2 + 2) + 2,
      (htP.mul ((((htP.mul ((((PB.const 3).mul (((((PB.const 4).mul htP).add htM).mul htμ).add
        (PB.const 1))).add (PB.const 2)).add (PB.const 2))).add (PB.const 2)).add (PB.const 2)))).add
        (PB.const 2), fun x k => ?_⟩
  have g0 := UPTabPolyGraded_gone (M x) (D x) (Di x) (PT x) (W x)
  have hI := UPTabPolyGraded_inv (M x) (D x) (Di x) (PT x) (W x) ((μ x).take k) 0 _
    ⟨g0.1, fun v hv => ⟨(g0.2 v hv).1, by simpa using (g0.2 v hv).2⟩⟩
  simp only [Nat.zero_add] at hI
  set P := len (PT x)
  set r := (μ x).take k
  have hk : r.length ≤ tμ (len x) := ((List.length_take_le' _ _).trans (length_le_len _)).trans (hlμ x)
  have hsM : Nat.size (M x) ≤ tM (len x) := by have := hlM x; rw [len_nat] at this; omega
  have hP : P ≤ tP (len x) := hlP x
  have hS := UPTabPolyGraded_C P (M x) r.length
  have hE : 3 * Nat.size ((P ^ 3 * ((M x + 1) * 2 ^ P)) ^ r.length) ≤
      3 * ((4 * tP (len x) + tM (len x)) * tμ (len x) + 1) := by
    have : (4 * P + Nat.size (M x)) * r.length ≤ (4 * tP (len x) + tM (len x)) * tμ (len x) := by
      gcongr
    omega
  refine (UPTabPolyGraded_lenl _ (tP (len x) * (3 * ((4 * tP (len x) + tM (len x)) * tμ (len x) + 1) + 2 + 2) + 2)
    _ (fun v hv => ?_) (hI.1.trans hP)).trans le_rfl
  refine (UPTabPolyGraded_lenl _ (3 * ((4 * tP (len x) + tM (len x)) * tμ (len x) + 1) + 2) _
    (fun e he => ?_) ((hI.2 v hv).1.trans hP)).trans le_rfl
  rw [len_nat]
  have := Nat.size_le_size ((hI.2 v hv).2 e he)
  omega

/-- **P10l.** -/
@[fun_prop] theorem polyT_phiVQ {W E : β → ℕ} {v : β → List ℕ} (hM : PolyT M) (hD : PolyT D) (hDi : PolyT Di) (hPT : PolyT PT) (hW : PolyT W)
    (hE : PolyT E) (hv : PolyT v) :
    PolyT fun x => phiVQ (opsMD (M x) (D x) (Di x)) (PT x) (W x) (E x) (v x) := by
  unfold phiVQ
  refine PolyT.map ?_ (polyT_rangeQ hPT (by fun_prop))
  refine polyT_md_vsumN (by fun_prop) (by fun_prop) (by fun_prop) (Unary.of_length (by fun_prop)) ?_
  refine PolyT.map ?_ (PolyT.range (Unary.of_length (by fun_prop)))
  fun_prop

/-- **P10l.** -/
@[fun_prop] theorem polyT_abrCQ {h i : β → ℕ} {a : β → List (List ℕ)} (hM : PolyT M) (hD : PolyT D) (hDi : PolyT Di) (hPT : PolyT PT) (hh : PolyT h)
    (ha : PolyT a) (hi : PolyT i) :
    PolyT fun x => abrCQ (opsMD (M x) (D x) (Di x)) (PT x) (h x) (a x) (i x) := by
  unfold abrCQ
  refine PolyT.map ?_ (polyT_rangeQ hPT (by fun_prop))
  fun_prop

/-- **P10l.** -/
@[fun_prop] theorem polyT_gOfQ {E : β → ℕ} {v : β → List ℕ} (hM : PolyT M) (hD : PolyT D) (hDi : PolyT Di) (hPT : PolyT PT) (hE : PolyT E) (hv : PolyT v) :
    PolyT fun x => gOfQ (opsMD (M x) (D x) (Di x)) (PT x) (E x) (v x) := by
  unfold gOfQ
  refine PolyT.map ?_ (polyT_rangeQ hPT (by fun_prop))
  fun_prop

end RingCSP.Unif
