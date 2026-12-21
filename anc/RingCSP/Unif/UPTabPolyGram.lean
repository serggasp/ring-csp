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

private theorem UPTabPolyGram_mat {γ : Type} [Enc γ] {d : β → ℕ} {f : β → ℕ → ℕ → γ} (hd : Unary d)
    (hf : PolyT fun q : (β × ℕ) × ℕ => f q.1.1 q.1.2 q.2) :
    PolyT fun x => (List.range (d x)).map fun i => (List.range (d x)).map fun j => f x i j := by
  refine map (f := fun x i => (List.range (d x)).map (f x i)) ?_ (range hd)
  exact map (f := fun (p : β × ℕ) j => f p.1 p.2 j) hf (range (hd.comp (by fun_prop)))

private theorem UPTabPolyGram_getD_mem {γ : Type} (l : List γ) (i : ℕ) (d : γ) :
    l.getD i d ∈ l ∨ l.getD i d = d := by
  rw [List.getD_eq_getElem?_getD]
  cases h : l[i]? with
  | none => right; simp
  | some a => left; simpa using List.mem_of_getElem? h

private theorem UPTabPolyGram_getM_le {M D Di V : ℕ} {X : List (List ℕ)}
    (h : ∀ r ∈ X, ∀ a ∈ r, a ≤ V) (i j : ℕ) : (opsMD M D Di).getM X i j ≤ V := by
  simp only [ROps.getM, ROps.get]
  rcases UPTabPolyGram_getD_mem X i [] with hr | hr
  · rcases UPTabPolyGram_getD_mem (X.getD i []) j (opsMD M D Di).zero with ha | ha
    · exact h _ hr _ ha
    · rw [ha]; exact Nat.zero_le _
  · rw [hr]; simp [opsMD, modOps]

private theorem UPTabPolyGram_add_le (M D Di a b : ℕ) : (opsMD M D Di).add a b ≤ a + b :=
  Nat.mod_le _ _

private theorem UPTabPolyGram_mul_le (M D Di a b : ℕ) : (opsMD M D Di).mul a b ≤ a * b :=
  Nat.mod_le _ _

private theorem UPTabPolyGram_sum_le (M D Di : ℕ) (l : List ℕ) : (opsMD M D Di).sum l ≤ l.sum := by
  induction l with
  | nil => simp [ROps.sum, opsMD, modOps]
  | cons a l ih =>
    simp only [ROps.sum, List.foldr_cons, List.sum_cons] at ih ⊢
    exact (UPTabPolyGram_add_le _ _ _ _ _).trans (Nat.add_le_add_left ih _)

private def UPTabPolyGram_Bd (d V : ℕ) (X : List (List ℕ)) : Prop :=
  X.length = d ∧ ∀ r ∈ X, r.length = d ∧ ∀ a ∈ r, a ≤ V

private theorem UPTabPolyGram_Bd_mono {d V V' : ℕ} {X : List (List ℕ)} (h : UPTabPolyGram_Bd d V X)
    (hV : V ≤ V') : UPTabPolyGram_Bd d V' X :=
  ⟨h.1, fun r hr => ⟨(h.2 r hr).1, fun a ha => ((h.2 r hr).2 a ha).trans hV⟩⟩

private theorem UPTabPolyGram_Bd_mat {d V : ℕ} {f : ℕ → ℕ → ℕ} (h : ∀ i j, f i j ≤ V) :
    UPTabPolyGram_Bd d V ((List.range d).map fun i => (List.range d).map fun j => f i j) := by
  refine ⟨by simp, fun r hr => ?_⟩
  simp only [List.mem_map, List.mem_range] at hr
  obtain ⟨i, -, rfl⟩ := hr
  refine ⟨by simp, fun a ha => ?_⟩
  simp only [List.mem_map, List.mem_range] at ha
  obtain ⟨j, -, rfl⟩ := ha
  exact h i j

private theorem UPTabPolyGram_madd_Bd {M D Di d V1 V2 : ℕ} {X Y : List (List ℕ)}
    (hX : ∀ r ∈ X, ∀ a ∈ r, a ≤ V1) (hY : ∀ r ∈ Y, ∀ a ∈ r, a ≤ V2) :
    UPTabPolyGram_Bd d (V1 + V2) (madd (opsMD M D Di) d X Y) :=
  UPTabPolyGram_Bd_mat fun i j => (UPTabPolyGram_add_le _ _ _ _ _).trans
    (Nat.add_le_add (UPTabPolyGram_getM_le hX i j) (UPTabPolyGram_getM_le hY i j))

private theorem UPTabPolyGram_mmul_Bd {M D Di d V1 V2 : ℕ} {X Y : List (List ℕ)}
    (hX : ∀ r ∈ X, ∀ a ∈ r, a ≤ V1) (hY : ∀ r ∈ Y, ∀ a ∈ r, a ≤ V2) :
    UPTabPolyGram_Bd d (d * (V1 * V2)) (mmul (opsMD M D Di) d X Y) := by
  refine UPTabPolyGram_Bd_mat fun i j => (UPTabPolyGram_sum_le _ _ _ _).trans ?_
  have := List.sum_le_length_nsmul ((List.range d).map fun k => (opsMD M D Di).mul
    ((opsMD M D Di).getM X i k) ((opsMD M D Di).getM Y k j)) (V1 * V2) (by
      intro a ha
      simp only [List.mem_map, List.mem_range] at ha
      obtain ⟨k, -, rfl⟩ := ha
      exact (UPTabPolyGram_mul_le _ _ _ _ _).trans
        (Nat.mul_le_mul (UPTabPolyGram_getM_le hX i k) (UPTabPolyGram_getM_le hY k j)))
  simpa using this

private theorem UPTabPolyGram_fold_Bd (M D Di d c L : ℕ) (N : List (List ℕ))
    (hN : ∀ r ∈ N, ∀ a ∈ r, a ≤ 2 ^ L) (hc : d + L + 1 ≤ c) :
    ∀ (r : List ℕ) (j : ℕ) (st : List (List ℕ) × List (List ℕ)),
      UPTabPolyGram_Bd d (2 ^ (j * c)) st.1 → UPTabPolyGram_Bd d (2 ^ (j * c)) st.2 →
      UPTabPolyGram_Bd d (2 ^ ((j + r.length) * c)) (r.foldl (fun st _ =>
          (madd (opsMD M D Di) d st.1 st.2, mmul (opsMD M D Di) d st.2 N)) st).1 ∧
      UPTabPolyGram_Bd d (2 ^ ((j + r.length) * c)) (r.foldl (fun st _ =>
          (madd (opsMD M D Di) d st.1 st.2, mmul (opsMD M D Di) d st.2 N)) st).2 := by
  intro r
  induction r with
  | nil => intro j st h1 h2; simpa using ⟨h1, h2⟩
  | cons e r ih =>
    intro j st h1 h2
    have hpow : 2 ^ ((j + 1) * c) = 2 ^ (j * c) * 2 ^ c := by rw [Nat.add_mul, one_mul, pow_add]
    have hd : d < 2 ^ d := Nat.lt_two_pow_self
    have hdL : d * 2 ^ L ≤ 2 ^ c := by
      calc d * 2 ^ L ≤ 2 ^ d * 2 ^ L := Nat.mul_le_mul_right _ hd.le
        _ = 2 ^ (d + L) := (pow_add _ _ _).symm
        _ ≤ 2 ^ c := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2c : 2 ≤ 2 ^ c := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ c := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hA := UPTabPolyGram_madd_Bd (M := M) (D := D) (Di := Di) (d := d) (fun r hr => (h1.2 r hr).2)
      (fun r hr => (h2.2 r hr).2)
    have hB := UPTabPolyGram_mmul_Bd (M := M) (D := D) (Di := Di) (d := d) (fun r hr => (h2.2 r hr).2) hN
    have hA' := UPTabPolyGram_Bd_mono hA (V' := 2 ^ ((j + 1) * c)) (by
      rw [hpow]; nlinarith [Nat.one_le_two_pow (n := j * c)])
    have hB' := UPTabPolyGram_Bd_mono hB (V' := 2 ^ ((j + 1) * c)) (by
      rw [hpow]
      calc d * (2 ^ (j * c) * 2 ^ L) = 2 ^ (j * c) * (d * 2 ^ L) := by ring
        _ ≤ 2 ^ (j * c) * 2 ^ c := Nat.mul_le_mul_left _ hdL)
    have := ih (j + 1) (madd (opsMD M D Di) d st.1 st.2, mmul (opsMD M D Di) d st.2 N) hA' hB'
    rw [List.foldl_cons, List.length_cons]
    rw [show j + (r.length + 1) = j + 1 + r.length by omega]
    exact this

private theorem UPTabPolyGram_len_list {γ : Type} [Enc γ] (l : List γ) (c : ℕ)
    (h : ∀ a ∈ l, len a ≤ c) : len l ≤ l.length * (c + 2) + 2 := by
  induction l with
  | nil => rw [len_nil]; simp
  | cons a l ih =>
    rw [len_cons, List.length_cons]
    have h1 := h a List.mem_cons_self
    have h2 := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    nlinarith

private theorem UPTabPolyGram_len_Bd {d V : ℕ} {X : List (List ℕ)} (h : UPTabPolyGram_Bd d V X) :
    len X ≤ d * ((d * (len V + 2) + 2) + 2) + 2 := by
  have := UPTabPolyGram_len_list X (d * (len V + 2) + 2) fun r hr => by
    have := UPTabPolyGram_len_list r (len V) fun a ha => len_nat_mono ((h.2 r hr).2 a ha)
    rwa [(h.2 r hr).1] at this
  rwa [h.1] at this

private theorem UPTabPolyGram_entry_le {X : List (List ℕ)} : ∀ r ∈ X, ∀ a ∈ r, a ≤ 2 ^ len X := by
  intro r hr a ha
  have h1 := len_le_of_mem ha
  have h2 := len_le_of_mem hr
  rw [len_nat] at h1
  have h3 : a < 2 ^ Nat.size a := Nat.lt_size_self a
  have h4 : 2 ^ Nat.size a ≤ 2 ^ len X := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- **P10k.** -/
theorem polyT_mmul {d : β → ℕ} {X Y : β → List (List ℕ)} (hM : PolyT M) (hD : PolyT D)
    (hDi : PolyT Di) (hd : Unary d) (hX : PolyT X) (hY : PolyT Y) :
    PolyT fun x => mmul (opsMD (M x) (D x) (Di x)) (d x) (X x) (Y x) := by
  unfold mmul
  refine UPTabPolyGram_mat (f := fun x i j => (opsMD (M x) (D x) (Di x)).sum ((List.range (d x)).map
    fun k => (opsMD (M x) (D x) (Di x)).mul ((opsMD (M x) (D x) (Di x)).getM (X x) i k)
      ((opsMD (M x) (D x) (Di x)).getM (Y x) k j))) hd ?_
  refine polyT_md_sum (by fun_prop) (by fun_prop) (by fun_prop) ?_
  refine map (f := fun (q : (β × ℕ) × ℕ) k => (opsMD (M q.1.1) (D q.1.1) (Di q.1.1)).mul
    ((opsMD (M q.1.1) (D q.1.1) (Di q.1.1)).getM (X q.1.1) q.1.2 k)
      ((opsMD (M q.1.1) (D q.1.1) (Di q.1.1)).getM (Y q.1.1) k q.2)) ?_ (range (hd.comp (by fun_prop)))
  fun_prop

/-- **P10k.** -/
theorem polyT_madd {d : β → ℕ} {X Y : β → List (List ℕ)} (hM : PolyT M) (hD : PolyT D)
    (hDi : PolyT Di) (hd : Unary d) (hX : PolyT X) (hY : PolyT Y) :
    PolyT fun x => madd (opsMD (M x) (D x) (Di x)) (d x) (X x) (Y x) := by
  unfold madd
  exact UPTabPolyGram_mat (f := fun x i j => (opsMD (M x) (D x) (Di x)).add
    ((opsMD (M x) (D x) (Di x)).getM (X x) i j) ((opsMD (M x) (D x) (Di x)).getM (Y x) i j)) hd
    (by fun_prop)

/-- **P10k.** -/
theorem polyT_mid {d : β → ℕ} (hM : PolyT M) (hD : PolyT D) (hDi : PolyT Di) (hd : Unary d) :
    PolyT fun x => mid (opsMD (M x) (D x) (Di x)) (d x) := by
  unfold mid
  exact UPTabPolyGram_mat (f := fun x i j => if i = j then (opsMD (M x) (D x) (Di x)).one
    else (opsMD (M x) (D x) (Di x)).zero) hd (by fun_prop)

/-- **P10k.** -/
theorem polyT_neumann {d : β → ℕ} {X : β → List (List ℕ)} (hM : PolyT M) (hD : PolyT D)
    (hDi : PolyT Di) (hd : Unary d) (hX : PolyT X) :
    PolyT fun x => neumann (opsMD (M x) (D x) (Di x)) (d x) (X x) := by
  unfold neumann
  have hd' : Unary fun p : β × (List (List ℕ) × List (List ℕ)) × ℕ => d p.1 := hd.comp (by fun_prop)
  refine fst (foldl (g := fun x st _ => (madd (opsMD (M x) (D x) (Di x)) (d x) st.1 st.2,
    mmul (opsMD (M x) (D x) (Di x)) (d x) st.2 (X x))) (range hd) ?_ ?_ ?_)
  · refine prodMk ?_ (polyT_mid hM hD hDi hd)
    exact UPTabPolyGram_mat (f := fun x _ _ => (opsMD (M x) (D x) (Di x)).zero) hd (by fun_prop)
  · exact prodMk (polyT_madd (by fun_prop) (by fun_prop) (by fun_prop) hd' (by fun_prop) (by fun_prop))
      (polyT_mmul (by fun_prop) (by fun_prop) (by fun_prop) hd' (by fun_prop) (by fun_prop))
  · obtain ⟨td, htd, -, hdl⟩ := len_bound hd
    obtain ⟨tX, htX, -, hXl⟩ := len_bound hX
    let Q : ℕ → ℕ := fun m => m * ((m * (3 * (m * (m + m + 1) + 1) + 2 + 2) + 2) + 2) + 2
    have hQ : PB Q := by
      simp only [Q]
      repeat (first | exact PB.id' | exact PB.const _ | apply PB.add | apply PB.mul)
    refine ⟨fun n => 2 * Q (td n + tX n) + 2, ?_, fun x k => ?_⟩
    · exact ((PB.const 2).mul (hQ.comp (htd.add htX))).add (PB.const 2)
    · set dd := d x with hdd
      set L := len (X x) with hL
      have hdx : dd ≤ td (len x) := by
        have := hdl x
        have h2 := length_le_len (List.replicate (d x) ())
        rw [List.length_replicate] at h2
        omega
      have hLx : L ≤ tX (len x) := hXl x
      set c := dd + L + 1 with hc
      have h1 : UPTabPolyGram_Bd dd (2 ^ (0 * c))
          ((List.range dd).map fun _ => (List.range dd).map fun _ => (opsMD (M x) (D x) (Di x)).zero) :=
        UPTabPolyGram_Bd_mat fun _ _ => by simp [opsMD, modOps]
      have h2 : UPTabPolyGram_Bd dd (2 ^ (0 * c)) (mid (opsMD (M x) (D x) (Di x)) dd) := by
        unfold mid
        refine UPTabPolyGram_Bd_mat fun i j => ?_
        split
        · exact (Nat.mod_le 1 (M x) : (opsMD (M x) (D x) (Di x)).one ≤ 1).trans (by simp)
        · simp [opsMD, modOps]
      have hF := UPTabPolyGram_fold_Bd (M x) (D x) (Di x) dd c L (X x) UPTabPolyGram_entry_le le_rfl
        ((List.range dd).take k) 0
        ((List.range dd).map fun _ => (List.range dd).map fun _ => (opsMD (M x) (D x) (Di x)).zero,
          mid (opsMD (M x) (D x) (Di x)) dd) h1 h2
      have hrl : ((List.range dd).take k).length ≤ dd := by simp
      have hV : len (2 ^ ((0 + ((List.range dd).take k).length) * c)) ≤ 3 * (dd * c + 1) + 2 := by
        have := len_nat_mono (Nat.pow_le_pow_right (n := 2) (by norm_num)
          (Nat.mul_le_mul_right c (show 0 + ((List.range dd).take k).length ≤ dd by omega)))
        rw [len_nat (2 ^ (dd * c)), Nat.size_pow] at this
        exact this
      have e1 := UPTabPolyGram_len_Bd hF.1
      have e2 := UPTabPolyGram_len_Bd hF.2
      have hB : dd * ((dd * (len (2 ^ ((0 + ((List.range dd).take k).length) * c)) + 2) + 2) + 2) + 2 ≤
          Q (td (len x) + tX (len x)) := by
        simp only [Q, hc]
        calc _ ≤ dd * ((dd * (3 * (dd * (dd + L + 1) + 1) + 2 + 2) + 2) + 2) + 2 := by gcongr
          _ ≤ _ := by gcongr <;> omega
      beta_reduce
      rw [len_pair]
      omega

/-- **P10k.** -/
@[fun_prop] theorem polyT_gramCQ {ht et : β → List (List ℕ)} {E : β → ℕ} (hM : PolyT M) (hD : PolyT D) (hDi : PolyT Di) (hPT : PolyT PT)
    (hht : PolyT ht) (het : PolyT et) (hE : PolyT E) :
    PolyT fun x => gramCQ (opsMD (M x) (D x) (Di x)) (PT x) (ht x) (et x) (E x) := by
  unfold gramCQ
  fun_prop

/-- **P10k.** -/
@[fun_prop] theorem polyT_ginvCQ {ht et : β → List (List ℕ)} {E : β → ℕ} (hM : PolyT M) (hD : PolyT D) (hDi : PolyT Di) (hPT : PolyT PT)
    (hht : PolyT ht) (het : PolyT et) (hE : PolyT E) :
    PolyT fun x => ginvCQ (opsMD (M x) (D x) (Di x)) (PT x) (ht x) (et x) (E x) := by
  have hd : Unary fun x => ((PT x).getD (E x) []).length := Unary.of_length (by fun_prop)
  have hr : PolyT fun x => List.range ((PT x).getD (E x) []).length := PolyT.range hd
  have hG : PolyT fun x => gramCQ (opsMD (M x) (D x) (Di x)) (PT x) (ht x) (et x) (E x) :=
    polyT_gramCQ hM hD hDi hPT hht het hE
  unfold ginvCQ
  dsimp only
  refine PolyT.map ?_ hr
  refine PolyT.getD ?_ (by fun_prop) (by fun_prop)
  refine polyT_neumann (by fun_prop) (by fun_prop) (by fun_prop) (hd.comp (by fun_prop)) ?_
  exact UPTabPolyGram_mat (d := fun p : β × ℕ => ((PT p.1).getD (E p.1) []).length)
    (f := fun p i j => (opsMD (M p.1) (D p.1) (Di p.1)).add
      (if i = j then (opsMD (M p.1) (D p.1) (Di p.1)).one else (opsMD (M p.1) (D p.1) (Di p.1)).zero)
      ((opsMD (M p.1) (D p.1) (Di p.1)).neg ((opsMD (M p.1) (D p.1) (Di p.1)).getM
        (gramCQ (opsMD (M p.1) (D p.1) (Di p.1)) (PT p.1) (ht p.1) (et p.1) (E p.1)) i
        (pidxQ (PT p.1) (E p.1) (conjLQ (PT p.1) (ppartQ (PT p.1) (E p.1) j))))))
    (hd.comp (by fun_prop)) (by fun_prop)

/-- **P10k.** -/
@[fun_prop] theorem polyT_fVQ {ht et : β → List (List ℕ)} {E νi : β → ℕ} (hM : PolyT M) (hD : PolyT D) (hDi : PolyT Di) (hPT : PolyT PT)
    (hht : PolyT ht) (het : PolyT et) (hE : PolyT E) (hν : PolyT νi) :
    PolyT fun x => fVQ (opsMD (M x) (D x) (Di x)) (PT x) (ht x) (et x) (E x) (νi x) := by
  have hd : Unary fun x => ((PT x).getD (E x) []).length := Unary.of_length (by fun_prop)
  have hr : PolyT fun x => List.range ((PT x).getD (E x) []).length := PolyT.range hd
  unfold fVQ
  exact polyT_md_vsumN hM hD hDi hd (by fun_prop)

/-- **P10k.** -/
@[fun_prop] theorem polyT_coordCQ {ht et : β → List (List ℕ)} {E νi : β → ℕ} {w : β → List ℕ}
    (hM : PolyT M) (hD : PolyT D) (hDi : PolyT Di) (hPT : PolyT PT) (hht : PolyT ht) (het : PolyT et) (hE : PolyT E) (hν : PolyT νi) (hw : PolyT w) :
    PolyT fun x => coordCQ (opsMD (M x) (D x) (Di x)) (PT x) (ht x) (et x) (E x) (νi x) (w x) := by
  unfold coordCQ
  fun_prop

end RingCSP.Unif
