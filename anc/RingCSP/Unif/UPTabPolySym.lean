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
public import RingCSP.Unif.UPTabPolyGraded

@[expose] public section

namespace RingCSP.Unif

open RingCSP.Rcsp RingCSP.Rcsp.Pc Groundwork Groundwork.PolyT

variable {β : Type} [Enc β]

variable {M D Di : β → ℕ} {PT : β → PartT}

/-- **P10m.** -/
@[fun_prop] theorem polyT_symIdxQ {PT : β → PartT} {E T : β → ℕ} (hPT : PolyT PT) (hE : PolyT E)
    (hT : PolyT T) : PolyT fun x => symIdxQ (PT x) (E x) (T x) := by
  unfold symIdxQ
  fun_prop

/-- **P10m.** -/
@[fun_prop] theorem polyT_jmulQ {E T n : β → ℕ} {S : β → List ℕ} (hM : PolyT M) (hD : PolyT D) (hDi : PolyT Di) (hPT : PolyT PT) (hE : PolyT E)
    (hT : PolyT T) (hn : PolyT n) (hS : PolyT S) :
    PolyT fun x => jmulQ (opsMD (M x) (D x) (Di x)) (PT x) (E x) (T x) (n x) (S x) := by
  unfold jmulQ jcQ jdQ
  fun_prop

/-! ### Size bounds for `symMonoQ` -/

private theorem UPTabPolySym_add_le (M D Di a b : ℕ) : (opsMD M D Di).add a b ≤ a + b := by
  simp only [opsMD, modOps]; exact Nat.mod_le _ _

private theorem UPTabPolySym_mul_le (M D Di a b : ℕ) : (opsMD M D Di).mul a b ≤ a * b := by
  simp only [opsMD, modOps]; exact Nat.mod_le _ _

private theorem UPTabPolySym_nat_le (M D Di k : ℕ) : (opsMD M D Di).nat k ≤ k := by
  simp only [opsMD, modOps]; exact Nat.mod_le _ _

private theorem UPTabPolySym_sgn_le (M D Di i : ℕ) : (opsMD M D Di).sgn i ≤ M + 1 := by
  simp only [ROps.sgn, opsMD, modOps]
  split <;> (refine (Nat.mod_le _ _).trans ?_; omega)

private theorem UPTabPolySym_sum_le (M D Di c : ℕ) :
    ∀ l : List ℕ, (∀ v ∈ l, v ≤ c) → (opsMD M D Di).sum l ≤ l.length * c
  | [], _ => by simp [ROps.sum, opsMD, modOps]
  | a :: l, h => by
    have h1 := UPTabPolySym_sum_le M D Di c l fun v hv => h v (List.mem_cons_of_mem _ hv)
    have h2 := h a List.mem_cons_self
    have h3 := UPTabPolySym_add_le M D Di a ((opsMD M D Di).sum l)
    change (opsMD M D Di).add a ((opsMD M D Di).sum l) ≤ _
    rw [List.length_cons, Nat.succ_mul]
    omega

private theorem UPTabPolySym_get_le (M D Di V : ℕ) (S : List ℕ) (hS : ∀ v ∈ S, v ≤ V) (i : ℕ) :
    (opsMD M D Di).get S i ≤ V := by
  simp only [ROps.get, List.getD_eq_getElem?_getD]
  cases h : S[i]? with
  | none => simp [opsMD, modOps]
  | some v => simpa using hS v (List.mem_of_getElem? h)

private theorem UPTabPolySym_chooseQ_le (PT : PartT) (n k : ℕ) : chooseQ PT n k ≤ 2 ^ PT.length :=
  (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) (Nat.min_le_right _ _))

private theorem UPTabPolySym_lt_two_pow_len (k : ℕ) : k < 2 ^ len k := by
  have h1 := Nat.lt_size_self k
  have h2 : Nat.size k ≤ len k := by rw [len_nat]; omega
  exact h1.trans_le (Nat.pow_le_pow_right (by norm_num) h2)

/-- One step of `symMonoQ` multiplies the entry bound by `len L · C`. -/
private theorem UPTabPolySym_jmul_le (M D Di : ℕ) (PT : PartT) (E T n V : ℕ) (S : List ℕ)
    (hS : ∀ v ∈ S, v ≤ V) : ∀ v ∈ jmulQ (opsMD M D Di) PT E T n S,
      v ≤ len (symIdxQ PT E T) * ((M + 1) * (2 ^ PT.length * 2 ^ len (symIdxQ PT E T)) * V) := by
  intro v hv
  unfold jmulQ at hv
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hv
  set L := symIdxQ PT E T
  set C := (M + 1) * (2 ^ PT.length * 2 ^ len L)
  have hpL : len p.1 + len p.2 + 2 ≤ len L := by rw [← len_pair]; exact len_le_of_mem hp
  have hl1 := length_le_len p.1
  have hl2 := length_le_len p.2
  have hC1 : 2 ^ PT.length ≤ C := by
    have : 1 ≤ 2 ^ len L := Nat.one_le_two_pow
    calc 2 ^ PT.length ≤ 1 * (2 ^ PT.length * 2 ^ len L) := by rw [one_mul]; exact Nat.le_mul_of_pos_right _ this
      _ ≤ C := Nat.mul_le_mul_right _ (by omega)
  have hX : (opsMD M D Di).sum (p.1.dedup.map fun l =>
      (opsMD M D Di).mul (jcQ (opsMD M D Di) PT n l)
        ((opsMD M D Di).get S (L.idxOf (p.1.erase l, p.2)))) ≤ p.1.length * (C * V) := by
    refine (UPTabPolySym_sum_le M D Di (C * V) _ ?_).trans ?_
    · intro w hw
      obtain ⟨l, -, rfl⟩ := List.mem_map.1 hw
      refine (UPTabPolySym_mul_le _ _ _ _ _).trans (Nat.mul_le_mul ?_ (UPTabPolySym_get_le M D Di V S hS _))
      exact (UPTabPolySym_nat_le _ _ _ _).trans ((UPTabPolySym_chooseQ_le _ _ _).trans hC1)
    · rw [List.length_map]
      exact Nat.mul_le_mul_right _ (List.dedup_sublist _).length_le
  have hY : (opsMD M D Di).sum (p.2.dedup.map fun k =>
      (opsMD M D Di).mul (jdQ (opsMD M D Di) PT n k)
        ((opsMD M D Di).get S (L.idxOf (p.1, p.2.erase k)))) ≤ p.2.length * (C * V) := by
    refine (UPTabPolySym_sum_le M D Di (C * V) _ ?_).trans ?_
    · intro w hw
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hw
      refine (UPTabPolySym_mul_le _ _ _ _ _).trans (Nat.mul_le_mul ?_ (UPTabPolySym_get_le M D Di V S hS _))
      unfold jdQ
      refine (UPTabPolySym_mul_le _ _ _ _ _).trans (Nat.mul_le_mul (UPTabPolySym_sgn_le _ _ _ _) ?_)
      refine (UPTabPolySym_nat_le _ _ _ _).trans (Nat.mul_le_mul (UPTabPolySym_chooseQ_le _ _ _) ?_)
      have hk2 : k ∈ p.2 := (List.dedup_sublist _).subset hk
      have h1 := len_le_of_mem hk2
      exact (UPTabPolySym_lt_two_pow_len k).le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    · rw [List.length_map]
      exact Nat.mul_le_mul_right _ (List.dedup_sublist _).length_le
  refine (UPTabPolySym_add_le _ _ _ _ _).trans ?_
  calc _ ≤ p.1.length * (C * V) + p.2.length * (C * V) := Nat.add_le_add hX hY
    _ = (p.1.length + p.2.length) * (C * V) := (Nat.add_mul _ _ _).symm
    _ ≤ len L * (C * V) := Nat.mul_le_mul_right _ (by omega)

private theorem UPTabPolySym_fold_le (M D Di : ℕ) (PT : PartT) (E T W : ℕ)
    (hW : len (symIdxQ PT E T) * ((M + 1) * (2 ^ PT.length * 2 ^ len (symIdxQ PT E T))) ≤ W) :
    ∀ (ns S : List ℕ) (V : ℕ), (∀ v ∈ S, v ≤ V) →
      ∀ v ∈ ns.foldl (fun S n => jmulQ (opsMD M D Di) PT E T n S) S, v ≤ W ^ ns.length * V
  | [], S, V, hS => by simpa using hS
  | n :: ns, S, V, hS => by
    intro v hv
    rw [List.foldl_cons] at hv
    have h1 := UPTabPolySym_fold_le M D Di PT E T W hW ns _ (W * V) (fun w hw =>
      (UPTabPolySym_jmul_le M D Di PT E T n V S hS w hw).trans (by
        rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ hW)) v hv
    rw [List.length_cons, pow_succ]
    rwa [Nat.mul_assoc]

private theorem UPTabPolySym_fold_length (M D Di : ℕ) (PT : PartT) (E T : ℕ) :
    ∀ (ns S : List ℕ), S.length = (symIdxQ PT E T).length →
      (ns.foldl (fun S n => jmulQ (opsMD M D Di) PT E T n S) S).length = (symIdxQ PT E T).length
  | [], S, hS => hS
  | n :: ns, S, _ => by
    rw [List.foldl_cons]
    exact UPTabPolySym_fold_length M D Di PT E T ns _ (by unfold jmulQ; rw [List.length_map])

private theorem UPTabPolySym_bound (M D Di : ℕ) (PT : PartT) (E T : ℕ) (ns : List ℕ) :
    len (ns.foldl (fun S n => jmulQ (opsMD M D Di) PT E T n S)
      ((symIdxQ PT E T).map fun p => if p = ([], []) then (opsMD M D Di).one else (opsMD M D Di).zero)) ≤
      len (symIdxQ PT E T) * (3 * ((2 * len (symIdxQ PT E T) + len M + len PT + 1) * ns.length + 1) + 4) + 2 := by
  set L := symIdxQ PT E T
  set Q := 2 * len L + len M + len PT + 1
  set F := ns.foldl (fun S n => jmulQ (opsMD M D Di) PT E T n S)
      (L.map fun p => if p = ([], []) then (opsMD M D Di).one else (opsMD M D Di).zero)
  -- the base `W ≤ 2 ^ Q`
  have hW : len L * ((M + 1) * (2 ^ PT.length * 2 ^ len L)) ≤ 2 ^ Q := by
    have e1 : len L ≤ 2 ^ len L := (Nat.lt_two_pow_self).le
    have e2 : M + 1 ≤ 2 ^ len M := UPTabPolySym_lt_two_pow_len M
    have e3 : 2 ^ PT.length ≤ 2 ^ len PT := Nat.pow_le_pow_right (by norm_num) (length_le_len PT)
    calc len L * ((M + 1) * (2 ^ PT.length * 2 ^ len L)) ≤ 2 ^ len L * (2 ^ len M * (2 ^ len PT * 2 ^ len L)) :=
          Nat.mul_le_mul e1 (Nat.mul_le_mul e2 (Nat.mul_le_mul_right _ e3))
      _ = 2 ^ (2 * len L + len M + len PT) := by rw [← pow_add, ← pow_add, ← pow_add]; ring_nf
      _ ≤ 2 ^ Q := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hent : ∀ v ∈ F, v ≤ 2 ^ (Q * ns.length) := by
    intro v hv
    have := UPTabPolySym_fold_le M D Di PT E T (2 ^ Q) hW ns _ 1 (by
      intro w hw
      obtain ⟨p, -, rfl⟩ := List.mem_map.1 hw
      split
      · simp only [opsMD, modOps]; exact Nat.mod_le _ _
      · simp [opsMD, modOps]) v hv
    rwa [mul_one, ← pow_mul] at this
  have hlenF : F.length = L.length :=
    UPTabPolySym_fold_length M D Di PT E T ns _ (by rw [List.length_map])
  have hlv : ∀ v ∈ F, len v + 2 ≤ 3 * (Q * ns.length + 1) + 4 := by
    intro v hv
    have h1 := len_nat_mono (hent v hv)
    have h2 := len_nat (2 ^ (Q * ns.length))
    rw [Nat.size_pow] at h2
    omega
  rw [len_list]
  have h2 : (F.map fun a => len a + 2).sum ≤ F.length * (3 * (Q * ns.length + 1) + 4) := by
    have := List.sum_le_length_nsmul (F.map fun a => len a + 2) (3 * (Q * ns.length + 1) + 4) (by
      intro w hw
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hw
      exact hlv v hv)
    simpa using this
  have h3 : F.length ≤ len L := hlenF ▸ length_le_len L
  have h4 := Nat.mul_le_mul_right (3 * (Q * ns.length + 1) + 4) h3
  omega

/-- **P10m.** -/
@[fun_prop] theorem polyT_symMonoQ {E T : β → ℕ} {μ : β → List ℕ} (hM : PolyT M) (hD : PolyT D) (hDi : PolyT Di) (hPT : PolyT PT) (hE : PolyT E)
    (hT : PolyT T) (hμ : PolyT μ) :
    PolyT fun x => symMonoQ (opsMD (M x) (D x) (Di x)) (PT x) (E x) (T x) (μ x) := by
  have hL : PolyT fun x => symIdxQ (PT x) (E x) (T x) := polyT_symIdxQ hPT hE hT
  have h0 : PolyT fun x => (symIdxQ (PT x) (E x) (T x)).map fun p =>
      if p = ([], []) then (opsMD (M x) (D x) (Di x)).one else (opsMD (M x) (D x) (Di x)).zero := by
    refine PolyT.map ?_ hL
    have hc : PolyT fun q : β × (List ℕ × List ℕ) => decide (q.2 = ([], [])) :=
      PolyT.decide_eq (by fun_prop) (by fun_prop)
    refine (PolyT.ite' (f := fun q : β × (List ℕ × List ℕ) => (opsMD (M q.1) (D q.1) (Di q.1)).one)
      (g := fun q : β × (List ℕ × List ℕ) => (opsMD (M q.1) (D q.1) (Di q.1)).zero) hc
      (by fun_prop) (by fun_prop)).congr fun q => ?_
    congr 1
  unfold symMonoQ
  refine PolyT.foldl (g := fun x S n => jmulQ (opsMD (M x) (D x) (Di x)) (PT x) (E x) (T x) n S) hμ
    h0 (by fun_prop) ?_
  obtain ⟨s, hs, -, hsL⟩ := len_bound hL
  obtain ⟨tM, htM, -, hMl⟩ := len_bound hM
  obtain ⟨tP, htP, -, hPl⟩ := len_bound hPT
  obtain ⟨tm, htm, -, hml⟩ := len_bound hμ
  refine ⟨fun n => s n * (3 * ((2 * s n + tM n + tP n + 1) * tm n + 1) + 4) + 2,
    ?_, fun x k => ?_⟩
  · have hZ := ((((PB.const 2).mul hs).add htM).add htP).add (PB.const 1)
    have hY := (hZ.mul htm).add (PB.const 1)
    have hX := ((PB.const 3).mul hY).add (PB.const 4)
    exact (hs.mul hX).add (PB.const 2)
  refine (UPTabPolySym_bound (M x) (D x) (Di x) (PT x) (E x) (T x) ((μ x).take k)).trans ?_
  have e1 := hsL x
  have e2 := hMl x
  have e3 := hPl x
  have e4 : ((μ x).take k).length ≤ tm (len x) :=
    ((List.length_take_le' _ _).trans (length_le_len _)).trans (hml x)
  dsimp only
  gcongr

/-- The cell of `applySymQ`, over an arbitrary context. -/
private theorem UPTabPolySym_cell {γ : Type} [Enc γ] {M D Di E K si pi : γ → ℕ} {PT : γ → PartT} {r : γ → ℤ}
    {S f κ : γ → List ℕ} (hM : PolyT M) (hD : PolyT D) (hDi : PolyT Di) (hPT : PolyT PT)
    (hE : PolyT E) (hK : PolyT K) (hr : PolyT r) (hS : PolyT S) (hf : PolyT f) (hκ : PolyT κ)
    (hsi : PolyT si) (hpi : PolyT pi) :
    PolyT fun y => if ((symAtQ (PT y) (E y) (K y) (pi y)).1.sum : ℤ) - ((symAtQ (PT y) (E y) (K y) (pi y)).2.sum : ℤ) = r y ∧
            msort ((ppartQ (PT y) (E y) (si y)).diff (symAtQ (PT y) (E y) (K y) (pi y)).2 ++
              (symAtQ (PT y) (E y) (K y) (pi y)).1) = κ y then
          (opsMD (M y) (D y) (Di y)).mul ((opsMD (M y) (D y) (Di y)).get (S y) (pi y))
            ((opsMD (M y) (D y) (Di y)).mul ((opsMD (M y) (D y) (Di y)).nat (fallC (ppartQ (PT y) (E y) (si y)) (symAtQ (PT y) (E y) (K y) (pi y)).2)) ((opsMD (M y) (D y) (Di y)).get (f y) (si y)))
        else (opsMD (M y) (D y) (Di y)).zero := by
  have hsa : PolyT fun y => symAtQ (PT y) (E y) (K y) (pi y) := by
    unfold symAtQ; fun_prop
  have hpp : PolyT fun y => ppartQ (PT y) (E y) (si y) := by fun_prop
  have hc1 : PolyT fun y => decide (((symAtQ (PT y) (E y) (K y) (pi y)).1.sum : ℤ) - ((symAtQ (PT y) (E y) (K y) (pi y)).2.sum : ℤ) = r y) :=
    PolyT.decide_eq (PolyT.subZ (PolyT.natCast (PolyT.sum (PolyT.fst hsa)))
      (PolyT.natCast (PolyT.sum (PolyT.snd hsa)))) hr
  have hc2 : PolyT fun y => decide (msort ((ppartQ (PT y) (E y) (si y)).diff (symAtQ (PT y) (E y) (K y) (pi y)).2 ++
              (symAtQ (PT y) (E y) (K y) (pi y)).1) = κ y) :=
    PolyT.decide_eq (polyT_msort (PolyT.append (polyT_diff hpp (PolyT.snd hsa)) (PolyT.fst hsa))) hκ
  refine PolyT.ite' ?_ ?_ ?_
  · exact PolyT.decide_and hc1 hc2
  · fun_prop
  · fun_prop

/-- **P10m.** -/
@[fun_prop] theorem polyT_applySymQ {E : β → ℕ} {r : β → ℤ} {S f : β → List ℕ} (hM : PolyT M) (hD : PolyT D) (hDi : PolyT Di) (hPT : PolyT PT)
    (hE : PolyT E) (hr : PolyT r) (hS : PolyT S) (hf : PolyT f) :
    PolyT fun x => applySymQ (opsMD (M x) (D x) (Di x)) (PT x) (E x) (r x) (S x) (f x) := by
  have hK : PolyT fun x => ((E x : ℤ) + r x).toNat := by fun_prop
  have hsym : PolyT fun x => symIdxQ (PT x) (E x) ((E x : ℤ) + r x).toNat := polyT_symIdxQ hPT hE hK
  unfold applySymQ
  refine PolyT.map (f := fun x κ => (opsMD (M x) (D x) (Di x)).sum <|
    (List.range (PT x |>.getD (E x) []).length).flatMap fun si =>
      (List.range (symIdxQ (PT x) (E x) ((E x : ℤ) + r x).toNat).length).map fun pi => _) ?_ (by fun_prop)
  refine polyT_md_sum (by fun_prop) (by fun_prop) (by fun_prop) ?_
  refine PolyT.flatMap ?_ (PolyT.range (Unary.of_length (by fun_prop)))
  refine PolyT.map ?_ (PolyT.range (Unary.of_length (by fun_prop)))
  exact UPTabPolySym_cell (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)

/-- **P10m.** -/
@[fun_prop] theorem polyT_vopCQ {E : β → ℕ} {r : β → ℤ} {a : β → List (List ℕ)}
    {f : β → List ℕ} (hM : PolyT M) (hD : PolyT D) (hDi : PolyT Di) (hPT : PolyT PT) (hE : PolyT E) (hr : PolyT r) (ha : PolyT a) (hf : PolyT f) :
    PolyT fun x => vopCQ (opsMD (M x) (D x) (Di x)) (PT x) (E x) (r x) (a x) (f x) := by
  unfold vopCQ
  refine polyT_md_vsumN hM hD hDi (Unary.of_length (by fun_prop)) ?_
  refine PolyT.flatMap ?_ (PolyT.range (Unary.of_length (by fun_prop)))
  refine PolyT.map ?_ (PolyT.range (Unary.of_length (by fun_prop)))
  fun_prop

/-- **P10m.** -/
@[fun_prop] theorem polyT_QsCQ {h E : β → ℕ} {s : β → ℤ} {a b : β → List (List ℕ)}
    {f : β → List ℕ} (hM : PolyT M) (hD : PolyT D) (hDi : PolyT Di) (hPT : PolyT PT) (hh : PolyT h) (hs : PolyT s) (ha : PolyT a) (hb : PolyT b)
    (hE : PolyT E) (hf : PolyT f) :
    PolyT fun x => QsCQ (opsMD (M x) (D x) (Di x)) (PT x) (h x) (s x) (a x) (b x) (E x) (f x) := by
  unfold QsCQ
  refine polyT_md_vsumN hM hD hDi (Unary.of_length (by fun_prop)) ?_
  refine PolyT.map ?_ (by fun_prop)
  refine PolyT.ite' (by fun_prop) ?_ (by fun_prop)
  fun_prop

end RingCSP.Unif
