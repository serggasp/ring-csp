module

public import RingCSP.Unif.PcCDefs

@[expose] public section

namespace RingCSP.Unif

open RingCSP.Rcsp RingCSP.Rcsp.Pc MvPolynomial

variable {α β : Type} {A : ROps α} {B : ROps β} {f : α → β} {K : ℕ}

private theorem PcCHomV_sum (hf : A.Hom B f K) (l : List α) :
    f (A.sum l) = B.sum (l.map f) := by
  induction l with
  | nil => simp [ROps.sum, hf.zero]
  | cons a l ih =>
    simp only [ROps.sum, List.foldr_cons, List.map_cons] at ih ⊢
    rw [hf.add, ih]

private theorem PcCHomV_get (hf : A.Hom B f K) (v : List α) (i : ℕ) :
    f (A.get v i) = B.get (v.map f) i := by
  unfold ROps.get
  rw [← hf.zero, List.getD_map]

private theorem PcCHomV_getD_map (X : List (List α)) (i : ℕ) :
    (X.map (List.map f)).getD i [] = (X.getD i []).map f := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases X[i]? <;> rfl

private theorem PcCHomV_getM (hf : A.Hom B f K) (X : List (List α)) (i j : ℕ) :
    f (A.getM X i j) = B.getM (X.map (List.map f)) i j := by
  unfold ROps.getM
  rw [PcCHomV_get hf, PcCHomV_getD_map]

private theorem PcCHomV_vadd (hf : A.Hom B f K) (a b : List α) :
    (A.vadd a b).map f = B.vadd (a.map f) (b.map f) := by
  induction a generalizing b with
  | nil => simp [ROps.vadd]
  | cons x a ih =>
    cases b with
    | nil => simp [ROps.vadd]
    | cons y b =>
      simp only [ROps.vadd, List.zipWith_cons_cons, List.map_cons] at ih ⊢
      rw [hf.add, ih]

private theorem PcCHomV_vscale (hf : A.Hom B f K) (c : α) (a : List α) :
    (A.vscale c a).map f = B.vscale (f c) (a.map f) := by
  simp only [ROps.vscale, List.map_map, Function.comp_def, hf.mul]

private theorem PcCHomV_vsumN (hf : A.Hom B f K) (n : ℕ) (l : List (List α)) :
    (A.vsumN n l).map f = B.vsumN n (l.map (List.map f)) := by
  induction l with
  | nil => simp [ROps.vsumN, List.map_replicate, hf.zero]
  | cons x l ih =>
    simp only [ROps.vsumN, List.foldr_cons, List.map_cons] at ih ⊢
    rw [PcCHomV_vadd hf, ih]

private theorem PcCHomV_sgn (hf : A.Hom B f K) (i : ℕ) : f (A.sgn i) = B.sgn i := by
  unfold ROps.sgn
  split_ifs
  · exact hf.one
  · rw [hf.neg, hf.one]

private theorem PcCHomV_basisV (hf : A.Hom B f K) (E : ℕ) (μ : List ℕ) :
    (basisV A E μ).map f = basisV B E μ := by
  unfold basisV
  rw [List.map_map]
  congr 1
  funext ν
  simp only [Function.comp_apply]
  split_ifs
  · exact hf.one
  · exact hf.zero

private theorem PcCHomV_vmul (hf : A.Hom B f K) (E1 E2 : ℕ) (a b : List α) :
    (vmul A E1 E2 a b).map f = vmul B E1 E2 (a.map f) (b.map f) := by
  unfold vmul
  rw [List.map_map]
  congr 1
  funext κ
  simp only [Function.comp_apply]
  rw [PcCHomV_sum hf, List.map_flatMap]
  congr 1
  congr 1
  funext i
  rw [List.map_map]
  congr 1
  funext j
  simp only [Function.comp_apply]
  split_ifs
  · rw [hf.mul, PcCHomV_get hf, PcCHomV_get hf]
  · exact hf.zero

private theorem PcCHomV_hStep (hf : A.Hom B f K) (tab : List (List α)) (n : ℕ) (hn : n + 1 ≤ K) :
    (hStep A tab n).map (List.map f) = hStep B (tab.map (List.map f)) n := by
  unfold hStep
  rw [List.map_append, List.map_cons, List.map_nil, PcCHomV_vscale hf,
    hf.inv (n + 1) (by omega) hn, PcCHomV_vsumN hf, List.map_map]
  congr 1
  congr 1
  congr 1
  congr 1
  congr 1
  funext k
  simp only [Function.comp_apply]
  rw [PcCHomV_vmul hf, PcCHomV_basisV hf, PcCHomV_getD_map]

private theorem PcCHomV_eStep (hf : A.Hom B f K) (tab : List (List α)) (n : ℕ) (hn : n + 1 ≤ K) :
    (eStep A tab n).map (List.map f) = eStep B (tab.map (List.map f)) n := by
  unfold eStep
  rw [List.map_append, List.map_cons, List.map_nil, PcCHomV_vscale hf,
    hf.inv (n + 1) (by omega) hn, PcCHomV_vsumN hf, List.map_map]
  congr 1
  congr 1
  congr 1
  congr 1
  congr 1
  funext k
  simp only [Function.comp_apply]
  rw [PcCHomV_vscale hf, PcCHomV_sgn hf, PcCHomV_vmul hf, PcCHomV_basisV hf, PcCHomV_getD_map]

private theorem PcCHomV_hTab_aux (hf : A.Hom B f K) (W : ℕ) :
    W ≤ K → ((List.range W).foldl (hStep A) [[A.one]]).map (List.map f) =
      (List.range W).foldl (hStep B) [[B.one]] := by
  induction W with
  | zero => intro _; simp [hf.one]
  | succ W ih =>
    intro hW
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [PcCHomV_hStep hf _ _ (by omega), ih (by omega)]

private theorem PcCHomV_eTab_aux (hf : A.Hom B f K) (W : ℕ) :
    W ≤ K → ((List.range W).foldl (eStep A) [[A.one]]).map (List.map f) =
      (List.range W).foldl (eStep B) [[B.one]] := by
  induction W with
  | zero => intro _; simp [hf.one]
  | succ W ih =>
    intro hW
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [PcCHomV_eStep hf _ _ (by omega), ih (by omega)]

private theorem PcCHomV_prod_aux (hf : A.Hom B f K) (tab : List (List α)) (ρ : List ℕ) :
    ∀ (s : ℕ) (v : List α),
      ((ρ.foldl (fun (acc : ℕ × List α) n => (acc.1 + n, vmul A acc.1 n acc.2 (tab.getD n []))) (s, v)).2).map f =
        (ρ.foldl (fun (acc : ℕ × List β) n =>
          (acc.1 + n, vmul B acc.1 n acc.2 ((tab.map (List.map f)).getD n []))) (s, v.map f)).2 := by
  induction ρ with
  | nil => intro s v; rfl
  | cons n ρ ih =>
    intro s v
    simp only [List.foldl_cons]
    rw [ih, PcCHomV_vmul hf, ← PcCHomV_getD_map]

private theorem PcCHomV_hallV_aux (hf : A.Hom B f K) (E : ℕ) (a b : List α) :
    f (hallV A E a b) = hallV B E (a.map f) (b.map f) := by
  unfold hallV
  rw [PcCHomV_sum hf, List.map_map]
  congr 1
  congr 1
  funext i
  simp only [Function.comp_apply, hf.mul, hf.nat, PcCHomV_get hf]

private theorem PcCHomV_productV (hf : A.Hom B f K) (tab : List (List α)) (ρ : List ℕ) :
    (productV A tab ρ).map f = productV B (tab.map (List.map f)) ρ := by
  unfold productV
  have h := PcCHomV_prod_aux hf tab ρ 0 [A.one]
  simp only [List.map_cons, List.map_nil, hf.one] at h
  exact h

private theorem PcCHomV_hallV (hf : A.Hom B f K) (E : ℕ) (a b : List α) :
    f (hallV A E a b) = hallV B E (a.map f) (b.map f) :=
  PcCHomV_hallV_aux hf E a b

private theorem PcCHomV_gramC (hf : A.Hom B f K) (ht et : List (List α)) (E : ℕ) :
    (gramC A ht et E).map (List.map f) = gramC B (ht.map (List.map f)) (et.map (List.map f)) E := by
  unfold gramC
  rw [List.map_map]
  congr 1
  funext μ
  simp only [Function.comp_apply]
  rw [List.map_map]
  congr 1
  funext ν
  simp only [Function.comp_apply]
  rw [PcCHomV_hallV hf, PcCHomV_productV hf, PcCHomV_productV hf]

private theorem PcCHomV_mmul (hf : A.Hom B f K) (d : ℕ) (X Y : List (List α)) :
    (mmul A d X Y).map (List.map f) = mmul B d (X.map (List.map f)) (Y.map (List.map f)) := by
  unfold mmul
  rw [List.map_map]
  congr 1
  funext i
  simp only [Function.comp_apply]
  rw [List.map_map]
  congr 1
  funext j
  simp only [Function.comp_apply]
  rw [PcCHomV_sum hf, List.map_map]
  congr 1
  congr 1
  funext k
  simp only [Function.comp_apply, hf.mul, PcCHomV_getM hf]

private theorem PcCHomV_madd (hf : A.Hom B f K) (d : ℕ) (X Y : List (List α)) :
    (madd A d X Y).map (List.map f) = madd B d (X.map (List.map f)) (Y.map (List.map f)) := by
  unfold madd
  rw [List.map_map]
  congr 1
  funext i
  simp only [Function.comp_apply]
  rw [List.map_map]
  congr 1
  funext j
  simp only [Function.comp_apply, hf.add, PcCHomV_getM hf]

private theorem PcCHomV_mid (hf : A.Hom B f K) (d : ℕ) :
    (mid A d).map (List.map f) = mid B d := by
  unfold mid
  rw [List.map_map]
  congr 1
  funext i
  simp only [Function.comp_apply]
  rw [List.map_map]
  congr 1
  funext j
  simp only [Function.comp_apply]
  split_ifs
  · exact hf.one
  · exact hf.zero

private theorem PcCHomV_zeroM (hf : A.Hom B f K) (d : ℕ) :
    ((List.range d).map (fun _ => (List.range d).map fun _ => A.zero)).map (List.map f) =
      (List.range d).map (fun _ => (List.range d).map fun _ => B.zero) := by
  rw [List.map_map]
  congr 1
  funext i
  simp only [Function.comp_apply]
  rw [List.map_map]
  congr 1
  funext j
  simp only [Function.comp_apply]
  exact hf.zero

private theorem PcCHomV_neumann_aux (hf : A.Hom B f K) (d : ℕ) (N : List (List α)) (l : List ℕ) :
    ∀ (X Y : List (List α)),
      ((l.foldl (fun (st : List (List α) × List (List α)) _ => (madd A d st.1 st.2, mmul A d st.2 N)) (X, Y)).1.map (List.map f) =
        (l.foldl (fun (st : List (List β) × List (List β)) _ =>
          (madd B d st.1 st.2, mmul B d st.2 (N.map (List.map f)))) (X.map (List.map f), Y.map (List.map f))).1) ∧
      ((l.foldl (fun (st : List (List α) × List (List α)) _ => (madd A d st.1 st.2, mmul A d st.2 N)) (X, Y)).2.map (List.map f) =
        (l.foldl (fun (st : List (List β) × List (List β)) _ =>
          (madd B d st.1 st.2, mmul B d st.2 (N.map (List.map f)))) (X.map (List.map f), Y.map (List.map f))).2) := by
  induction l with
  | nil => intro X Y; exact ⟨rfl, rfl⟩
  | cons _ l ih =>
    intro X Y
    simp only [List.foldl_cons]
    have h1 := PcCHomV_madd hf d X Y
    have h2 := PcCHomV_mmul hf d Y N
    have := ih (madd A d X Y) (mmul A d Y N)
    rw [h1, h2] at this
    exact this

private theorem PcCHomV_neumann (hf : A.Hom B f K) (d : ℕ) (N : List (List α)) :
    (neumann A d N).map (List.map f) = neumann B d (N.map (List.map f)) := by
  unfold neumann
  rw [(PcCHomV_neumann_aux hf d N (List.range d) _ _).1, PcCHomV_zeroM hf, PcCHomV_mid hf]

private theorem PcCHomV_Nmat (hf : A.Hom B f K) (G : List (List α)) (idx : ℕ → ℕ) (d : ℕ) :
    ((List.range d).map fun i => (List.range d).map fun j =>
      A.add (if i = j then A.one else A.zero) (A.neg (A.getM G i (idx j)))).map (List.map f) =
    (List.range d).map fun i => (List.range d).map fun j =>
      B.add (if i = j then B.one else B.zero) (B.neg (B.getM (G.map (List.map f)) i (idx j))) := by
  rw [List.map_map]
  congr 1
  funext i
  simp only [Function.comp_apply]
  rw [List.map_map]
  congr 1
  funext j
  simp only [Function.comp_apply]
  rw [hf.add, hf.neg, PcCHomV_getM hf]
  split_ifs
  · rw [hf.one]
  · rw [hf.zero]

private theorem PcCHomV_ginvC (hf : A.Hom B f K) (ht et : List (List α)) (E : ℕ) :
    (ginvC A ht et E).map (List.map f) = ginvC B (ht.map (List.map f)) (et.map (List.map f)) E := by
  simp only [ginvC]
  rw [List.map_map]
  congr 1
  funext i
  simp only [Function.comp_apply]
  rw [← PcCHomV_getD_map, PcCHomV_neumann hf, PcCHomV_Nmat hf, PcCHomV_gramC hf]

private theorem PcCHomV_fV (hf : A.Hom B f K) (ht et : List (List α)) (E νi : ℕ) :
    (fV A ht et E νi).map f = fV B (ht.map (List.map f)) (et.map (List.map f)) E νi := by
  unfold fV
  rw [PcCHomV_vsumN hf, List.map_map]
  congr 1
  congr 1
  funext ρ
  simp only [Function.comp_apply]
  rw [PcCHomV_vscale hf, PcCHomV_getM hf, PcCHomV_productV hf, PcCHomV_ginvC hf]

/-- **PC01.** Sums. -/
theorem ROps.Hom.map_sum (hf : A.Hom B f K) (l : List α) : f (A.sum l) = B.sum (l.map f) :=
  PcCHomV_sum hf l

/-- **PC01.** Products of vectors. -/
theorem ROps.Hom.map_vmul (hf : A.Hom B f K) (E1 E2 : ℕ) (a b : List α) :
    (vmul A E1 E2 a b).map f = vmul B E1 E2 (a.map f) (b.map f) :=
  PcCHomV_vmul hf E1 E2 a b

/-- **PC01.** Newton tables (`h`). -/
theorem ROps.Hom.map_hTab (hf : A.Hom B f K) (W : ℕ) (hW : W ≤ K) :
    (hTab A W).map (List.map f) = hTab B W := by
  unfold hTab
  exact PcCHomV_hTab_aux hf W hW

/-- **PC01.** Newton tables (`e`). -/
theorem ROps.Hom.map_eTab (hf : A.Hom B f K) (W : ℕ) (hW : W ≤ K) :
    (eTab A W).map (List.map f) = eTab B W := by
  unfold eTab
  exact PcCHomV_eTab_aux hf W hW

/-- **PC01.** Products over a partition. -/
theorem ROps.Hom.map_productV (hf : A.Hom B f K) (tab : List (List α)) (ρ : List ℕ) :
    (productV A tab ρ).map f = productV B (tab.map (List.map f)) ρ :=
  PcCHomV_productV hf tab ρ

/-- **PC01.** The Hall pairing. -/
theorem ROps.Hom.map_hallV (hf : A.Hom B f K) (E : ℕ) (a b : List α) :
    f (hallV A E a b) = hallV B E (a.map f) (b.map f) :=
  PcCHomV_hallV hf E a b

/-- **PC01.** The coordinates (through the Gram inverse and the dual family). -/
theorem ROps.Hom.map_coordC (hf : A.Hom B f K) (ht et : List (List α)) (E νi : ℕ) (w : List α) :
    f (coordC A ht et E νi w) =
      coordC B (ht.map (List.map f)) (et.map (List.map f)) E νi (w.map f) := by
  unfold coordC
  rw [PcCHomV_hallV hf, PcCHomV_fV hf]

end RingCSP.Unif
