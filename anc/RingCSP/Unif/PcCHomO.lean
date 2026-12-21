module

public import RingCSP.Unif.PcCHomV

@[expose] public section

namespace RingCSP.Unif

open RingCSP.Rcsp RingCSP.Rcsp.Pc MvPolynomial

variable {α β : Type} {A : ROps α} {B : ROps β} {f : α → β} {K : ℕ}

/-! Private helpers (prefixed `pcCHomO_`). They use the PC01 statements from `PcCHomV`. -/

private theorem pcCHomO_get (hf : A.Hom B f K) (S : List α) (i : ℕ) :
    f (A.get S i) = B.get (S.map f) i := by
  unfold ROps.get
  rw [← hf.zero, List.getD_map]

private theorem pcCHomO_getDL (X : List (List α)) (i : ℕ) :
    (X.map (List.map f)).getD i [] = (X.getD i []).map f := by
  have h := List.getD_map X [] (n := i) (List.map f)
  simpa using h

private theorem pcCHomO_getM (hf : A.Hom B f K) (X : List (List α)) (i j : ℕ) :
    f (A.getM X i j) = B.getM (X.map (List.map f)) i j := by
  unfold ROps.getM
  rw [pcCHomO_getDL, pcCHomO_get hf]

private theorem pcCHomO_ite (hf : A.Hom B f K) (P : Prop) [Decidable P] :
    f (if P then A.one else A.zero) = if P then B.one else B.zero := by
  split_ifs <;> simp [hf.one, hf.zero]

private theorem pcCHomO_sgn (hf : A.Hom B f K) (i : ℕ) : f (A.sgn i) = B.sgn i := by
  unfold ROps.sgn
  split_ifs <;> simp [hf.one, hf.neg]

private theorem pcCHomO_vadd (hf : A.Hom B f K) :
    ∀ a b : List α, (A.vadd a b).map f = B.vadd (a.map f) (b.map f)
  | [], _ => by simp [ROps.vadd]
  | _ :: _, [] => by simp [ROps.vadd]
  | x :: xs, y :: ys => by
      have ih := pcCHomO_vadd hf xs ys
      simp only [ROps.vadd, List.zipWith, List.map_cons, hf.add] at ih ⊢
      rw [ih]

private theorem pcCHomO_vsumN (hf : A.Hom B f K) (n : ℕ) :
    ∀ l : List (List α), (A.vsumN n l).map f = B.vsumN n (l.map (List.map f))
  | [] => by simp [ROps.vsumN, hf.zero]
  | x :: l => by
      have ih := pcCHomO_vsumN hf n l
      simp only [ROps.vsumN, List.foldr_cons, List.map_cons] at ih ⊢
      rw [pcCHomO_vadd hf, ih]

private theorem pcCHomO_vscale (hf : A.Hom B f K) (c : α) (a : List α) :
    (A.vscale c a).map f = B.vscale (f c) (a.map f) := by
  unfold ROps.vscale
  rw [List.map_map, List.map_map]
  congr 1
  funext x
  simp [hf.mul]

private theorem pcCHomO_zeroV (hf : A.Hom B f K) (E : ℕ) : (zeroV A E).map f = zeroV B E := by
  unfold zeroV
  simp [hf.zero]

private theorem pcCHomO_basisV (hf : A.Hom B f K) (E : ℕ) (μ : List ℕ) :
    (basisV A E μ).map f = basisV B E μ := by
  unfold basisV
  rw [List.map_map]
  congr 1
  funext ν
  try simp only [Function.comp_apply]
  exact pcCHomO_ite hf _

private theorem pcCHomO_gmul (hf : A.Hom B f K) (W : ℕ) (a b : List (List α)) :
    (gmul A W a b).map (List.map f) = gmul B W (a.map (List.map f)) (b.map (List.map f)) := by
  unfold gmul
  rw [List.map_map]
  apply List.map_congr_left
  intro w _
  try simp only [Function.comp_apply]
  rw [pcCHomO_vsumN hf, List.map_map]
  congr 1
  apply List.map_congr_left
  intro w1 _
  try simp only [Function.comp_apply]
  rw [hf.map_vmul, pcCHomO_getDL, pcCHomO_getDL]

private theorem pcCHomO_gone (hf : A.Hom B f K) (W : ℕ) :
    (gone A W).map (List.map f) = gone B W := by
  unfold gone
  rw [List.map_map]
  apply List.map_congr_left
  intro w _
  try simp only [Function.comp_apply]
  split_ifs
  · simp [hf.one]
  · exact pcCHomO_zeroV hf w

private theorem pcCHomO_phiP (hf : A.Hom B f K) (W n : ℕ) :
    (phiP A W n).map (List.map f) = phiP B W n := by
  unfold phiP
  rw [List.map_map]
  apply List.map_congr_left
  intro w _
  try simp only [Function.comp_apply]
  split_ifs
  · rw [pcCHomO_vscale hf, pcCHomO_basisV hf, hf.mul, pcCHomO_sgn hf, hf.nat]
  · exact pcCHomO_zeroV hf w

private theorem pcCHomO_foldGmul (hf : A.Hom B f K) (W : ℕ) :
    ∀ (μ : List ℕ) (g : List (List α)),
      (μ.foldl (fun acc n => gmul A W acc (phiP A W n)) g).map (List.map f) =
        μ.foldl (fun acc n => gmul B W acc (phiP B W n)) (g.map (List.map f))
  | [], g => by simp
  | n :: μ, g => by
      simp only [List.foldl_cons]
      rw [pcCHomO_foldGmul hf W μ, pcCHomO_gmul hf, pcCHomO_phiP hf]

private theorem pcCHomO_phiMono (hf : A.Hom B f K) (W : ℕ) (μ : List ℕ) :
    (phiMono A W μ).map (List.map f) = phiMono B W μ := by
  unfold phiMono
  rw [pcCHomO_foldGmul hf, pcCHomO_gone hf]

private theorem pcCHomO_phiMono_getD (hf : A.Hom B f K) (W : ℕ) (μ : List ℕ) (w : ℕ) :
    ((phiMono A W μ).getD w []).map f = (phiMono B W μ).getD w [] := by
  rw [← pcCHomO_getDL, pcCHomO_phiMono hf]

private theorem pcCHomO_phiV (hf : A.Hom B f K) (W E : ℕ) (v : List α) :
    (phiV A W E v).map (List.map f) = phiV B W E (v.map f) := by
  unfold phiV
  rw [List.map_map]
  apply List.map_congr_left
  intro w _
  try simp only [Function.comp_apply]
  rw [pcCHomO_vsumN hf, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  try simp only [Function.comp_apply]
  rw [pcCHomO_vscale hf, pcCHomO_get hf, pcCHomO_phiMono_getD hf]

private theorem pcCHomO_abrC (hf : A.Hom B f K) (h : ℕ) (a : List (List α)) (i : ℕ) :
    (abrC A h a i).map (List.map f) = abrC B h (a.map (List.map f)) i := by
  unfold abrC
  rw [List.map_map]
  apply List.map_congr_left
  intro h' _
  try simp only [Function.comp_apply]
  rw [pcCHomO_vscale hf, hf.nat, pcCHomO_getDL]

private theorem pcCHomO_gOf (hf : A.Hom B f K) (E : ℕ) (v : List α) :
    (gOf A E v).map (List.map f) = gOf B E (v.map f) := by
  unfold gOf
  rw [List.map_map]
  apply List.map_congr_left
  intro w _
  try simp only [Function.comp_apply]
  split_ifs <;> simp [pcCHomO_zeroV hf]

private theorem pcCHomO_madd (hf : A.Hom B f K) (d : ℕ) (X Y : List (List α)) :
    (madd A d X Y).map (List.map f) = madd B d (X.map (List.map f)) (Y.map (List.map f)) := by
  unfold madd
  simp [List.map_map, Function.comp_def, hf.add, pcCHomO_getM hf]

private theorem pcCHomO_mid (hf : A.Hom B f K) (d : ℕ) :
    (mid A d).map (List.map f) = mid B d := by
  unfold mid
  simp [List.map_map, Function.comp_def, pcCHomO_ite hf]

private theorem pcCHomO_mmul (hf : A.Hom B f K) (d : ℕ) (X Y : List (List α)) :
    (mmul A d X Y).map (List.map f) = mmul B d (X.map (List.map f)) (Y.map (List.map f)) := by
  unfold mmul
  simp [List.map_map, Function.comp_def, hf.map_sum, hf.mul, pcCHomO_getM hf]

private theorem pcCHomO_foldN (hf : A.Hom B f K) (d : ℕ) (N : List (List α)) :
    ∀ (l : List ℕ) (s : List (List α) × List (List α)),
      (l.foldl (fun (st : List (List α) × List (List α)) (_ : ℕ) =>
          (madd A d st.1 st.2, mmul A d st.2 N)) s).1.map (List.map f) =
        (l.foldl (fun (st : List (List β) × List (List β)) (_ : ℕ) =>
          (madd B d st.1 st.2, mmul B d st.2 (N.map (List.map f))))
          (s.1.map (List.map f), s.2.map (List.map f))).1 ∧
      (l.foldl (fun (st : List (List α) × List (List α)) (_ : ℕ) =>
          (madd A d st.1 st.2, mmul A d st.2 N)) s).2.map (List.map f) =
        (l.foldl (fun (st : List (List β) × List (List β)) (_ : ℕ) =>
          (madd B d st.1 st.2, mmul B d st.2 (N.map (List.map f))))
          (s.1.map (List.map f), s.2.map (List.map f))).2
  | [], s => by simp
  | _ :: l, s => by
      simp only [List.foldl_cons]
      have := pcCHomO_foldN hf d N l (madd A d s.1 s.2, mmul A d s.2 N)
      simpa [pcCHomO_madd hf, pcCHomO_mmul hf] using this

private theorem pcCHomO_neumann (hf : A.Hom B f K) (d : ℕ) (N : List (List α)) :
    (neumann A d N).map (List.map f) = neumann B d (N.map (List.map f)) := by
  unfold neumann
  have h := (pcCHomO_foldN hf d N (List.range d)
    ((List.range d).map (fun _ => (List.range d).map fun _ => A.zero), mid A d)).1
  have hz : ((List.range d).map (fun _ => (List.range d).map fun _ => A.zero)).map (List.map f) =
      (List.range d).map (fun _ => (List.range d).map fun _ => B.zero) := by
    simp [hf.zero]
  rw [h, pcCHomO_mid hf, hz]

private theorem pcCHomO_gramC (hf : A.Hom B f K) (ht et : List (List α)) (E : ℕ) :
    (gramC A ht et E).map (List.map f) = gramC B (ht.map (List.map f)) (et.map (List.map f)) E := by
  unfold gramC
  simp [List.map_map, Function.comp_def, hf.map_hallV, hf.map_productV]

private theorem pcCHomO_N (hf : A.Hom B f K) (E d : ℕ) (G : List (List α)) :
    ((List.range d).map fun i => (List.range d).map fun j =>
        A.add (if i = j then A.one else A.zero)
          (A.neg (A.getM G i (pidx E (conjL (ppart E j)))))).map (List.map f) =
      (List.range d).map fun i => (List.range d).map fun j =>
        B.add (if i = j then B.one else B.zero)
          (B.neg (B.getM (G.map (List.map f)) i (pidx E (conjL (ppart E j))))) := by
  simp [List.map_map, Function.comp_def, hf.add, hf.neg, pcCHomO_getM hf, pcCHomO_ite hf]

private theorem pcCHomO_ginvC (hf : A.Hom B f K) (ht et : List (List α)) (E : ℕ) :
    (ginvC A ht et E).map (List.map f) = ginvC B (ht.map (List.map f)) (et.map (List.map f)) E := by
  simp only [ginvC]
  rw [List.map_map]
  apply List.map_congr_left
  intro i _
  try simp only [Function.comp_apply]
  rw [← pcCHomO_getDL, pcCHomO_neumann hf, pcCHomO_N hf, pcCHomO_gramC hf]

private theorem pcCHomO_fV (hf : A.Hom B f K) (ht et : List (List α)) (E νi : ℕ) :
    (fV A ht et E νi).map f = fV B (ht.map (List.map f)) (et.map (List.map f)) E νi := by
  unfold fV
  rw [pcCHomO_vsumN hf]
  congr 1
  rw [List.map_map]
  apply List.map_congr_left
  intro ρ _
  try simp only [Function.comp_apply]
  rw [pcCHomO_vscale hf, pcCHomO_getM hf, hf.map_productV, pcCHomO_ginvC hf]

private theorem pcCHomO_axC (hf : A.Hom B f K) (h : ℕ) (ht et : List (List α)) (x : ℕ) :
    (axC A h ht et x).map (List.map f) = axC B h (ht.map (List.map f)) (et.map (List.map f)) x := by
  unfold axC
  rw [pcCHomO_phiV hf, pcCHomO_fV hf]

private theorem pcCHomO_bvC (hf : A.Hom B f K) (h : ℕ) (et : List (List α)) (v : ℕ) :
    (bvC A h et v).map f = bvC B h (et.map (List.map f)) v := by
  unfold bvC
  exact hf.map_productV _ _

private theorem pcCHomO_jc (hf : A.Hom B f K) (n l : ℕ) : f (jc A n l) = jc B n l := by
  unfold jc
  exact hf.nat _

private theorem pcCHomO_jd (hf : A.Hom B f K) (n k : ℕ) : f (jd A n k) = jd B n k := by
  unfold jd
  rw [hf.mul, pcCHomO_sgn hf, hf.nat]

private theorem pcCHomO_jmul (hf : A.Hom B f K) (E T n : ℕ) (S : List α) :
    (jmul A E T n S).map f = jmul B E T n (S.map f) := by
  unfold jmul
  rw [List.map_map]
  apply List.map_congr_left
  intro p _
  try simp only [Function.comp_apply]
  rw [hf.add, hf.map_sum, hf.map_sum]
  congr 1
  · congr 1
    rw [List.map_map]
    apply List.map_congr_left
    intro l _
    try simp only [Function.comp_apply]
    rw [hf.mul, pcCHomO_jc hf, pcCHomO_get hf]
  · congr 1
    rw [List.map_map]
    apply List.map_congr_left
    intro k _
    try simp only [Function.comp_apply]
    rw [hf.mul, pcCHomO_jd hf, pcCHomO_get hf]

private theorem pcCHomO_foldJ (hf : A.Hom B f K) (E T : ℕ) :
    ∀ (μ : List ℕ) (S : List α),
      (μ.foldl (fun S n => jmul A E T n S) S).map f =
        μ.foldl (fun S n => jmul B E T n S) (S.map f)
  | [], S => by simp
  | n :: μ, S => by
      simp only [List.foldl_cons]
      rw [pcCHomO_foldJ hf E T μ, pcCHomO_jmul hf]

private theorem pcCHomO_symMono (hf : A.Hom B f K) (E T : ℕ) (μ : List ℕ) :
    (symMono A E T μ).map f = symMono B E T μ := by
  unfold symMono
  rw [pcCHomO_foldJ hf]
  congr 1
  rw [List.map_map]
  apply List.map_congr_left
  intro p _
  try simp only [Function.comp_apply]
  exact pcCHomO_ite hf _

private theorem pcCHomO_applySym (hf : A.Hom B f K) (E : ℕ) (r : ℤ) (S x : List α) :
    (applySym A E r S x).map f = applySym B E r (S.map f) (x.map f) := by
  unfold applySym
  rw [List.map_map]
  apply List.map_congr_left
  intro κ _
  try simp only [Function.comp_apply]
  rw [hf.map_sum]
  congr 1
  rw [List.map_flatMap]
  congr 1
  funext si
  rw [List.map_map]
  apply List.map_congr_left
  intro pi _
  try simp only [Function.comp_apply]
  split_ifs
  · simp only [hf.mul, hf.nat, pcCHomO_get hf]
  · exact hf.zero

private theorem pcCHomO_vopC (hf : A.Hom B f K) (E : ℕ) (r : ℤ) (a : List (List α)) (v : List α) :
    (vopC A E r a v).map f = vopC B E r (a.map (List.map f)) (v.map f) := by
  unfold vopC
  rw [pcCHomO_vsumN hf, List.length_map, List.map_flatMap]
  congr 1
  congr 1
  funext w
  rw [List.map_map]
  congr 1
  funext i
  try simp only [Function.comp_apply]
  rw [pcCHomO_vscale hf, pcCHomO_get hf, pcCHomO_getDL, pcCHomO_applySym hf,
    pcCHomO_symMono hf]

private theorem pcCHomO_QsC (hf : A.Hom B f K) (h : ℕ) (s : ℤ) (a b : List (List α)) (E : ℕ)
    (x : List α) :
    (QsC A h s a b E x).map f = QsC B h s (a.map (List.map f)) (b.map (List.map f)) E (x.map f) := by
  unfold QsC
  rw [pcCHomO_vsumN hf]
  congr 1
  rw [List.map_map]
  apply List.map_congr_left
  intro i _
  try simp only [Function.comp_apply]
  split_ifs
  · rw [pcCHomO_vscale hf, pcCHomO_sgn hf, pcCHomO_vopC hf, pcCHomO_vopC hf, pcCHomO_abrC hf]
  · exact pcCHomO_zeroV hf E

/-- **PC02.** The operators `a[r]`. -/
theorem ROps.Hom.map_vopC (hf : A.Hom B f K) (E : ℕ) (r : ℤ) (a : List (List α)) (v : List α) :
    (vopC A E r a v).map f = vopC B E r (a.map (List.map f)) (v.map f) :=
  pcCHomO_vopC hf E r a v

/-- **PC02.** The values `A_θ`. -/
theorem ROps.Hom.map_AC (hf : A.Hom B f K) (h : ℕ) (ht et : List (List α)) (θ x y u v : ℕ) :
    f (AC A h ht et θ x y u v) = AC B h (ht.map (List.map f)) (et.map (List.map f)) θ x y u v := by
  unfold AC
  rw [hf.map_coordC, pcCHomO_QsC hf, pcCHomO_axC hf, pcCHomO_gOf hf, pcCHomO_bvC hf,
    pcCHomO_bvC hf]

/-- **PC02.** The row factors (left). -/
theorem ROps.Hom.map_frC (hf : A.Hom B f K) (h : ℕ) (ht et : List (List α)) (θ a b ℓ : ℕ) :
    f (frC A h ht et θ a b ℓ) = frC B h (ht.map (List.map f)) (et.map (List.map f)) θ a b ℓ := by
  simp only [frC, hf.mul, pcCHomO_sgn hf, hf.map_coordC, hf.map_vopC, pcCHomO_abrC hf,
    pcCHomO_axC hf, pcCHomO_bvC hf]

/-- **PC02.** The row factors (right). -/
theorem ROps.Hom.map_hrC (hf : A.Hom B f K) (h : ℕ) (ht et : List (List α)) (θ a b ℓ : ℕ) :
    f (hrC A h ht et θ a b ℓ) = hrC B h (ht.map (List.map f)) (et.map (List.map f)) θ a b ℓ := by
  simp only [hrC, hf.map_coordC, hf.map_vopC, pcCHomO_gOf hf, pcCHomO_bvC hf, hf.map_productV]

/-- **PC02.** The column factors (left). -/
theorem ROps.Hom.map_fcC (hf : A.Hom B f K) (h : ℕ) (ht et : List (List α)) (θ a b ℓ : ℕ) :
    f (fcC A h ht et θ a b ℓ) = fcC B h (ht.map (List.map f)) (et.map (List.map f)) θ a b ℓ := by
  simp only [fcC, hf.mul, pcCHomO_sgn hf, hf.map_coordC, hf.map_vopC, pcCHomO_abrC hf,
    pcCHomO_axC hf, hf.map_productV]

/-- **PC02.** The column factors (right). -/
theorem ROps.Hom.map_hcC (hf : A.Hom B f K) (h : ℕ) (ht et : List (List α)) (θ a b ℓ : ℕ) :
    f (hcC A h ht et θ a b ℓ) = hcC B h (ht.map (List.map f)) (et.map (List.map f)) θ a b ℓ := by
  simp only [hcC, hf.map_coordC, hf.map_vopC, pcCHomO_gOf hf, pcCHomO_bvC hf]

end RingCSP.Unif
