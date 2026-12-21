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

@[expose] public section

namespace RingCSP.Unif

open RingCSP.Rcsp RingCSP.Rcsp.Pc Groundwork Groundwork.PolyT

variable {β : Type} [Enc β]

variable {M D Di : β → ℕ} {PT : β → PartT}

private theorem UPTabPolyVec_rangeLen {γ δ : Type} [Enc γ] [Enc δ] {l : γ → List δ} (hl : PolyT l) :
    PolyT fun x => List.range (l x).length := range (Unary.of_length hl)

/-- **P10j.** -/
@[fun_prop] theorem polyT_vmulQ {E1 E2 : β → ℕ} {a b : β → List ℕ} (hM : PolyT M) (hD : PolyT D) (hDi : PolyT Di) (hPT : PolyT PT)
    (h1 : PolyT E1) (h2 : PolyT E2) (ha : PolyT a) (hb : PolyT b) :
    PolyT fun x => vmulQ (opsMD (M x) (D x) (Di x)) (PT x) (E1 x) (E2 x) (a x) (b x) := by
  unfold vmulQ
  refine map ?_ (by fun_prop)
  refine polyT_md_sum (by fun_prop) (by fun_prop) (by fun_prop) ?_
  refine flatMap ?_ (UPTabPolyVec_rangeLen (by fun_prop))
  refine map ?_ (UPTabPolyVec_rangeLen (by fun_prop))
  refine ite' ?_ (by fun_prop) (by fun_prop)
  exact decide_eq (by fun_prop) (by fun_prop)

/-- **P10j.** -/
@[fun_prop] theorem polyT_hStepQ {tab : β → List (List ℕ)} {n : β → ℕ} (hM : PolyT M) (hD : PolyT D) (hDi : PolyT Di) (hPT : PolyT PT)
    (ht : PolyT tab) (hn : PolyT n) :
    PolyT fun x => hStepQ (opsMD (M x) (D x) (Di x)) (PT x) (tab x) (n x) := by
  unfold hStepQ
  refine append ht (cons' ?_ (const []))
  refine polyT_md_vscale hM hD hDi (by fun_prop) ?_
  exact polyT_md_vsumN hM hD hDi (Unary.of_length (by fun_prop)) (by fun_prop)

/-- **P10j.** -/
@[fun_prop] theorem polyT_eStepQ {tab : β → List (List ℕ)} {n : β → ℕ} (hM : PolyT M) (hD : PolyT D) (hDi : PolyT Di) (hPT : PolyT PT)
    (ht : PolyT tab) (hn : PolyT n) :
    PolyT fun x => eStepQ (opsMD (M x) (D x) (Di x)) (PT x) (tab x) (n x) := by
  unfold eStepQ
  refine append ht (cons' ?_ (const []))
  refine polyT_md_vscale hM hD hDi (by fun_prop) ?_
  exact polyT_md_vsumN hM hD hDi (Unary.of_length (by fun_prop)) (by fun_prop)

section bounds
variable (m d di : ℕ)

private theorem UPTabPolyVec_add_le (a b : ℕ) : (opsMD m d di).add a b ≤ a + b := Nat.mod_le _ _
private theorem UPTabPolyVec_mul_le (a b : ℕ) : (opsMD m d di).mul a b ≤ a * b := Nat.mod_le _ _
private theorem UPTabPolyVec_zero : (opsMD m d di).zero = 0 := rfl
private theorem UPTabPolyVec_one_le : (opsMD m d di).one ≤ 1 := Nat.mod_le _ _
private theorem UPTabPolyVec_inv_le (k : ℕ) : (opsMD m d di).inv k ≤ d * di :=
  (Nat.mod_le _ _).trans (Nat.mul_le_mul_right _ (Nat.div_le_self _ _))
private theorem UPTabPolyVec_sgn_le (k : ℕ) : (opsMD m d di).sgn k ≤ m + 1 := by
  unfold ROps.sgn
  split
  · exact (UPTabPolyVec_one_le m d di).trans (by omega)
  · exact ((Nat.mod_le _ _).trans (Nat.sub_le _ _)).trans (by omega)

private theorem UPTabPolyVec_sum_le (V : ℕ) : ∀ l : List ℕ, (∀ e ∈ l, e ≤ V) →
    (opsMD m d di).sum l ≤ l.length * V
  | [], _ => by simp [ROps.sum, UPTabPolyVec_zero]
  | e :: r, h => by
    have ih := UPTabPolyVec_sum_le V r fun e he => h e (List.mem_cons_of_mem _ he)
    have he := h e List.mem_cons_self
    have : (opsMD m d di).sum (e :: r) = (opsMD m d di).add e ((opsMD m d di).sum r) := rfl
    rw [this, List.length_cons, Nat.succ_mul]
    exact (UPTabPolyVec_add_le m d di _ _).trans (by omega)

private theorem UPTabPolyVec_get_le (V : ℕ) (v : List ℕ) (h : ∀ e ∈ v, e ≤ V) (i : ℕ) :
    (opsMD m d di).get v i ≤ V := by
  unfold ROps.get
  rw [List.getD_eq_getElem?_getD]
  cases hv : v[i]? with
  | none => simp [UPTabPolyVec_zero]
  | some e => exact h e (List.mem_of_getElem? hv)

private theorem UPTabPolyVec_vmul_le (PT : PartT) (R : ℕ) (hR : ∀ E, (PT.getD E []).length ≤ R)
    (E1 E2 Va Vb : ℕ) (a b : List ℕ) (ha : ∀ e ∈ a, e ≤ Va) (hb : ∀ e ∈ b, e ≤ Vb) :
    (vmulQ (opsMD m d di) PT E1 E2 a b).length ≤ R ∧
      ∀ e ∈ vmulQ (opsMD m d di) PT E1 E2 a b, e ≤ R * R * (Va * Vb) := by
  unfold vmulQ
  refine ⟨by rw [List.length_map]; exact hR _, ?_⟩
  intro e he
  obtain ⟨κ, -, rfl⟩ := List.mem_map.1 he
  refine (UPTabPolyVec_sum_le m d di (Va * Vb) _ ?_).trans (Nat.mul_le_mul_right _ ?_)
  · intro e he
    simp only [List.mem_flatMap, List.mem_map, List.mem_range] at he
    obtain ⟨i, -, j, -, rfl⟩ := he
    split
    · exact (UPTabPolyVec_mul_le m d di _ _).trans (Nat.mul_le_mul
        (UPTabPolyVec_get_le m d di Va a ha i) (UPTabPolyVec_get_le m d di Vb b hb j))
    · simp [UPTabPolyVec_zero]
  · rw [List.length_flatMap]
    simp only [List.length_map, List.length_range, List.map_const', List.sum_replicate, smul_eq_mul]
    exact Nat.mul_le_mul (hR _) (hR _)

private theorem UPTabPolyVec_vadd_le (V W : ℕ) (a b : List ℕ) (ha : ∀ e ∈ a, e ≤ V) (hb : ∀ e ∈ b, e ≤ W) :
    ∀ e ∈ (opsMD m d di).vadd a b, e ≤ V + W := by
  intro e he
  unfold ROps.vadd at he
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  rw [List.getElem_zipWith]
  exact (UPTabPolyVec_add_le m d di _ _).trans (Nat.add_le_add (ha _ (List.getElem_mem _))
    (hb _ (List.getElem_mem _)))

private theorem UPTabPolyVec_vsumN_le (n V : ℕ) : ∀ l : List (List ℕ), (∀ v ∈ l, ∀ e ∈ v, e ≤ V) →
    ((opsMD m d di).vsumN n l).length ≤ n ∧ ∀ e ∈ (opsMD m d di).vsumN n l, e ≤ l.length * V
  | [], _ => by
    refine ⟨by simp [ROps.vsumN], fun e he => ?_⟩
    simp only [ROps.vsumN, List.foldr_nil, List.mem_replicate] at he
    simp [he.2, UPTabPolyVec_zero]
  | v :: r, h => by
    obtain ⟨ih1, ih2⟩ := UPTabPolyVec_vsumN_le n V r fun v hv => h v (List.mem_cons_of_mem _ hv)
    have : (opsMD m d di).vsumN n (v :: r) = (opsMD m d di).vadd v ((opsMD m d di).vsumN n r) := rfl
    rw [this]
    refine ⟨?_, ?_⟩
    · unfold ROps.vadd; rw [List.length_zipWith]; omega
    · have := UPTabPolyVec_vadd_le m d di V _ _ _ (h v List.mem_cons_self) ih2
      intro e he
      exact (this e he).trans (by rw [List.length_cons, Nat.succ_mul]; omega)

private theorem UPTabPolyVec_vscale_le (c V : ℕ) (v : List ℕ) (h : ∀ e ∈ v, e ≤ V) :
    ((opsMD m d di).vscale c v).length = v.length ∧ ∀ e ∈ (opsMD m d di).vscale c v, e ≤ c * V := by
  unfold ROps.vscale
  refine ⟨List.length_map .., fun e he => ?_⟩
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he
  exact (UPTabPolyVec_mul_le m d di _ _).trans (Nat.mul_le_mul_left _ (h x hx))

private theorem UPTabPolyVec_basis_le (PT : PartT) (E : ℕ) (μ : List ℕ) :
    ∀ e ∈ basisVQ (opsMD m d di) PT E μ, e ≤ 1 := by
  intro e he
  unfold basisVQ at he
  obtain ⟨ν, -, rfl⟩ := List.mem_map.1 he
  split
  · exact UPTabPolyVec_one_le m d di
  · simp [UPTabPolyVec_zero]

private theorem UPTabPolyVec_getD_le (V R : ℕ) (tab : List (List ℕ)) (h : ∀ v ∈ tab, v.length ≤ R ∧ ∀ e ∈ v, e ≤ V)
    (k : ℕ) : ∀ e ∈ tab.getD k [], e ≤ V := by
  rw [List.getD_eq_getElem?_getD]
  cases hv : tab[k]? with
  | none => simp
  | some v => exact (h v (List.mem_of_getElem? hv)).2

/-- The common bound of the Newton steps. -/
private def UPTabPolyVec_B (R : ℕ) : ℕ := d * di * (m + 1) * (R * R * R) + 1

private theorem UPTabPolyVec_step_le (PT : PartT) (R : ℕ) (hR : ∀ E, (PT.getD E []).length ≤ R)
    (hP : PT.length ≤ R) (sg : Bool) (tab : List (List ℕ)) (n : ℕ)
    (h : ∀ v ∈ tab, v.length ≤ R ∧ ∀ e ∈ v, e ≤ UPTabPolyVec_B m d di R ^ n) :
    let A := opsMD m d di
    let w := A.vscale (A.inv (n + 1)) (A.vsumN (PT.getD (n + 1) []).length ((rangeQ PT (n + 1)).map
      fun k => if sg then A.vscale (A.sgn k) (vmulQ A PT (k + 1) (n - k) (basisVQ A PT (k + 1) [k + 1])
        (tab.getD (n - k) [])) else vmulQ A PT (k + 1) (n - k) (basisVQ A PT (k + 1) [k + 1])
        (tab.getD (n - k) [])))
    w.length ≤ R ∧ ∀ e ∈ w, e ≤ UPTabPolyVec_B m d di R ^ (n + 1) := by
  intro A w
  set B := UPTabPolyVec_B m d di R
  have hinner : ∀ v ∈ (rangeQ PT (n + 1)).map
      (fun k => if sg then A.vscale (A.sgn k) (vmulQ A PT (k + 1) (n - k) (basisVQ A PT (k + 1) [k + 1])
        (tab.getD (n - k) [])) else vmulQ A PT (k + 1) (n - k) (basisVQ A PT (k + 1) [k + 1])
        (tab.getD (n - k) [])), ∀ e ∈ v, e ≤ (m + 1) * (R * R * (1 * B ^ n)) := by
    intro v hv
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hv
    have hm := (UPTabPolyVec_vmul_le m d di PT R hR (k + 1) (n - k) 1 (B ^ n) _ _
      (UPTabPolyVec_basis_le m d di PT (k + 1) [k + 1]) (UPTabPolyVec_getD_le _ R tab h (n - k))).2
    cases sg
    · intro e he
      exact (hm e he).trans (Nat.le_mul_of_pos_left _ (by omega))
    · intro e he
      exact ((UPTabPolyVec_vscale_le m d di _ _ _ hm).2 e he).trans
        (Nat.mul_le_mul_right _ (UPTabPolyVec_sgn_le m d di k))
  obtain ⟨hs1, hs2⟩ := UPTabPolyVec_vsumN_le m d di (PT.getD (n + 1) []).length _ _ hinner
  obtain ⟨hw1, hw2⟩ := UPTabPolyVec_vscale_le m d di (A.inv (n + 1)) _ _ hs2
  refine ⟨hw1.le.trans (hs1.trans (hR _)), fun e he => (hw2 e he).trans ?_⟩
  have hlen : ((rangeQ PT (n + 1)).map fun k => if sg then A.vscale (A.sgn k) (vmulQ A PT (k + 1) (n - k)
      (basisVQ A PT (k + 1) [k + 1]) (tab.getD (n - k) [])) else vmulQ A PT (k + 1) (n - k)
      (basisVQ A PT (k + 1) [k + 1]) (tab.getD (n - k) [])).length ≤ R := by
    rw [List.length_map, rangeQ, List.length_range]; omega
  have hi := UPTabPolyVec_inv_le m d di (n + 1)
  calc A.inv (n + 1) * (_ * ((m + 1) * (R * R * (1 * B ^ n))))
      ≤ (d * di) * (R * ((m + 1) * (R * R * (1 * B ^ n)))) :=
        Nat.mul_le_mul hi (Nat.mul_le_mul_right _ hlen)
    _ = (d * di * (m + 1) * (R * R * R)) * B ^ n := by ring
    _ ≤ B * B ^ n := Nat.mul_le_mul_right _ (by simp [B, UPTabPolyVec_B])
    _ = B ^ (n + 1) := by ring

private theorem UPTabPolyVec_hStep_eq (PT : PartT) (tab : List (List ℕ)) (n : ℕ) :
    hStepQ (opsMD m d di) PT tab n = tab ++ [let A := opsMD m d di
    A.vscale (A.inv (n + 1)) (A.vsumN (PT.getD (n + 1) []).length ((rangeQ PT (n + 1)).map
      fun k => if false then A.vscale (A.sgn k) (vmulQ A PT (k + 1) (n - k) (basisVQ A PT (k + 1) [k + 1])
        (tab.getD (n - k) [])) else vmulQ A PT (k + 1) (n - k) (basisVQ A PT (k + 1) [k + 1])
        (tab.getD (n - k) [])))] := rfl

private theorem UPTabPolyVec_eStep_eq (PT : PartT) (tab : List (List ℕ)) (n : ℕ) :
    eStepQ (opsMD m d di) PT tab n = tab ++ [let A := opsMD m d di
    A.vscale (A.inv (n + 1)) (A.vsumN (PT.getD (n + 1) []).length ((rangeQ PT (n + 1)).map
      fun k => if true then A.vscale (A.sgn k) (vmulQ A PT (k + 1) (n - k) (basisVQ A PT (k + 1) [k + 1])
        (tab.getD (n - k) [])) else vmulQ A PT (k + 1) (n - k) (basisVQ A PT (k + 1) [k + 1])
        (tab.getD (n - k) [])))] := rfl

private theorem UPTabPolyVec_B_pos (R : ℕ) : 1 ≤ UPTabPolyVec_B m d di R := by simp [UPTabPolyVec_B]

private theorem UPTabPolyVec_tab_inv (PT : PartT) (R : ℕ) (hR : ∀ E, (PT.getD E []).length ≤ R)
    (hP : PT.length ≤ R) (hR1 : 1 ≤ R) (sg : Bool) (st : List (List ℕ) → ℕ → List (List ℕ))
    (hst : ∀ tab n, st tab n = tab ++ [let A := opsMD m d di
      A.vscale (A.inv (n + 1)) (A.vsumN (PT.getD (n + 1) []).length ((rangeQ PT (n + 1)).map
      fun k => if sg then A.vscale (A.sgn k) (vmulQ A PT (k + 1) (n - k) (basisVQ A PT (k + 1) [k + 1])
        (tab.getD (n - k) [])) else vmulQ A PT (k + 1) (n - k) (basisVQ A PT (k + 1) [k + 1])
        (tab.getD (n - k) [])))]) :
    ∀ k, ((List.range k).foldl st [[(opsMD m d di).one]]).length = k + 1 ∧
      ∀ v ∈ (List.range k).foldl st [[(opsMD m d di).one]], v.length ≤ R ∧
        ∀ e ∈ v, e ≤ UPTabPolyVec_B m d di R ^ k
  | 0 => by
    refine ⟨rfl, fun v hv => ?_⟩
    simp only [List.range_zero, List.foldl_nil, List.mem_singleton] at hv
    subst hv
    refine ⟨by simpa using hR1, fun e he => ?_⟩
    simp only [List.mem_singleton] at he
    subst he
    simpa using UPTabPolyVec_one_le m d di
  | k + 1 => by
    obtain ⟨ih1, ih2⟩ := UPTabPolyVec_tab_inv PT R hR hP hR1 sg st hst k
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, hst]
    have hs := UPTabPolyVec_step_le m d di PT R hR hP sg _ k ih2
    refine ⟨by rw [List.length_append, ih1]; rfl, fun v hv => ?_⟩
    rcases List.mem_append.1 hv with hv | hv
    · obtain ⟨h1, h2⟩ := ih2 v hv
      exact ⟨h1, fun e he => (h2 e he).trans
        (Nat.pow_le_pow_right (UPTabPolyVec_B_pos m d di R) (by omega))⟩
    · simp only [List.mem_singleton] at hv
      subst hv
      exact hs

end bounds

private theorem UPTabPolyVec_len_list_le {γ : Type} [Enc γ] (c : ℕ) :
    ∀ l : List γ, (∀ a ∈ l, len a ≤ c) → len l ≤ l.length * (c + 2) + 2
  | [], _ => by simp [len_nil]
  | a :: r, h => by
    have ih := UPTabPolyVec_len_list_le c r fun a ha => h a (List.mem_cons_of_mem _ ha)
    have := h a List.mem_cons_self
    rw [len_cons, List.length_cons, Nat.succ_mul]
    omega

private theorem UPTabPolyVec_len_pow_le (B : ℕ) : ∀ k, len (B ^ k) ≤ k * len B + 5
  | 0 => by simp [len_nat]
  | k + 1 => by
    have ih := UPTabPolyVec_len_pow_le B k
    rw [pow_succ]
    have := len_mul_le (B ^ k) B
    rw [Nat.succ_mul]
    omega

private theorem UPTabPolyVec_len_vec_le (V R : ℕ) (v : List ℕ) (h1 : v.length ≤ R) (h2 : ∀ e ∈ v, e ≤ V) :
    len v ≤ R * (len V + 2) + 2 := by
  have := UPTabPolyVec_len_list_le (len V) v fun e he => len_nat_mono (h2 e he)
  have h3 : v.length * (len V + 2) ≤ R * (len V + 2) := Nat.mul_le_mul_right _ h1
  omega

private theorem UPTabPolyVec_len_le_self (n : ℕ) : len n ≤ 3 * n + 2 := by
  rw [len_nat]
  have : Nat.size n ≤ n := Nat.size_le.2 n.lt_two_pow_self
  omega

private theorem UPTabPolyVec_rows (PT : PartT) (E : ℕ) : (PT.getD E []).length ≤ len PT := by
  refine (length_le_len _).trans ?_
  rw [List.getD_eq_getElem?_getD]
  cases hv : PT[E]? with
  | none => exact two_le_len_list PT
  | some v => exact len_le_of_mem (List.mem_of_getElem? hv)

private theorem UPTabPolyVec_len_B (m d di R : ℕ) :
    len (UPTabPolyVec_B m d di R) ≤ len d + len di + len m + 9 * R + 12 := by
  unfold UPTabPolyVec_B
  have h1 := len_le_of_le_dbl (a := d * di * (m + 1) * (R * R * R) + 1)
    (c := d * di * (m + 1) * (R * R * R)) (by omega)
  have h2 := len_mul_le (d * di * (m + 1)) (R * R * R)
  have h3 := len_mul_le (d * di) (m + 1)
  have h4 := len_mul_le d di
  have h5 := len_mul_le (R * R) R
  have h6 := len_mul_le R R
  have h7 := len_le_of_le_dbl (a := m + 1) (c := m) (by omega)
  have h8 := UPTabPolyVec_len_le_self R
  omega

private theorem UPTabPolyVec_tabQ (sg : Bool) (st : ℕ → ℕ → ℕ → PartT → List (List ℕ) → ℕ → List (List ℕ))
    (hst : ∀ m d di PT tab n, st m d di PT tab n = tab ++ [let A := opsMD m d di
      A.vscale (A.inv (n + 1)) (A.vsumN (PT.getD (n + 1) []).length ((rangeQ PT (n + 1)).map
      fun k => if sg then A.vscale (A.sgn k) (vmulQ A PT (k + 1) (n - k) (basisVQ A PT (k + 1) [k + 1])
        (tab.getD (n - k) [])) else vmulQ A PT (k + 1) (n - k) (basisVQ A PT (k + 1) [k + 1])
        (tab.getD (n - k) [])))])
    {W : β → ℕ} (hM : PolyT M) (hD : PolyT D) (hDi : PolyT Di) (hPT : PolyT PT) (hW : PolyT W)
    (hstP : PolyT fun p : β × List (List ℕ) × ℕ => st (M p.1) (D p.1) (Di p.1) (PT p.1) p.2.1 p.2.2) :
    PolyT fun x => (rangeQ (PT x) (W x)).foldl (st (M x) (D x) (Di x) (PT x))
      [[(opsMD (M x) (D x) (Di x)).one]] := by
  obtain ⟨tM, htM, hmM, hlM⟩ := len_bound hM
  obtain ⟨tD, htD, hmD, hlD⟩ := len_bound hD
  obtain ⟨tDi, htDi, hmDi, hlDi⟩ := len_bound hDi
  obtain ⟨tP, htP, hmP, hlP⟩ := len_bound hPT
  refine foldl (polyT_rangeQ hPT hW) (cons' (cons' (polyT_md_one hM hD hDi) (const [])) (const [])) hstP
    ⟨fun n => (tP n + 1) * (tP n * (tP n * (tD n + tDi n + tM n + 9 * tP n + 12) + 5 + 2) + 2 + 2) + 2,
      ?_, fun x k => ?_⟩
  · have hP := htP
    exact ((hP.add (PB.const 1)).mul (((hP.mul (((hP.mul (((((htD.add htDi).add htM).add
      ((PB.const 9).mul hP)).add (PB.const 12)))).add (PB.const 5)).add (PB.const 2))).add
      (PB.const 2)).add (PB.const 2))).add (PB.const 2)
  · rw [rangeQ, List.take_range]
    set R := len (PT x)
    set k' := min k (min (W x) (PT x).length)
    have hk' : k' ≤ R := (min_le_right _ _).trans ((min_le_right _ _).trans (length_le_len _))
    have hR1 : 1 ≤ R := le_trans (by norm_num) (two_le_len_list (PT x))
    obtain ⟨h1, h2⟩ := UPTabPolyVec_tab_inv (M x) (D x) (Di x) (PT x) R (UPTabPolyVec_rows (PT x))
      (length_le_len _) hR1 sg _ (hst (M x) (D x) (Di x) (PT x)) k'
    set B := UPTabPolyVec_B (M x) (D x) (Di x) R
    have hl := UPTabPolyVec_len_list_le (R * (len (B ^ k') + 2) + 2) _
      fun v hv => UPTabPolyVec_len_vec_le _ R v (h2 v hv).1 (h2 v hv).2
    rw [h1] at hl
    have hB : len B ≤ len (D x) + len (Di x) + len (M x) + 9 * R + 12 := UPTabPolyVec_len_B (M x) (D x) (Di x) R
    have hpow := UPTabPolyVec_len_pow_le B k'
    have hRle : R ≤ tP (len x) := hlP x
    have hBle : len B ≤ tD (len x) + tDi (len x) + tM (len x) + 9 * tP (len x) + 12 := by
      have := hlM x; have := hlD x; have := hlDi x; omega
    have hpow' : len (B ^ k') ≤ tP (len x) * (tD (len x) + tDi (len x) + tM (len x) + 9 * tP (len x) + 12) + 5 :=
      hpow.trans (by gcongr; omega)
    refine hl.trans (Nat.add_le_add_right (Nat.mul_le_mul (by omega) ?_) _)
    exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul hRle (by omega)) _) _

private theorem UPTabPolyVec_prod_inv (m d di : ℕ) (PT : PartT) (tab : List (List ℕ)) (R T : ℕ)
    (hR : ∀ E, (PT.getD E []).length ≤ R) (hT : ∀ v ∈ tab, ∀ e ∈ v, e ≤ T) :
    ∀ (r : List ℕ) (w : ℕ) (v : List ℕ) (j : ℕ), v.length ≤ R → (∀ e ∈ v, e ≤ (R * R * T) ^ j) →
      (r.foldl (fun (acc : ℕ × List ℕ) n => (acc.1 + n,
        vmulQ (opsMD m d di) PT acc.1 n acc.2 (tab.getD n []))) (w, v)).1 = w + r.sum ∧
      (r.foldl (fun (acc : ℕ × List ℕ) n => (acc.1 + n,
        vmulQ (opsMD m d di) PT acc.1 n acc.2 (tab.getD n []))) (w, v)).2.length ≤ R ∧
      ∀ e ∈ (r.foldl (fun (acc : ℕ × List ℕ) n => (acc.1 + n,
        vmulQ (opsMD m d di) PT acc.1 n acc.2 (tab.getD n []))) (w, v)).2, e ≤ (R * R * T) ^ (j + r.length)
  | [], w, v, j, h1, h2 => ⟨by simp, h1, by simpa using h2⟩
  | n :: r, w, v, j, h1, h2 => by
    have hT' : ∀ e ∈ tab.getD n [], e ≤ T := by
      rw [List.getD_eq_getElem?_getD]
      cases hv : tab[n]? with
      | none => simp
      | some u => exact hT u (List.mem_of_getElem? hv)
    obtain ⟨g1, g2⟩ := UPTabPolyVec_vmul_le m d di PT R hR w n _ T v _ h2 hT'
    have := UPTabPolyVec_prod_inv m d di PT tab R T hR hT r (w + n) _ (j + 1) g1
      (fun e he => (g2 e he).trans (by rw [pow_succ]; ring_nf; rfl))
    simp only [List.foldl_cons, List.sum_cons, List.length_cons]
    refine ⟨by rw [this.1]; ring, this.2.1, fun e he => (this.2.2 e he).trans (le_of_eq (by ring_nf))⟩

/-- **P10j.** -/
@[fun_prop] theorem polyT_hTabQ {W : β → ℕ} (hM : PolyT M) (hD : PolyT D) (hDi : PolyT Di) (hPT : PolyT PT) (hW : PolyT W) :
    PolyT fun x => hTabQ (opsMD (M x) (D x) (Di x)) (PT x) (W x) := by
  exact UPTabPolyVec_tabQ false (fun m d di PT => hStepQ (opsMD m d di) PT)
    (fun m d di PT tab n => UPTabPolyVec_hStep_eq m d di PT tab n) hM hD hDi hPT hW (by fun_prop)

/-- **P10j.** -/
@[fun_prop] theorem polyT_eTabQ {W : β → ℕ} (hM : PolyT M) (hD : PolyT D) (hDi : PolyT Di) (hPT : PolyT PT) (hW : PolyT W) :
    PolyT fun x => eTabQ (opsMD (M x) (D x) (Di x)) (PT x) (W x) := by
  exact UPTabPolyVec_tabQ true (fun m d di PT => eStepQ (opsMD m d di) PT)
    (fun m d di PT tab n => UPTabPolyVec_eStep_eq m d di PT tab n) hM hD hDi hPT hW (by fun_prop)

private theorem UPTabPolyVec_entry_le {tab : List (List ℕ)} : ∀ v ∈ tab, ∀ e ∈ v, e ≤ 2 ^ len tab := by
  intro v hv e he
  have h1 : len e ≤ len tab := (len_le_of_mem he).trans (len_le_of_mem hv)
  have h2 : Nat.size e ≤ len e := by rw [len_nat]; omega
  exact (Nat.lt_size_self e).le.trans (Nat.pow_le_pow_right (by norm_num) (h2.trans h1))

/-- **P10j.** -/
@[fun_prop] theorem polyT_productVQ {tab : β → List (List ℕ)} {ρ : β → List ℕ} (hM : PolyT M) (hD : PolyT D) (hDi : PolyT Di) (hPT : PolyT PT)
    (ht : PolyT tab) (hρ : PolyT ρ) :
    PolyT fun x => productVQ (opsMD (M x) (D x) (Di x)) (PT x) (tab x) (ρ x) := by
  unfold productVQ
  refine snd ?_
  obtain ⟨tP, htP, hmP, hlP⟩ := len_bound hPT
  obtain ⟨tT, htT, hmT, hlT⟩ := len_bound ht
  obtain ⟨tr, htr, hmr, hlr⟩ := len_bound hρ
  obtain ⟨tS, htS, hmS, hlS⟩ := len_bound (PolyT.sum hρ)
  refine foldl (g := fun x (acc : ℕ × List ℕ) n => (acc.1 + n,
      vmulQ (opsMD (M x) (D x) (Di x)) (PT x) acc.1 n acc.2 ((tab x).getD n []))) hρ
    (by fun_prop) (by fun_prop)
    ⟨fun n => tS n + (tP n * (tr n * (6 * tP n + 3 * tT n + 9) + 5 + 2) + 2) + 2, ?_, fun x k => ?_⟩
  · exact (htS.add ((htP.mul (((htr.mul ((((PB.const 6).mul htP).add ((PB.const 3).mul htT)).add
      (PB.const 9))).add (PB.const 5)).add (PB.const 2))).add (PB.const 2))).add (PB.const 2)
  · set R := len (PT x)
    set T := 2 ^ len (tab x)
    have hR1 : 1 ≤ R := le_trans (by norm_num) (two_le_len_list (PT x))
    obtain ⟨i1, i2, i3⟩ := UPTabPolyVec_prod_inv (M x) (D x) (Di x) (PT x) (tab x) R T
      (UPTabPolyVec_rows (PT x)) UPTabPolyVec_entry_le ((ρ x).take k) 0
      [(opsMD (M x) (D x) (Di x)).one] 0 (by simpa using hR1)
      (by simpa using UPTabPolyVec_one_le (M x) (D x) (Di x))
    rw [len_pair]
    have hw : len (List.foldl (fun (acc : ℕ × List ℕ) n => (acc.1 + n, vmulQ (opsMD (M x) (D x) (Di x))
        (PT x) acc.1 n acc.2 ((tab x).getD n []))) (0, [(opsMD (M x) (D x) (Di x)).one])
        (List.take k (ρ x))).1 ≤ tS (len x) := by
      rw [i1]
      refine (len_nat_mono ?_).trans (hlS x)
      have := congrArg List.sum (List.take_append_drop k (ρ x))
      rw [List.sum_append] at this
      omega
    have hv := UPTabPolyVec_len_vec_le _ R _ i2 i3
    have hpow := UPTabPolyVec_len_pow_le (R * R * T) (0 + ((ρ x).take k).length)
    have hC : len (R * R * T) ≤ 6 * R + 3 * len (tab x) + 9 := by
      have := len_mul_le (R * R) T
      have := len_mul_le R R
      have := UPTabPolyVec_len_le_self R
      have : len T = 3 * (len (tab x) + 1) + 2 := by
        simp only [T, len_nat, Nat.size_pow]
      omega
    have hk : 0 + ((ρ x).take k).length ≤ tr (len x) :=
      by have := (List.length_take_le' k (ρ x)).trans ((length_le_len _).trans (hlr x)); omega
    have hRle : R ≤ tP (len x) := hlP x
    have hTle := hlT x
    have hpow' : len ((R * R * T) ^ (0 + ((ρ x).take k).length)) ≤
        tr (len x) * (6 * tP (len x) + 3 * tT (len x) + 9) + 5 :=
      hpow.trans (Nat.add_le_add_right (Nat.mul_le_mul hk (by omega)) _)
    have hv' := hv.trans (Nat.add_le_add_right (Nat.mul_le_mul hRle (Nat.add_le_add_right hpow' _)) _)
    simp only at hw hv' ⊢
    omega

/-- **P10j.** -/
@[fun_prop] theorem polyT_hallVQ {E : β → ℕ} {a b : β → List ℕ} (hM : PolyT M) (hD : PolyT D) (hDi : PolyT Di) (hPT : PolyT PT)
    (hE : PolyT E) (ha : PolyT a) (hb : PolyT b) :
    PolyT fun x => hallVQ (opsMD (M x) (D x) (Di x)) (PT x) (E x) (a x) (b x) := by
  unfold hallVQ
  refine polyT_md_sum hM hD hDi ?_
  exact map (by fun_prop) (UPTabPolyVec_rangeLen (by fun_prop))

end RingCSP.Unif
