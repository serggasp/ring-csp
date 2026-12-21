module

public import RingCSP.SpaceLogW2.VLDefs
public import RingCSP.Value.Parse
public import RingCSP.Value.SdV
public import RingCSP.Value.EnvAgree

@[expose] public section

namespace RingCSP.SpaceLogW2

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecValue RingCSP.Unif RingCSP.Cont RingCSP.Value RingCSP.WFree

/-- Helper: a positive domain list gives positive `domL`. -/
theorem VLGf_domL_pos {dom : List ℕ} (hpos : ∀ k ∈ dom, 1 ≤ k) (x : ℕ) : 1 ≤ domL dom x := by
  unfold domL
  by_cases hx : x < dom.length
  · rw [List.getD_eq_getElem _ _ hx]
    exact hpos _ (List.getElem_mem hx)
  · rw [List.getD_eq_default _ _ (by omega)]

/-- Helper: dropping the variables of domain `1` does not change the table size. -/
theorem VLGf_prod_eff {dom : List ℕ} (hpos : ∀ k ∈ dom, 1 ≤ k) (s : List ℕ) :
    prodDom dom (effScope dom s) = prodDom dom s := by
  unfold prodDom effScope
  induction s with
  | nil => rfl
  | cons x s ih =>
    by_cases hx : 2 ≤ domL dom x
    · rw [List.filter_cons_of_pos (by simpa using hx)]
      simp only [List.map_cons, List.prod_cons]
      rw [ih]
    · have h1 : domL dom x = 1 := by have := VLGf_domL_pos hpos x; omega
      rw [List.filter_cons_of_neg (by simpa using hx)]
      simp only [List.map_cons, List.prod_cons, h1, one_mul]
      exact ih

/-- Helper: the prepared data of the `inr` case. -/
theorem VLGf_prep {h : ℕ} {I : VInst} {p : VPrep} (hp : vPrepT (h, toVT I) = .inr p) :
    ∃ h' : ℕ, p.R = remV h' I.dom (toVT I).2.2 ∧ p.R ≠ [] ∧ p.dom = I.dom ∧
      p.sd = sdV I.dom p.R := by
  obtain ⟨-, hR, -, hpe⟩ := vPrepT_inr hp
  subst hpe
  exact ⟨_, rfl, hR, rfl, rfl⟩

/-- Helper: the reduced shape data are valid. -/
theorem VLGf_valid {h : ℕ} {I : VInst} (hI : I.WellFormed) {p : VPrep}
    (hp : vPrepT (h, toVT I) = .inr p) : p.sd.Valid := by
  obtain ⟨h', hR, hne, -, hsd⟩ := VLGf_prep hp
  rw [hsd, hR]
  apply sdV_valid I.dom (toVT I).2.2 h' (toVT_wf I hI)
  rw [← hR]
  exact hne

/-- Helper: the engine instance is well formed as an instance of `cor:value`. -/
theorem VLGf_vlInst_wf {h : ℕ} {I : VInst} (hI : I.WellFormed) {p : VPrep}
    (hp : vPrepT (h, toVT I) = .inr p) : (vlInst p).WellFormed := by
  obtain ⟨h', hR, -, hdom, -⟩ := VLGf_prep hp
  obtain ⟨hn, hpos, hC⟩ := hI
  refine ⟨by simp [vlInst], ?_, ?_⟩
  · intro k hk
    have hk' : k ∈ p.dom := hk
    rw [hdom] at hk'
    exact hpos k hk'
  · intro c hc
    obtain ⟨c0, hc0, rfl⟩ := List.mem_map.1 hc
    rw [hR] at hc0
    unfold remV at hc0
    obtain ⟨c1, hc1, rfl⟩ := List.mem_map.1 hc0
    obtain ⟨hc1a, -⟩ := List.mem_filter.1 hc1
    have hc1b : c1 ∈ I.C.map fun c => (c.scope, c.cost) := hc1a
    obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hc1b
    obtain ⟨h1, h2, h3⟩ := hC c' hc'
    refine ⟨fun x hx => ?_, h2.filter _, ?_⟩
    · have hx' : x ∈ c'.scope := (List.mem_filter.1 hx).1
      have hx'' := h1 x hx'
      show x < p.dom.length
      rw [hdom, hn]
      exact hx''
    · show (capT h' c'.cost).length = ((effScope I.dom c'.scope).map fun x => p.dom.getD x 1).prod
      rw [hdom]
      simp only [capT, List.length_map]
      rw [h3]
      exact (VLGf_prod_eff hpos c'.scope).symm

/-- Helper: the parsed evaluator is the capped cost of the reduced instance. -/
theorem VLGf_vlEv {h : ℕ} {I : VInst} (hI : I.WellFormed) {p : VPrep}
    (hp : vPrepT (h, toVT I) = .inr p) (k : ℕ) (vals : List ℕ) :
    vlEv (vlDat p) k vals = some (costQ p.dom p.R (k, vals)) := by
  have hw := VLGf_vlInst_wf hI hp
  have hpar := parseV_nats 0 (vlInst p) hw
  unfold vlEv vlDat
  rw [hpar]
  simp [vlInst, toVT, List.map_map, Function.comp_def]

/-- Helper: sums of `some` values. -/
theorem VLGf_optSum_map_some {α : Type} (f : α → ℕ) (l : List α) :
    optSum (l.map fun a => some (f a)) = some (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, optSum, ih, List.sum_cons]

/-- Helper: a list sum over `range` is a finite sum. -/
theorem VLGf_range_sum (g : ℕ → ℕ) (m : ℕ) :
    ((List.range m).map g).sum = ∑ k ∈ Finset.range m, g k := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

/-- Helper: the scopes of the shape of valid data. -/
theorem VLGf_scopeList_val (sd : SData) (hV : sd.Valid) (c : Fin (shapeOfSD sd).m) :
    (scopeList (shapeOfSD sd) c).map Fin.val = sd.scope c := by
  have h := congrArg SData.sc (sdata_shapeOfSD sd hV)
  simp only [sdata] at h
  unfold SData.scope
  rw [← h]
  simp [List.getD_eq_getElem?_getD]

/-- Helper: the values of an assignment on the scope of a shape. -/
theorem VLGf_ysOf (sd : SData) (c : Fin (shapeOfSD sd).m) (ψ : (shapeOfSD sd).FullAssign) :
    ysOf (shapeOfSD sd) c (fun x => ψ x) =
      (scopeList (shapeOfSD sd) c).map (fun a => (ψ a).val) := by
  unfold ysOf
  exact List.attach_map_val (f := fun a : Fin (shapeOfSD sd).n => (ψ a).val)

/-- Helper: the forward map from assignments of the instance to assignments of the shape. -/
def VLGf_fw (p : VPrep) (φ : (vlBC p).Asg) (x : Fin (shapeOfSD p.sd).n) :
    Fin ((shapeOfSD p.sd).dom x) :=
  if h : x.1 < (vlBC p).n then
    ⟨(φ ⟨x.1, h⟩).val, lt_of_lt_of_le (φ ⟨x.1, h⟩).isLt (le_max_right _ _)⟩
  else ⟨0, (shapeOfSD p.sd).dom_pos x⟩

/-- Helper: the value of the forward map. -/
theorem VLGf_fw_val (p : VPrep) (φ : (vlBC p).Asg) (x : Fin (shapeOfSD p.sd).n)
    (h : x.1 < (vlBC p).n) : (VLGf_fw p φ x).val = (φ ⟨x.1, h⟩).val := by
  unfold VLGf_fw
  rw [dif_pos h]

/-- Helper: the backward map. -/
def VLGf_bw (p : VPrep) (hp1 : ∀ y : Fin (vlBC p).n, 0 < (vlBC p).domAt y.1)
    (ψ : (shapeOfSD p.sd).FullAssign) (y : Fin (vlBC p).n) : Fin ((vlBC p).domAt y.1) :=
  if h : y.1 < (shapeOfSD p.sd).n then
    ⟨(ψ ⟨y.1, h⟩).val % (vlBC p).domAt y.1, Nat.mod_lt _ (hp1 y)⟩
  else ⟨0, hp1 y⟩

/-- Helper: the value of the backward map. -/
theorem VLGf_bw_val (p : VPrep) (hp1 : ∀ y : Fin (vlBC p).n, 0 < (vlBC p).domAt y.1)
    (ψ : (shapeOfSD p.sd).FullAssign) (y : Fin (vlBC p).n) (h : y.1 < (shapeOfSD p.sd).n) :
    (VLGf_bw p hp1 ψ y).val = (ψ ⟨y.1, h⟩).val % (vlBC p).domAt y.1 := by
  unfold VLGf_bw
  rw [dif_pos h]

/-- **V2.** The engine instance is well formed. -/
theorem vlBC_wf (h : ℕ) (I : VInst) (hI : I.WellFormed) (p : VPrep)
    (hp : vPrepT (h, toVT I) = .inr p) : (vlBC p).WF := by
  have hV := VLGf_valid hI hp
  obtain ⟨hdl, hscl, -, hsc, hdd⟩ := hV
  refine ⟨?_, ?_⟩
  · intro d hd
    have hd' : d ∈ p.sd.dom := hd
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd'
    have := (hdd i (by omega)).1
    simp only [SData.d] at this
    rw [List.getD_eq_getElem _ _ hi] at this
    omega
  · intro s hs
    have hs' : s ∈ p.sd.sc := hs
    obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem hs'
    have hcm : c < p.sd.m := by omega
    obtain ⟨hp', -, hlt⟩ := hsc c hcm
    have hget : p.sd.sc[c] = p.sd.scope c := by
      unfold SData.scope
      rw [List.getD_eq_getElem _ _ hc]
    rw [hget]
    refine ⟨hp'.imp fun h => ne_of_lt h, fun x hx => ?_⟩
    show x < p.sd.dom.length
    rw [hdl]
    exact hlt x hx

/-- **V2.** The coefficient of degree `e` is the number of assignments of the reduced shape of
capped cost `e`. -/
theorem vlBC_gfCoef (h : ℕ) (I : VInst) (hI : I.WellFormed) (p : VPrep)
    (hp : vPrepT (h, toVT I) = .inr p) (e : ℕ) :
    gfCoef vlEv (vlBC p) e =
      (Finset.univ.filter fun φ : (shapeOfSD p.sd).FullAssign =>
        ∑ c, costF (shapeOfSD p.sd) p.dom p.R c (fun x => φ x) = e).card := by
  have hV := VLGf_valid hI hp
  have hdl := hV.1
  have hscl := hV.2.1
  have hsc := hV.2.2.2.1
  have hdd := hV.2.2.2.2
  have hn : (vlBC p).n = p.sd.n := hdl
  have hm : (vlBC p).m = (shapeOfSD p.sd).m := hscl
  have hn1 : ∀ x : Fin (shapeOfSD p.sd).n, x.1 < (vlBC p).n := fun x => by
    have := x.2
    have h2 : (shapeOfSD p.sd).n = p.sd.n := rfl
    omega
  have hn2 : ∀ y : Fin (vlBC p).n, y.1 < (shapeOfSD p.sd).n := fun y => by
    have := y.2
    have h2 : (shapeOfSD p.sd).n = p.sd.n := rfl
    omega
  have hpos : ∀ x : Fin (shapeOfSD p.sd).n, 1 ≤ p.sd.d x.1 := fun x =>
    (hdd x.1 x.2).1 |> fun h2 => by omega
  have hp1 : ∀ y : Fin (vlBC p).n, 0 < (vlBC p).domAt y.1 := fun y => by
    have h2 := (hdd y.1 (by have := y.2; omega)).1
    show 0 < p.sd.d y.1
    omega
  have hys : ∀ (φ : (vlBC p).Asg) (c : Fin (shapeOfSD p.sd).m),
      ysOf (shapeOfSD p.sd) c (fun x => VLGf_fw p φ x) =
        (vlBC p).vals φ ((vlBC p).scope c.1) := by
    intro φ c
    rw [VLGf_ysOf p.sd c (fun x => VLGf_fw p φ x)]
    show _ = (p.sd.scope c.1).map (fun x => if h : x < (vlBC p).n then (φ ⟨x, h⟩).val else 0)
    rw [← VLGf_scopeList_val p.sd hV c, List.map_map]
    apply List.map_congr_left
    intro a _
    simp only [Function.comp]
    rw [dif_pos (hn1 a), VLGf_fw_val p φ a (hn1 a)]
  have hsum : ∀ φ : (vlBC p).Asg, bWt vlEv (vlBC p) φ =
      some (∑ k ∈ Finset.range (vlBC p).m,
        costQ p.dom p.R (k, (vlBC p).vals φ ((vlBC p).scope k))) := by
    intro φ
    unfold bWt
    have hc : ∀ k ∈ List.range (vlBC p).m,
        vlEv (vlBC p).dat k ((vlBC p).vals φ ((vlBC p).scope k)) =
          some (costQ p.dom p.R (k, (vlBC p).vals φ ((vlBC p).scope k))) :=
      fun k _ => VLGf_vlEv hI hp _ _
    rw [List.map_congr_left hc, VLGf_optSum_map_some, VLGf_range_sum]
  have hbW : ∀ φ : (vlBC p).Asg, bWt vlEv (vlBC p) φ =
      some (∑ c : Fin (shapeOfSD p.sd).m, costF (shapeOfSD p.sd) p.dom p.R c
        (fun x => VLGf_fw p φ x)) := by
    intro φ
    rw [hsum φ, hm, Finset.sum_range]
    congr 1
    apply Finset.sum_congr rfl
    intro c _
    simp only [costF]
    rw [hys φ c]
  have hright : ∀ ψ : (shapeOfSD p.sd).FullAssign,
      (fun x => VLGf_fw p (VLGf_bw p hp1 ψ) x) = ψ := by
    intro ψ
    funext x
    apply Fin.ext
    rw [VLGf_fw_val p _ x (hn1 x), VLGf_bw_val p hp1 ψ ⟨x.1, hn1 x⟩ x.2]
    show (ψ x).val % (vlBC p).domAt x.1 = (ψ x).val
    apply Nat.mod_eq_of_lt
    exact lt_of_lt_of_eq (ψ x).isLt (max_eq_right (hpos x))
  have hf : ∀ ψ : (shapeOfSD p.sd).FullAssign, ∀ c : Fin (shapeOfSD p.sd).m,
      costF (shapeOfSD p.sd) p.dom p.R c (fun x => VLGf_fw p (VLGf_bw p hp1 ψ) x) =
        costF (shapeOfSD p.sd) p.dom p.R c (fun x => ψ x) := by
    intro ψ c
    congr 1
    funext x
    exact congrFun (hright ψ) x.1
  unfold gfCoef
  apply Finset.card_nbij' (fun φ => fun x => VLGf_fw p φ x) (fun ψ => VLGf_bw p hp1 ψ)
  · intro φ hφ
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hφ ⊢
    exact Option.some.inj ((hbW φ).symm.trans hφ)
  · intro ψ hψ
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hψ ⊢
    rw [hbW, Finset.sum_congr rfl (fun c _ => hf ψ c)]
    exact congrArg some hψ
  · intro φ _
    funext y
    apply Fin.ext
    show (VLGf_bw p hp1 (fun x => VLGf_fw p φ x) y).val = (φ y).val
    rw [VLGf_bw_val p hp1 _ y (hn2 y), VLGf_fw_val p φ ⟨y.1, hn2 y⟩ y.2]
    exact Nat.mod_eq_of_lt (φ y).isLt
  · intro ψ _
    exact hright ψ

end RingCSP.SpaceLogW2
