module

public import RingCSP.Cont.PMDefs

@[expose] public section

namespace RingCSP.Cont.Pack

open RingCSP.Cont

/-- E08 (copied: `splitTabs_flatten` of `EExtract` is not in this unit's import chain). -/
private theorem splitTabs_flatten' (T : List (List ℕ)) (f : ℕ)
    (hf : (T.map fun t => t.length :: t).flatten.length ≤ f) :
    splitTabs f (T.map fun t => t.length :: t).flatten = T := by
  induction T generalizing f with
  | nil => cases f <;> simp [splitTabs]
  | cons t T ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons] at hf
    obtain ⟨g, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    simp only [List.map_cons, List.flatten_cons, List.cons_append, splitTabs]
    rw [List.take_left' rfl, List.drop_left' rfl]
    congr 1
    apply ih
    omega

private theorem binIdx_lt (vs : List ℕ) (hvs : ∀ v ∈ vs, v ≤ 1) :
    binIdx vs < 2 ^ vs.length := by
  induction vs with
  | nil => simp [binIdx]
  | cons v vs ih =>
    have h1 := ih (fun w hw => hvs w (List.mem_cons_of_mem _ hw))
    have h2 := hvs v (List.mem_cons_self)
    have hb : binIdx (v :: vs) = v + 2 * binIdx vs := rfl
    rw [hb, List.length_cons, pow_succ]
    omega

private theorem bitsOf_binIdx (vs : List ℕ) (hvs : ∀ v ∈ vs, v ≤ 1) :
    bitsOf vs.length (binIdx vs) = vs := by
  induction vs with
  | nil => simp [bitsOf]
  | cons v vs ih =>
    have hv : v ≤ 1 := hvs v (List.mem_cons_self)
    have ih' := ih (fun w hw => hvs w (List.mem_cons_of_mem _ hw))
    have hb : binIdx (v :: vs) = v + 2 * binIdx vs := rfl
    unfold bitsOf at ih' ⊢
    rw [hb, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    · simp only [pow_zero, Nat.div_one]
      omega
    · refine (List.map_congr_left ?_).trans ih'
      intro a _
      simp only [Function.comp_apply]
      rw [pow_succ', ← Nat.div_div_eq_div_mul, show (v + 2 * binIdx vs) / 2 = binIdx vs by omega]

private theorem kindTab_getD (κ : PKind) (vs : List ℕ) (hvs : ∀ v ∈ vs, v ≤ 1) :
    (kindTab κ vs.length).getD (binIdx vs) 0 = optCode (kindEv κ vs) := by
  have hlt := binIdx_lt vs hvs
  unfold kindTab
  rw [List.getD_eq_getElem _ _ (by simpa using hlt)]
  simp only [List.getElem_map, List.getElem_range]
  rw [bitsOf_binIdx vs hvs]

/-- The table evaluator on the tables of `toBCspU`. -/
private theorem tabEv_toBCspU (C : PCsp) (deg : List Unit) (k : ℕ) (c : List ℕ × PKind)
    (hk : C.cons[k]? = some c) (vs : List ℕ) (hl : vs.length = c.1.length)
    (hvs : ∀ v ∈ vs, v ≤ 1) :
    tabEv (toBCspU C deg).dat k vs = kindEv c.2 vs := by
  have hdat : (toBCspU C deg).dat = ((C.cons.map fun c => kindTab c.2 c.1.length).map
      fun t => t.length :: t).flatten := by
    simp [toBCspU, BCsp.dat, List.map_map, Function.comp_def]
  have hT : (splitTabs (toBCspU C deg).dat.length (toBCspU C deg).dat).getD k [] =
      kindTab c.2 c.1.length := by
    rw [hdat, splitTabs_flatten' _ _ le_rfl]
    simp [hk]
  unfold tabEv
  rw [hT, ← hl, kindTab_getD c.2 vs hvs]
  cases h : kindEv c.2 vs with
  | none => rfl
  | some a => rfl

private theorem toBCspU_n (C : PCsp) (deg : List Unit) : (toBCspU C deg).n = C.nv := by
  simp [toBCspU, BCsp.n, BCsp.dom]

private theorem optSum_cons (o : Option ℕ) (l : List (Option ℕ)) :
    optSum (o :: l) = Option.map₂ (· + ·) o (optSum l) := by
  cases o <;> cases h : optSum l <;> simp [optSum, h, Option.map₂]

private theorem optSum_range {α : Type} (L : List α) (g : ℕ → Option ℕ) (f : α → Option ℕ)
    (x0 : α) (hg : ∀ k < L.length, g k = f (L.getD k x0)) :
    optSum ((List.range L.length).map g) = L.foldr (fun c acc => Option.map₂ (· + ·) (f c) acc) (some 0) := by
  induction L generalizing g with
  | nil => simp [optSum]
  | cons c L ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, optSum_cons,
      List.foldr_cons, ih (g ∘ Nat.succ)]
    · congr 1
      have := hg 0 (by simp)
      simpa using this
    · intro k hk
      have := hg (k + 1) (by simp; omega)
      simpa using this

private theorem card_transport {n nv : ℕ} (hn : n = nv) (D : Fin n → ℕ) (hD : ∀ x, D x = 2)
    (P : ((x : Fin n) → Fin (D x)) → Prop) (Q : (Fin nv → Fin 2) → Prop)
    [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ φ, P φ ↔ Q (fun x => Fin.cast (hD (Fin.cast hn.symm x)) (φ (Fin.cast hn.symm x)))) :
    (Finset.univ.filter P).card = (Finset.univ.filter Q).card := by
  subst hn
  refine Finset.card_equiv (Equiv.piCongrRight fun x => finCongr (hD x)) ?_
  intro φ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hPQ]
  rfl

theorem gfCoef_toBCspU (C : PCsp) (deg : List Unit) (e : ℕ) :
    gfCoef tabEv (toBCspU C deg) e = pcCount C e := by
  have hn := toBCspU_n C deg
  have hD : ∀ x : Fin (toBCspU C deg).n, (toBCspU C deg).domAt x = 2 := by
    intro x
    have hx : (x : ℕ) < C.nv := by have := x.isLt; omega
    simp [toBCspU, BCsp.domAt, BCsp.dom, List.getD_eq_getElem?_getD, hx]
  have hm : (toBCspU C deg).m = C.cons.length := by simp [toBCspU, BCsp.m, BCsp.sc]
  have hψ : ∀ φ : (toBCspU C deg).Asg, ∀ x : ℕ,
      (if h : x < C.nv then ((Fin.cast (hD (Fin.cast hn.symm ⟨x, h⟩))
        (φ (Fin.cast hn.symm ⟨x, h⟩)) : Fin 2) : ℕ) else 0) ≤ 1 := by
    intro φ x
    split_ifs
    · have := (Fin.cast (hD (Fin.cast hn.symm ⟨x, ‹x < C.nv›⟩)) (φ (Fin.cast hn.symm ⟨x, ‹x < C.nv›⟩))).isLt
      omega
    · exact Nat.zero_le _
  unfold gfCoef pcCount
  refine card_transport hn _ hD (fun φ => bWt tabEv (toBCspU C deg) φ = some e)
    (fun f => PCsp.val C (fun x => if h : x < C.nv then ((f ⟨x, h⟩ : Fin 2) : ℕ) else 0) = some e) ?_
  intro φ
  have key : bWt tabEv (toBCspU C deg) φ = PCsp.val C (fun x => if h : x < C.nv then
      ((Fin.cast (hD (Fin.cast hn.symm ⟨x, h⟩)) (φ (Fin.cast hn.symm ⟨x, h⟩)) : Fin 2) : ℕ)
      else 0) := by
    unfold bWt PCsp.val
    rw [hm]
    refine optSum_range C.cons _ (fun c => kindEv c.2 (c.1.map fun x => if h : x < C.nv then
      ((Fin.cast (hD (Fin.cast hn.symm ⟨x, h⟩)) (φ (Fin.cast hn.symm ⟨x, h⟩)) : Fin 2) : ℕ)
      else 0)) ([], .first) ?_
    intro k hk
    have hc : C.cons[k]? = some (C.cons.getD k ([], .first)) := by
      simp [List.getD_eq_getElem?_getD, hk]
    have hsc : (toBCspU C deg).scope k = (C.cons.getD k ([], .first)).1 := by
      show (C.cons.map Prod.fst).getD k [] = _
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, hc]
      rfl
    rw [hsc]
    have hv : (toBCspU C deg).vals φ (C.cons.getD k ([], .first)).1 =
        (C.cons.getD k ([], .first)).1.map fun x => if h : x < C.nv then
          ((Fin.cast (hD (Fin.cast hn.symm ⟨x, h⟩)) (φ (Fin.cast hn.symm ⟨x, h⟩)) : Fin 2) : ℕ)
          else 0 := by
      unfold BCsp.vals
      apply List.map_congr_left
      intro x _
      dsimp only
      by_cases h : x < C.nv
      · have h' : x < (toBCspU C deg).n := by omega
        rw [dif_pos h, dif_pos h']
        simp
      · have h' : ¬ x < (toBCspU C deg).n := by omega
        rw [dif_neg h, dif_neg h']
    rw [hv]
    exact tabEv_toBCspU C deg k _ hc _ (by simp) (by
      intro v hv
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hv
      exact hψ φ x)
  dsimp only
  rw [key]

theorem gfCoef_toBCsp (C : PCsp) (D e : ℕ) : gfCoef tabEv (toBCsp C D) e = pcCount C e :=
  gfCoef_toBCspU C _ e

theorem gf_toBCspU_getD (C : PCsp) (deg : List Unit) (e : ℕ) (he : e ≤ deg.length) :
    (gf tabEv (toBCspU C deg)).getD e 0 = pcCount C e := by
  show ((List.range (deg.length + 1)).map (gfCoef tabEv (toBCspU C deg))).getD e 0 = _
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega : e < deg.length + 1)]
  simp [gfCoef_toBCspU]

theorem toBCspU_WF (C : PCsp) (deg : List Unit)
    (hC : ∀ c ∈ C.cons, c.1.Nodup ∧ ∀ x ∈ c.1, x < C.nv) : (toBCspU C deg).WF := by
  refine ⟨fun d hd => ?_, fun s hs => ?_⟩
  · have hd' : d ∈ List.replicate C.nv 2 := hd
    have := (List.mem_replicate.mp hd').2
    omega
  · have hs' : s ∈ C.cons.map Prod.fst := hs
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hs'
    obtain ⟨h1, h2⟩ := hC c hc
    refine ⟨h1, fun x hx => ?_⟩
    rw [toBCspU_n]
    exact h2 x hx

end RingCSP.Cont.Pack
