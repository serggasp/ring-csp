module

public import RingCSP.Cont.SCMDefs
public import RingCSP.Cont.SCWidth
public import RingCSP.Cont.IODecode

@[expose] public section

namespace RingCSP.Cont.SC

open Finset RingCSPSpec RingCSPSpecUniform RingCSPSpecCont RingCSP.Cont RingCSP.Unif Groundwork

private lemma scB_n (J : SCInst) (pad : List Unit) (r : List ℕ) :
    (scB J pad r).n = (scCsp J r).nv := by
  simp [scB, BCsp.n, BCsp.dom]

private lemma scB_dom (J : SCInst) (pad : List Unit) (r : List ℕ) :
    (scB J pad r).dom = List.replicate (scCsp J r).nv 2 := rfl

theorem scB_wf (J : SCInst) (pad : List Unit) (r : List ℕ) : (scB J pad r).WF := by
  refine ⟨?_, ?_⟩
  · intro d hd
    rw [scB_dom] at hd
    obtain ⟨_, rfl⟩ := List.mem_replicate.1 hd
    norm_num
  · intro s hs
    have hs' : s ∈ (scCsp J r).scopes := hs
    obtain ⟨h1, h2⟩ := scCsp_scopes_nodup J r s hs'
    refine ⟨h1, fun x hx => ?_⟩
    rw [scB_n]
    exact h2 x hx

private lemma scEv_scDat (J : SCInst) (r : List ℕ) (k : ℕ) (vs : List ℕ)
    (hn : J.n ≤ (J.sets.map List.length).sum) :
    scEv (scDat J r) k vs = (scCsp J r).ev k vs := by
  simp [scEv, scDat, List.drop_left', List.take_left', toSC_parseSC, hn]

private lemma foldl_add_none (l : List (Option ℕ)) :
    l.foldl (fun acc o => match acc, o with | some a, some b => some (a + b) | _, _ => none) none
      = none := by
  induction l with
  | nil => rfl
  | cons o l ih => simpa using ih

private lemma foldl_add_eq_optSum (l : List (Option ℕ)) : ∀ a : ℕ,
    l.foldl (fun acc o => match acc, o with | some a, some b => some (a + b) | _, _ => none)
      (some a) = match optSum l with | some s => some (a + s) | none => none := by
  induction l with
  | nil => intro a; simp [optSum]
  | cons o l ih =>
    intro a
    cases o with
    | none => simp [optSum, foldl_add_none]
    | some b =>
      simp only [List.foldl_cons]
      rw [ih (a + b)]
      cases h : optSum l <;> simp [optSum, h, Nat.add_assoc]

private lemma scB_dom_two (J : SCInst) (pad : List Unit) (r : List ℕ) (x : Fin (scB J pad r).n) :
    (scB J pad r).domAt x = 2 := by
  have hx : (x : ℕ) < (scCsp J r).nv := lt_of_lt_of_eq x.isLt (scB_n J pad r)
  simp [BCsp.domAt, scB_dom, hx]

private def scAsgBool (J : SCInst) (pad : List Unit) (r : List ℕ)
    (φ : (scB J pad r).Asg) : Fin (scCsp J r).nv → Bool :=
  fun x => decide ((φ (Fin.cast (scB_n J pad r).symm x)).val = 1)

private lemma vals_eq (J : SCInst) (pad : List Unit) (r : List ℕ) (φ : (scB J pad r).Asg)
    (s : List ℕ) :
    (scB J pad r).vals φ s = s.map (fun x => if h : x < (scCsp J r).nv then
      (scAsgBool J pad r φ ⟨x, h⟩).toNat else 0) := by
  unfold BCsp.vals
  apply List.map_congr_left
  intro x _
  by_cases hx : x < (scCsp J r).nv
  · have hxb : x < (scB J pad r).n := lt_of_lt_of_eq hx (scB_n J pad r).symm
    rw [dite_eq_left hxb, dite_eq_left hx]
    have hb2 : (φ ⟨x, hxb⟩).val < 2 :=
      lt_of_lt_of_eq (φ ⟨x, hxb⟩).isLt (scB_dom_two J pad r ⟨x, hxb⟩)
    have hfin : (φ (Fin.cast (scB_n J pad r).symm ⟨x, hx⟩)).val = (φ ⟨x, hxb⟩).val := rfl
    simp only [scAsgBool, hfin]
    rcases (by omega : (φ ⟨x, hxb⟩).val = 0 ∨ (φ ⟨x, hxb⟩).val = 1) with h | h <;> simp [h]
  · have hxb : ¬ x < (scB J pad r).n := fun h => hx (lt_of_lt_of_eq h (scB_n J pad r))
    rw [dif_neg hxb, dif_neg hx]

private lemma valueOf_list (l : List ℕ) (g : ℕ → Option ℕ) :
    l.foldl (fun acc j => match acc, g j with | some a, some b => some (a + b) | _, _ => none)
      (some 0) = optSum (l.map g) := by
  have h := foldl_add_eq_optSum (l.map g) 0
  rw [List.foldl_map] at h
  rw [h]
  cases optSum (l.map g) <;> simp

private lemma bWt_eq (J : SCInst) (pad : List Unit) (r : List ℕ)
    (hn : J.n ≤ (J.sets.map List.length).sum) (φ : (scB J pad r).Asg) :
    bWt scEv (scB J pad r) φ = (scCsp J r).valueOf (scAsgBool J pad r φ) := by
  have hel : ∀ k, scEv (scB J pad r).dat k ((scB J pad r).vals φ ((scB J pad r).scope k)) =
      (scCsp J r).ev k (((scCsp J r).scopes.getD k []).map (fun x => if h : x < (scCsp J r).nv then
        (scAsgBool J pad r φ ⟨x, h⟩).toNat else 0)) := by
    intro k
    rw [vals_eq]
    exact scEv_scDat J r k _ hn
  unfold bWt SCCsp.valueOf
  simp only [hel]
  exact (valueOf_list (List.range (scCsp J r).scopes.length) _).symm

private lemma scAsgBool_inv (J : SCInst) (pad : List Unit) (r : List ℕ)
    (g : Fin (scCsp J r).nv → Bool) :
    scAsgBool J pad r (fun x : Fin (scB J pad r).n => (⟨if g (Fin.cast (scB_n J pad r) x) then 1 else 0,
      by rw [scB_dom_two J pad r x]; split_ifs <;> norm_num⟩ : Fin ((scB J pad r).domAt x))) = g := by
  funext x
  simp only [scAsgBool]
  by_cases hgx : g x = true <;> simp [hgx]

theorem gf_scB (J : SCInst) (pad : List Unit) (r : List ℕ) (hpad : J.n * J.W ≤ pad.length)
    (hn : J.n ≤ (J.sets.map List.length).sum) :
    gf scEv (scB J pad r) = (List.range (J.n * J.W + 1)).map (scCsp J r).coeff := by
  unfold gf
  have hD : (scB J pad r).D = J.n * J.W := by
    show (pad.take (J.n * J.W)).length = J.n * J.W
    rw [List.length_take]
    omega
  rw [hD]
  apply List.map_congr_left
  intro e _
  unfold gfCoef SCCsp.coeff
  apply Finset.card_nbij' (fun φ => scAsgBool J pad r φ)
    (fun g => (fun x : Fin (scB J pad r).n => (⟨if g (Fin.cast (scB_n J pad r) x) then 1 else 0,
      by rw [scB_dom_two J pad r x]; split_ifs <;> norm_num⟩ : Fin ((scB J pad r).domAt x))))
  · intro φ hφ
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hφ ⊢
    rw [← bWt_eq J pad r hn]
    exact hφ
  · intro g hg
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    rw [bWt_eq J pad r hn, scAsgBool_inv]
    exact hg
  · intro φ _
    funext x
    apply Fin.ext
    have hb : (φ x).val < 2 := lt_of_lt_of_eq (φ x).isLt (scB_dom_two J pad r x)
    show (if decide ((φ x).val = 1) = true then 1 else 0) = (φ x).val
    rcases (by omega : (φ x).val = 0 ∨ (φ x).val = 1) with h | h <;> simp [h]
  · intro g _
    exact scAsgBool_inv J pad r g

end RingCSP.Cont.SC
