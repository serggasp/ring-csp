module

public import RingCSP.Cont.TSound
public import RingCSP.Cont.TComplete

@[expose] public section

namespace RingCSP.Cont

open Finset RingCSPSpecCont

namespace TGen

theorem fold_aux {α : Type} (p : List ℕ → α × List ℕ) (enc : α → List ℕ)
    (hp : ∀ a r', p (enc a ++ r') = (a, r')) (L : List α) (acc : List α) (rest : List ℕ) :
    (List.replicate L.length ()).foldl
      (fun (st : List α × List ℕ) (_ : Unit) => (st.1 ++ [(p st.2).1], (p st.2).2))
      (acc, (L.map enc).flatten ++ rest) = (acc ++ L, rest) := by
  induction L generalizing acc with
  | nil => simp
  | cons c L ih =>
    rw [List.length_cons, List.replicate_succ, List.foldl_cons]
    simp only [List.map_cons, List.flatten_cons, List.append_assoc]
    rw [hp, ih]
    simp

theorem loop_aux {α : Type} (p : List ℕ → α × List ℕ) (enc : α → List ℕ)
    (hp : ∀ a r', p (enc a ++ r') = (a, r')) (hne : ∀ a, (enc a) ≠ []) (L : List α)
    (rest : List ℕ) : loopIO p L.length ((L.map enc).flatten ++ rest) = (L, rest) := by
  have hlen : L.length ≤ ((L.map enc).flatten ++ rest).length := by
    have : L.length ≤ ((L.map enc).flatten).length := by
      induction L with
      | nil => simp
      | cons c L ih =>
        simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons]
        have := List.length_pos_of_ne_nil (hne c)
        have ih' := ih
        omega
    simp only [List.length_append]; omega
  unfold loopIO
  rw [Nat.min_eq_left hlen, fold_aux p enc hp]
  simp

theorem digRest (G : Digraph) (rest : List ℕ) :
    parseDigRest (G.nats ++ rest) = ((G.n, G.W, G.arcs), rest) := by
  have h := loop_aux parseArc (fun a => [a.1, a.2.1, a.2.2]) (fun a r => by simp [parseArc])
    (fun _ => by simp) G.arcs rest
  simp only [parseDigRest, Digraph.nats, List.cons_append, List.nil_append,
    List.headD_cons, List.drop_succ_cons, List.drop_zero]
  rw [h]

theorem optSum_map {α : Type} (L : List α) (f : α → Option ℕ) (a : ℕ) :
    optSum (L.map f) = some a ↔ (∀ x ∈ L, (f x).isSome) ∧ (L.map fun x => (f x).getD 0).sum = a := by
  induction L generalizing a with
  | nil => simp [optSum]
  | cons x L ih =>
    rw [List.map_cons]
    show (match f x, optSum (L.map f) with
      | some a, some s => some (a + s)
      | _, _ => none) = some a ↔ _
    cases hfx : f x with
    | none => simp [hfx]
    | some v =>
      cases hs : optSum (L.map f) with
      | none =>
        simp only [List.mem_cons, forall_eq_or_imp, hfx, Option.isSome_some, true_and,
          reduceCtorEq, false_iff, not_and]
        intro h
        have := (ih _).2 ⟨h, rfl⟩
        rw [hs] at this; cases this
      | some t =>
        have ht := (ih t).1 hs
        simp only [Option.some.injEq, List.mem_cons, forall_eq_or_imp, hfx, Option.isSome_some,
          true_and, List.map_cons, List.sum_cons, Option.getD_some]
        constructor
        · rintro rfl; exact ⟨ht.1, by rw [ht.2]⟩
        · rintro ⟨_, h2⟩; rw [← h2, ht.2]

theorem bool_aux (b : Bool) : decide (b.toNat = 1) = b := by cases b <;> rfl

theorem fin2_aux (v : ℕ) (h : v < 2) : (decide (v = 1)).toNat = v := by
  rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> rfl

theorem listSum_range (z : ℕ) (f : ℕ → ℕ) : ((List.range z).map f).sum = ∑ i ∈ range z, f i := by
  induction z with
  | zero => simp
  | succ z ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

theorem allLists_nodup (k B : ℕ) : (allLists k B).Nodup := by
  induction k with
  | zero => simp [allLists]
  | succ k ih =>
    unfold allLists
    rw [List.nodup_flatMap]
    refine ⟨fun a _ => ih.map (fun x y h => List.cons_injective h), ?_⟩
    refine List.Pairwise.imp_of_mem ?_ (List.nodup_range)
    intro a b _ _ hab
    refine List.disjoint_left.2 fun c hc hc' => ?_
    simp only [List.mem_map] at hc hc'
    obtain ⟨x, _, rfl⟩ := hc
    obtain ⟨y, _, h⟩ := hc'
    exact hab (List.cons_eq_cons.1 h).1.symm

theorem bitsFn_le (N : ℕ) (ψ : Fin N → Bool) (x : ℕ) : bitsFn N ψ x ≤ 1 := by
  unfold bitsFn; split_ifs
  · exact Bool.toNat_le _
  · omega

end TGen

open TGen in
theorem gfCoef_tBCsp (G : Digraph) (r : List ℕ) (a : ℕ) :
    gfCoef tEvE (tBCsp G r) a = tCount G r a := by
  have hn : (tBCsp G r).n = tNv G r := by simp [tBCsp, BCsp.n, BCsp.dom]
  have hdom : ∀ x : Fin (tBCsp G r).n, (tBCsp G r).domAt x = 2 := by
    intro x
    have : (x : ℕ) < tNv G r := hn ▸ x.2
    simp [tBCsp, BCsp.domAt, BCsp.dom, this]
  have hdat : ∀ k vals, tEvE (tBCsp G r).dat k vals = tEv G r k vals := by
    intro k vals
    simp only [tEvE, BCsp.dat, tBCsp, digRest]; rfl
  -- the two maps
  let e : (tBCsp G r).Asg → (Fin (tNv G r) → Bool) := fun φ x =>
    decide ((φ (Fin.cast hn.symm x)).val = 1)
  let d : (Fin (tNv G r) → Bool) → (tBCsp G r).Asg := fun ψ x =>
    ⟨(ψ (Fin.cast hn x)).toNat, by rw [hdom x]; cases ψ (Fin.cast hn x) <;> simp⟩
  have hvals : ∀ φ : (tBCsp G r).Asg, ∀ s, (tBCsp G r).vals φ s = s.map (bitsFn (tNv G r) (e φ)) := by
    intro φ s
    unfold BCsp.vals
    refine List.map_congr_left fun x _ => ?_
    unfold bitsFn
    by_cases hx : x < tNv G r
    · have hx' : x < (tBCsp G r).n := hn ▸ hx
      rw [dif_pos hx', dif_pos hx]
      have h2 : (φ ⟨x, hx'⟩).val < 2 := lt_of_lt_of_eq (φ _).2 (hdom _)
      simp only [e, Fin.cast_mk]
      exact (fin2_aux _ h2).symm
    · rw [dif_neg (by omega), dif_neg hx]
  have hm : (tBCsp G r).m = tZ G.n := by simp [tBCsp, BCsp.m, BCsp.sc]
  have hsc : ∀ k < tZ G.n, (tBCsp G r).scope k = tScope G r k := by
    intro k hk; simp [tBCsp, BCsp.scope, BCsp.sc, hk]
  have hkey : ∀ φ : (tBCsp G r).Asg, bWt tEvE (tBCsp G r) φ = some a ↔
      tSat G r (bitsFn (tNv G r) (e φ)) a := by
    intro φ
    unfold bWt
    rw [hm]
    have : ((List.range (tZ G.n)).map fun k => tEvE (tBCsp G r).dat k
        ((tBCsp G r).vals φ ((tBCsp G r).scope k))) =
        (List.range (tZ G.n)).map fun k => cval G r (bitsFn (tNv G r) (e φ)) k := by
      refine List.map_congr_left fun k hk => ?_
      rw [hdat, hsc k (List.mem_range.1 hk), hvals, tEv_scope]
    rw [this, optSum_map, listSum_range]
    unfold tSat
    simp only [List.mem_range]
  unfold gfCoef tCount
  refine Finset.card_bij' (fun φ _ => e φ) (fun ψ _ => d ψ) ?_ ?_ ?_ ?_
  · intro φ hφ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hφ ⊢
    exact (hkey φ).1 hφ
  · intro ψ hψ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hψ ⊢
    rw [hkey]
    have : e (d ψ) = ψ := by
      funext x
      simp only [e, d, Fin.cast_cast, Fin.cast_eq_self]
      exact bool_aux _
    rw [this]; exact hψ
  · intro φ _
    funext x
    apply Fin.ext
    have h2 : (φ x).val < 2 := lt_of_lt_of_eq (φ _).2 (hdom _)
    simp only [e, d, Fin.cast_cast, Fin.cast_eq_self]
    exact fin2_aux _ h2
  · intro ψ _
    funext x
    simp only [e, d, Fin.cast_cast, Fin.cast_eq_self]
    exact bool_aux _

open TGen in
theorem sum_tCount (G : Digraph) (hwf : G.WellFormed) (hp : padN G.n = G.n) (a : ℕ) :
    ((tGuesses G).map fun r => tCount G r a).sum = G.hamCount a := by
  classical
  have hnd : (tGuesses G).Nodup := (allLists_nodup _ _).filter _
  rw [← List.sum_toFinset _ hnd]
  unfold tCount Digraph.hamCount
  rw [← Finset.card_sigma]
  have hmem : ∀ p : (r : List ℕ) × (Fin (tNv G r) → Bool),
      p ∈ (tGuesses G).toFinset.sigma (fun r => Finset.univ.filter fun φ : Fin (tNv G r) → Bool =>
        tSat G r (bitsFn (tNv G r) φ) a) ↔
        p.1 ∈ tGuesses G ∧ tSat G p.1 (bitsFn (tNv G p.1) p.2) a := by
    intro p
    simp [Finset.mem_sigma]
  refine Finset.card_bij (fun p hpm => Classical.choose (tour_complete G hwf hp p.1
    ((hmem p).1 hpm).1 (bitsFn _ p.2) (bitsFn_le _ _) a ((hmem p).1 hpm).2)) ?_ ?_ ?_
  · intro p hpm
    have := Classical.choose_spec (tour_complete G hwf hp p.1
      ((hmem p).1 hpm).1 (bitsFn _ p.2) (bitsFn_le _ _) a ((hmem p).1 hpm).2)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨this.1, this.2.1⟩
  · intro p1 hp1 p2 hp2 heq
    have s1 := Classical.choose_spec (tour_complete G hwf hp p1.1
      ((hmem p1).1 hp1).1 (bitsFn _ p1.2) (bitsFn_le _ _) a ((hmem p1).1 hp1).2)
    have s2 := Classical.choose_spec (tour_complete G hwf hp p2.1
      ((hmem p2).1 hp2).1 (bitsFn _ p2.2) (bitsFn_le _ _) a ((hmem p2).1 hp2).2)
    rw [heq] at s1
    obtain ⟨r1, ψ1⟩ := p1
    obtain ⟨r2, ψ2⟩ := p2
    simp only at s1 s2
    have hr : r1 = r2 := s1.2.2.1.symm.trans s2.2.2.1
    subst hr
    have hdet := bSet_determines G r1 (bitsFn _ ψ1) (bitsFn _ ψ2) (bitsFn_le _ _) (bitsFn_le _ _)
      (fun b hb => by rw [s1.2.2.2 b hb, s2.2.2.2 b hb]; exact ⟨rfl, rfl⟩)
    have : ψ1 = ψ2 := by
      funext x
      have := hdet x x.2
      simp only [bitsFn, dif_pos x.2] at this
      rw [← bool_aux (ψ1 x), ← bool_aux (ψ2 x), this]
    subst this
    rfl
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    obtain ⟨hr, φ, hφ1, hφ0, hsat, hbs⟩ := tour_sound G hwf hp s hs.1
    let ψ : Fin (tNv G (tourGuess G s)) → Bool := fun x => decide (φ x = 1)
    have hψ : bitsFn _ ψ = φ := by
      funext x
      unfold bitsFn
      split_ifs with hx
      · exact fin2_aux _ (Nat.lt_succ_of_le (hφ1 _))
      · exact (hφ0 x (by omega)).symm
    have hm : (⟨tourGuess G s, ψ⟩ : (r : List ℕ) × (Fin (tNv G r) → Bool)) ∈
        (tGuesses G).toFinset.sigma (fun r => Finset.univ.filter fun φ : Fin (tNv G r) → Bool =>
          tSat G r (bitsFn (tNv G r) φ) a) := by
      rw [hmem]
      refine ⟨hr, ?_⟩
      simp only
      rw [hψ, ← hs.2]; exact hsat
    refine ⟨_, hm, ?_⟩
    have s1 := Classical.choose_spec (tour_complete G hwf hp _
      ((hmem _).1 hm).1 (bitsFn _ ψ) (bitsFn_le _ _) a ((hmem _).1 hm).2)
    refine tourZ_inj G hwf hp _ s s1.1 hs.1 fun b hb => ?_
    have h1 := s1.2.2.2 b hb
    have h2 := (congrArg (fun f => bSet G (tourGuess G s) f b) hψ.symm).trans h1
    rw [hbs b hb] at h2
    exact (Option.some.inj h2).symm

end RingCSP.Cont
