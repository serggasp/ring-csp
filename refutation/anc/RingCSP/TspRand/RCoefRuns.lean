module

public import RingCSP.TspRand.RMDefs
public import RingCSP.TspRand.RLoop
public import RingCSP.TspRand.RFormat
public import RingCSP.WFree.PtRuns
public import RingCSP.WFree.PtSel
public import RingCSP.WFree.WCount

@[expose] public section

namespace RingCSP.TspRand

open Finset Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecCont RingCSP.Cont RingCSP.ContSp RingCSP.Cont.TM RingCSP.WFree

private theorem RCoefRuns_orbit_map {τ τ' : Type} {nxt : τ → Option τ} {nxt' : τ' → Option τ'}
    (g : τ → τ') (hg : ∀ x, nxt' (g x) = (nxt x).map g) {o : Option τ} {L : List τ}
    (h : Stepped.Orbit nxt o L) : Stepped.Orbit nxt' (o.map g) (L.map g) := by
  induction h with
  | nil => exact Stepped.Orbit.nil
  | @cons x xs _ ih => exact Stepped.Orbit.cons (by rw [hg]; exact ih)

private theorem RCoefRuns_allLists_length (B : ℕ) : ∀ k, (allLists k B).length = (B + 1) ^ k
  | 0 => rfl
  | k + 1 => by
    simp only [allLists, List.length_flatMap, List.length_map, RCoefRuns_allLists_length B k,
      List.map_const', List.length_range, List.sum_replicate, smul_eq_mul, pow_succ]
    ring

private theorem RCoefRuns_mem_allLists (B : ℕ) : ∀ k (l : List ℕ), l ∈ allLists k B →
    l.length = k ∧ ∀ x ∈ l, x ≤ B
  | 0, l, h => by simp [allLists] at h; subst h; simp
  | k + 1, l, h => by
    simp only [allLists, List.mem_flatMap, List.mem_range, List.mem_map] at h
    obtain ⟨a, ha, l', hl', rfl⟩ := h
    obtain ⟨h1, h2⟩ := RCoefRuns_mem_allLists B k l' hl'
    refine ⟨by simp [h1], fun x hx => ?_⟩
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · omega
    · exact h2 x hx

private theorem RCoefRuns_tZ_le (n : ℕ) : tZ n ≤ n := by
  unfold tZ
  cases h : (List.range (n + 1)).find? (fun z => decide (n ≤ z ^ 3)) with
  | none => simp
  | some z =>
    have := List.mem_of_find?_eq_some h
    simp at this ⊢; omega

private theorem RCoefRuns_tZ_pos (n : ℕ) (hn : 1 ≤ n) : 1 ≤ tZ n := by
  unfold tZ
  cases h : (List.range (n + 1)).find? (fun z => decide (n ≤ z ^ 3)) with
  | none => simpa using hn
  | some z =>
    have := List.find?_some h
    simp only [decide_eq_true_eq] at this
    simp only [Option.getD_some]
    rcases Nat.eq_zero_or_pos z with rfl | hz
    · simp at this; omega
    · exact hz

private theorem RCoefRuns_scope_lt (P : Digraph) (r : List ℕ) (h x : ℕ) (hx : x ∈ rScope P r h) :
    x < rNv P r := by
  simp only [rScope, rScBlocks, List.mem_flatMap, List.mem_filter, List.mem_map,
    List.mem_range] at hx
  obtain ⟨b, ⟨hb, _⟩, i, hi, rfl⟩ := hx
  have := rOff_add_le P r b hb
  omega

private theorem RCoefRuns_scope_nodup (P : Digraph) (r : List ℕ) (h : ℕ) :
    (rScope P r h).Nodup := by
  unfold rScope
  rw [List.nodup_flatMap]
  refine ⟨fun b _ => ?_, ?_⟩
  · refine (List.nodup_range).map ?_
    intro i j hij; simpa using hij
  · have hnd : (rScBlocks P h).Nodup := (rBList_nodup _).filter _
    refine (List.Nodup.pairwise_of_forall_ne hnd fun b hb b' hb' hne => ?_)
    simp only [rScBlocks, List.mem_filter] at hb hb'
    rw [Function.onFun, List.disjoint_left]
    intro x hx hx'
    simp only [List.mem_map, List.mem_range] at hx hx'
    obtain ⟨i, hi, rfl⟩ := hx
    obtain ⟨i', hi', he⟩ := hx'
    exact rOff_disj P r b b' hb.1 hb'.1 hne i i' hi hi' he.symm

private theorem RCoefRuns_wf (P : Digraph) (r : List ℕ) : (rBCsp P r).WF := by
  refine ⟨fun d hd => ?_, fun s hs => ?_⟩
  · have := List.eq_of_mem_replicate hd
    rw [this]; omega
  · obtain ⟨h, _, rfl⟩ := List.mem_map.1 hs
    refine ⟨RCoefRuns_scope_nodup P r h, fun x hx => ?_⟩
    show x < (List.replicate (rNv P r) 2).length
    rw [List.length_replicate]
    exact RCoefRuns_scope_lt P r h x hx

private theorem RCoefRuns_wfD (P : Digraph) (r : List ℕ) : (rBCspD P r).WF :=
  RCoefRuns_wf P r

private theorem RCoefRuns_dom_len (P : Digraph) (p q : ℕ) :
    (rDom P p q).length ≤ 2 * P.arcs.length := by
  unfold rDom
  rw [List.length_flatMap]
  simp only [List.length_cons, List.length_nil]
  rw [List.map_const', List.sum_replicate, smul_eq_mul]
  have := List.length_filter_le (fun i => decide ((arcAt P i).1 % tZ P.n = p ∧
    (arcAt P i).2 % tZ P.n = q)) (List.range P.arcs.length)
  simp only [List.length_range] at this
  omega

private theorem RCoefRuns_rNv_le (P : Digraph) (r : List ℕ) :
    rNv P r ≤ tZ P.n * tZ P.n * (2 * P.arcs.length) := by
  unfold rNv
  have h := List.sum_le_length_nsmul ((rBList (tZ P.n)).map (rBits P r)) (2 * P.arcs.length)
    (fun x hx => by
      obtain ⟨b, _, rfl⟩ := List.mem_map.1 hx
      unfold rBits blkBits
      refine Nat.clog_le_of_le_pow ((Nat.choose_le_two_pow _ _).trans ?_)
      exact Nat.pow_le_pow_right (by omega) (RCoefRuns_dom_len P b.1 b.2))
  rw [List.length_map, rBList_length, smul_eq_mul] at h
  exact h

private theorem RCoefRuns_size_nat_le (k : ℕ) : size k ≤ k + 1 := by
  rw [size_nat]; have := Nat.size_le.2 (Nat.lt_two_pow_self (n := k)); omega

private theorem RCoefRuns_size_list_le {α : Type} [HasSize α] (l : List α) (K : ℕ)
    (h : ∀ x ∈ l, size x ≤ K) : size l ≤ l.length * (K + 1) + 1 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have h1 := h x List.mem_cons_self
    have h2 := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [size_list, List.map_cons, List.sum_cons, List.length_cons] at h2 ⊢
    nlinarith

private theorem RCoefRuns_size_natlist_le (l : List ℕ) (K : ℕ) (h : ∀ x ∈ l, x ≤ K) :
    size l ≤ l.length * (K + 2) + 1 :=
  RCoefRuns_size_list_le l (K + 1) fun x hx =>
    (RCoefRuns_size_nat_le x).trans (by have := h x hx; omega)

private theorem RCoefRuns_pow_add_le (a b E : ℕ) (hE : 1 ≤ E) : a ^ E + b ^ E ≤ (a + b) ^ E := by
  obtain ⟨E, rfl⟩ : ∃ E', E = E' + 1 := ⟨E - 1, by omega⟩
  rw [pow_succ, pow_succ, pow_succ, mul_add]
  have h1 : a ^ E ≤ (a + b) ^ E := Nat.pow_le_pow_left (by omega) _
  have h2 : b ^ E ≤ (a + b) ^ E := Nat.pow_le_pow_left (by omega) _
  have := Nat.mul_le_mul h1 (le_refl a)
  have := Nat.mul_le_mul h2 (le_refl b)
  nlinarith

private theorem RCoefRuns_sum_pow_le (l : List ℕ) (E : ℕ) (hE : 1 ≤ E) :
    (l.map (· ^ E)).sum ≤ l.sum ^ E := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (Nat.add_le_add_left ih _).trans (RCoefRuns_pow_add_le _ _ _ hE)

private theorem RCoefRuns_length_le_size {α : Type} [HasSize α] (l : List α) :
    l.length ≤ size l := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [size_list, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢; omega

private theorem RCoefRuns_size_mono {x y : ℕ} (h : x ≤ y) : size x ≤ size y := by
  simp only [size_nat]; have := Nat.size_le_size h; omega

private theorem RCoefRuns_size_mul (a b : ℕ) : size (a * b) ≤ size a + size b := by
  simp only [size_nat]
  have ha := Nat.lt_size_self a
  have hb := Nat.lt_size_self b
  have : a * b < 2 ^ (a.size + b.size) := by
    rw [pow_add]; exact Nat.mul_lt_mul'' ha hb
  have := Nat.size_le.2 this
  omega

private theorem RCoefRuns_foldl_add {β : Type} (f : β → ℕ) (l : List β) : ∀ init : ℕ,
    l.foldl (fun c x => c + f x) init = init + (l.map f).sum := by
  induction l with
  | nil => intro init; simp
  | cons x l ih =>
    intro init; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; ring

private theorem RCoefRuns_sum_prefix_le {β : Type} (f : β → ℕ) {l xs : List β} (h : l <+: xs) :
    (l.map f).sum ≤ (xs.map f).sum := by
  obtain ⟨l', rfl⟩ := h
  simp

private theorem RCoefRuns_engLam_pos (c : ℝ) (ev : List ℕ → ℕ → List ℕ → Option ℕ) (b : BCsp) :
    1 ≤ engLam c ev b := by
  unfold engLam
  split
  · exact le_rfl
  · exact Nat.ceil_pos.2 (by unfold RingCSP.Unif.TsqU; positivity)

private theorem RCoefRuns_sum_ite (l : List (List ℕ)) (q : List ℕ → Prop) [DecidablePred q]
    (g : List ℕ → ℕ) :
    (l.map fun r => if q r then g r else 0).sum = ((l.filter fun r => decide (q r)).map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => by_cases hq : q a <;> simp [hq, ih]

private theorem RCoefRuns_size_rBCsp (Q : Digraph) (r : List ℕ) (T : ℕ) (hn : Q.n ≤ T)
    (harcs : Q.arcs.length ≤ T) (hx : ∀ x ∈ Q.nats ++ r, size x ≤ T) (hrl : r.length ≤ T ^ 3)
    (hT : rNv Q r ≤ T) (h1 : 2 ≤ T) : size (rBCsp Q r) + 1 ≤ 40 * T ^ 4 := by
  have hdat : size (Q.nats ++ r) ≤ (3 + 3 * T + T ^ 3) * (T + 1) + 1 := by
    refine (RCoefRuns_size_list_le _ T hx).trans ?_
    have : (Q.nats ++ r).length = 3 + 3 * Q.arcs.length + r.length := by
      simp [Digraph.nats, List.length_flatten, List.map_map, Function.comp_def]; omega
    rw [this]
    gcongr
  have hdom : size (List.replicate (rNv Q r) 2) ≤ T * (T + 2) + 1 := by
    refine (RCoefRuns_size_natlist_le _ T
      (fun x hx => by rw [List.eq_of_mem_replicate hx]; omega)).trans ?_
    simp only [List.length_replicate]; gcongr
  have hsc1 : ∀ h, size (rScope Q r h) ≤ T * (T + 2) + 1 := by
    intro h
    refine (RCoefRuns_size_natlist_le _ T
      (fun x hx => (RCoefRuns_scope_lt Q r h x hx).le.trans hT)).trans ?_
    have hl : (rScope Q r h).length ≤ T := by
      have hsub : (rScope Q r h).toFinset ⊆ Finset.range (rNv Q r) := by
        intro x hx; simp only [List.mem_toFinset] at hx
        simpa using RCoefRuns_scope_lt Q r h x hx
      have := Finset.card_le_card hsub
      rw [List.toFinset_card_of_nodup (RCoefRuns_scope_nodup Q r h)] at this
      simp at this; omega
    gcongr
  have hsc : size ((List.range (tZ Q.n)).map (rScope Q r)) ≤ T * (T * (T + 2) + 2) + 1 := by
    refine (RCoefRuns_size_list_le _ (T * (T + 2) + 1) (fun l hl => ?_)).trans ?_
    · obtain ⟨h, _, rfl⟩ := List.mem_map.1 hl; exact hsc1 h
    · simp only [List.length_map, List.length_range]
      have := (RCoefRuns_tZ_le Q.n).trans hn
      gcongr
  have hdeg : size ([] : List Unit) ≤ 1 := by simp [size_list]
  have hs : size (rBCsp Q r) = size (Q.nats ++ r) + (size (List.replicate (rNv Q r) 2) +
      (size ((List.range (tZ Q.n)).map (rScope Q r)) + size ([] : List Unit))) := rfl
  rw [hs]
  have h4 : T ^ 3 * T = T ^ 4 := by ring
  nlinarith [Nat.pow_le_pow_left h1 3, Nat.pow_le_pow_right (by omega : 0 < T) (by omega : 3 ≤ 4)]

private theorem RCoefRuns_rSatCount_le (P : Digraph) (r : List ℕ) (j : ℕ) :
    rSatCount P r j ≤ 2 ^ rNv P r := by
  classical
  unfold rSatCount
  refine (Finset.card_filter_le _ _).trans ?_
  simp

/-- **R04.** -/
theorem rCoefW_runs (c1 : ℕ) (hc1 : RingCSP.Unif.C1OK c1) (cp : ℕ) :
    ∃ x0 : ℕ, 1 ≤ x0 ∧ ∃ c' : ℝ, 0 < c' ∧ ∃ c e : ℕ, ∀ t : DigT, (toDig t).WellFormed →
      2 ≤ t.1 → ∀ d ≤ t.1 * t.2.1,
      ∃ T S : ℕ, (rCoefW c1 cp x0).Runs ((t, List.replicate (wPadLen t) ()), d) T S
          (rCoef (toDig t) d) ∧
        T ≤ c * (rCountLam c' (toDig t) * (size t + t.1 * t.2.1 + 2)) ^ e ∧
        S ≤ c * (size t + t.1 + 2) ^ e := by
  obtain ⟨x0, hx0, c', hc', e', hE⟩ := engPtM_runs c1 hc1 cp
  obtain ⟨M0, hM0⟩ : ∃ M0 : ℕ, M0 = 640 := ⟨_, rfl⟩
  obtain ⟨E, hEd⟩ : ∃ E, E = 13 * (e' + 1) := ⟨_, rfl⟩
  refine ⟨x0, hx0, c', hc', (2 * (M0 + 1) ^ (e' + 1) + 50) * 2 ^ E, E,
    fun t hwf hn2 d hd => ?_⟩
  obtain ⟨P, hP⟩ : ∃ P, P = toDig t := ⟨_, rfl⟩
  rw [← hP] at hwf ⊢
  have hPn : P.n = t.1 := by rw [hP]; rfl
  have hPW : P.W = t.2.1 := by rw [hP]; rfl
  have hPa' : P.arcs = t.2.2 := by rw [hP]; rfl
  obtain ⟨pad, hpad⟩ : ∃ pad : List Unit, pad = List.replicate (wPadLen t) () := ⟨_, rfl⟩
  rw [← hpad]
  have hpadlen : pad.length = 2 * t.1 + 2 := by rw [hpad, List.length_replicate]; rfl
  obtain ⟨B0, hB0⟩ : ∃ B0, B0 = size t + t.1 + 2 := ⟨_, rfl⟩
  rw [← hB0]
  obtain ⟨Yt, hYt⟩ : ∃ Yt, Yt = size t + t.1 * t.2.1 + 2 := ⟨_, rfl⟩
  rw [← hYt]
  obtain ⟨Y0, hY0⟩ : ∃ Y0, Y0 = 2 * B0 := ⟨_, rfl⟩
  -- basic bounds
  have hst : size t = size t.1 + (size t.2.1 + size t.2.2) := rfl
  have hs1 : 1 ≤ size t.1 := by simp
  have hs2 : 1 ≤ size t.2.1 := by simp
  have hs3 : 1 ≤ size t.2.2 := by simp [size_list]
  have hGa : P.arcs.length ≤ size t := by
    have h1 := RCoefRuns_length_le_size t.2.2
    rw [hPa']; omega
  have hsW : size P.W ≤ size t := by rw [hPW]; omega
  have hsd : size d ≤ size t := by
    have := (RCoefRuns_size_mono hd).trans (RCoefRuns_size_mul t.1 t.2.1)
    omega
  have hNY : P.n + 1 ≤ Y0 := by rw [hY0, hB0, hPn]; omega
  have hPa : P.arcs.length + 1 ≤ Y0 := by rw [hY0, hB0]; omega
  have hY14 : 14 ≤ Y0 := by rw [hY0, hB0]; omega
  have hsY : size t ≤ Y0 := by rw [hY0, hB0]; omega
  have hNY' : P.n ≤ Y0 := by omega
  -- the context and the loop
  obtain ⟨ctx, hctx⟩ : ∃ ctx : TC, ctx = (t, pad) := ⟨_, rfl⟩
  have hctxP : toDig ctx.1 = P := by rw [hctx, hP]
  have hnOK : nOK ctx = true := by
    simp only [nOK, decide_eq_true_eq]
    rw [hctxP, hPn, hctx]
    simp only [hpadlen]; omega
  obtain ⟨L, hL⟩ : ∃ L, L = allLists (tZ P.n * tZ P.n) P.n := ⟨_, rfl⟩
  obtain ⟨xs, hxs⟩ : ∃ xs : List (RSt × ℕ), xs = L.map fun l => ((ctx, l), d) := ⟨_, rfl⟩
  have horb : Stepped.Orbit (fun s : RSt × ℕ => (rNext s.1).map fun s' => (s', s.2))
      ((fun z : TC × ℕ => (rStart z.1).map fun s => (s, z.2)) ((t, pad), d)) xs := by
    have h0 := rLoop_orbit ctx hnOK
    rw [hctxP, ← hL] at h0
    have h1 := RCoefRuns_orbit_map (nxt' := fun s : RSt × ℕ => (rNext s.1).map fun s' => (s', s.2))
      (fun s : RSt => (s, d)) (fun s => rfl) h0
    rw [List.map_map] at h1
    rw [hxs, ← hctx]
    exact h1
  -- the states
  have hok : ∀ l : List ℕ, rOK (ctx, l) = decide (rGood P l) := by
    intro l; simp only [rOK, hnOK, ite_true, hctxP]
  have hinst : ∀ l : List ℕ, rOK (ctx, l) = true → rInst (ctx, l) = rBCsp P l := by
    intro l h; simp only [rInst, h, ite_true, hctxP]
  obtain ⟨vout, hvout⟩ : ∃ vout : RSt × ℕ → ℕ,
      vout = fun s => if rOK s.1 then gfCoef rEvG (rInst s.1) s.2 else 0 := ⟨_, rfl⟩
  obtain ⟨μ, hμ⟩ : ∃ μ : RSt × ℕ → ℕ,
      μ = fun s => if rOK s.1 then max 1 (engLam c' rEvG (rBCspD (toDig s.1.1.1) s.1.2))
        else 1 := ⟨_, rfl⟩
  have hvμ : ∀ l : List ℕ,
      vout ((ctx, l), d) = (if rGood P l then gfCoef rEvG (rBCsp P l) d else 0) ∧
      μ ((ctx, l), d) = (if rGood P l then max 1 (engLam c' rEvG (rBCspD P l)) else 1) := by
    intro l
    by_cases hg : rGood P l
    · have h1 : rOK (ctx, l) = true := by rw [hok]; simpa using hg
      simp only [hvout, hμ, h1, ite_true, if_pos hg, hinst l h1, hctxP, and_self]
    · have h1 : rOK (ctx, l) = false := by rw [hok]; simpa using hg
      simp only [hvout, hμ, h1, if_neg hg]
      simp
  have hμsum : (xs.map μ).sum = rCountLam c' P := by
    rw [hxs, List.map_map]
    unfold rCountLam
    rw [← hL]
    exact congrArg List.sum (List.map_congr_left fun l _ => (hvμ l).2)
  have hentry : (xs.map vout).sum = rCoef P d := by
    rw [hxs, List.map_map]
    unfold rCoef
    rw [← hL, ← RCoefRuns_sum_ite]
    exact congrArg List.sum (List.map_congr_left fun l _ => (hvμ l).1)
  have hout : xs.foldl (fun acc s => acc + vout s) 0 = rCoef P d := by
    rw [RCoefRuns_foldl_add, zero_add, hentry]
  -- sizes of the guesses
  have hz : tZ P.n ≤ P.n := RCoefRuns_tZ_le P.n
  have hzz : tZ P.n * tZ P.n ≤ Y0 * Y0 := Nat.mul_le_mul (hz.trans hNY') (hz.trans hNY')
  have hLmem : ∀ l ∈ L, l.length = tZ P.n * tZ P.n ∧ ∀ x ∈ l, x ≤ P.n := by
    intro l hl; rw [hL] at hl; exact RCoefRuns_mem_allLists _ _ l hl
  have hpadsize : size pad ≤ 2 * Y0 + 1 := by
    have := RCoefRuns_size_list_le pad 1 (fun x _ => by simp)
    omega
  obtain ⟨Sx, hSx⟩ : ∃ Sx, Sx = 20 * Y0 ^ 4 := ⟨_, rfl⟩
  have hxsize : ∀ s ∈ xs, size s ≤ Sx := by
    intro s hs
    rw [hxs] at hs
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hs
    obtain ⟨hl1, hl2⟩ := hLmem l hl
    have h1 := RCoefRuns_size_natlist_le l Y0 (fun x hx => (hl2 x hx).trans hNY')
    rw [hl1] at h1
    have h2 := Nat.mul_le_mul_right (Y0 + 2) hzz
    have hs : size ((ctx, l), d) = size t + size pad + size l + size d := by rw [hctx]; rfl
    rw [hs, hSx]
    have h3 : Y0 * Y0 * (Y0 + 2) = Y0 ^ 3 + 2 * Y0 ^ 2 := by ring
    have h4 : Y0 ^ 2 ≤ Y0 ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
    have h5 : Y0 ^ 3 ≤ Y0 ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
    have h6 : Y0 ≤ Y0 ^ 4 := Nat.le_self_pow (by omega) _
    have h7 : 1 ≤ Y0 ^ 4 := Nat.one_le_pow _ _ (by omega)
    linarith
  -- sizes of the engine instances
  obtain ⟨Tm, hTm⟩ : ∃ Tm, Tm = 2 * Y0 ^ 3 := ⟨_, rfl⟩
  have hY3 : Y0 ≤ Y0 ^ 3 := Nat.le_self_pow (by omega) _
  have hYTm : Y0 ≤ Tm := by omega
  have hnvT : ∀ l : List ℕ, rNv P l ≤ Tm := by
    intro l
    refine (RCoefRuns_rNv_le P l).trans ?_
    have := Nat.mul_le_mul hzz (by omega : 2 * P.arcs.length ≤ 2 * Y0)
    have e : Y0 * Y0 * (2 * Y0) = 2 * Y0 ^ 3 := by ring
    omega
  obtain ⟨Ycap, hYcap⟩ : ∃ Ycap, Ycap = 40 * Tm ^ 4 := ⟨_, rfl⟩
  have hinstsz : ∀ l ∈ L, size (rBCsp P l) + 1 ≤ Ycap := by
    intro l hl
    obtain ⟨hl1, hl2⟩ := hLmem l hl
    have hx : ∀ x ∈ P.nats ++ l, size x ≤ Tm := by
      intro x hx
      simp only [Digraph.nats, List.mem_append, List.mem_cons, List.mem_flatten,
        List.mem_map] at hx
      rcases hx with ((rfl | rfl | rfl | hx) | ⟨l', ⟨a, ha, rfl⟩, hx⟩) | hx
      · have := RCoefRuns_size_nat_le P.n; omega
      · omega
      · have := RCoefRuns_size_nat_le P.arcs.length; omega
      · simp at hx
      · obtain ⟨h1, h2, -, h4⟩ := hwf.1 a ha
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        have h1' := RCoefRuns_size_nat_le a.1
        have h2' := RCoefRuns_size_nat_le a.2.1
        have h3' := RCoefRuns_size_mono h4
        rcases hx with rfl | rfl | rfl <;> omega
      · have := RCoefRuns_size_nat_le x; have := hl2 x hx; omega
    rw [hYcap]
    refine RCoefRuns_size_rBCsp P l Tm (by omega) (by omega) hx ?_ (hnvT l) (by omega)
    rw [hl1]
    exact hzz.trans (by
      have : Y0 * Y0 ≤ Tm ^ 3 := by
        have := Nat.mul_le_mul hYTm hYTm
        have h2 : Tm * Tm ≤ Tm ^ 3 := by
          rw [pow_succ, pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
        omega
      exact this)
  -- sizes of the partial sums
  have hlen : xs.length = (P.n + 1) ^ (tZ P.n * tZ P.n) := by
    rw [hxs, List.length_map, hL, RCoefRuns_allLists_length]
  have hvle : ∀ s ∈ xs, vout s ≤ 2 ^ Tm := by
    intro s hs
    rw [hxs] at hs
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hs
    rw [(hvμ l).1]
    split_ifs with hg
    · rw [gfCoef_rBCsp P l d hg.1]
      exact (RCoefRuns_rSatCount_le P l d).trans (Nat.pow_le_pow_right (by omega) (hnvT l))
    · exact Nat.zero_le _
  obtain ⟨Sc, hSc⟩ : ∃ Sc, Sc = 3 * Y0 ^ 3 + 2 := ⟨_, rfl⟩
  have hpart : ∀ l, l <+: xs → size (l.foldl (fun acc s => acc + vout s) 0) ≤ Sc := by
    intro l hl
    rw [RCoefRuns_foldl_add, zero_add]
    have h1 : (l.map vout).sum ≤ l.length * 2 ^ Tm := by
      have := List.sum_le_length_nsmul (l.map vout) (2 ^ Tm) (fun x hx => by
        obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx
        exact hvle s (hl.subset hs))
      simpa using this
    have h2 : l.length ≤ (P.n + 1) ^ (tZ P.n * tZ P.n) := hlen ▸ hl.length_le
    have h3 : (P.n + 1) ^ (tZ P.n * tZ P.n) ≤ 2 ^ (P.n * (tZ P.n * tZ P.n)) := by
      rw [pow_mul (2 : ℕ)]; exact Nat.pow_le_pow_left (Nat.lt_two_pow_self) _
    have h4 : (l.map vout).sum < 2 ^ (P.n * (tZ P.n * tZ P.n) + Tm + 1) := by
      rw [pow_succ, pow_add]
      have := Nat.mul_le_mul_right (2 ^ Tm) (h2.trans h3)
      have hp : 0 < 2 ^ (P.n * (tZ P.n * tZ P.n)) * 2 ^ Tm := by positivity
      omega
    have h5 := Nat.size_le.2 h4
    have h6 : P.n * (tZ P.n * tZ P.n) ≤ Y0 ^ 3 := by
      have := Nat.mul_le_mul hNY' hzz
      have e : Y0 * (Y0 * Y0) = Y0 ^ 3 := by ring
      omega
    rw [size_nat, hSc]
    omega
  -- the runs of the body
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = rCountLam c' P := ⟨_, rfl⟩
  have hμpos : ∀ s, 1 ≤ μ s := by
    intro s; simp only [hμ]; split_ifs
    · exact le_max_left _ _
    · exact le_rfl
  have hYc1 : 1 ≤ Ycap := by rw [hYcap]; have := Nat.one_le_pow 4 Tm (by omega); omega
  obtain ⟨Wc, hWc⟩ : ∃ Wc, Wc = Ycap + Yt := ⟨_, rfl⟩
  have hWc1 : 1 ≤ Wc := by omega
  have hdYt : d + 1 ≤ Yt := by rw [hYt]; omega
  have hpw : ∀ X : ℕ, 1 ≤ X → X ^ e' + 1 ≤ 2 * X ^ (e' + 1) := by
    intro X hX
    have := Nat.pow_le_pow_right hX (by omega : e' ≤ e' + 1)
    have := Nat.one_le_pow (e' + 1) X hX
    omega
  obtain ⟨Sm, hSm⟩ : ∃ Sm, Sm = (Ycap + Y0) ^ e' + Sx + 3 := ⟨_, rfl⟩
  have hrun : ∀ s ∈ xs, ∃ T' : ℕ,
      (Stepped.branch (fun s : RSt × ℕ => if rOK s.1 then Sum.inl s else Sum.inr s)
        (Stepped.mapIn (fun s : RSt × ℕ => (rInst s.1, s.2)) (engPtM c1 cp x0 rEvG))
        (Stepped.ofFun fun _ : RSt × ℕ => (0 : ℕ))).Runs s T' Sm (vout s) ∧
      T' + 1 ≤ 2 * (μ s * Wc) ^ (e' + 1) := by
    intro s hs
    have hsx := hxsize s hs
    rw [hxs] at hs
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hs
    cases hk : rOK (ctx, l) with
    | false =>
      have hvo : vout ((ctx, l), d) = 0 := by simp [hvout, hk]
      have hmo : μ ((ctx, l), d) = 1 := by simp [hμ, hk]
      refine ⟨1, ?_, ?_⟩
      · rw [hvo]
        refine (Stepped.branch_runs_inr (by simp [hk])
          (Stepped.ofFun_runs (fun _ : RSt × ℕ => (0 : ℕ)) ((ctx, l), d))).mono le_rfl ?_
        have : size (0 : ℕ) = 1 := rfl
        rw [hSm]; omega
      · rw [hmo, one_mul]
        have := Nat.one_le_pow (e' + 1) Wc hWc1
        omega
    | true =>
      have hg : rGood P l := by rw [hok] at hk; simpa using hk
      have hci := hinst l hk
      have hwfb : (rInst (ctx, l)).WF := by rw [hci]; exact RCoefRuns_wf _ _
      obtain ⟨T0, Sz, hT0, hSz, hR⟩ := hE rEvG (rInst (ctx, l)) hwfb d
      have hvo : vout ((ctx, l), d) = gfCoef rEvG (rInst (ctx, l)) d := by simp [hvout, hk]
      have hmo : μ ((ctx, l), d) = max 1 (engLam c' rEvG (rBCspD P l)) := by
        rw [(hvμ l).2, if_pos hg]
      have hlam : ptLam c' rEvG (rInst (ctx, l)) d ≤ μ ((ctx, l), d) := by
        have he : ptLam c' rEvG (rInst (ctx, l)) d = ptLam c' rEvG (rBCspD P l) d := by
          rw [hci]; rfl
        rw [he, hmo]
        refine ptLam_le c' rEvG _ (RCoefRuns_wfD _ _) d ?_
        show d ≤ (List.replicate (_ * _) ()).length
        rw [List.length_replicate, hPn, hPW]; exact hd
      have hsz : size (rInst (ctx, l)) + 1 ≤ Ycap := by rw [hci]; exact hinstsz l hl
      refine ⟨T0, ?_, ?_⟩
      · rw [hvo]
        refine (Stepped.branch_runs_inl
          (M₂ := Stepped.ofFun fun _ : RSt × ℕ => (0 : ℕ))
          (sel := fun s : RSt × ℕ => if rOK s.1 then Sum.inl s else Sum.inr s)
          (a := ((ctx, l), d)) (x := ((ctx, l), d)) (by simp only [hk, ite_true])
          (Stepped.mapIn_runs (f := fun s : RSt × ℕ => (rInst s.1, s.2)) (a := ((ctx, l), d))
            hR)).mono le_rfl ?_
        have : (size (rInst (ctx, l)) + size d + 1) ^ e' ≤ (Ycap + Y0) ^ e' :=
          Nat.pow_le_pow_left (by omega) _
        rw [hSm]; omega
      · have hb1 : ptLam c' rEvG (rInst (ctx, l)) d * (size (rInst (ctx, l)) + d + 2) ≤
            μ ((ctx, l), d) * Wc := Nat.mul_le_mul hlam (by omega)
        have h1 := Nat.pow_le_pow_left hb1 e'
        have h2 := hpw (μ ((ctx, l), d) * Wc) (Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero
          (by have := hμpos ((ctx, l), d); omega) (by omega)))
        omega
  choose! tf htf using hrun
  -- the loop
  have hcore : (rCoefW c1 cp x0).Runs ((t, pad), d) ((xs.map fun s => tf s + 1).sum)
      (Sx + (Sc + Sm) + 1) (xs.foldl (fun acc s => acc + vout s) 0) :=
    Stepped.foldWhile_runs (start := fun z : TC × ℕ => (rStart z.1).map fun s => (s, z.2))
      (g := fun acc _ v => acc + v) (c₀ := fun _ => 0) (a := ((t, pad), d)) horb tf vout Sx Sc Sm
      (fun s hs => (htf s hs).1) hxsize hpart
  rw [hout] at hcore
  -- final bounds
  have hlenΛ : xs.length ≤ Λ := by
    rw [hΛ, ← hμsum]
    have := List.length_le_sum_of_one_le (xs.map μ) (fun i hi => by
      obtain ⟨s, _, rfl⟩ := List.mem_map.1 hi; exact hμpos s)
    simpa using this
  have hPn1 : 1 ≤ P.n := by omega
  have hΛn : P.n + 1 ≤ Λ := by
    have hz1 := RCoefRuns_tZ_pos P.n hPn1
    have : P.n + 1 ≤ (P.n + 1) ^ (tZ P.n * tZ P.n) :=
      Nat.le_self_pow (Nat.mul_ne_zero (by omega) (by omega)) _
    omega
  have ht1 : t.1 + 1 ≤ Λ := by rw [← hPn]; omega
  have hYt2 : size t + 2 ≤ Yt := by rw [hYt]; omega
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = 2 * (Λ * Yt) := ⟨_, rfl⟩
  have hZY : Y0 ≤ Z := by
    rw [hZ, hY0, hB0]
    have h1 := Nat.mul_le_mul ht1 hYt2
    have h2 : (t.1 + 1) * (size t + 2) = t.1 * size t + 2 * t.1 + size t + 2 := by ring
    omega
  have hΛZ : Λ ≤ Z := by
    rw [hZ]; have := Nat.le_mul_of_pos_right Λ (by omega : 0 < Yt); omega
  have hYtZ : Λ * Yt ≤ Z := by omega
  have hZ1 : 1 ≤ Z := by omega
  have hYc : Ycap ≤ M0 * Y0 ^ 12 := by
    rw [hYcap, hM0, hTm]
    have : 40 * (2 * Y0 ^ 3) ^ 4 = 640 * Y0 ^ 12 := by ring
    omega
  have hZ12 : Y0 ^ 12 ≤ Z ^ 12 := Nat.pow_le_pow_left hZY 12
  have hZ13 : Z ≤ Z ^ 13 := Nat.le_self_pow (by omega) Z
  have hLW : Λ * Wc ≤ (M0 + 1) * Z ^ 13 := by
    have h1 : Λ * Ycap ≤ Z * (M0 * Z ^ 12) :=
      Nat.mul_le_mul hΛZ (hYc.trans (Nat.mul_le_mul_left _ hZ12))
    have h2 : Z * (M0 * Z ^ 12) = M0 * Z ^ 13 := by ring
    have h3 : (M0 + 1) * Z ^ 13 = M0 * Z ^ 13 + Z ^ 13 := by ring
    rw [hWc, mul_add]
    linarith
  have hLWE : (Λ * Wc) ^ (e' + 1) ≤ (M0 + 1) ^ (e' + 1) * Z ^ E := by
    calc (Λ * Wc) ^ (e' + 1) ≤ ((M0 + 1) * Z ^ 13) ^ (e' + 1) := Nat.pow_le_pow_left hLW _
      _ = (M0 + 1) ^ (e' + 1) * Z ^ E := by rw [hEd, mul_pow, ← pow_mul]
  have hZE : Z ^ E = 2 ^ E * (Λ * Yt) ^ E := by rw [hZ, mul_pow]
  have hTc : (xs.map fun s => tf s + 1).sum ≤ 2 * (Λ * Wc) ^ (e' + 1) := by
    calc (xs.map fun s => tf s + 1).sum ≤ (xs.map fun s => 2 * (μ s * Wc) ^ (e' + 1)).sum :=
          List.sum_le_sum fun s hs => (htf s hs).2
      _ = 2 * ((xs.map fun s => μ s * Wc).map (· ^ (e' + 1))).sum := by
          rw [List.sum_map_mul_left, List.map_map]; rfl
      _ ≤ 2 * (xs.map fun s => μ s * Wc).sum ^ (e' + 1) :=
          Nat.mul_le_mul_left _ (RCoefRuns_sum_pow_le _ _ (by omega))
      _ = 2 * (Λ * Wc) ^ (e' + 1) := by rw [List.sum_map_mul_right, hμsum, hΛ]
  refine ⟨_, _, hcore, ?_, ?_⟩
  · rw [← hΛ]
    calc (xs.map fun s => tf s + 1).sum ≤ 2 * ((M0 + 1) ^ (e' + 1) * (2 ^ E * (Λ * Yt) ^ E)) := by
          rw [← hZE]; omega
      _ ≤ (2 * (M0 + 1) ^ (e' + 1) + 50) * 2 ^ E * (Λ * Yt) ^ E := by
          have : 2 * ((M0 + 1) ^ (e' + 1) * (2 ^ E * (Λ * Yt) ^ E)) =
              2 * (M0 + 1) ^ (e' + 1) * 2 ^ E * (Λ * Yt) ^ E := by ring
          rw [this]
          gcongr
          omega
  · have hY1 : 1 ≤ Y0 := by omega
    have hEe : 12 * e' ≤ E := by omega
    have hYE4 : Y0 ^ 4 ≤ Y0 ^ E := Nat.pow_le_pow_right hY1 (by omega)
    have hYE3 : Y0 ^ 3 ≤ Y0 ^ E := Nat.pow_le_pow_right hY1 (by omega)
    have hYE1 : 1 ≤ Y0 ^ E := Nat.one_le_pow _ _ hY1
    have hYcY : Ycap + Y0 ≤ (M0 + 1) * Y0 ^ 12 := by
      have : Y0 ≤ Y0 ^ 12 := Nat.le_self_pow (by omega) Y0
      have : (M0 + 1) * Y0 ^ 12 = M0 * Y0 ^ 12 + Y0 ^ 12 := by ring
      linarith
    have hYcE : (Ycap + Y0) ^ e' ≤ (M0 + 1) ^ (e' + 1) * Y0 ^ E := by
      calc (Ycap + Y0) ^ e' ≤ ((M0 + 1) * Y0 ^ 12) ^ e' := Nat.pow_le_pow_left hYcY _
        _ = (M0 + 1) ^ e' * Y0 ^ (12 * e') := by rw [mul_pow, ← pow_mul]
        _ ≤ (M0 + 1) ^ (e' + 1) * Y0 ^ E :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by omega))
            (Nat.pow_le_pow_right hY1 hEe)
    have hYB : Y0 ^ E = 2 ^ E * B0 ^ E := by rw [hY0, mul_pow]
    have hS : Sx + (Sc + Sm) + 1 ≤ ((M0 + 1) ^ (e' + 1) + 50) * Y0 ^ E := by
      rw [hSm, hSx, hSc]
      have : ((M0 + 1) ^ (e' + 1) + 50) * Y0 ^ E =
          (M0 + 1) ^ (e' + 1) * Y0 ^ E + 50 * Y0 ^ E := by ring
      linarith
    calc Sx + (Sc + Sm) + 1 ≤ ((M0 + 1) ^ (e' + 1) + 50) * (2 ^ E * B0 ^ E) := by
          rw [← hYB]; exact hS
      _ ≤ (2 * (M0 + 1) ^ (e' + 1) + 50) * 2 ^ E * B0 ^ E := by
          rw [← mul_assoc]
          gcongr
          omega

end RingCSP.TspRand
