module

public import RingCSP.Cont.PMLevels
public import RingCSP.Cont.PMTab
public import RingCSP.Cont.PFreq
public import RingCSP.Cont.PPrime

@[expose] public section

namespace RingCSP.Cont.Pack

open RingCSPSpecCont RingCSP.Cont

theorem trialPrime_iff (p : ℕ) : trialPrime p = true ↔ p.Prime := by
  rw [Nat.prime_def_lt']
  simp only [trialPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range'_1,
    bne_iff_ne, ne_eq, Nat.dvd_iff_mod_eq_zero]
  constructor
  · rintro ⟨h2, h⟩
    exact ⟨h2, fun m hm1 hm2 => h m ⟨hm1, by omega⟩⟩
  · rintro ⟨h2, h⟩
    exact ⟨h2, fun m hm => h m hm.1 (by omega)⟩

/-- `find?` on an interval finds the least element satisfying the predicate. -/
theorem find?_range'_eq (P : ℕ → Bool) (p : ℕ) :
    ∀ (n a : ℕ), a ≤ p → p < a + n → P p = true → (∀ q, a ≤ q → q < p → P q = false) →
      (List.range' a n).find? P = some p
  | 0, a, h1, h2, _, _ => by omega
  | n + 1, a, h1, h2, hp, hmin => by
    rw [List.range'_succ, List.find?_cons]
    by_cases hap : a = p
    · subst hap; simp [hp]
    · have hlt : a < p := by omega
      rw [hmin a le_rfl hlt]
      exact find?_range'_eq P p n (a + 1) (by omega) (by omega) hp
        (fun q hq1 hq2 => hmin q (by omega) hq2)

theorem primeTD_eq (pad : List Unit) (N : ℕ) (h : N + 2 ≤ pad.length) :
    primeTD pad N = primeAbove N := by
  unfold primeTD
  simp only [h, ↓reduceIte]
  have hlt := lt_primeAbove N
  have hle := primeAbove_le N
  rw [find?_range'_eq trialPrime (primeAbove N) (N + 2) (N + 1) (by omega) (by omega)
    ((trialPrime_iff _).mpr (primeAbove_prime N))]
  · rfl
  · intro q hq1 hq2
    have := Nat.find_min (Nat.exists_infinite_primes (N + 1)) hq2
    simp only [not_and] at this
    rw [Bool.eq_false_iff]
    intro hq
    exact this hq1 ((trialPrime_iff q).mp hq)

theorem bParL_eq (d k : ℕ) : bParL d k = bPar d k := by
  unfold bParL bPar
  congr 1
  have hex : ∃ b, bTarget k ≤ b ^ (2 * d) ∨ bTarget k ≤ b := ⟨bTarget k, Or.inr le_rfl⟩
  have hle : Nat.find hex ≤ bTarget k := Nat.find_min' hex (Or.inr le_rfl)
  rw [List.range_eq_range', find?_range'_eq _ (Nat.find hex) (bTarget k + 1) 0 (by omega)
    (by omega) (by simpa using Nat.find_spec hex)]
  · rfl
  · intro q _ hq
    have := Nat.find_min hex hq
    simpa using this

theorem occOfL_eq (S : List (List ℕ)) (F : List ℕ) : occOfL S F = occOf (setsF S) F := by
  funext v
  unfold occOfL occOf
  apply List.filter_congr
  intro i _
  simp

theorem elemsOfL_eq (S : List (List ℕ)) (F : List ℕ) : elemsOfL S F = elemsOf (setsF S) F := by
  apply (sortN_sorted _ (List.nodup_dedup _)).eq_of_mem_iff (Finset.sortedLT_sort _).pairwise
  intro a
  simp [mem_sortN]

theorem elemConsL_eq (S : List (List ℕ)) (F : List ℕ) : ∀ (base : ℕ) (vs : List ℕ),
    elemConsL S F base vs = elemCons (setsF S) F base vs
  | _, [] => by simp [elemConsL, elemCons]
  | base, v :: vs => by
    simp only [elemConsL, elemCons, occOfL_eq]
    rw [← occOfL_eq, elemConsL_eq S F _ vs, occOfL_eq]

theorem pkCspL_eq (S : List (List ℕ)) (w : List ℕ) (B : ℕ) (F : List ℕ) :
    pkCspL S w B F = pkCsp (setsF S) (wtF w) B F := by
  unfold pkCspL pkCsp
  rw [elemConsL_eq, elemsOfL_eq, occOfL_eq]

theorem famBestL_eq (S : List (List ℕ)) (w : List ℕ) (j : ℕ) (pad : List Unit) (F : List ℕ)
    (hF : F.Pairwise (· < ·)) (hpad : (j + 1) * bigBL w F ≤ pad.length) :
    famBestL S w j pad F = famBest (setsF S) (wtF w) j F.toFinset := by
  have hB : bigBL w F = bigB (wtF w) F.toFinset := by
    unfold bigBL bigB
    rw [wtL_eq w F hF.nodup]
  unfold famBest
  rw [← hB, sort_toFinset_eq hF]
  unfold famBestL famBestOf famBCsp
  rw [pkCspL_eq]
  have hlen : (gf tabEv (toBCspU (pkCsp (setsF S) (wtF w) (bigBL w F) F)
      (pad.take ((j + 1) * bigBL w F)))).length = (j + 1) * bigBL w F + 1 := by
    simp [gf, BCsp.D, BCsp.deg, toBCspU, hpad]
  rw [hlen, min_eq_left (by nlinarith)]
  congr 1
  apply List.filter_congr
  intro a ha
  rw [List.mem_range] at ha
  rw [gf_toBCspU_getD]
  rw [List.length_take, min_eq_left hpad]
  nlinarith

theorem foldl_maxGetD (l : List (Option ℕ)) (acc : ℕ) :
    l.foldl (fun acc o => max acc (o.getD 0)) acc = max acc ((l.filterMap id).foldr max 0) := by
  induction l generalizing acc with
  | nil => simp
  | cons x l ih =>
    rw [List.foldl_cons, ih]
    cases x with
    | none => simp
    | some a => simp [max_assoc]

theorem optMax_none (o : Option ℕ) : optMax o none = o := by
  cases o <;> rfl

theorem foldl_optMax (l : List (Option ℕ)) (o : Option ℕ) :
    l.foldl optMax o = optMax o (l.filterMap id).max? := by
  induction l generalizing o with
  | nil => simp [optMax_none]
  | cons x l ih =>
    rw [List.foldl_cons, ih]
    cases x with
    | none => simp [optMax_none]
    | some a =>
      have h1 : List.filterMap id (some a :: l) = a :: l.filterMap id := rfl
      rw [h1, List.max?_cons]
      generalize (l.filterMap id).max? = M
      cases o <;> cases M <;> simp [optMax, max_assoc]

theorem mem_freqOutL {m D : ℕ} {L : List (List ℕ)} {F : List ℕ} (hF : F ∈ freqOutL m D L) :
    (∀ i ∈ F, i < m) ∧ F.length ≤ m := by
  simp only [freqOutL, List.mem_flatMap, List.mem_map] at hF
  obtain ⟨_, _, s, _, rfl⟩ := hF
  refine ⟨fun i hi => ?_, ?_⟩
  · simp only [freqSetL, List.mem_filter, List.mem_range] at hi
    exact hi.1
  · exact (List.length_filter_le _ _).trans (by simp)

theorem wtL_le (t : SCT) (F : List ℕ) (hF : ∀ i ∈ F, i < t.2.2.1.length)
    (hlen : F.length ≤ t.2.2.1.length) : wtL t.2.2.2 F ≤ t.2.2.1.length * wmax t := by
  unfold wtL
  have h : ∀ x ∈ F.map (fun i => t.2.2.2.getD i 0), x ≤ wmax t := by
    intro x hx
    simp only [List.mem_map] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    unfold wmax
    apply le_foldr_max
    simp only [List.mem_map, List.mem_range]
    exact ⟨i, hF i hi, rfl⟩
  have := List.sum_le_length_nsmul _ _ h
  rw [List.length_map, smul_eq_mul] at this
  exact this.trans (Nat.mul_le_mul_right _ hlen)

theorem two_pow_le_centralBinom' : ∀ n : ℕ, 2 ^ n ≤ n.centralBinom
  | 0 => by simp
  | n + 1 => by
    have ih := two_pow_le_centralBinom' n
    have h := Nat.succ_mul_centralBinom_succ n
    have h2 : 2 * n.centralBinom ≤ (n + 1).centralBinom := by
      have : (n + 1) * (2 * n.centralBinom) ≤ (n + 1) * (n + 1).centralBinom := by
        rw [h]; nlinarith [Nat.centralBinom_pos n]
      exact Nat.le_of_mul_le_mul_left this (Nat.succ_pos n)
    rw [pow_succ]; omega

theorem two_pow_le_lpadLen (d j r : ℕ) (hd : 1 ≤ d) (hr : 2 * r ≤ j) : 2 ^ r ≤ lpadLen d j r := by
  have h1 : 2 ^ r ≤ 2 ^ (d * r) := Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_left r hd)
  have h2 : 2 ^ (d * r) ≤ (d * j).choose (d * r) := by
    refine (two_pow_le_centralBinom' _).trans ?_
    rw [Nat.centralBinom_eq_two_mul_choose]
    exact Nat.choose_le_choose _ (by nlinarith)
  have h3 : (d * j).choose (d * r) ≤
      ((List.range (r + 1)).map fun i => (d * j).choose (d * i)).foldr max 0 := by
    have hm : (d * j).choose (d * r) ∈ (List.range (r + 1)).map fun i => (d * j).choose (d * i) :=
      List.mem_map.2 ⟨r, List.mem_range.2 (Nat.lt_succ_self r), rfl⟩
    exact le_foldr_max hm
  unfold lpadLen; omega

theorem pkBestL_eq (d : ℕ) (hd : 1 ≤ d) (k W : ℕ) (S : List (List ℕ)) (w : List ℕ)
    (hS : ∀ A ∈ S, A.Pairwise (· < ·)) (hSd : ∀ A ∈ S, A.length ≤ d) (j : ℕ)
    (hj : j ≤ min k S.length) :
    pkBestL d (k, W, S, w) (List.replicate (gLen d (k, W, S, w)) ()) j =
      pkBest d k j S.length (setsF S) (wtF w) := by
  set t : SCT := (k, W, S, w) with ht
  set pad := List.replicate (gLen d t) () with hpad
  have hpadlen : pad.length = gLen d t := List.length_replicate
  have hPeq : primeTD pad (pbound d S) = pkPrime d S.length (setsF S) := by
    rw [primeTD_eq _ _ (by rw [hpadlen, ht]; unfold gLen; dsimp only; omega)]
    unfold pkPrime
    rw [pbound_eq]
  have : Fact (pkPrime d S.length (setsF S)).Prime := ⟨primeAbove_prime _⟩
  have hP : pbound d S < pkPrime d S.length (setsF S) := by
    unfold pkPrime; rw [← pbound_eq]; exact lt_primeAbove _
  have hrj : rOf d t j ≤ j := by
    unfold rOf
    split_ifs
    · exact le_rfl
    · exact Nat.div_le_self _ _
  have hlev := levelsL_eq (pkPrime d S.length (setsF S)) d j S w
    (List.replicate (lpadLen d j (rOf d t j)) ()) hd hS hSd hP (rOf d t j) hrj (by simp)
    (rOf d t j) le_rfl
  have hlevOf : levOf d t pad j = levelsL (pkPrime d S.length (setsF S)) d j S.length (psetsL d S)
      w (List.replicate (lpadLen d j (rOf d t j)) ()) (rOf d t j) := by
    unfold levOf
    rw [hPeq]
  have hbk : bParL d t.1 = bPar d k := bParL_eq d k
  unfold pkBestL pkBest
  rw [hbk]
  split_ifs with hjb
  · have hr : rOf d t j = j := by unfold rOf; rw [hbk]; simp [hjb]
    rw [hr] at hlev hlevOf
    rw [hlevOf]
    unfold localPacking
    rw [← hlev.1, List.map_map]
    congr 1
    apply List.map_congr_left
    intro Q hQ
    exact wtL_eq w Q (hlev.2 Q hQ).nodup
  · have hr : rOf d t j = j / bPar d k := by unfold rOf; rw [hbk]; simp [hjb]
    rw [hr] at hlev hlevOf
    have hcap : ∀ Q ∈ levOf d t pad j, 2 ^ Q.length ≤ lpadLen d j (rOf d t j) := by
      intro Q hQ
      rw [hlevOf] at hQ
      have hQ' : Q.toFinset ∈ levels (pkPrime d S.length (setsF S)) d j S.length
          (padA d S.length (setsF S)) (wtF w) (j / bPar d k) := by
        rw [← hlev.1]; exact List.mem_map_of_mem hQ
      have hp := levels_isPack _ _ _ _ _ _ _ Q.toFinset hQ'
      have hlen : Q.length = j / bPar d k := by
        rw [← List.toFinset_card_of_nodup (hlev.2 Q hQ).nodup]; exact hp.2.1
      have hb2 : 2 ≤ bPar d k := hbk ▸ le_max_left _ _
      have h2 : 2 * (j / bPar d k) ≤ j :=
        (Nat.mul_le_mul_right _ hb2).trans ((Nat.mul_comm _ _).le.trans (Nat.div_mul_le_self j _))
      rw [hr, hlen]
      exact two_pow_le_lpadLen d j _ hd h2
    unfold famsL sparsify
    rw [capL_of_le _ _ hcap]
    rw [hbk, hlevOf, ← hlev.1, ← freqOutL_map _ _ _ hlev.2, foldl_optMax]
    show (List.filterMap id _).max? = _
    rw [List.filterMap_map, List.filterMap_map]
    congr 1
    apply List.filterMap_congr
    intro F hF
    have hF' := mem_freqOutL hF
    simp only [Function.comp_apply, id]
    apply famBestL_eq S w j pad F (freqOutL_sorted _ _ _ F hF)
    rw [hpadlen]
    have hw := wtL_le t F hF'.1 hF'.2
    unfold bigBL gLen
    have : (j + 1) * (wtL w F + 1) ≤ (min k S.length + 1) * (S.length * wmax t + 1) :=
      Nat.mul_le_mul (by omega) (by simpa [t] using Nat.succ_le_succ hw)
    simp only [t] at this ⊢
    omega

theorem pkSolveL_eq (d : ℕ) (hd : 1 ≤ d) (t : SCT) (hS : ∀ A ∈ t.2.2.1, A.Pairwise (· < ·))
    (hSd : ∀ A ∈ t.2.2.1, A.length ≤ d) : pkSolveL d t = pkSolve d (toPack t) := by
  obtain ⟨k, W, S, w⟩ := t
  unfold pkSolveL pkSolve
  show _ = ((List.range (min k S.length + 1)).filterMap fun j =>
    pkBest d k j S.length (setsF S) (wtF w)).foldr max 0
  rw [List.map_congr_left (fun j hj => pkBestL_eq d hd k W S w hS hSd j
    (by simp only [List.mem_range] at hj; omega)), foldl_maxGetD, List.filterMap_map]
  simp

end RingCSP.Cont.Pack
