module

public import RingCSP.Cont.KMDefs
public import QueryMachines.Runs

@[expose] public section

namespace RingCSP.Cont

open Groundwork QueryMachines

private theorem filter_split (P : ℕ → Prop) [DecidablePred P] (y : ℕ) :
    ∀ u, y < u → (List.range u).filter (fun x => decide (y ≤ x ∧ P x)) =
      (if P y then [y] else []) ++ (List.range u).filter (fun x => decide (y + 1 ≤ x ∧ P x)) := by
  intro u
  induction u with
  | zero => intro h; omega
  | succ u ih =>
    intro h
    rw [List.range_succ, List.filter_append, List.filter_append]
    rcases Nat.lt_or_ge y u with h' | h'
    · rw [ih h', List.append_assoc]
      congr 2
      simp only [List.filter_cons, List.filter_nil]
      by_cases hP : P u <;> simp [hP, h'.le, h']
    · have hy : y = u := by omega
      subst hy
      have e1 : (List.range y).filter (fun x => decide (y ≤ x ∧ P x)) = [] := by
        simp only [List.filter_eq_nil_iff, List.mem_range, decide_eq_true_eq, not_and]
        intro a ha h2; omega
      have e2 : (List.range y).filter (fun x => decide (y + 1 ≤ x ∧ P x)) = [] := by
        simp only [List.filter_eq_nil_iff, List.mem_range, decide_eq_true_eq, not_and]
        intro a ha h2; omega
      rw [e1, e2]
      by_cases hP : P y <;> simp [hP]

private theorem dfsFrom_succ_eq (u ℓ : ℕ) (mem : Finset ℕ → Bool) (f : ℕ) (T : Finset ℕ) (y : ℕ)
    (hy : y < u) :
    dfsFrom u ℓ mem (f + 1) T y =
      (if (insert y T).card ≤ ℓ ∧ y ∉ T ∧ mem (insert y T) = true then
        insert y T :: dfsFrom u ℓ mem f (insert y T) (y + 1) else []) ++
      dfsFrom u ℓ mem (f + 1) T (y + 1) := by
  simp only [dfsFrom]
  rw [filter_split (fun x => (insert x T).card ≤ ℓ ∧ x ∉ T ∧ mem (insert x T) = true) y u hy,
    List.flatMap_append]
  congr 1
  split_ifs <;> simp

private theorem dfsFrom_nil (u ℓ : ℕ) (mem : Finset ℕ → Bool) (f : ℕ) (T : Finset ℕ) (y : ℕ)
    (h : u ≤ y ∨ ℓ ≤ T.card) : dfsFrom u ℓ mem f T y = [] := by
  cases f with
  | zero => rfl
  | succ f =>
    simp only [dfsFrom, List.flatMap_eq_nil_iff, List.mem_filter, List.mem_range,
      decide_eq_true_eq, reduceCtorEq, imp_false, not_and]
    intro x hx h1 h2 h3
    rcases h with h | h
    · omega
    · rw [Finset.card_insert_of_notMem h3] at h2; omega

private theorem dfsFrom_good (u ℓ : ℕ) (mem : Finset ℕ → Bool) :
    ∀ f T y, ∀ X ∈ dfsFrom u ℓ mem f T y, X.card ≤ ℓ ∧ ∀ e ∈ X, e < u ∨ e ∈ T := by
  intro f
  induction f with
  | zero => intro T y X hX; simp [dfsFrom] at hX
  | succ f ih =>
    intro T y X hX
    simp only [dfsFrom, List.mem_flatMap, List.mem_filter, List.mem_range, decide_eq_true_eq,
      List.mem_cons] at hX
    obtain ⟨x, ⟨hx, -, h2, -, -⟩, hX | hX⟩ := hX
    · subst hX
      refine ⟨h2, fun e he => ?_⟩
      rw [Finset.mem_insert] at he
      rcases he with rfl | he
      · exact Or.inl hx
      · exact Or.inr he
    · obtain ⟨h1, h3⟩ := ih _ _ X hX
      refine ⟨h1, fun e he => ?_⟩
      rcases h3 e he with h | h
      · exact Or.inl h
      · rw [Finset.mem_insert] at h
        rcases h with rfl | h
        · exact Or.inl hx
        · exact Or.inr h

private theorem sortL_snoc (S : List ℕ) (y : ℕ) (hS : S.Pairwise (· < ·)) (hy : ∀ e ∈ S, e < y) :
    sortL (insert y S.toFinset) = S ++ [y] := by
  have e : insert y S.toFinset = (S ++ [y]).toFinset := by ext; simp
  have hp : (S ++ [y]).Pairwise (· < ·) := by
    rw [List.pairwise_append]
    exact ⟨hS, by simp, fun a ha b hb => by simp at hb; subst hb; exact hy a ha⟩
  rw [e, sortL, List.toFinset_sort _ hp.nodup]
  exact hp.imp le_of_lt

private theorem size_nat_le (n : ℕ) : size n ≤ n + 1 := by
  show n.size + 1 ≤ n + 1
  have : n.size ≤ n := Nat.size_le.2 Nat.lt_two_pow_self
  omega

private theorem size_list_le {α : Type} [HasSize α] (l : List α) (B : ℕ)
    (h : ∀ x ∈ l, size x ≤ B) : size l ≤ l.length * (B + 1) + 1 := by
  show (l.map fun x => size x + 1).sum + 1 ≤ _
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have := h a List.mem_cons_self
    nlinarith

/-- Good states (bounded shape) of the listing machine. -/
private def GoodSt (u ℓ N : ℕ) (s : DfsSt) : Prop :=
  s.1 = (u, ℓ) ∧ s.2.1.length ≤ ℓ + 1 ∧
  (∀ fr ∈ s.2.1, fr.1.length ≤ ℓ ∧ (∀ e ∈ fr.1, e < u) ∧ fr.2 ≤ u) ∧
  s.2.2.1.length ≤ N ∧ (∀ T ∈ s.2.2.1, T.length ≤ ℓ ∧ ∀ e ∈ T, e < u) ∧
  (∀ q, s.2.2.2.1 = some q → q.length ≤ ℓ ∧ ∀ e ∈ q, e < u)

private theorem size_natList (u ℓ K : ℕ) (hK : K = u + ℓ + 2) (T : List ℕ) (h1 : T.length ≤ ℓ)
    (h2 : ∀ e ∈ T, e < u) : size T ≤ K * K := by
  subst hK
  have := size_list_le T (u + 1) (fun x hx => (size_nat_le x).trans (by have := h2 x hx; omega))
  have : T.length * (u + 1 + 1) ≤ ℓ * (u + 2) := Nat.mul_le_mul h1 le_rfl
  nlinarith

private theorem size_good (u ℓ N : ℕ) (s : DfsSt) (h : GoodSt u ℓ N s) :
    size s ≤ 10 * (N + 1) * (u + ℓ + 2) ^ 3 := by
  obtain ⟨p, stk, acc, pend, dn⟩ := s
  obtain ⟨hp, hl, hfr, hN, hacc, hpend⟩ := h
  simp only at hp hl hfr hN hacc hpend
  subst hp
  obtain ⟨K, hK⟩ : ∃ K, K = u + ℓ + 2 := ⟨_, rfl⟩
  rw [← hK]
  have hK2 : 2 ≤ K := by omega
  have e : size (((u, ℓ), stk, acc, pend, dn) : DfsSt) =
      size (u, ℓ) + (size stk + (size acc + (size pend + size dn))) := rfl
  rw [e]
  have h1 : size (u, ℓ) ≤ K := by
    have := size_nat_le u; have := size_nat_le ℓ
    show size u + size ℓ ≤ K; omega
  have h2 : size stk ≤ K * (K * K + K + 1) + 1 := by
    have := size_list_le stk (K * K + K) (fun fr hfr' => by
      obtain ⟨a, b, c⟩ := hfr fr hfr'
      have := size_natList u ℓ K hK fr.1 a b
      have := size_nat_le fr.2
      show size fr.1 + size fr.2 ≤ _; omega)
    have : stk.length * (K * K + K + 1) ≤ K * (K * K + K + 1) := Nat.mul_le_mul (by omega) le_rfl
    omega
  have h3 : size acc ≤ N * (K * K + 1) + 1 := by
    have := size_list_le acc (K * K) (fun T hT => size_natList u ℓ K hK T (hacc T hT).1 (hacc T hT).2)
    have : acc.length * (K * K + 1) ≤ N * (K * K + 1) := Nat.mul_le_mul hN le_rfl
    omega
  have h4 : size pend ≤ K * K + 1 := by
    cases pend with
    | none => show 1 ≤ _; nlinarith
    | some q =>
      have := size_natList u ℓ K hK q (hpend q rfl).1 (hpend q rfl).2
      show size q + 1 ≤ _; omega
  have h5 : size dn = 1 := rfl
  have e3 : 10 * (N + 1) * K ^ 3 = 10 * (N * (K * K * K)) + 10 * (K * K * K) := by ring
  have hB : 2 * K ≤ K * K := Nat.mul_le_mul_right K hK2
  have hA : 2 * (K * K) ≤ K * K * K := by nlinarith
  have hD : N * (K * K + 1) ≤ N * (K * K * K) := Nat.mul_le_mul_left N (by omega)
  have hE : K * (K * K + K + 1) = K * K * K + K * K + K := by ring
  rw [e3]
  omega

private theorem pop_run (u ℓ N Smax : ℕ) (mem : Finset ℕ → Bool)
    (hB : ∀ s, GoodSt u ℓ N s → size s ≤ Smax) {b : List (List ℕ)} (S : List ℕ) (y : ℕ)
    (rest : List (List ℕ × ℕ)) (acc : List (List ℕ)) (own' : ℕ) (L' : List (List ℕ))
    (hpop : u ≤ y ∨ ℓ ≤ S.length)
    (hG : GoodSt u ℓ N (((u, ℓ), (S, y) :: rest, acc, none, false) : DfsSt))
    (hr : dfsQM.Reaches (memO mem) Smax b (((u, ℓ), rest, acc, none, false) : DfsSt) own' L') :
    dfsQM.Reaches (memO mem) Smax b (((u, ℓ), (S, y) :: rest, acc, none, false) : DfsSt)
      (1 + own') L' := by
  have e : dfsQM.step (((u, ℓ), (S, y) :: rest, acc, none, false) : DfsSt) =
      (((u, ℓ), rest, acc, none, false) : DfsSt) := by
    simp [dfsQM, dfsStep, hpop]
  rw [Nat.add_comm]
  exact .step rfl rfl (hB _ hG) (by rw [e]; exact hr)

private theorem frame_run (u ℓ N Smax : ℕ) (mem : Finset ℕ → Bool)
    (hB : ∀ s, GoodSt u ℓ N s → size s ≤ Smax) (b : List (List ℕ)) :
    ∀ (f : ℕ) (S : List ℕ) (y : ℕ) (rest : List (List ℕ × ℕ)) (acc : List (List ℕ)) (own' : ℕ)
      (L' : List (List ℕ)),
      S.Pairwise (· < ·) → (∀ e ∈ S, e < y) → S.length ≤ ℓ → y ≤ u → u + 1 ≤ f + y →
      rest.length ≤ S.length → (∀ fr ∈ rest, fr.1.length ≤ ℓ ∧ (∀ e ∈ fr.1, e < u) ∧ fr.2 ≤ u) →
      (∀ T ∈ acc, T.length ≤ ℓ ∧ ∀ e ∈ T, e < u) →
      acc.length + (dfsFrom u ℓ mem f S.toFinset y).length ≤ N →
      dfsQM.Reaches (memO mem) Smax b (((u, ℓ), rest,
        acc ++ (dfsFrom u ℓ mem f S.toFinset y).map sortL, none, false) : DfsSt) own' L' →
      ∃ (own₁ : ℕ) (L₁ : List (List ℕ)),
        own₁ ≤ (dfsFrom u ℓ mem f S.toFinset y).length * (u + 1) + (u - y) + 1 ∧
        L₁.length ≤ (dfsFrom u ℓ mem f S.toFinset y).length * u + (u - y) ∧
        (∀ q ∈ L₁, q.length ≤ ℓ ∧ ∀ e ∈ q, e < u) ∧
        dfsQM.Reaches (memO mem) Smax b (((u, ℓ), (S, y) :: rest, acc, none, false) : DfsSt)
          (own₁ + own') (L₁ ++ L') := by
  intro f
  induction f with
  | zero => intro S y rest acc own' L' _ _ _ hy hf; omega
  | succ f ihf =>
    suffices H : ∀ k y, u - y = k → ∀ (rest : List (List ℕ × ℕ)) (acc : List (List ℕ)) (own' : ℕ)
      (L' : List (List ℕ)) (S : List ℕ),
      S.Pairwise (· < ·) → (∀ e ∈ S, e < y) → S.length ≤ ℓ → y ≤ u → u + 1 ≤ f + 1 + y →
      rest.length ≤ S.length → (∀ fr ∈ rest, fr.1.length ≤ ℓ ∧ (∀ e ∈ fr.1, e < u) ∧ fr.2 ≤ u) →
      (∀ T ∈ acc, T.length ≤ ℓ ∧ ∀ e ∈ T, e < u) →
      acc.length + (dfsFrom u ℓ mem (f + 1) S.toFinset y).length ≤ N →
      dfsQM.Reaches (memO mem) Smax b (((u, ℓ), rest,
        acc ++ (dfsFrom u ℓ mem (f + 1) S.toFinset y).map sortL, none, false) : DfsSt) own' L' →
      ∃ (own₁ : ℕ) (L₁ : List (List ℕ)),
        own₁ ≤ (dfsFrom u ℓ mem (f + 1) S.toFinset y).length * (u + 1) + (u - y) + 1 ∧
        L₁.length ≤ (dfsFrom u ℓ mem (f + 1) S.toFinset y).length * u + (u - y) ∧
        (∀ q ∈ L₁, q.length ≤ ℓ ∧ ∀ e ∈ q, e < u) ∧
        dfsQM.Reaches (memO mem) Smax b (((u, ℓ), (S, y) :: rest, acc, none, false) : DfsSt)
          (own₁ + own') (L₁ ++ L') by
      intro S y rest acc own' L' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
      exact H _ y rfl rest acc own' L' S h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    intro k
    induction k with
    | zero =>
      intro y hk rest acc own' L' S h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
      have hnil : dfsFrom u ℓ mem (f + 1) S.toFinset y = [] :=
        dfsFrom_nil u ℓ mem _ _ _ (Or.inl (by omega))
      rw [hnil] at h9 h10 ⊢
      simp only [List.map_nil, List.append_nil] at h10
      refine ⟨1, [], by simp, by simp, by simp, ?_⟩
      refine pop_run u ℓ N Smax mem hB S y rest acc own' L' (Or.inl (by omega)) ?_ h10
      refine ⟨rfl, by simp; omega, ?_, by simpa using h9, h8, by simp⟩
      intro fr hfr
      rcases List.mem_cons.1 hfr with rfl | hfr
      · exact ⟨h3, fun e he => by have := h2 e he; omega, h4⟩
      · exact h7 fr hfr
    | succ k ihk =>
      intro y hk rest acc own' L' S h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
      have hyu : y < u := by omega
      have hcard : S.toFinset.card = S.length := List.toFinset_card_of_nodup h1.nodup
      have hframe : ∀ fr ∈ (S, y) :: rest, fr.1.length ≤ ℓ ∧ (∀ e ∈ fr.1, e < u) ∧ fr.2 ≤ u := by
        intro fr hfr
        rcases List.mem_cons.1 hfr with rfl | hfr
        · exact ⟨h3, fun e he => by have := h2 e he; omega, h4⟩
        · exact h7 fr hfr
      by_cases hl : ℓ ≤ S.length
      · have hnil : dfsFrom u ℓ mem (f + 1) S.toFinset y = [] :=
          dfsFrom_nil u ℓ mem _ _ _ (Or.inr (by omega))
        rw [hnil] at h9 h10 ⊢
        simp only [List.map_nil, List.append_nil] at h10
        refine ⟨1, [], by simp, by simp, by simp, ?_⟩
        refine pop_run u ℓ N Smax mem hB S y rest acc own' L' (Or.inr hl) ?_ h10
        exact ⟨rfl, by simp; omega, hframe, by simpa using h9, h8, by simp⟩
      push Not at hl
      have hyS : y ∉ S.toFinset := by
        intro h; have := h2 y (List.mem_toFinset.1 h); omega
      have hins : (insert y S.toFinset).card = S.length + 1 := by
        rw [Finset.card_insert_of_notMem hyS, hcard]
      have hsnoc : (S ++ [y]).toFinset = insert y S.toFinset := by ext; simp
      have hsort : sortL (insert y S.toFinset) = S ++ [y] := sortL_snoc S y h1 h2
      have heq := dfsFrom_succ_eq u ℓ mem f S.toFinset y hyu
      have hpw : (S ++ [y]).Pairwise (· < ·) := by
        rw [List.pairwise_append]
        exact ⟨h1, by simp, fun a ha b hb => by simp at hb; subst hb; exact h2 a ha⟩
      -- the machine: ask for `S ++ [y]`
      set s0 : DfsSt := ((u, ℓ), (S, y) :: rest, acc, none, false) with hs0
      set s1 : DfsSt := ((u, ℓ), (S, y) :: rest, acc, some (S ++ [y]), false) with hs1
      have e01 : dfsQM.step s0 = s1 := by
        simp only [hs0, hs1, dfsQM, dfsStep]
        split_ifs with h
        · omega
        · rfl
      have hG0 : GoodSt u ℓ N s0 := ⟨rfl, by simp [hs0]; omega, hframe, by simp [hs0]; omega, h8,
        by simp [hs0]⟩
      have hG1 : GoodSt u ℓ N s1 := ⟨rfl, by simp [hs1]; omega, hframe, by simp [hs1]; omega, h8, by
        intro q hq
        simp only [hs1, Option.some.injEq] at hq
        subst hq
        refine ⟨by simp; omega, fun e he => ?_⟩
        simp at he
        rcases he with he | rfl
        · have := h2 e he; omega
        · exact hyu⟩
      have hask : dfsQM.ask s1 = some (S ++ [y]) := rfl
      have hO : memO mem (S ++ [y]) = some (mem (insert y S.toFinset)) := by
        simp only [memO, hsnoc]
      have hqgood : (S ++ [y]).length ≤ ℓ ∧ ∀ e ∈ S ++ [y], e < u := by
        refine ⟨by simp; omega, fun e he => ?_⟩
        simp at he
        rcases he with he | rfl
        · have := h2 e he; omega
        · exact hyu
      cases hm : mem (insert y S.toFinset) with
      | false =>
        have hlist : dfsFrom u ℓ mem (f + 1) S.toFinset y =
            dfsFrom u ℓ mem (f + 1) S.toFinset (y + 1) := by
          rw [heq, hm]; simp
        rw [hlist] at h9 h10 ⊢
        have er : dfsQM.resume s1 false = (((u, ℓ), (S, y + 1) :: rest, acc, none, false) : DfsSt) := by
          simp [hs1, dfsQM, dfsResume]
        obtain ⟨o, L, ho, hL, hq, hr⟩ := ihk (y + 1) (by omega) rest acc own' L' S h1
          (fun e he => by have := h2 e he; omega) h3 (by omega) (by omega) h6 h7 h8 h9 h10
        refine ⟨o + 1, (S ++ [y]) :: L, ?_, ?_, ?_, ?_⟩
        · have : u - y = u - (y + 1) + 1 := by omega
          rw [this]; nlinarith
        · simp only [List.length_cons]
          have : u - y = u - (y + 1) + 1 := by omega
          rw [this]; omega
        · intro q hq'
          rcases List.mem_cons.1 hq' with rfl | hq'
          · exact hqgood
          · exact hq q hq'
        · have : o + 1 + own' = (o + own') + 1 := by ring
          rw [this]
          refine .step rfl rfl (hB _ hG0) ?_
          rw [e01]
          refine .query rfl hask (by rw [hO, hm]) (hB _ hG1) ?_
          rw [er]; exact hr
      | true =>
        have hlist : dfsFrom u ℓ mem (f + 1) S.toFinset y = insert y S.toFinset :: (dfsFrom u ℓ mem f (insert y S.toFinset) (y + 1)) ++ (dfsFrom u ℓ mem (f + 1) S.toFinset (y + 1)) := by
          rw [heq, hm]; simp [hins, hyS, hl]
        rw [hlist] at h9 h10 ⊢
        have er : dfsQM.resume s1 true = (((u, ℓ), (S ++ [y], y + 1) :: (S, y + 1) :: rest,
            acc ++ [S ++ [y]], none, false) : DfsSt) := by
          simp [hs1, dfsQM, dfsResume]
        have hCgood : ∀ T ∈ (dfsFrom u ℓ mem f (insert y S.toFinset) (y + 1)).map sortL, T.length ≤ ℓ ∧ ∀ e ∈ T, e < u := by
          intro T hT
          obtain ⟨X, hX, rfl⟩ := List.mem_map.1 hT
          obtain ⟨hc, he⟩ := dfsFrom_good u ℓ mem f _ _ X hX
          refine ⟨by simp [sortL]; exact hc, fun e he' => ?_⟩
          simp only [sortL, Finset.mem_sort] at he'
          rcases he e he' with h | h
          · exact h
          · rw [Finset.mem_insert, List.mem_toFinset] at h
            rcases h with rfl | h
            · exact hyu
            · have := h2 e h; omega
        have hacc2 : ∀ T ∈ acc ++ [S ++ [y]] ++ (dfsFrom u ℓ mem f (insert y S.toFinset) (y + 1)).map sortL, T.length ≤ ℓ ∧ ∀ e ∈ T, e < u := by
          intro T hT
          simp only [List.mem_append, List.mem_singleton] at hT
          rcases hT with (hT | rfl) | hT
          · exact h8 T hT
          · exact hqgood
          · exact hCgood T hT
        have h10' : dfsQM.Reaches (memO mem) Smax b (((u, ℓ), rest,
            (acc ++ [S ++ [y]] ++ (dfsFrom u ℓ mem f (insert y S.toFinset) (y + 1)).map sortL) ++ (dfsFrom u ℓ mem (f + 1) S.toFinset (y + 1)).map sortL, none, false) : DfsSt) own' L' := by
          convert h10 using 4
          simp [hsort]
        obtain ⟨or_, Lr, hor, hLr, hqr, hrr⟩ := ihk (y + 1) (by omega) rest
          (acc ++ [S ++ [y]] ++ (dfsFrom u ℓ mem f (insert y S.toFinset) (y + 1)).map sortL) own' L' S h1
          (fun e he => by have := h2 e he; omega) h3 (by omega) (by omega) h6 h7 hacc2
          (by simp at h9 ⊢; omega) h10'
        have hrest' : ∀ fr ∈ (S, y + 1) :: rest,
            fr.1.length ≤ ℓ ∧ (∀ e ∈ fr.1, e < u) ∧ fr.2 ≤ u := by
          intro fr hfr
          rcases List.mem_cons.1 hfr with rfl | hfr
          · exact ⟨h3, fun e he => by have := h2 e he; omega, by omega⟩
          · exact h7 fr hfr
        have hacc1 : ∀ T ∈ acc ++ [S ++ [y]], T.length ≤ ℓ ∧ ∀ e ∈ T, e < u := by
          intro T hT
          simp only [List.mem_append, List.mem_singleton] at hT
          rcases hT with hT | rfl
          · exact h8 T hT
          · exact hqgood
        have hrr' : dfsQM.Reaches (memO mem) Smax b (((u, ℓ), (S, y + 1) :: rest,
            acc ++ [S ++ [y]] ++ (dfsFrom u ℓ mem f (S ++ [y]).toFinset (y + 1)).map sortL,
            none, false) : DfsSt) (or_ + own') (Lr ++ L') := by
          rw [hsnoc]; exact hrr
        obtain ⟨oc, Lc, hoc, hLc, hqc, hrc⟩ := ihf (S ++ [y]) (y + 1) ((S, y + 1) :: rest)
          (acc ++ [S ++ [y]]) (or_ + own') (Lr ++ L') hpw
          (fun e he => by
            simp at he
            rcases he with he | rfl
            · have := h2 e he; omega
            · omega)
          (by simp; omega) (by omega) (by omega) (by simp; omega) hrest' hacc1
          (by rw [hsnoc]; simp at h9 ⊢; omega) hrr'
        rw [hsnoc] at hoc hLc
        refine ⟨oc + or_ + 1, (S ++ [y]) :: (Lc ++ Lr), ?_, ?_, ?_, ?_⟩
        · have e1 : (insert y S.toFinset :: (dfsFrom u ℓ mem f (insert y S.toFinset) (y + 1)) ++
              (dfsFrom u ℓ mem (f + 1) S.toFinset (y + 1))).length =
              (dfsFrom u ℓ mem f (insert y S.toFinset) (y + 1)).length + 1 +
              (dfsFrom u ℓ mem (f + 1) S.toFinset (y + 1)).length := by simp; omega
          rw [e1, add_mul, add_mul, one_mul]
          omega
        · have e1 : (insert y S.toFinset :: (dfsFrom u ℓ mem f (insert y S.toFinset) (y + 1)) ++
              (dfsFrom u ℓ mem (f + 1) S.toFinset (y + 1))).length =
              (dfsFrom u ℓ mem f (insert y S.toFinset) (y + 1)).length + 1 +
              (dfsFrom u ℓ mem (f + 1) S.toFinset (y + 1)).length := by simp; omega
          rw [e1, add_mul, add_mul, one_mul]
          simp only [List.length_cons, List.length_append]
          omega
        · intro q hq'
          rcases List.mem_cons.1 hq' with rfl | hq'
          · exact hqgood
          · rcases List.mem_append.1 hq' with hq' | hq'
            · exact hqc q hq'
            · exact hqr q hq'
        · have : oc + or_ + 1 + own' = (oc + (or_ + own')) + 1 := by ring
          rw [this]
          refine .step rfl rfl (hB _ hG0) ?_
          rw [e01]
          refine .query rfl hask (by rw [hO, hm]) (hB _ hG1) ?_
          rw [er]
          have : (Lc ++ Lr).append L' = Lc ++ (Lr ++ L') := List.append_assoc _ _ _
          rw [this]; exact hrc

theorem dfsQM_runs : ∃ c : ℕ, ∀ (u ℓ : ℕ) (mem : Finset ℕ → Bool),
    ∃ (own : ℕ) (Lq : List (List ℕ)) (S : ℕ),
      dfsQM.Runs (memO mem) (u, ℓ) own Lq S ((dfsList u ℓ mem).map sortL) ∧
      (∀ q ∈ Lq, q.length ≤ ℓ ∧ ∀ x ∈ q, x < u) ∧
      Lq.length ≤ ((dfsList u ℓ mem).length + 1) * (u + 1) ∧
      own ≤ c * ((dfsList u ℓ mem).length + 1) * (u + ℓ + 2) ^ c ∧
      S ≤ c * ((dfsList u ℓ mem).length + 1) * (u + ℓ + 2) ^ c := by
  refine ⟨10, fun u ℓ mem => ?_⟩
  set N := (dfsList u ℓ mem).length with hN
  have hB : ∀ s, GoodSt u ℓ N s → size s ≤ 10 * (N + 1) * (u + ℓ + 2) ^ 3 := size_good u ℓ N
  have hK3 : (u + ℓ + 2) ^ 3 ≤ (u + ℓ + 2) ^ 10 := Nat.pow_le_pow_right (by omega) (by omega)
  have hKK : (N + 1) * (u + ℓ + 2) ≤ (N + 1) * (u + ℓ + 2) ^ 10 :=
    Nat.mul_le_mul_left _ (by
      calc u + ℓ + 2 = (u + ℓ + 2) ^ 1 := (pow_one _).symm
        _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega))
  have hSz : 10 * (N + 1) * (u + ℓ + 2) ^ 3 ≤ 10 * (N + 1) * (u + ℓ + 2) ^ 10 :=
    Nat.mul_le_mul_left _ hK3
  have e10 : 10 * (N + 1) * (u + ℓ + 2) ^ 10 = 10 * ((N + 1) * (u + ℓ + 2) ^ 10) := by ring
  have hinitG : GoodSt u ℓ N (dfsInit (u, ℓ)) :=
    ⟨rfl, by simp [dfsInit], by simp [dfsInit], by simp [dfsInit], by simp [dfsInit],
      by intro q hq; simp [dfsInit] at hq; subst hq; simp⟩
  have hask : dfsQM.ask (dfsQM.init (u, ℓ)) = some [] := rfl
  cases hm : mem ∅ with
  | false =>
    have hl : dfsList u ℓ mem = [] := by simp [dfsList, hm]
    have hN0 : N = 0 := by rw [hN, hl]; rfl
    have er : dfsQM.resume (dfsQM.init (u, ℓ)) false =
        (((u, ℓ), [], [], none, true) : DfsSt) := rfl
    refine ⟨0, [[]], 10 * (N + 1) * (u + ℓ + 2) ^ 3, ?_, by simp, by simp [hN0], by simp, hSz⟩
    rw [hl]
    refine .query rfl hask (show memO mem [] = some false by simp [memO, hm]) (hB _ hinitG) ?_
    rw [er]
    exact .halt rfl (hB _ ⟨rfl, by simp, by simp, by simp, by simp, by simp⟩)
  | true =>
    have hl : dfsList u ℓ mem = ∅ :: dfsFrom u ℓ mem (u + 1) ∅ 0 := by simp [dfsList, hm]
    have hNe : N = (dfsFrom u ℓ mem (u + 1) ∅ 0).length + 1 := by rw [hN, hl]; rfl
    have hlist : (dfsList u ℓ mem).map sortL =
        [[]] ++ (dfsFrom u ℓ mem (u + 1) ([] : List ℕ).toFinset 0).map sortL := by
      rw [hl]; simp [sortL]
    have er : dfsQM.resume (dfsQM.init (u, ℓ)) true =
        (((u, ℓ), [([], 0)], [[]], none, false) : DfsSt) := rfl
    have hgoodL : ∀ T ∈ [[]] ++ (dfsFrom u ℓ mem (u + 1) ([] : List ℕ).toFinset 0).map sortL,
        T.length ≤ ℓ ∧ ∀ e ∈ T, e < u := by
      intro T hT
      simp only [List.mem_append, List.mem_singleton, List.mem_map] at hT
      rcases hT with rfl | ⟨X, hX, rfl⟩
      · simp
      · obtain ⟨hc, he⟩ := dfsFrom_good u ℓ mem _ _ _ X hX
        refine ⟨by simp [sortL]; exact hc, fun e he' => ?_⟩
        simp only [sortL, Finset.mem_sort] at he'
        rcases he e he' with h | h
        · exact h
        · simp at h
    have hfin : dfsQM.Reaches (memO mem) (10 * (N + 1) * (u + ℓ + 2) ^ 3)
        ((dfsList u ℓ mem).map sortL)
        (((u, ℓ), [], [[]] ++ (dfsFrom u ℓ mem (u + 1) ([] : List ℕ).toFinset 0).map sortL,
          none, false) : DfsSt) 1 [] := by
      have hlen : ([[]] ++ (dfsFrom u ℓ mem (u + 1) ([] : List ℕ).toFinset 0).map sortL).length
          ≤ N := by simp [hNe]
      refine .step rfl rfl (hB _ ⟨rfl, by simp, by simp, hlen, hgoodL, by simp⟩) ?_
      have es : dfsQM.step (((u, ℓ), [], [[]] ++ (dfsFrom u ℓ mem (u + 1) ([] : List ℕ).toFinset 0).map
          sortL, none, false) : DfsSt) = (((u, ℓ), [], [[]] ++ (dfsFrom u ℓ mem (u + 1)
          ([] : List ℕ).toFinset 0).map sortL, none, true) : DfsSt) := rfl
      rw [es]
      refine .halt (by rw [hlist]; rfl) (hB _ ⟨rfl, by simp, by simp, hlen, hgoodL, by simp⟩)
    obtain ⟨o, L, ho, hL, hq, hr⟩ := frame_run u ℓ N _ mem hB ((dfsList u ℓ mem).map sortL)
      (u + 1) [] 0 [] [[]] 1 [] (by simp) (by simp) (by simp) (by omega) (by omega) (by simp)
      (by simp) (by simp) (by simp [hNe]; omega) hfin
    have hD : (dfsFrom u ℓ mem (u + 1) ([] : List ℕ).toFinset 0).length + 1 = N := by
      rw [hNe]; rfl
    refine ⟨o + 1, [] :: (L ++ []), 10 * (N + 1) * (u + ℓ + 2) ^ 3, ?_, ?_, ?_, ?_, hSz⟩
    · refine .query rfl hask (show memO mem [] = some true by simp [memO, hm]) (hB _ hinitG) ?_
      rw [er]; exact hr
    · intro q hq'
      rcases List.mem_cons.1 hq' with rfl | hq'
      · simp
      · exact hq q (by simpa using hq')
    · simp only [List.length_cons, List.append_nil]
      rw [← hD]
      simp only [Nat.sub_zero] at hL
      nlinarith
    · simp only [Nat.sub_zero] at ho
      have h1 : o + 1 ≤ (N + 1) * (u + ℓ + 2) := by rw [← hD]; nlinarith
      rw [e10]; omega

end RingCSP.Cont
