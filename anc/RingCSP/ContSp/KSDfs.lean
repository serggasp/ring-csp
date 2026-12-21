module

public import RingCSP.ContSp.WhileRuns
public import RingCSP.ContSp.KSDefs
public import RingCSP.Cont.KEnum
public import RingCSP.Cont.KMContRuns

@[expose] public section

namespace RingCSP.ContSp

open Groundwork RingCSP.Cont

/-! ### Helpers (copies of the private lemmas of `Cont/KMDfsRuns.lean`) -/

private theorem K1_filter_split (P : ℕ → Prop) [DecidablePred P] (y : ℕ) :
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

private theorem K1_dfsFrom_succ_eq (u ℓ : ℕ) (mem : Finset ℕ → Bool) (f : ℕ) (T : Finset ℕ)
    (y : ℕ) (hy : y < u) :
    dfsFrom u ℓ mem (f + 1) T y =
      (if (insert y T).card ≤ ℓ ∧ y ∉ T ∧ mem (insert y T) = true then
        insert y T :: dfsFrom u ℓ mem f (insert y T) (y + 1) else []) ++
      dfsFrom u ℓ mem (f + 1) T (y + 1) := by
  simp only [dfsFrom]
  rw [K1_filter_split (fun x => (insert x T).card ≤ ℓ ∧ x ∉ T ∧ mem (insert x T) = true) y u hy,
    List.flatMap_append]
  congr 1
  split_ifs <;> simp

private theorem K1_dfsFrom_nil (u ℓ : ℕ) (mem : Finset ℕ → Bool) (f : ℕ) (T : Finset ℕ) (y : ℕ)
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

private theorem K1_sortL_snoc (S : List ℕ) (y : ℕ) (hS : S.Pairwise (· < ·))
    (hy : ∀ e ∈ S, e < y) : sortL (insert y S.toFinset) = S ++ [y] := by
  have e : insert y S.toFinset = (S ++ [y]).toFinset := by ext; simp
  have hp : (S ++ [y]).Pairwise (· < ·) := by
    rw [List.pairwise_append]
    exact ⟨hS, by simp, fun a ha b hb => by simp at hb; subst hb; exact hy a ha⟩
  rw [e, sortL, List.toFinset_sort _ hp.nodup]
  exact hp.imp le_of_lt

/-! ### Sizes of the loop states -/

private def K1_Good (u ℓ : ℕ) (stk : List DFr) : Prop :=
  stk.length ≤ ℓ + 1 ∧ ∀ fr ∈ stk, fr.1.length ≤ ℓ ∧ (∀ e ∈ fr.1, e < u) ∧ fr.2 ≤ u

private theorem K1_size_list_le {α : Type} [HasSize α] (l : List α) (B : ℕ)
    (h : ∀ x ∈ l, size x ≤ B) : size l ≤ l.length * (B + 1) + 1 := by
  show (l.map fun x => size x + 1).sum + 1 ≤ _
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have := h a List.mem_cons_self
    nlinarith

private theorem K1_size_le_of_le {a b : ℕ} (h : a ≤ b) : size a ≤ size b := by
  have := Nat.size_le_size h; simp only [size_nat]; omega

private theorem K1_size_stk (u ℓ : ℕ) (stk : List DFr) (h : K1_Good u ℓ stk) :
    size u + size ℓ + size stk ≤ (ℓ + 2) * (ℓ + 2) * (size u + size ℓ + 2) := by
  obtain ⟨hl, hfr⟩ := h
  have hf : ∀ fr ∈ stk, size fr ≤ ℓ * (size u + 1) + 1 + size u := by
    intro fr hfr'
    obtain ⟨h1, h2, h3⟩ := hfr fr hfr'
    have a := K1_size_list_le fr.1 (size u) (fun e he => K1_size_le_of_le (h2 e he).le)
    have b := K1_size_le_of_le h3
    have c : fr.1.length * (size u + 1) ≤ ℓ * (size u + 1) := Nat.mul_le_mul_right _ h1
    show size fr.1 + size fr.2 ≤ _
    omega
  have hs := K1_size_list_le stk _ hf
  have c : stk.length * (ℓ * (size u + 1) + 1 + size u + 1) ≤
      (ℓ + 1) * (ℓ * (size u + 1) + 1 + size u + 1) := Nat.mul_le_mul_right _ hl
  have hst : size stk ≤ (ℓ + 1) * (ℓ * (size u + 1) + 1 + size u + 1) + 1 := by omega
  clear hs c hf hfr hl
  generalize size u = a at *
  generalize size ℓ = b at *
  generalize size stk = z at *
  nlinarith [Nat.zero_le (ℓ * a), Nat.zero_le (ℓ * b), Nat.zero_le (ℓ * ℓ * b), Nat.zero_le (ℓ * ℓ),
    Nat.zero_le (ℓ * ℓ * a)]

private theorem K1_size_state {C γ : Type} [HasSize C] [HasSize γ] (x : C) (u ℓ : ℕ)
    (stk : List DFr) (acc : γ) (h : K1_Good u ℓ stk) :
    size ((x, ((u, ℓ), stk, acc)) : DVS C γ) ≤
      size x + (ℓ + 2) * (ℓ + 2) * (size u + size ℓ + 2) + size acc := by
  have := K1_size_stk u ℓ stk h
  show size x + ((size u + size ℓ) + (size stk + size acc)) ≤ _
  omega

private theorem K1_arith (a b k u w : ℕ) (hk : k + 1 ≤ u) :
    w + (a * (u + 1) + k + 1) * w + (b * (u + 1) + k + 1) * w ≤
      ((1 + a + b) * (u + 1) + (k + 1) + 1) * w := by
  have h : 1 + (a * (u + 1) + k + 1) + (b * (u + 1) + k + 1) ≤
      (1 + a + b) * (u + 1) + (k + 1) + 1 := by nlinarith
  nlinarith [Nat.mul_le_mul_right w h]

private abbrev K1_F {γ : Type} (vf : List ℕ → γ → γ) (acc : γ) (T : Finset ℕ) : γ :=
  vf (sortL T) acc

private theorem K1_foldl_P {γ : Type} (vf : List ℕ → γ → γ) (P : γ → Prop)
    (hPv : ∀ T acc, P acc → P (vf T acc)) :
    ∀ (l : List (Finset ℕ)) (acc : γ), P acc → P (l.foldl (K1_F vf) acc) := by
  intro l
  induction l with
  | nil => intro acc h; exact h
  | cons a l ih => intro acc h; exact ih _ (hPv _ _ h)

/-! ### Rounds of the loop -/

section rounds

variable {C γ : Type} [HasSize C] [HasSize γ]

private theorem K1_stop (O : Stepped (C × List ℕ) Bool) (V : Stepped (C × (List ℕ × γ)) γ)
    (s : DVS C γ) (B : ℕ) (hs : s.2.2.1 = []) (hB : size s + 4 ≤ B) :
    (dvLoop O V).Runs s 2 B s.2.2.2 := by
  have hsel : dvSel s = .inl s.2.2.2 := by simp [dvSel, hs]
  have h1 := Stepped.branch_runs_inl (M₂ := Stepped.branch id
      (Stepped.ofFun (Sum.inl : DVS C γ → DVS C γ ⊕ γ)) (dvQuery O V)) hsel
    (Stepped.ofFun_runs (Sum.inr : γ → DVS C γ ⊕ γ) s.2.2.2)
  have h2 := whileM_stop (dvBody O V) h1
  refine h2.mono le_rfl ?_
  have : size s.2.2.2 ≤ size s := by
    obtain ⟨a, b, c, d⟩ := s; simp only [size_prod]; omega
  simp only [size_inr]
  omega

private theorem K1_pop (O : Stepped (C × List ℕ) Bool) (V : Stepped (C × (List ℕ × γ)) γ)
    (x : C) (u ℓ : ℕ) (S : List ℕ) (y : ℕ) (rest : List DFr) (acc : γ) (B T' : ℕ) {R : γ}
    (hpop : u ≤ y ∨ ℓ ≤ S.length)
    (hB : size ((x, ((u, ℓ), (S, y) :: rest, acc)) : DVS C γ) + 5 ≤ B)
    (hc : (dvLoop O V).Runs ((x, ((u, ℓ), rest, acc)) : DVS C γ) T' B R) :
    (dvLoop O V).Runs ((x, ((u, ℓ), (S, y) :: rest, acc)) : DVS C γ) (2 + T') B R := by
  set s : DVS C γ := (x, ((u, ℓ), (S, y) :: rest, acc)) with hs
  set s' : DVS C γ := (x, ((u, ℓ), rest, acc)) with hs'
  have hsel : dvSel s = .inr (.inl s') := by simp [s, s', dvSel, hpop]
  have h0 := Stepped.branch_runs_inl (sel := id) (M₂ := dvQuery O V) (a := (.inl s' : _ ⊕ _))
    rfl (Stepped.ofFun_runs (Sum.inl : DVS C γ → DVS C γ ⊕ γ) s')
  have h1 := Stepped.branch_runs_inr (M₁ := Stepped.ofFun (Sum.inr : γ → DVS C γ ⊕ γ)) hsel h0
  have h2 := whileM_cont (dvBody O V) h1 hc
  refine h2.mono (by omega) ?_
  have : size s' ≤ size s := by
    simp only [s, s', size_prod, size_list, List.map_cons, List.sum_cons]; omega
  simp only [size_inl]
  omega

private theorem K1_no (O : Stepped (C × List ℕ) Bool) (V : Stepped (C × (List ℕ × γ)) γ)
    (x : C) (u ℓ : ℕ) (S : List ℕ) (y : ℕ) (rest : List DFr) (acc : γ) (B T' tO SO : ℕ) {R : γ}
    (hu : y < u) (hl : S.length < ℓ)
    (hq : O.Runs (x, S ++ [y]) tO SO false)
    (hB : size ((x, ((u, ℓ), (S, y) :: rest, acc)) : DVS C γ) + SO + 5 ≤ B)
    (hB' : size ((x, ((u, ℓ), (S, y + 1) :: rest, acc)) : DVS C γ) + 8 ≤ B)
    (hc : (dvLoop O V).Runs ((x, ((u, ℓ), (S, y + 1) :: rest, acc)) : DVS C γ) T' B R) :
    (dvLoop O V).Runs ((x, ((u, ℓ), (S, y) :: rest, acc)) : DVS C γ) (tO + 3 + T') B R := by
  set s : DVS C γ := (x, ((u, ℓ), (S, y) :: rest, acc)) with hs
  set s' : DVS C γ := (x, ((u, ℓ), (S, y + 1) :: rest, acc)) with hs'
  have hsel : dvSel s = .inr (.inr s) := by
    simp only [s, dvSel]; simp only [show ¬(u ≤ y ∨ ℓ ≤ S.length) by omega, ite_false]
  have hno : dvNo s = .inl s' := rfl
  have hq' : O.Runs (dvAsk s) tO SO false := hq
  have hn := Stepped.branch_runs_inr (sel := dvAns)
    (M₁ := Stepped.bind (Stepped.mapIn dvVIn V) (Stepped.ofFun dvPush))
    (a := (s, false)) rfl (Stepped.ofFun_runs dvNo s)
  have hqq := Stepped.bind_runs (Stepped.mapIn_runs (f := dvAsk) hq') hn
  have h0 := Stepped.branch_runs_inr (sel := id)
    (M₁ := Stepped.ofFun (Sum.inl : DVS C γ → DVS C γ ⊕ γ)) (M₂ := dvQuery O V)
    (a := (.inr s : _ ⊕ _)) rfl hqq
  have h1 := Stepped.branch_runs_inr (M₁ := Stepped.ofFun (Sum.inr : γ → DVS C γ ⊕ γ)) hsel h0
  rw [hno] at h1
  have h2 := whileM_cont (dvBody O V) h1 hc
  refine h2.mono (by omega) ?_
  have : size s ≤ size s' + 1 := by
    have : size y ≤ size (y + 1) := by
      have := Nat.size_le_size (show y ≤ y + 1 by omega); simp only [size_nat]; omega
    simp only [s, s', size_prod, size_list, List.map_cons, List.sum_cons] at this ⊢; omega
  simp only [size_inl]
  omega

private theorem K1_yes (O : Stepped (C × List ℕ) Bool) (V : Stepped (C × (List ℕ × γ)) γ)
    (x : C) (u ℓ : ℕ) (S : List ℕ) (y : ℕ) (rest : List DFr) (acc acc' : γ)
    (B T' tO SO tV SV : ℕ) {R : γ}
    (hu : y < u) (hl : S.length < ℓ)
    (hq : O.Runs (x, S ++ [y]) tO SO true)
    (hv : V.Runs (x, (S ++ [y], acc)) tV SV acc')
    (hB : size ((x, ((u, ℓ), (S, y) :: rest, acc)) : DVS C γ) + SO + SV + size acc' + 8 ≤ B)
    (hB' : size ((x, ((u, ℓ), (S ++ [y], y + 1) :: (S, y + 1) :: rest, acc')) : DVS C γ) + 8 ≤ B)
    (hc : (dvLoop O V).Runs
      ((x, ((u, ℓ), (S ++ [y], y + 1) :: (S, y + 1) :: rest, acc')) : DVS C γ) T' B R) :
    (dvLoop O V).Runs ((x, ((u, ℓ), (S, y) :: rest, acc)) : DVS C γ) (tO + tV + 4 + T') B R := by
  set s : DVS C γ := (x, ((u, ℓ), (S, y) :: rest, acc)) with hs
  set s' : DVS C γ := (x, ((u, ℓ), (S ++ [y], y + 1) :: (S, y + 1) :: rest, acc')) with hs'
  have hsel : dvSel s = .inr (.inr s) := by
    simp only [s, dvSel]; simp only [show ¬(u ≤ y ∨ ℓ ≤ S.length) by omega, ite_false]
  have hpush : dvPush (s, acc') = .inl s' := rfl
  have hq' : O.Runs (dvAsk s) tO SO true := hq
  have hv' : V.Runs (dvVIn s) tV SV acc' := hv
  have hm := Stepped.bind_runs (Stepped.mapIn_runs (f := dvVIn) hv') (Stepped.ofFun_runs dvPush (s, acc'))
  have hn := Stepped.branch_runs_inl (sel := dvAns) (M₂ := Stepped.ofFun dvNo)
    (a := (s, true)) rfl hm
  have hqq := Stepped.bind_runs (Stepped.mapIn_runs (f := dvAsk) hq') hn
  have h0 := Stepped.branch_runs_inr (sel := id)
    (M₁ := Stepped.ofFun (Sum.inl : DVS C γ → DVS C γ ⊕ γ)) (M₂ := dvQuery O V)
    (a := (.inr s : _ ⊕ _)) rfl hqq
  have h1 := Stepped.branch_runs_inr (M₁ := Stepped.ofFun (Sum.inr : γ → DVS C γ ⊕ γ)) hsel h0
  rw [hpush] at h1
  have h2 := whileM_cont (dvBody O V) h1 hc
  refine h2.mono (by omega) ?_
  have e : size (s, acc') = size s + size acc' := rfl
  simp only [size_inl, e]
  omega

end rounds

/-! ### The frame lemma: the loop from a frame follows `dfsFrom` -/

private theorem K1_frame {C γ : Type} [HasSize C] [HasSize γ]
    (O : Stepped (C × List ℕ) Bool) (V : Stepped (C × (List ℕ × γ)) γ) (x : C)
    (u ℓ : ℕ) (mem : Finset ℕ → Bool) (vf : List ℕ → γ → γ) (P : γ → Prop)
    (tO SO SV Sc B : ℕ) (tV : List ℕ → ℕ) (D : List (Finset ℕ))
    (hO : ∀ q : List ℕ, q.length ≤ ℓ → (∀ y ∈ q, y < u) → O.Runs (x, q) tO SO (mem q.toFinset))
    (hPv : ∀ T acc, P acc → P (vf T acc))
    (hV : ∀ T ∈ D, ∀ acc, P acc →
      V.Runs (x, (sortL T, acc)) (tV (sortL T)) (SV + size acc + size (vf (sortL T) acc))
        (vf (sortL T) acc))
    (hB : ∀ stk (acc : γ), K1_Good u ℓ stk → size acc ≤ Sc →
      size ((x, ((u, ℓ), stk, acc)) : DVS C γ) + SO + SV + 3 * Sc + 8 ≤ B) :
    ∀ (f : ℕ) (S : List ℕ) (y : ℕ) (rest : List DFr) (acc : γ) (T' : ℕ) (R : γ),
      S.Pairwise (· < ·) → (∀ e ∈ S, e < y) → S.length ≤ ℓ → y ≤ u → u + 1 ≤ f + y →
      rest.length ≤ S.length → (∀ fr ∈ rest, fr.1.length ≤ ℓ ∧ (∀ e ∈ fr.1, e < u) ∧ fr.2 ≤ u) →
      P acc → (∀ T ∈ dfsFrom u ℓ mem f S.toFinset y, T ∈ D) →
      (∀ l, l <+: dfsFrom u ℓ mem f S.toFinset y → size (l.foldl (K1_F vf) acc) ≤ Sc) →
      (dvLoop O V).Runs ((x, ((u, ℓ), rest,
        (dfsFrom u ℓ mem f S.toFinset y).foldl (K1_F vf) acc)) : DVS C γ) T' B R →
      ∃ T₁, T₁ ≤ ((dfsFrom u ℓ mem f S.toFinset y).length * (u + 1) + (u - y) + 1) * (tO + 3) +
          ((dfsFrom u ℓ mem f S.toFinset y).map fun T => tV (sortL T) + 1).sum ∧
        (dvLoop O V).Runs ((x, ((u, ℓ), (S, y) :: rest, acc)) : DVS C γ) (T₁ + T') B R := by
  intro f
  induction f with
  | zero => intro S y rest acc T' R _ _ _ hy hf; omega
  | succ f ihf =>
    suffices H : ∀ k y, u - y = k → ∀ (rest : List DFr) (acc : γ) (T' : ℕ) (R : γ) (S : List ℕ),
      S.Pairwise (· < ·) → (∀ e ∈ S, e < y) → S.length ≤ ℓ → y ≤ u → u + 1 ≤ f + 1 + y →
      rest.length ≤ S.length → (∀ fr ∈ rest, fr.1.length ≤ ℓ ∧ (∀ e ∈ fr.1, e < u) ∧ fr.2 ≤ u) →
      P acc → (∀ T ∈ dfsFrom u ℓ mem (f + 1) S.toFinset y, T ∈ D) →
      (∀ l, l <+: dfsFrom u ℓ mem (f + 1) S.toFinset y → size (l.foldl (K1_F vf) acc) ≤ Sc) →
      (dvLoop O V).Runs ((x, ((u, ℓ), rest,
        (dfsFrom u ℓ mem (f + 1) S.toFinset y).foldl (K1_F vf) acc)) : DVS C γ) T' B R →
      ∃ T₁, T₁ ≤ ((dfsFrom u ℓ mem (f + 1) S.toFinset y).length * (u + 1) + (u - y) + 1) *
            (tO + 3) + ((dfsFrom u ℓ mem (f + 1) S.toFinset y).map fun T => tV (sortL T) + 1).sum ∧
        (dvLoop O V).Runs ((x, ((u, ℓ), (S, y) :: rest, acc)) : DVS C γ) (T₁ + T') B R by
      intro S y rest acc T' R h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
      exact H _ y rfl rest acc T' R S h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
    intro k
    induction k with
    | zero =>
      intro y hk rest acc T' R S h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
      have hnil : dfsFrom u ℓ mem (f + 1) S.toFinset y = [] :=
        K1_dfsFrom_nil u ℓ mem _ _ _ (Or.inl (by omega))
      rw [hnil] at h10 h11 ⊢
      have hacc : size acc ≤ Sc := h10 [] (List.nil_prefix)
      refine ⟨2, by
        simp only [List.length_nil, zero_mul, zero_add, List.map_nil, List.sum_nil, add_zero]
        nlinarith [Nat.zero_le (u - y)], ?_⟩
      refine K1_pop O V x u ℓ S y rest acc B T' (Or.inl (by omega)) ?_ h11
      have := hB ((S, y) :: rest) acc ⟨by simp; omega, by
        intro fr hfr
        rcases List.mem_cons.1 hfr with rfl | hfr
        · exact ⟨h3, fun e he => by have := h2 e he; omega, h4⟩
        · exact h7 fr hfr⟩ hacc
      omega
    | succ k ihk =>
      intro y hk rest acc T' R S h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
      have hyu : y < u := by omega
      have hacc : size acc ≤ Sc := h10 [] List.nil_prefix
      have hcard : S.toFinset.card = S.length := List.toFinset_card_of_nodup h1.nodup
      have hframe : ∀ fr ∈ (S, y) :: rest,
          fr.1.length ≤ ℓ ∧ (∀ e ∈ fr.1, e < u) ∧ fr.2 ≤ u := by
        intro fr hfr
        rcases List.mem_cons.1 hfr with rfl | hfr
        · exact ⟨h3, fun e he => by have := h2 e he; omega, h4⟩
        · exact h7 fr hfr
      have hG0 : K1_Good u ℓ ((S, y) :: rest) := ⟨by simp; omega, hframe⟩
      have hB0 := hB _ acc hG0 hacc
      by_cases hl : ℓ ≤ S.length
      · have hnil : dfsFrom u ℓ mem (f + 1) S.toFinset y = [] :=
          K1_dfsFrom_nil u ℓ mem _ _ _ (Or.inr (by omega))
        rw [hnil] at h10 h11 ⊢
        refine ⟨2, by
          simp only [List.length_nil, zero_mul, zero_add, List.map_nil, List.sum_nil, add_zero]
          nlinarith [Nat.zero_le (u - y)], ?_⟩
        exact K1_pop O V x u ℓ S y rest acc B T' (Or.inr hl) (by omega) h11
      push Not at hl
      have hyS : y ∉ S.toFinset := by
        intro h; have := h2 y (List.mem_toFinset.1 h); omega
      have hins : (insert y S.toFinset).card = S.length + 1 := by
        rw [Finset.card_insert_of_notMem hyS, hcard]
      have hsnoc : (S ++ [y]).toFinset = insert y S.toFinset := by ext; simp
      have hsort : sortL (insert y S.toFinset) = S ++ [y] := K1_sortL_snoc S y h1 h2
      have heq := K1_dfsFrom_succ_eq u ℓ mem f S.toFinset y hyu
      have hpw : (S ++ [y]).Pairwise (· < ·) := by
        rw [List.pairwise_append]
        exact ⟨h1, by simp, fun a ha b hb => by simp at hb; subst hb; exact h2 a ha⟩
      have hqgood : (S ++ [y]).length ≤ ℓ ∧ ∀ e ∈ S ++ [y], e < u := by
        refine ⟨by simp; omega, fun e he => ?_⟩
        simp at he
        rcases he with he | rfl
        · have := h2 e he; omega
        · exact hyu
      have hq := hO (S ++ [y]) hqgood.1 hqgood.2
      rw [hsnoc] at hq
      have hrest1 : ∀ fr ∈ (S, y + 1) :: rest,
          fr.1.length ≤ ℓ ∧ (∀ e ∈ fr.1, e < u) ∧ fr.2 ≤ u := by
        intro fr hfr
        rcases List.mem_cons.1 hfr with rfl | hfr
        · exact ⟨h3, fun e he => by have := h2 e he; omega, by omega⟩
        · exact h7 fr hfr
      cases hm : mem (insert y S.toFinset) with
      | false =>
        rw [hm] at hq
        have hlist : dfsFrom u ℓ mem (f + 1) S.toFinset y =
            dfsFrom u ℓ mem (f + 1) S.toFinset (y + 1) := by
          rw [heq, hm]; simp
        rw [hlist] at h9 h10 h11 ⊢
        obtain ⟨T₁, hT₁, hr⟩ := ihk (y + 1) (by omega) rest acc T' R S h1
          (fun e he => by have := h2 e he; omega) h3 (by omega) (by omega) h6 h7 h8 h9 h10 h11
        refine ⟨tO + 3 + T₁, ?_, ?_⟩
        · have : u - y = u - (y + 1) + 1 := by omega
          rw [this]; nlinarith
        · have hG1 : K1_Good u ℓ ((S, y + 1) :: rest) := ⟨by simp; omega, hrest1⟩
          have hB1 := hB _ acc hG1 hacc
          have := K1_no O V x u ℓ S y rest acc B (T₁ + T') tO SO hyu hl hq (by omega)
            (by omega) hr
          rwa [show tO + 3 + (T₁ + T') = tO + 3 + T₁ + T' by ring] at this
      | true =>
        rw [hm] at hq
        set L1 := dfsFrom u ℓ mem f (insert y S.toFinset) (y + 1) with hL1
        set L2 := dfsFrom u ℓ mem (f + 1) S.toFinset (y + 1) with hL2
        have hlist : dfsFrom u ℓ mem (f + 1) S.toFinset y = insert y S.toFinset :: L1 ++ L2 := by
          rw [heq, hm]; simp [hins, hyS, hl]
        rw [hlist] at h9 h10 h11 ⊢
        have hTD : insert y S.toFinset ∈ D := h9 _ (by simp)
        have hfold : ∀ l, (insert y S.toFinset :: L1 ++ l).foldl (K1_F vf) acc =
            l.foldl (K1_F vf) (L1.foldl (K1_F vf) (vf (S ++ [y]) acc)) := by
          intro l
          rw [List.foldl_append, List.foldl_cons]
          simp only [K1_F, hsort]
        have hfold1 : ∀ l, (insert y S.toFinset :: l).foldl (K1_F vf) acc =
            l.foldl (K1_F vf) (vf (S ++ [y]) acc) := by
          intro l
          rw [List.foldl_cons]
          simp only [K1_F, hsort]
        have hacc' : size (vf (S ++ [y]) acc) ≤ Sc := by
          have := h10 [insert y S.toFinset] (List.cons_prefix_cons.2 ⟨rfl, List.nil_prefix⟩)
          rwa [hfold1 []] at this
        have hP' : P (vf (S ++ [y]) acc) := hPv _ _ h8
        rw [hfold L2] at h11
        obtain ⟨Tr, hTr, hrr⟩ := ihk (y + 1) (by omega) rest
          (L1.foldl (K1_F vf) (vf (S ++ [y]) acc)) T' R S h1
          (fun e he => by have := h2 e he; omega) h3 (by omega) (by omega) h6 h7
          (K1_foldl_P vf P hPv L1 _ hP') (fun T hT => h9 T (List.mem_append_right _ hT))
          (fun l hl' => by
            have := h10 (insert y S.toFinset :: L1 ++ l) ((List.prefix_append_right_inj _).2 hl')
            rwa [hfold l] at this) h11
        have ihf' := ihf (S ++ [y]) (y + 1)
        rw [hsnoc] at ihf'
        obtain ⟨Tc, hTc, hrc⟩ := ihf' ((S, y + 1) :: rest) (vf (S ++ [y]) acc) (Tr + T') R hpw
          (fun e he => by
            simp at he
            rcases he with he | rfl
            · have := h2 e he; omega
            · omega)
          (by simp; omega) (by omega) (by omega) (by simp; omega) hrest1 hP'
          (fun T hT => h9 T (List.mem_append_left _ (List.mem_cons_of_mem _ hT)))
          (fun l hl' => by
            have := h10 (insert y S.toFinset :: l)
              (List.cons_prefix_cons.2 ⟨rfl, hl'.trans (List.prefix_append _ _)⟩)
            rwa [hfold1 l] at this) hrr
        have hv := hV _ hTD acc h8
        rw [hsort] at hv
        have hG2 : K1_Good u ℓ ((S ++ [y], y + 1) :: (S, y + 1) :: rest) := by
          refine ⟨by simp; omega, ?_⟩
          intro fr hfr
          rcases List.mem_cons.1 hfr with rfl | hfr
          · exact ⟨hqgood.1, hqgood.2, by omega⟩
          · exact hrest1 fr hfr
        have hB2 := hB _ _ hG2 hacc'
        have hy := K1_yes O V x u ℓ S y rest acc (vf (S ++ [y]) acc) B (Tc + (Tr + T')) tO SO
          (tV (S ++ [y])) (SV + size acc + size (vf (S ++ [y]) acc)) hyu hl hq hv (by omega)
          (by omega) hrc
        refine ⟨tO + tV (S ++ [y]) + 4 + Tc + Tr, ?_, ?_⟩
        · have ha := K1_arith L1.length L2.length (u - (y + 1)) u (tO + 3) (by omega)
          have e1 : u - y = u - (y + 1) + 1 := by omega
          rw [e1]
          simp only [List.cons_append, List.length_cons, List.length_append, List.map_cons,
            List.map_append, List.sum_cons, List.sum_append, hsort]
          have e2 : (L1.length + L2.length + 1) = 1 + L1.length + L2.length := by ring
          rw [e2]
          nlinarith
        · rwa [show tO + tV (S ++ [y]) + 4 + Tc + Tr + T' = tO + tV (S ++ [y]) + 4 + (Tc + (Tr + T'))
            by ring]

/-- **K1.** The depth-first visitor: the members of `𝒮_{≤ℓ}` in the order of `dfsList`, each
visited by `V` (on the invariant `P` of the accumulator). -/
theorem dfsVisitM_runs : ∃ c : ℕ, ∀ {C γ : Type} [HasSize C] [HasSize γ]
    (O : Stepped (C × List ℕ) Bool) (V : Stepped (C × (List ℕ × γ)) γ) (x : C) (u ℓ : ℕ)
    (mem : Finset ℕ → Bool) (vf : List ℕ → γ → γ) (P : γ → Prop) (acc₀ : γ)
    (tO SO SV Sc : ℕ) (tV : List ℕ → ℕ),
    (∀ q : List ℕ, q.length ≤ ℓ → (∀ y ∈ q, y < u) → O.Runs (x, q) tO SO (mem q.toFinset)) →
    P acc₀ → (∀ T acc, P acc → P (vf T acc)) →
    (∀ T ∈ dfsList u ℓ mem, ∀ acc, P acc →
      V.Runs (x, (sortL T, acc)) (tV (sortL T)) (SV + size acc + size (vf (sortL T) acc))
        (vf (sortL T) acc)) →
    (∀ l, l <+: dfsList u ℓ mem → size (l.foldl (fun acc T => vf (sortL T) acc) acc₀) ≤ Sc) →
    ∃ T S : ℕ, (dfsVisitM O V).Runs (x, ((u, ℓ), acc₀)) T S
        ((dfsList u ℓ mem).foldl (fun acc T => vf (sortL T) acc) acc₀) ∧
      T ≤ c * ((dfsList u ℓ mem).length + 1) * (u + 2) * (tO + 2) +
        c * ((dfsList u ℓ mem).map fun T => tV (sortL T) + 1).sum ∧
      S ≤ c * (size x + SO + SV + Sc + (ℓ + 2) * (ℓ + 2) * (size u + size ℓ + 2)) := by
  refine ⟨40, ?_⟩
  intro C γ _ _ O V x u ℓ mem vf P acc₀ tO SO SV Sc tV hO hP hPv hV hS
  set Q := (ℓ + 2) * (ℓ + 2) * (size u + size ℓ + 2) with hQ
  have hQ1 : 1 ≤ Q := by
    have : 0 < Q := by rw [hQ]; positivity
    omega
  set B := size x + Q + SO + SV + 4 * Sc + 20 with hBdef
  have hB : ∀ stk (acc : γ), K1_Good u ℓ stk → size acc ≤ Sc →
      size ((x, ((u, ℓ), stk, acc)) : DVS C γ) + SO + SV + 3 * Sc + 8 ≤ B := by
    intro stk acc hg ha
    have := K1_size_state x u ℓ stk acc hg
    omega
  set a : C × ((ℕ × ℕ) × γ) := (x, ((u, ℓ), acc₀)) with ha
  have hacc0 : size acc₀ ≤ Sc := hS [] List.nil_prefix
  have hsa : size a ≤ size x + Q + Sc := by
    have : size u + size ℓ ≤ Q := by
      have := K1_size_stk u ℓ [] ⟨by simp, by simp⟩
      omega
    show size x + ((size u + size ℓ) + size acc₀) ≤ _
    omega
  have hq0 := hO [] (by simp) (by simp)
  have e0 : ([] : List ℕ).toFinset = ∅ := rfl
  rw [e0] at hq0
  have hq0' : O.Runs (dvRootAsk a) tO SO (mem ∅) := hq0
  cases hm : mem ∅ with
  | false =>
    rw [hm] at hq0'
    have hl : dfsList u ℓ mem = [] := by simp [dfsList, hm]
    have h1 := Stepped.bind_runs (Stepped.mapIn_runs (f := dvRootAsk) hq0')
      (Stepped.branch_runs_inr (sel := dvStart)
        (M₁ := Stepped.bind (Stepped.mapIn dvRootIn V) (Stepped.mapIn dvRootSt (dvLoop O V)))
        (a := (a, false)) rfl (Stepped.ofFun_runs (fun a : C × ((ℕ × ℕ) × γ) => a.2.2) a))
    rw [hl]
    refine ⟨_, _, h1, ?_, ?_⟩
    · simp only [List.length_nil, zero_add, mul_one, List.map_nil, List.sum_nil, mul_zero,
        add_zero]
      nlinarith
    · have : size a.2.2 ≤ size a := by
        show size acc₀ ≤ size x + ((size u + size ℓ) + size acc₀); omega
      have : max (size a) (size a.2.2) = size a := max_eq_left this
      rw [this]
      have h40 : 40 * (size x + SO + SV + Sc + Q) = 40 * size x + 40 * SO + 40 * SV + 40 * Sc + 40 * Q :=
        by ring
      rw [h40]
      omega
  | true =>
    rw [hm] at hq0'
    have hl : dfsList u ℓ mem = ∅ :: dfsFrom u ℓ mem (u + 1) ∅ 0 := by simp [dfsList, hm]
    have hsort0 : sortL (∅ : Finset ℕ) = [] := by simp [sortL]
    have hmem0 : (∅ : Finset ℕ) ∈ dfsList u ℓ mem := by rw [hl]; exact List.mem_cons_self
    have hv := hV ∅ hmem0 acc₀ hP
    rw [hsort0] at hv
    have hv' : V.Runs (dvRootIn a) (tV []) (SV + size acc₀ + size (vf [] acc₀)) (vf [] acc₀) := hv
    set L := dfsFrom u ℓ mem (u + 1) ∅ 0 with hL
    have hfold1 : ∀ l, ((∅ : Finset ℕ) :: l).foldl (K1_F vf) acc₀ = l.foldl (K1_F vf) (vf [] acc₀) := by
      intro l; rw [List.foldl_cons]; simp only [K1_F, hsort0]
    have hacc1 : size (vf [] acc₀) ≤ Sc := by
      have := hS [∅] (by rw [hl]; exact List.cons_prefix_cons.2 ⟨rfl, List.nil_prefix⟩)
      rwa [hfold1 []] at this
    have hfin : size (L.foldl (K1_F vf) (vf [] acc₀)) ≤ Sc := by
      have := hS (∅ :: L) (by rw [hl])
      rwa [hfold1 L] at this
    have hstop := K1_stop O V ((x, ((u, ℓ), [], L.foldl (K1_F vf) (vf [] acc₀))) : DVS C γ) B rfl
      (by have := hB [] _ ⟨by simp, by simp⟩ hfin; omega)
    have hfr := K1_frame O V x u ℓ mem vf P tO SO SV Sc B tV (dfsList u ℓ mem) hO hPv hV hB
      (u + 1) [] 0 [] (vf [] acc₀) 2 (L.foldl (K1_F vf) (vf [] acc₀))
    rw [e0] at hfr
    obtain ⟨T₁, hT₁, hrun⟩ := hfr (by simp) (by simp) (by simp) (by omega) (by omega) (by simp)
      (by simp) (hPv _ _ hP) (fun T hT => by rw [hl]; exact List.mem_cons_of_mem _ hT)
      (fun l hl' => by
        have := hS (∅ :: l) (by rw [hl]; exact List.cons_prefix_cons.2 ⟨rfl, hl'⟩)
        rwa [hfold1 l] at this) hstop
    rw [← hL] at hT₁
    have hrun' : (dvLoop O V).Runs (dvRootSt (a, vf [] acc₀)) (T₁ + 2) B
        (L.foldl (K1_F vf) (vf [] acc₀)) := hrun
    have h1 := Stepped.bind_runs (Stepped.mapIn_runs (f := dvRootAsk) hq0')
      (Stepped.branch_runs_inl (sel := dvStart)
        (M₂ := Stepped.ofFun fun a : C × ((ℕ × ℕ) × γ) => a.2.2)
        (a := (a, true)) rfl
        (Stepped.bind_runs (Stepped.mapIn_runs (f := dvRootIn) hv')
          (Stepped.mapIn_runs (f := dvRootSt) hrun')))
    have eres : (dfsList u ℓ mem).foldl (fun acc T => vf (sortL T) acc) acc₀ =
        L.foldl (K1_F vf) (vf [] acc₀) := by rw [hl]; exact hfold1 L
    rw [eres]
    refine ⟨_, _, h1, ?_, ?_⟩
    · rw [hl]
      simp only [List.length_cons, List.map_cons, List.sum_cons, hsort0, Nat.sub_zero] at hT₁ ⊢
      have hw : (L.length * (u + 1) + u + 1) * (tO + 3) ≤
          2 * ((L.length + 1 + 1) * (u + 2) * (tO + 2)) := by
        have e1 : L.length * (u + 1) + u + 1 = (L.length + 1) * (u + 1) := by ring
        rw [e1]
        have a1 : (L.length + 1) * (u + 1) ≤ (L.length + 1 + 1) * (u + 2) :=
          Nat.mul_le_mul (by omega) (by omega)
        have a2 : tO + 3 ≤ 2 * (tO + 2) := by omega
        calc (L.length + 1) * (u + 1) * (tO + 3)
            ≤ (L.length + 1 + 1) * (u + 2) * (2 * (tO + 2)) := Nat.mul_le_mul a1 a2
          _ = 2 * ((L.length + 1 + 1) * (u + 2) * (tO + 2)) := by ring
      have hw2 : tO + 2 ≤ (L.length + 1 + 1) * (u + 2) * (tO + 2) := by
        have : 1 ≤ (L.length + 1 + 1) * (u + 2) := Nat.one_le_iff_ne_zero.2 (by positivity)
        nlinarith
      have e2 : 40 * (L.length + 1 + 1) * (u + 2) * (tO + 2) =
          40 * ((L.length + 1 + 1) * (u + 2) * (tO + 2)) := by ring
      rw [e2, Nat.mul_add 40]
      omega
    · have h40 : 40 * (size x + SO + SV + Sc + Q) =
          40 * size x + 40 * SO + 40 * SV + 40 * Sc + 40 * Q := by ring
      rw [h40]
      simp only [Nat.add_le_add_iff_right] at *
      omega

end RingCSP.ContSp
