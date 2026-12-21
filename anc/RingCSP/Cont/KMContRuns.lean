module

public import RingCSP.Cont.KMDfsRuns
public import RingCSP.Cont.KMConts
public import QueryMachines.CombRuns

@[expose] public section

namespace RingCSP.Cont

open Groundwork QueryMachines

/-! ### Helpers -/

theorem dfsFrom_bound (u ℓ : ℕ) (mem : Finset ℕ → Bool) : ∀ (f : ℕ) (S : Finset ℕ) (lo : ℕ),
    S ⊆ Finset.range u → S.card ≤ ℓ → ∀ T ∈ dfsFrom u ℓ mem f S lo, T ⊆ Finset.range u ∧ T.card ≤ ℓ := by
  intro f
  induction f with
  | zero => intro S lo _ _ T hT; simp [dfsFrom] at hT
  | succ f ih =>
    intro S lo hS hc T hT
    simp only [dfsFrom, List.mem_flatMap] at hT
    obtain ⟨x, hx, hT⟩ := hT
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hx
    obtain ⟨hxu, -, hcard, -, -⟩ := hx
    have hsub : insert x S ⊆ Finset.range u :=
      Finset.insert_subset_iff.2 ⟨Finset.mem_range.2 hxu, hS⟩
    rcases List.mem_cons.1 hT with rfl | hT
    · exact ⟨hsub, hcard⟩
    · exact ih _ (x + 1) hsub hcard T hT

theorem dfsList_bound (u ℓ : ℕ) (mem : Finset ℕ → Bool) :
    ∀ T ∈ dfsList u ℓ mem, T ⊆ Finset.range u ∧ T.card ≤ ℓ := by
  intro T hT
  unfold dfsList at hT
  split_ifs at hT with hm
  · rcases List.mem_cons.1 hT with rfl | hT
    · exact ⟨Finset.empty_subset _, Nat.zero_le _⟩
    · exact dfsFrom_bound u ℓ mem (u + 1) ∅ 0 (Finset.empty_subset _) (Nat.zero_le _) T hT
  · simp at hT

theorem size_list_le' {α : Type} [HasSize α] (l : List α) (k s : ℕ) (hl : l.length ≤ k)
    (hs : ∀ x ∈ l, size x ≤ s) : size l ≤ k * (s + 1) + 1 := by
  change (l.map fun x => size x + 1).sum + 1 ≤ _
  have h1 : (l.map fun x => size x + 1).sum ≤ l.length * (s + 1) := by
    have := List.sum_le_length_nsmul (l.map fun x => size x + 1) (s + 1) (by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      have := hs x hx
      omega)
    simpa [List.length_map, smul_eq_mul] using this
  have h2 : l.length * (s + 1) ≤ k * (s + 1) := Nat.mul_le_mul_right _ hl
  omega

theorem size_nat_le {x u : ℕ} (h : x < u) : size x ≤ u := by
  change x.size + 1 ≤ u
  have : x.size ≤ x := Nat.size_le.2 Nat.lt_two_pow_self
  omega

theorem fg_len_step (u ℓ d : ℕ) (L : List (List ℕ)) (S : List ℕ) (st : List ℕ × List ℕ) :
    (fgStepL u ℓ d L S st).1.length + (fgStepL u ℓ d L S st).2.length ≤
      st.1.length + st.2.length + 1 := by
  unfold fgStepL
  by_cases hc : ℓ * d < (activeL u L st.1 st.2).length
  · rw [if_pos hc]
    rcases hch : chooseL u L st.1 st.2 with _ | v
    · simp
    · by_cases hs : S.contains v = true
      · simp only [hs, if_true]
        simp
        omega
      · simp only [hs]
        simp
        omega
  · rw [if_neg hc]
    omega

theorem fgRunL_len (u ℓ d : ℕ) (L : List (List ℕ)) (S : List ℕ) :
    (fgRunL u ℓ d L S).1.length + (fgRunL u ℓ d L S).2.length ≤ u := by
  have key : ∀ n : ℕ, ((List.range n).foldl (fun st _ => fgStepL u ℓ d L S st) (([] : List ℕ), ([] : List ℕ))).1.length +
      ((List.range n).foldl (fun st _ => fgStepL u ℓ d L S st) (([] : List ℕ), ([] : List ℕ))).2.length ≤ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      have := fg_len_step u ℓ d L S (((List.range n).foldl (fun st _ => fgStepL u ℓ d L S st) (([] : List ℕ), ([] : List ℕ))))
      omega
  exact key u

theorem contOfL_length_le (u ℓ d : ℕ) (L : List (List ℕ)) (S : List ℕ) :
    (contOfL u ℓ d L S).length ≤ 2 * u := by
  unfold contOfL
  rw [List.length_append]
  have h1 := fgRunL_len u ℓ d L S
  have h2 : (activeL u L (fgRunL u ℓ d L S).1 (fgRunL u ℓ d L S).2).length ≤ u := by
    unfold activeL
    exact (List.length_filter_le _ _).trans (by simp)
  omega

theorem size_nat_le' (x : ℕ) : size x ≤ x + 1 := by
  change x.size + 1 ≤ x + 1
  have : x.size ≤ x := Nat.size_le.2 Nat.lt_two_pow_self
  omega

theorem contQM_arith (c0 N u ℓ d S0 own0 sa sb sf Y : ℕ)
    (hown0 : own0 ≤ c0 * (N + 1) * (u + ℓ + 2) ^ c0)
    (hS0 : S0 ≤ c0 * (N + 1) * (u + ℓ + 2) ^ c0)
    (hsa : sa ≤ u + ℓ + d + 3) (hsb : sb ≤ N * (ℓ * (u + 1) + 1 + 1) + 1)
    (hsf : sf ≤ N * (2 * u * (u + 1) + 1 + 1) + 1)
    (hY : (u + ℓ + d + 2) ^ 2 ≤ Y) (hYc : (u + ℓ + 2) ^ c0 ≤ Y) :
    own0 + 1 + 1 ≤ (c0 + 10) * ((N + 1) * Y) ∧
      max (sa + S0) (max (sa + sb) sf + 1) + 1 ≤ (c0 + 10) * ((N + 1) * Y) := by
  have hMM : (u + ℓ + d + 2) ^ 2 = (u + ℓ + d + 2) * (u + ℓ + d + 2) := by ring
  have hu1 : u + 1 ≤ u + ℓ + d + 2 := by omega
  have hl1 : ℓ ≤ u + ℓ + d + 2 := by omega
  have hu0 : u ≤ u + ℓ + d + 2 := by omega
  have hlu : ℓ * (u + 1) ≤ Y := by
    have := Nat.mul_le_mul hl1 hu1
    omega
  have huu : u * (u + 1) ≤ Y := by
    have := Nat.mul_le_mul hu0 hu1
    omega
  have hMY : u + ℓ + d + 3 ≤ Y := by
    have : u + ℓ + d + 3 ≤ (u + ℓ + d + 2) * (u + ℓ + d + 2) := by nlinarith
    omega
  have hY1 : 1 ≤ Y := by
    have : 1 ≤ (u + ℓ + d + 2) ^ 2 := Nat.one_le_pow _ _ (by omega)
    omega
  have hZeq : (N + 1) * Y = N * Y + Y := by ring
  have hZ : Y ≤ (N + 1) * Y := by omega
  have hYc' : (N + 1) * (u + ℓ + 2) ^ c0 ≤ (N + 1) * Y := Nat.mul_le_mul_left _ hYc
  have hfac1 : c0 * (N + 1) * (u + ℓ + 2) ^ c0 = c0 * ((N + 1) * (u + ℓ + 2) ^ c0) := by ring
  have hc0Y := Nat.mul_le_mul_left c0 hYc'
  have hown' : own0 ≤ c0 * ((N + 1) * Y) := by omega
  have hS0' : S0 ≤ c0 * ((N + 1) * Y) := by omega
  have hNY : N * (3 * Y) ≤ 3 * ((N + 1) * Y) := by
    have : N * (3 * Y) = 3 * (N * Y) := by ring
    omega
  have hsb' : sb ≤ 3 * ((N + 1) * Y) + 1 := by
    have h3 : ℓ * (u + 1) + 1 + 1 ≤ 3 * Y := by omega
    have := Nat.mul_le_mul_left N h3
    omega
  have hsf' : sf ≤ 4 * ((N + 1) * Y) + 1 := by
    have h3 : 2 * u * (u + 1) + 1 + 1 ≤ 4 * Y := by
      have : 2 * u * (u + 1) = 2 * (u * (u + 1)) := by ring
      omega
    have := Nat.mul_le_mul_left N h3
    have h4 : N * (4 * Y) = 4 * (N * Y) := by ring
    omega
  have hZ1 : 1 ≤ (N + 1) * Y := by omega
  have hsaZ : sa ≤ (N + 1) * Y := by omega
  have hc1 : (c0 + 1) * ((N + 1) * Y) = (N + 1) * Y + c0 * ((N + 1) * Y) := by ring
  have hmono1 : (c0 + 1) * ((N + 1) * Y) ≤ (c0 + 9) * ((N + 1) * Y) :=
    Nat.mul_le_mul_right _ (by omega)
  have hmono2 : 6 * ((N + 1) * Y) ≤ (c0 + 9) * ((N + 1) * Y) :=
    Nat.mul_le_mul_right _ (by omega)
  have hmono3 : (c0 + 10) * ((N + 1) * Y) = (c0 + 9) * ((N + 1) * Y) + (N + 1) * Y := by ring
  have e1 : sa + S0 ≤ (c0 + 1) * ((N + 1) * Y) := by omega
  have e2 : sa + sb ≤ 5 * ((N + 1) * Y) := by omega
  have e3 : max (sa + sb) sf + 1 ≤ 6 * ((N + 1) * Y) := by
    have : max (sa + sb) sf ≤ 5 * ((N + 1) * Y) := max_le e2 (by omega)
    omega
  have e4 : max (sa + S0) (max (sa + sb) sf + 1) ≤ (c0 + 9) * ((N + 1) * Y) := by
    apply max_le
    · omega
    · omega
  exact ⟨by omega, by omega⟩

theorem contQM_runs : ∃ c : ℕ, ∀ (u ℓ d : ℕ) (mem : Finset ℕ → Bool),
    ∃ (own : ℕ) (Lq : List (List ℕ)) (S : ℕ),
      contQM.Runs (memO mem) (u, ℓ, d) own Lq S (contsL u ℓ d ((dfsList u ℓ mem).map sortL)) ∧
      (∀ q ∈ Lq, q.length ≤ ℓ ∧ ∀ x ∈ q, x < u) ∧
      Lq.length ≤ ((dfsList u ℓ mem).length + 1) * (u + 1) ∧
      own ≤ c * ((dfsList u ℓ mem).length + 1) * (u + ℓ + d + 2) ^ c ∧
      S ≤ c * ((dfsList u ℓ mem).length + 1) * (u + ℓ + d + 2) ^ c := by
  obtain ⟨c0, hc0⟩ := dfsQM_runs
  refine ⟨c0 + 10, fun u ℓ d mem => ?_⟩
  obtain ⟨own0, Lq0, S0, h0, hLq, hLqlen, hown0, hS0⟩ := hc0 u ℓ mem
  set N := (dfsList u ℓ mem).length with hNdef
  set L' := (dfsList u ℓ mem).map sortL with hL'def
  have hLlen : L'.length = N := List.length_map _
  -- the listing, then the containers in one step
  have hR : (QueryMachine.mapIn (fun p : ℕ × ℕ × ℕ => (p.1, p.2.1)) dfsQM).Runs (memO mem)
      (u, ℓ, d) own0 Lq0 S0 L' := QueryMachine.mapIn_reaches h0
  have hF : (QueryMachine.lift (Stepped.ofFun fun q : (ℕ × ℕ × ℕ) × List (List ℕ) =>
      contsL q.1.1 q.1.2.1 q.1.2.2 q.2)).Runs (memO mem) ((u, ℓ, d), L') 1 []
      (max (size ((u, ℓ, d), L')) (size (contsL u ℓ d L')) + 1) (contsL u ℓ d L') :=
    QueryMachine.lift_reaches (Stepped.ofFun_runs _ _)
  have hB := QueryMachine.bind_reaches hR hF
  -- sizes
  have hsa : size (u, ℓ, d) ≤ u + ℓ + d + 3 := by
    have h1 := size_nat_le' u
    have h2 := size_nat_le' ℓ
    have h3 := size_nat_le' d
    show size u + (size ℓ + size d) ≤ _
    omega
  have hsb_inner : ∀ X ∈ L', size X ≤ ℓ * (u + 1) + 1 := by
    intro X hX
    obtain ⟨T, hT, rfl⟩ := List.mem_map.1 hX
    obtain ⟨hsub, hcard⟩ := dfsList_bound u ℓ mem T hT
    refine size_list_le' (sortL T) ℓ u ?_ ?_
    · rw [sortL_length]
      exact hcard
    · intro x hx
      have hxT : x ∈ T := by
        unfold sortL at hx
        exact (Finset.mem_sort _).1 hx
      exact size_nat_le (Finset.mem_range.1 (hsub hxT))
  have hsb : size L' ≤ N * (ℓ * (u + 1) + 1 + 1) + 1 :=
    size_list_le' L' N (ℓ * (u + 1) + 1) hLlen.le hsb_inner
  have hK : ∀ K ∈ contsL u ℓ d L', K.length ≤ 2 * u ∧ ∀ x ∈ K, x < u := by
    intro K hK
    refine ⟨?_, fun x hx => contsL_lt u ℓ d L' K hK x hx⟩
    unfold contsL at hK
    obtain ⟨X, -, rfl⟩ := List.mem_map.1 hK
    exact contOfL_length_le u ℓ d L' X
  have hsf_inner : ∀ K ∈ contsL u ℓ d L', size K ≤ 2 * u * (u + 1) + 1 := by
    intro K hKm
    obtain ⟨hl, hx⟩ := hK K hKm
    exact size_list_le' K (2 * u) u hl (fun x hxK => size_nat_le (hx x hxK))
  have hsf : size (contsL u ℓ d L') ≤ N * (2 * u * (u + 1) + 1 + 1) + 1 := by
    have hlen : (contsL u ℓ d L').length ≤ N := by
      have := contsL_length_le u ℓ d L'
      rw [hLlen] at this
      exact this
    exact size_list_le' _ N (2 * u * (u + 1) + 1) hlen hsf_inner
  have hpair : size ((u, ℓ, d), L') = size (u, ℓ, d) + size L' := rfl
  have harith := contQM_arith c0 N u ℓ d S0 own0 (size (u, ℓ, d)) (size L')
    (size (contsL u ℓ d L')) ((u + ℓ + d + 2) ^ (c0 + 10)) hown0 hS0 hsa hsb hsf
    (Nat.pow_le_pow_right (by omega) (by omega))
    (calc (u + ℓ + 2) ^ c0 ≤ (u + ℓ + d + 2) ^ c0 := Nat.pow_le_pow_left (by omega) _
      _ ≤ (u + ℓ + d + 2) ^ (c0 + 10) := Nat.pow_le_pow_right (by omega) (by omega))
  refine ⟨own0 + 1 + 1, Lq0 ++ [], max (size (u, ℓ, d) + S0)
      (max (size ((u, ℓ, d), L')) (size (contsL u ℓ d L')) + 1) + 1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hpair]
    exact hB
  · simpa using hLq
  · simpa using hLqlen
  · have e : (c0 + 10) * (N + 1) * (u + ℓ + d + 2) ^ (c0 + 10) =
        (c0 + 10) * ((N + 1) * (u + ℓ + d + 2) ^ (c0 + 10)) := by ring
    rw [e]
    exact harith.1
  · have e : (c0 + 10) * (N + 1) * (u + ℓ + d + 2) ^ (c0 + 10) =
        (c0 + 10) * ((N + 1) * (u + ℓ + d + 2) ^ (c0 + 10)) := by ring
    rw [e, hpair]
    exact harith.2

end RingCSP.Cont
