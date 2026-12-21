module

public import RingCSP.Sparse3.CHeavyRuns
public import RingCSP.ContSp.KSDfs
public import RingCSP.Sparse2.LTopRuns

@[expose] public section

namespace RingCSP.Sparse3

open Finset Groundwork QueryMachines RingCSPSpecSparsify RingCSP.Cont RingCSP.ContSp RingCSP.Sparse

/-- The closed visitor. -/
def CListRuns_V (O : List ℕ → Option Bool) : Stepped (CP × (List ℕ × CAcc)) CAcc :=
  Stepped.branch cvSel
    (Stepped.bind (Stepped.mapIn (fun p : CP × (List ℕ × CAcc) => (p.1, p.2.1)) (hcontQ.close O))
      (Stepped.ofFun fun q : (CP × (List ℕ × CAcc)) × List ℕ => Sparse2.pickUpd q.1.2.2 q.2))
    (Stepped.ofFun (id : CAcc → CAcc))

theorem CListRuns_close (O : List ℕ → Option Bool) : contListQ.close O =
    Stepped.mapOut (Stepped.mapIn clIn
      (dfsVisitM (Stepped.ofOption fun p : CP × List ℕ => O p.2) (CListRuns_V O)))
      (fun acc : CAcc => acc.2.2) := by
  simp only [contListQ, cvQ, CListRuns_V, QueryMachine.close_mapOut, QueryMachine.close_mapIn,
    CQClose_dfs, QueryMachine.close_branch, QueryMachine.close_bind, QueryMachine.close_lift]

theorem CListRuns_foldF {α β γ : Type} (p : α → Prop) [DecidablePred p] (f : α → β)
    (g : γ → β → γ) : ∀ (l : List α) (a : γ),
    l.foldl (fun acc T => if p T then g acc (f T) else acc) a =
      ((l.filter fun T => decide (p T)).map f).foldl g a
  | [], _ => rfl
  | T :: l, a => by
    by_cases h : p T
    · simp only [List.foldl_cons, List.filter_cons, h, ite_true, decide_true, List.map_cons]
      exact CListRuns_foldF p f g l _
    · simp only [List.foldl_cons, List.filter_cons, h, ite_false, decide_false]
      exact CListRuns_foldF p f g l _

theorem CListRuns_contSub (u : ℕ) (𝒜 : Finset (Finset ℕ)) (d : ℝ) (Y : Finset ℕ)
    (hY : Y ⊆ range u) : Containers_C (range u) 𝒜 d Y ⊆ range u := by
  unfold Containers_C
  split_ifs
  · exact Finset.filter_subset _ _
  · exact hY

theorem CListRuns_sizeSort (u : ℕ) (Y : Finset ℕ) (hY : Y ⊆ range u) :
    size (Y.sort (· ≤ ·)) ≤ u * (u + 1) + 1 := by
  have hp : (Y.sort (· ≤ ·)).Pairwise (· < ·) := (Finset.sortedLT_sort _).pairwise
  have hu : ∀ y ∈ Y.sort (· ≤ ·), y < u := fun y hy =>
    Finset.mem_range.1 (hY ((Finset.mem_sort _).1 hy))
  exact CHeavyRuns_sizeL u u _ (CHeavyRuns_lenLt u _ hp hu) hu

theorem CListRuns_arT (c0 KH n u T : ℕ)
    (h : T ≤ c0 * (n + 1) * (u + 2) * (1 + 2) + c0 * (n * (KH * (n + 1) * (u + 2) ^ 3 + 2 + 1))) :
    T ≤ (c0 * (KH + 6)) * (n + 1) ^ 2 * (u + 2) ^ 4 := by
  have h1 : (n + 1) * (u + 2) ≤ (n + 1) ^ 2 * (u + 2) ^ 4 := by
    have a1 : n + 1 ≤ (n + 1) ^ 2 := by nlinarith
    have a2 : u + 2 ≤ (u + 2) ^ 4 := by
      have : 1 ≤ (u + 2) ^ 3 := Nat.one_le_pow _ _ (by omega)
      calc u + 2 = (u + 2) * 1 := by ring
        _ ≤ (u + 2) * (u + 2) ^ 3 := Nat.mul_le_mul_left _ this
        _ = (u + 2) ^ 4 := by ring
    exact Nat.mul_le_mul a1 a2
  have h2 : n * (KH * (n + 1) * (u + 2) ^ 3) ≤ KH * ((n + 1) ^ 2 * (u + 2) ^ 4) := by
    have : n * (KH * (n + 1) * (u + 2) ^ 3) = KH * (n * (n + 1) * (u + 2) ^ 3) := by ring
    rw [this]; apply Nat.mul_le_mul_left
    have : (n + 1) ^ 2 * (u + 2) ^ 4 = ((n + 1) * (n + 1) * (u + 2) ^ 3) * (u + 2) := by ring
    rw [this]
    calc n * (n + 1) * (u + 2) ^ 3 ≤ (n + 1) * (n + 1) * (u + 2) ^ 3 := by gcongr; omega
      _ ≤ _ := Nat.le_mul_of_pos_right _ (by omega)
  have h3 : n * 3 ≤ 3 * ((n + 1) ^ 2 * (u + 2) ^ 4) := by nlinarith
  have e : c0 * (KH + 6) * (n + 1) ^ 2 * (u + 2) ^ 4 =
      c0 * (KH * ((n + 1) ^ 2 * (u + 2) ^ 4) + 6 * ((n + 1) ^ 2 * (u + 2) ^ 4)) := by ring
  have e2 : c0 * (n + 1) * (u + 2) * (1 + 2) + c0 * (n * (KH * (n + 1) * (u + 2) ^ 3 + 2 + 1)) =
      c0 * (3 * ((n + 1) * (u + 2)) + n * 3 + n * (KH * (n + 1) * (u + 2) ^ 3)) := by ring
  rw [e2] at h
  rw [e]
  have : 3 * ((n + 1) * (u + 2)) + n * 3 + n * (KH * (n + 1) * (u + 2) ^ 3) ≤
      KH * ((n + 1) ^ 2 * (u + 2) ^ 4) + 6 * ((n + 1) ^ 2 * (u + 2) ^ 4) := by omega
  exact h.trans (Nat.mul_le_mul_left c0 this)

theorem CListRuns_arS (c0 KH W A : ℕ) (hW : 2 ≤ W)
    (h : A ≤ W + (W + W * W + 2) + (W + W * W + KH * W ^ 4 + W * W + 10) + (W + W + W * W + 1) +
      W * W * (2 * W)) :
    c0 * A ≤ (c0 * (KH + 30)) * W ^ 5 := by
  have hX1 : W ≤ W * W := by nlinarith
  have hX2 : W * W ≤ W * W * W := by nlinarith
  have hX3 : W * W * W ≤ W ^ 4 := by
    rw [show W ^ 4 = W * W * W * W by ring]; nlinarith
  have hX0 : 16 ≤ W ^ 4 := by
    have : 2 ^ 4 ≤ W ^ 4 := Nat.pow_le_pow_left hW 4
    simpa using this
  have hX4 : W ^ 4 ≤ W ^ 5 := by
    rw [show W ^ 5 = W ^ 4 * W by ring]; nlinarith
  have e : W * W * (2 * W) = 2 * (W * W * W) := by ring
  have hA : A ≤ (KH + 30) * W ^ 5 := by
    have : KH * W ^ 4 ≤ KH * W ^ 5 := Nat.mul_le_mul_left _ hX4
    rw [show (KH + 30) * W ^ 5 = KH * W ^ 5 + 30 * W ^ 5 by ring]
    omega
  calc c0 * A ≤ c0 * ((KH + 30) * W ^ 5) := Nat.mul_le_mul_left _ hA
    _ = _ := by ring

theorem CListRuns_main : ∃ c : ℕ, ∀ (u ℓ dn dd i : ℕ) (𝒮 : Finset (Finset ℕ)),
    1 ≤ ℓ → 1 ≤ dd → dd ≤ dn → (∀ S ∈ 𝒮, S ⊆ range u) → (∀ S ∈ 𝒮, ∀ T ⊆ S, T ∈ 𝒮) →
    ∃ T S : ℕ, (contListQ.close (contOracle u ℓ 𝒮)).Runs (u, ℓ, dn, dd, i) T S
        (((contSpecL u ℓ dn dd 𝒮)[i]?).map fun C => C.sort (· ≤ ·)) ∧
      T ≤ c * ((𝒮.filter fun S => S.card ≤ ℓ).card + 1) ^ 2 * (u + 2) ^ 4 ∧
      S ≤ c * (u + size ℓ + size dn + size dd + size i + 2) ^ 5 := by
  obtain ⟨c0, hc0⟩ := dfsVisitM_runs
  obtain ⟨KH, hKH⟩ := CHeavyRuns_main
  refine ⟨c0 * (KH + 6) + c0 * (KH + 30), ?_⟩
  intro u ℓ dn dd i 𝒮 hℓ hdd hdn hsub hdown
  rw [CListRuns_close]
  set W := u + size ℓ + size dn + size dd + size i + 2 with hW
  set n := (𝒮.filter fun S => S.card ≤ ℓ).card with hn
  set ctx : CP := (u, ℓ, dn, dd) with hctx
  set 𝒜 := 𝒮.filter fun S => S.card = ℓ with h𝒜
  set O := contOracle u ℓ 𝒮 with hO
  set ℓ' := min ℓ u with hℓ'
  have hsdn : 1 ≤ size dn := by simp only [size_nat]; omega
  have hsdd : 1 ≤ size dd := by simp only [size_nat]; omega
  have hsl : 1 ≤ size ℓ := by simp only [size_nat]; omega
  have hsi : 1 ≤ size i := by simp only [size_nat]; omega
  have hsu : size u ≤ u + 1 := by
    simp only [size_nat]; have : Nat.size u ≤ u := (Nat.size_le).2 Nat.lt_two_pow_self; omega
  have hW2 : 2 ≤ W := by omega
  have hsctx : size ctx ≤ W := by simp only [hctx, size_prod]; omega
  have hQ : u * (u + 1) + 1 ≤ W * W := by nlinarith
  obtain ⟨hlen, hmemD⟩ := CHeavy_dfs u ℓ 𝒮 hsub hdown
  set D := dfsList u ℓ' (memOf 𝒮) with hD
  have hlen' : D.length = n := hlen
  have hTsub : ∀ T ∈ D, T ⊆ range u := fun T hT => hsub T ((hmemD T).1 hT).1
  -- the visitor function
  set f : Finset ℕ → List ℕ := fun T => (Containers_C (range u) 𝒜 ((dn : ℝ) / dd) T).sort (· ≤ ·)
    with hf
  set vf : List ℕ → CAcc → CAcc := fun L acc =>
    if L.length ≤ ℓ - 1 then Sparse2.pickUpd acc (f L.toFinset) else acc with hvf
  have hfold : ∀ (l : List (Finset ℕ)) (a : CAcc), l.foldl (fun acc T => vf (sortL T) acc) a =
      ((l.filter fun T => decide (T.card ≤ ℓ - 1)).map f).foldl Sparse2.pickUpd a := by
    intro l a
    have : (fun acc T => vf (sortL T) acc) =
        (fun (acc : CAcc) (T : Finset ℕ) => if T.card ≤ ℓ - 1 then Sparse2.pickUpd acc (f T) else acc) := by
      funext acc T
      simp only [hvf, sortL, Finset.length_sort, Finset.sort_toFinset]
    rw [this]
    exact CListRuns_foldF (fun T : Finset ℕ => T.card ≤ ℓ - 1) f Sparse2.pickUpd l a
  -- the oracle
  have hOr : ∀ q : List ℕ, q.length ≤ ℓ' → (∀ y ∈ q, y < u) →
      (Stepped.ofOption fun p : CP × List ℕ => O p.2).Runs (ctx, q) 1 (W + W * W + 2)
        (memOf 𝒮 q.toFinset) := by
    intro q hl hq
    have hl' : q.length ≤ ℓ := le_trans hl (min_le_left _ _)
    have hg : (fun p : CP × List ℕ => O p.2) (ctx, q) = some (memOf 𝒮 q.toFinset) := by
      show contOracle u ℓ 𝒮 q = _
      rw [contOracle]
      split_ifs with h
      · rfl
      · exact absurd ⟨hl', hq⟩ h
    refine (Stepped.ofOption_runs (g := fun p : CP × List ℕ => O p.2) (a := (ctx, q)) hg).mono
      le_rfl ?_
    have h1 := CHeavyRuns_sizeL u ℓ' q hl hq
    have h2 : ℓ' * (u + 1) + 1 ≤ W * W := by
      have : ℓ' ≤ u := min_le_right _ _
      nlinarith
    have : max (size (ctx, q)) (size (memOf 𝒮 q.toFinset)) ≤ W + W * W + 1 :=
      max_le (by show size ctx + size q ≤ _; omega) (by rw [size_bool]; omega)
    omega
  -- the visitor runs
  set SV := W + W * W + KH * W ^ 4 + W * W + 10 with hSV
  set tV : List ℕ → ℕ := fun _ => KH * (n + 1) * (u + 2) ^ 3 + 2 with htV
  have hV : ∀ T ∈ D, ∀ acc : CAcc, True →
      (CListRuns_V O).Runs (ctx, (sortL T, acc)) (tV (sortL T))
        (SV + size acc + size (vf (sortL T) acc)) (vf (sortL T) acc) := by
    intro T hT acc _
    have hTu := hTsub T hT
    have hp : (sortL T).Pairwise (· < ·) := (Finset.sortedLT_sort _).pairwise
    have hu : ∀ y ∈ sortL T, y < u := fun y hy =>
      Finset.mem_range.1 (hTu ((Finset.mem_sort _).1 hy))
    have hsL : size (sortL T) ≤ W * W := (CListRuns_sizeSort u T hTu).trans hQ
    by_cases hc : (sortL T).length ≤ ℓ - 1
    · obtain ⟨Th, Sh, hrh, hTh, hSh⟩ := hKH u ℓ dn dd 𝒮 (sortL T) hℓ hdd hdn hsub hdown hp hu
      have hres : (Containers_C (range u) (𝒮.filter fun S => S.card = ℓ) ((dn : ℝ) / dd)
          (sortL T).toFinset).sort (· ≤ ·) = f (sortL T).toFinset := rfl
      rw [hres] at hrh
      have hTh' : Th ≤ KH * (n + 1) * (u + 2) ^ 3 := hTh
      have hsel : cvSel (ctx, (sortL T, acc)) = .inl (ctx, (sortL T, acc)) := by
        simp only [cvSel, hctx]; rw [if_pos hc]
      have hr := Stepped.branch_runs_inl (M₂ := Stepped.ofFun (id : CAcc → CAcc)) hsel
        (Stepped.bind_runs
          (Stepped.mapIn_runs (f := fun p : CP × (List ℕ × CAcc) => (p.1, p.2.1))
            (a := (ctx, (sortL T, acc))) hrh)
          (Stepped.ofFun_runs (fun q : (CP × (List ℕ × CAcc)) × List ℕ => Sparse2.pickUpd q.1.2.2 q.2)
            ((ctx, (sortL T, acc)), f (sortL T).toFinset)))
      have hv : vf (sortL T) acc = Sparse2.pickUpd acc (f (sortL T).toFinset) := by
        simp only [hvf]; rw [if_pos hc]
      rw [hv]
      refine hr.mono ?_ ?_
      · simp only [htV]; omega
      · have hTf : (sortL T).toFinset ⊆ range u := by
          rw [sortL, Finset.sort_toFinset]; exact hTu
        have hsf : size (f (sortL T).toFinset) ≤ W * W :=
          (CListRuns_sizeSort u _ (CListRuns_contSub u 𝒜 _ _ hTf)).trans hQ
        have hW4 : (u + size ℓ + size dn + size dd + 2) ^ 4 ≤ W ^ 4 :=
          Nat.pow_le_pow_left (by omega) 4
        have hSh' : Sh ≤ KH * W ^ 4 := hSh.trans (Nat.mul_le_mul_left _ hW4)
        have e1 : size ((ctx, (sortL T, acc)) : CP × (List ℕ × CAcc)) =
            size ctx + size (sortL T) + size acc := by
          simp only [size_prod]; omega
        have e2 : size (((ctx, (sortL T, acc)), f (sortL T).toFinset) :
            (CP × (List ℕ × CAcc)) × List ℕ) =
            size ctx + size (sortL T) + size acc + size (f (sortL T).toFinset) := by
          simp only [size_prod]; omega
        simp only [e1, e2]
        have m1 : max (size ctx + size (sortL T) + size acc + size (f (sortL T).toFinset))
            (size (Sparse2.pickUpd acc (f (sortL T).toFinset))) ≤
            size ctx + size (sortL T) + size acc + size (f (sortL T).toFinset) +
              size (Sparse2.pickUpd acc (f (sortL T).toFinset)) := max_le (by omega) (by omega)
        have m2 : max (size ctx + size (sortL T) + size acc + Sh)
            (max (size ctx + size (sortL T) + size acc + size (f (sortL T).toFinset))
              (size (Sparse2.pickUpd acc (f (sortL T).toFinset))) + 1) ≤
            size ctx + size (sortL T) + size acc + Sh + size (f (sortL T).toFinset) +
              size (Sparse2.pickUpd acc (f (sortL T).toFinset)) + 1 := max_le (by omega) (by omega)
        simp only [hSV]
        omega
    · have hsel : cvSel (ctx, (sortL T, acc)) = .inr acc := by
        simp only [cvSel, hctx]; rw [if_neg hc]
      have hr := Stepped.branch_runs_inr
        (M₁ := Stepped.bind (Stepped.mapIn (fun p : CP × (List ℕ × CAcc) => (p.1, p.2.1))
            (hcontQ.close O))
          (Stepped.ofFun fun q : (CP × (List ℕ × CAcc)) × List ℕ => Sparse2.pickUpd q.1.2.2 q.2))
        hsel (Stepped.ofFun_runs (id : CAcc → CAcc) acc)
      have hv : vf (sortL T) acc = acc := by simp only [hvf]; rw [if_neg hc]
      rw [hv]
      refine hr.mono ?_ ?_
      · simp only [htV]; omega
      · have : max (size acc) (size (id acc)) ≤ size acc := max_le le_rfl le_rfl
        simp only [hSV]; omega
  -- the accumulator sizes
  have hnb : n < 2 ^ (u + 1) := CHeavyRuns_cardS u ℓ 𝒮 hsub
  have hSc : ∀ l, l <+: D →
      size (l.foldl (fun acc T => vf (sortL T) acc) ((i, 0, none) : CAcc)) ≤ W + W + W * W + 1 := by
    intro l hl
    rw [hfold]
    set m := (l.filter fun T => decide (T.card ≤ ℓ - 1)).map f with hm
    have hll : m.length ≤ n := by
      rw [hm, List.length_map, ← hlen']
      exact (List.length_filter_le _ _).trans hl.length_le
    have h1 := Sparse2.LTopRuns_pick_fst m ((i, 0, none) : CAcc)
    have h2 := Sparse2.LTopRuns_pick_cnt m ((i, 0, none) : CAcc)
    have hsz2 : size (m.foldl Sparse2.pickUpd ((i, 0, none) : CAcc)).2.1 ≤ u + 2 := by
      have hk : (m.foldl Sparse2.pickUpd ((i, 0, none) : CAcc)).2.1 ≤ n := by
        rw [h2]; simpa using hll
      exact CHeavyRuns_sizeN _ (u + 1) (lt_of_le_of_lt hk hnb)
    have hsz3 : size (m.foldl Sparse2.pickUpd ((i, 0, none) : CAcc)).2.2 ≤ W * W + 1 := by
      cases ho : (m.foldl Sparse2.pickUpd ((i, 0, none) : CAcc)).2.2 with
      | none => simp only [size_none]; omega
      | some e =>
        rcases Sparse2.LTopRuns_pick_mem m _ e ho with h | h
        · simp at h
        · rw [hm] at h
          obtain ⟨T, hT, rfl⟩ := List.mem_map.1 h
          have hTD : T ∈ D := hl.subset (List.mem_filter.1 hT).1
          have : size (f T) ≤ W * W := (CListRuns_sizeSort u _
            (CListRuns_contSub u 𝒜 ((dn : ℝ) / dd) T (hTsub T hTD))).trans hQ
          simp only [size_some]; omega
    have e : size (m.foldl Sparse2.pickUpd ((i, 0, none) : CAcc)) =
        size (m.foldl Sparse2.pickUpd ((i, 0, none) : CAcc)).1 +
          size (m.foldl Sparse2.pickUpd ((i, 0, none) : CAcc)).2.1 +
          size (m.foldl Sparse2.pickUpd ((i, 0, none) : CAcc)).2.2 := by
      simp only [size_prod]; omega
    rw [e, h1]
    have : size i ≤ W := by omega
    simp only at this ⊢
    omega
  obtain ⟨T, S, hrun, hT, hS⟩ := hc0 (Stepped.ofOption fun p : CP × List ℕ => O p.2) (CListRuns_V O)
    ctx u ℓ' (memOf 𝒮) vf (fun _ => True) ((i, 0, none) : CAcc) 1 (W + W * W + 2) SV
    (W + W + W * W + 1) tV hOr trivial (fun _ _ _ => trivial) hV hSc
  have hres : (D.foldl (fun acc T => vf (sortL T) acc) ((i, 0, none) : CAcc)).2.2 =
      ((contSpecL u ℓ dn dd 𝒮)[i]?).map fun C => C.sort (· ≤ ·) := by
    rw [hfold, Sparse2.LTopRuns_pick_zero, contSpecL, List.getElem?_map, List.getElem?_map,
      Option.map_map]
    rfl
  refine ⟨T, S, ?_, ?_, ?_⟩
  · rw [← hres]
    exact Stepped.mapOut_runs (Stepped.mapIn_runs hrun)
  · rw [hlen'] at hT
    have hsum : ((dfsList u ℓ' (memOf 𝒮)).map fun T => tV (sortL T) + 1).sum =
        n * (KH * (n + 1) * (u + 2) ^ 3 + 2 + 1) := by
      simp only [htV, List.map_const', List.sum_replicate, smul_eq_mul]; rw [hlen']
    rw [hsum] at hT
    have := CListRuns_arT c0 KH n u T hT
    calc T ≤ c0 * (KH + 6) * (n + 1) ^ 2 * (u + 2) ^ 4 := this
      _ ≤ _ := by gcongr; omega
  · have hl'u : ℓ' ≤ u := min_le_right _ _
    have hsl' : size ℓ' ≤ u + 1 := by
      have : size ℓ' ≤ size u := by
        simp only [size_nat]; have := Nat.size_le_size hl'u; omega
      omega
    have hQ2 : (ℓ' + 2) * (ℓ' + 2) * (size u + size ℓ' + 2) ≤ W * W * (2 * W) := by
      have a : ℓ' + 2 ≤ W := by omega
      have b : size u + size ℓ' + 2 ≤ 2 * W := by omega
      gcongr
    have hA : size ctx + (W + W * W + 2) + SV + (W + W + W * W + 1) +
        (ℓ' + 2) * (ℓ' + 2) * (size u + size ℓ' + 2) ≤
        W + (W + W * W + 2) + (W + W * W + KH * W ^ 4 + W * W + 10) + (W + W + W * W + 1) +
          W * W * (2 * W) := by
      simp only [hSV]; omega
    have := CListRuns_arS c0 KH W _ hW2 hA
    calc S ≤ c0 * (size ctx + (W + W * W + 2) + SV + (W + W + W * W + 1) +
          (ℓ' + 2) * (ℓ' + 2) * (size u + size ℓ' + 2)) := hS
      _ ≤ c0 * (KH + 30) * W ^ 5 := this
      _ ≤ _ := by gcongr; omega

end RingCSP.Sparse3
