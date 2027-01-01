/-
Paper II, Appendix A, Part G, `enc:trial-sum` (support): transcripts of a check program obey a
Kraft inequality, `Σ_t 2^{-bits(t)} ≤ 1` over the transcripts with replay defined; hence at most
`2^B` transcripts have at most `B` bits. Also: the prefix tests of a transcript have positive
widths when every operand width is positive.
-/
import PaperII.Proofs.Enc8TranscriptM

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.style.multiGoal false
set_option linter.unnecessarySeqFocus false

namespace PaperII.Batch8.G.Enc8Trial

open PaperII.Batch8.G Finset

variable {K : KeyData} {P : GParams}

/-- The Kraft weight `2^{-bits}` of a transcript (`0` if replay is undefined). -/
noncomputable def kr (P : GParams) (K : KeyData) (pr : Prog) (t : List TItem) : ℚ :=
  ((replay P K pr t).map fun x => (1 / 2 : ℚ) ^ x.2).getD 0

lemma kr_of {pr : Prog} {t : List TItem} {obs : List Oblig} {bits : ℕ}
    (h : replay P K pr t = some (obs, bits)) : kr P K pr t = (1 / 2 : ℚ) ^ bits := by
  simp [kr, h]

lemma kr_nonneg (pr : Prog) (t : List TItem) : 0 ≤ kr P K pr t := by
  unfold kr
  cases h : replay P K pr t with
  | none => simp
  | some x => simp

lemma kr_ne_zero {pr : Prog} {t : List TItem} (h : kr P K pr t ≠ 0) :
    ∃ obs bits, replay P K pr t = some (obs, bits) := by
  unfold kr at h
  cases h' : replay P K pr t with
  | none => rw [h'] at h; simp at h
  | some x => exact ⟨x.1, x.2, rfl⟩

/-- A generic Kraft step: if every weighted list of `F` splits as a prefix `f i` (`i ∈ I`) and a
rest of weight `k' i`, with `Σ k' i ≤ 1` on every finite set, then `Σ_F k ≤ Σ_I wt`. -/
lemma kraft_gen {ι : Type} (F : Finset (List TItem)) (k : List TItem → ℚ) (I : Finset ι)
    (f : ι → List TItem) (wt : ι → ℚ) (k' : ι → List TItem → ℚ)
    (hw : ∀ i, 0 ≤ wt i) (hk' : ∀ i u, 0 ≤ k' i u)
    (h1 : ∀ i ∈ I, ∀ G : Finset (List TItem), ∑ u ∈ G, k' i u ≤ 1)
    (hcov : ∀ t ∈ F, k t ≠ 0 → ∃ i ∈ I, ∃ u, t = f i ++ u ∧ k t ≤ wt i * k' i u) :
    ∑ t ∈ F, k t ≤ ∑ i ∈ I, wt i := by
  classical
  let G : ι → Finset (List TItem) := fun i => F.image (List.drop (f i).length)
  have hnn : ∀ t i u, 0 ≤ (if t = f i ++ u then wt i * k' i u else 0) := fun t i u => by
    split_ifs
    · exact mul_nonneg (hw i) (hk' i u)
    · exact le_refl 0
  calc ∑ t ∈ F, k t
      ≤ ∑ t ∈ F, ∑ i ∈ I, ∑ u ∈ G i, (if t = f i ++ u then wt i * k' i u else 0) := by
        apply sum_le_sum
        intro t ht
        by_cases hk : k t = 0
        · rw [hk]; exact sum_nonneg fun i _ => sum_nonneg fun u _ => hnn t i u
        obtain ⟨i, hi, u, rfl, hle⟩ := hcov t ht hk
        have hu : u ∈ G i := mem_image.2 ⟨_, ht, by simp⟩
        calc k (f i ++ u) ≤ wt i * k' i u := hle
          _ = (if f i ++ u = f i ++ u then wt i * k' i u else 0) := by simp
          _ ≤ ∑ u' ∈ G i, (if f i ++ u = f i ++ u' then wt i * k' i u' else 0) :=
              single_le_sum (f := fun u' => if f i ++ u = f i ++ u' then wt i * k' i u' else 0)
                (fun u' _ => hnn _ i u') hu
          _ ≤ ∑ i' ∈ I, ∑ u' ∈ G i', (if f i ++ u = f i' ++ u' then wt i' * k' i' u' else 0) :=
              single_le_sum (f := fun i' => ∑ u' ∈ G i',
                  (if f i ++ u = f i' ++ u' then wt i' * k' i' u' else 0))
                (fun i' _ => sum_nonneg fun u' _ => hnn _ i' u') hi
    _ = ∑ i ∈ I, ∑ u ∈ G i, ∑ t ∈ F, (if t = f i ++ u then wt i * k' i u else 0) := by
        rw [sum_comm]; apply sum_congr rfl; intro i _; rw [sum_comm]
    _ ≤ ∑ i ∈ I, ∑ u ∈ G i, wt i * k' i u := by
        apply sum_le_sum; intro i _; apply sum_le_sum; intro u _
        rw [sum_ite_eq' F (f i ++ u)]
        split_ifs
        · exact le_refl _
        · exact mul_nonneg (hw i) (hk' i u)
    _ = ∑ i ∈ I, wt i * ∑ u ∈ G i, k' i u := by simp [mul_sum]
    _ ≤ ∑ i ∈ I, wt i := sum_le_sum fun i hi => by
        have := h1 i hi (G i); have := hw i; nlinarith

/-! ### Inversion of `replay` node by node -/

variable (P) in
/-- The bits of a scalar read. -/
def rdBits : SDesc → ℕ
  | .len i => Nat.clog 2 (P.t i + 1)
  | _ => 1

lemma inv_out {bit : Bool} {t : List TItem} {obs : List Oblig} {bits : ℕ}
    (h : replay P K (.out bit) t = some (obs, bits)) : bit = true ∧ t = [] ∧ obs = [] ∧ bits = 0 := by
  cases bit <;> cases t <;> simp [replay] at h ⊢
  exact ⟨h.1, h.2.symm⟩

lemma inv_read {hm : Side × ℕ} {d : SDesc} {next : ℕ → Prog} {t : List TItem} {obs : List Oblig}
    {bits : ℕ} (h : replay P K (.read hm d next) t = some (obs, bits)) :
    ∃ v rest obs' bits', t = .read v :: rest ∧ v ≤ d.maxv P ∧
      replay P K (next v) rest = some (obs', bits') ∧ obs = .sread hm d v :: obs' ∧
      bits = bits' + rdBits P d := by
  rcases t with _ | ⟨it, rest⟩
  · simp [replay] at h
  cases it with
  | read v =>
    simp only [replay] at h
    split_ifs at h with hv
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨⟨obs', bits'⟩, h1, h2⟩ := h
    simp only [Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    exact ⟨v, rest, obs', bits', rfl, hv, h1, rfl, by cases d <;> rfl⟩
  | _ => simp [replay] at h

lemma inv_cmp {o1 o2 : Opnd} {next : CmpRes → Prog} {t : List TItem} {obs : List Oblig}
    {bits : ℕ} (h : replay P K (.cmp o1 o2 next) t = some (obs, bits)) :
    (∃ rest obs' bits', t = .eq :: rest ∧ replay P K (next .eq) rest = some (obs', bits') ∧
      obs = .pref o1 o2 (o1.desc.width P K) :: obs' ∧
      bits = bits' + Nat.clog 2 (2 * o1.desc.width P K + 1)) ∨
    (∃ j b1 rest obs' bits', t = .diff j b1 (!b1) :: rest ∧ 1 ≤ j ∧ j ≤ o1.desc.width P K ∧
      replay P K (next (.diff j b1)) rest = some (obs', bits') ∧
      obs = diffObl o1 o2 j b1 (!b1) ++ obs' ∧
      bits = bits' + Nat.clog 2 (2 * o1.desc.width P K + 1) + 2) := by
  rcases t with _ | ⟨it, rest⟩
  · simp [replay] at h
  cases it with
  | eq =>
    simp only [replay, Option.map_eq_some_iff] at h
    obtain ⟨⟨obs', bits'⟩, h1, h2⟩ := h
    simp only [Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    exact Or.inl ⟨rest, obs', bits', rfl, h1, rfl, rfl⟩
  | diff j b1 b2 =>
    simp only [replay] at h
    split_ifs at h with hc
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨⟨obs', bits'⟩, h1, h2⟩ := h
    simp only [Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    have hb2 : b2 = !b1 := by cases b1 <;> cases b2 <;> simp_all
    subst hb2
    exact Or.inr ⟨j, b1, rest, obs', bits', rfl, hc.1, hc.2.1, h1, rfl, rfl⟩
  | _ => simp [replay] at h

lemma inv_search {o : Opnd} {hm : Side × ℕ} {i : ℕ} {next : SrchRes → Prog} {t : List TItem}
    {obs : List Oblig} {bits : ℕ} (h : replay P K (.search o hm i next) t = some (obs, bits)) :
    let w := o.desc.width P K
    let c1 := Nat.clog 2 (2 * P.t i + 2)
    let c2 := Nat.clog 2 (P.t i + 1)
    let cb := Nat.clog 2 (2 * w) + 1 + 2
    (∃ q rest obs' bits', t = .hit q :: rest ∧ 1 ≤ q ∧ q ≤ P.t i ∧
      replay P K (next (.hit q)) rest = some (obs', bits') ∧
      obs = .pref o (entryOp hm i q) w :: obs' ∧ bits = bits' + c1) ∨
    (∃ rest obs' bits', t = .gap 0 0 :: rest ∧
      replay P K (next (.gap 0)) rest = some (obs', bits') ∧
      obs = .sread hm (.len i) 0 :: obs' ∧ bits = bits' + c1 + c2) ∨
    (∃ m j rest obs' bits', t = .gap 0 m :: .diff j false true :: rest ∧ 1 ≤ m ∧ m ≤ P.t i ∧
      1 ≤ j ∧ j ≤ w ∧ replay P K (next (.gap 0)) rest = some (obs', bits') ∧
      obs = .sread hm (.len i) m :: diffObl o (entryOp hm i 1) j false true ++ obs' ∧
      bits = bits' + c1 + c2 + cb) ∨
    (∃ q j rest obs' bits', t = .gap q q :: .diff j true false :: rest ∧ 1 ≤ q ∧ q ≤ P.t i ∧
      1 ≤ j ∧ j ≤ w ∧ replay P K (next (.gap q)) rest = some (obs', bits') ∧
      obs = .sread hm (.len i) q :: diffObl o (entryOp hm i q) j true false ++ obs' ∧
      bits = bits' + c1 + c2 + cb) ∨
    (∃ q m j j' rest obs' bits',
      t = .gap q m :: .diff j true false :: .diff j' false true :: rest ∧ 1 ≤ q ∧ q < m ∧
      m ≤ P.t i ∧ 1 ≤ j ∧ j ≤ w ∧ 1 ≤ j' ∧ j' ≤ w ∧
      replay P K (next (.gap q)) rest = some (obs', bits') ∧
      obs = .sread hm (.len i) m :: (diffObl o (entryOp hm i q) j true false ++
        diffObl o (entryOp hm i (q + 1)) j' false true) ++ obs' ∧
      bits = bits' + c1 + c2 + 2 * cb) := by
  dsimp only
  rcases t with _ | ⟨it, rest⟩
  · simp [replay] at h
  cases it with
  | hit q =>
    simp only [replay] at h
    split_ifs at h with hc
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨⟨obs', bits'⟩, h1, h2⟩ := h
    simp only [Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    exact Or.inl ⟨q, rest, obs', bits', rfl, hc.1, hc.2, h1, rfl, rfl⟩
  | gap q m =>
    simp only [replay] at h
    split_ifs at h with hc
    rcases q with _ | q
    · by_cases hqm : 0 < m
      · rcases rest with _ | ⟨it2, rest2⟩
        · simp [hqm] at h
        cases it2 with
        | diff j b1 b2 =>
          simp only [hqm, decide_true] at h
          split_ifs at h with hc2
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨⟨obs', bits'⟩, h1, h2⟩ := h
          simp only [Prod.mk.injEq] at h2
          obtain ⟨rfl, rfl⟩ := h2
          obtain ⟨hj1, hj2, rfl, rfl⟩ := hc2
          right; right; left
          exact ⟨m, j, rest2, obs', bits', rfl, hqm, hc.2, hj1, hj2, h1, by simp, by simp⟩
        | _ => simp [hqm] at h
      · have hm0 : m = 0 := by omega
        subst hm0
        simp only [lt_self_iff_false, decide_false] at h
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨⟨obs', bits'⟩, h1, h2⟩ := h
        simp only [Prod.mk.injEq] at h2
        obtain ⟨rfl, rfl⟩ := h2
        right; left
        exact ⟨rest, obs', bits', rfl, h1, rfl, rfl⟩
    · by_cases hqm : q + 1 < m
      · rcases rest with _ | ⟨it2, _ | ⟨it3, rest3⟩⟩
        · simp [hqm] at h
        · cases it2 <;> simp [hqm] at h
        cases it2 with
        | diff j b1 b2 =>
          cases it3 with
          | diff j' b1' b2' =>
            simp only [hqm, decide_true] at h
            split_ifs at h with hc2
            simp only [Option.map_eq_some_iff] at h
            obtain ⟨⟨obs', bits'⟩, h1, h2⟩ := h
            simp only [Prod.mk.injEq] at h2
            obtain ⟨rfl, rfl⟩ := h2
            obtain ⟨hj1, hj2, rfl, rfl, hj1', hj2', rfl, rfl⟩ := hc2
            right; right; right; right
            exact ⟨q + 1, m, j, j', rest3, obs', bits', rfl, by omega, hqm, hc.2, hj1, hj2, hj1', hj2',
              h1, by simp, by simp⟩
          | _ => simp [hqm] at h
        | _ => simp [hqm] at h
      · rcases rest with _ | ⟨it2, rest2⟩
        · simp [hqm] at h
        cases it2 with
        | diff j b1 b2 =>
          simp only [hqm, decide_false] at h
          split_ifs at h with hc2
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨⟨obs', bits'⟩, h1, h2⟩ := h
          simp only [Prod.mk.injEq] at h2
          obtain ⟨rfl, rfl⟩ := h2
          obtain ⟨hj1, hj2, rfl, rfl⟩ := hc2
          have hmq : m = q + 1 := by omega
          subst hmq
          right; right; right; left
          exact ⟨q + 1, j, rest2, obs', bits', rfl, by omega, hc.2, hj1, hj2, h1, by simp,
            by simp⟩
        | _ => simp [hqm] at h
  | _ => simp [replay] at h

/-! ### The Kraft inequality -/

/-- The index type of the outcomes of a list search. -/
abbrev SIdx := ℕ ⊕ (Unit ⊕ ((ℕ × ℕ) ⊕ ((ℕ × ℕ) ⊕ ((ℕ × ℕ) × (ℕ × ℕ)))))

lemma half_pow_mul_le {c N : ℕ} (h : N ≤ 2 ^ c) : (N : ℚ) * (1 / 2) ^ c ≤ 1 := by
  rw [one_div_pow, mul_one_div, div_le_one (by positivity)]
  exact_mod_cast h

/-- **Kraft inequality** for the transcripts of a program. -/
theorem kraft : ∀ (pr : Prog) (F : Finset (List TItem)), ∑ t ∈ F, kr P K pr t ≤ 1
  | .out bit, F => by
    classical
    calc ∑ t ∈ F, kr P K (.out bit) t ≤ ∑ t ∈ F, (if t = [] then (1 : ℚ) else 0) := by
          apply sum_le_sum; intro t _
          by_cases hk : kr P K (.out bit) t = 0
          · rw [hk]; split_ifs <;> norm_num
          obtain ⟨obs, bits, h⟩ := kr_ne_zero hk
          obtain ⟨-, rfl, -, rfl⟩ := inv_out h
          rw [kr_of h]; simp
      _ ≤ 1 := by rw [sum_ite_eq' F []]; split_ifs <;> norm_num
  | .read hm d next, F => by
    classical
    have ih := fun v => kraft (next v)
    refine (kraft_gen F (kr P K (.read hm d next)) (range (d.maxv P + 1)) (fun v => [.read v])
      (fun _ => (1 / 2 : ℚ) ^ rdBits P d) (fun v => kr P K (next v)) (fun _ => by positivity)
      (fun v u => kr_nonneg _ _) (fun v _ G => ih v G) ?_).trans ?_
    · intro t _ hk
      obtain ⟨obs, bits, h⟩ := kr_ne_zero hk
      obtain ⟨v, rest, obs', bits', rfl, hv, h1, -, rfl⟩ := inv_read h
      refine ⟨v, mem_range.2 (by omega), rest, rfl, ?_⟩
      rw [kr_of h, kr_of h1, pow_add, mul_comm]
    · rw [sum_const, card_range, nsmul_eq_mul]
      apply half_pow_mul_le
      cases d <;> simp [SDesc.maxv, rdBits]
      exact Nat.le_pow_clog (by norm_num) _
  | .cmp o1 o2 next, F => by
    classical
    set w := o1.desc.width P K
    set c := Nat.clog 2 (2 * w + 1)
    have ih := fun x => kraft (next x)
    let I : Finset (Option (ℕ × Bool)) := insert none ((Icc 1 w ×ˢ univ).map ⟨some, Option.some_injective _⟩)
    let f : Option (ℕ × Bool) → List TItem := fun x => match x with
      | none => [.eq]
      | some (j, b1) => [.diff j b1 (!b1)]
    let nx : Option (ℕ × Bool) → CmpRes := fun x => match x with
      | none => .eq
      | some (j, b1) => .diff j b1
    let wt : Option (ℕ × Bool) → ℚ := fun x => match x with
      | none => (1 / 2 : ℚ) ^ c
      | some _ => (1 / 2 : ℚ) ^ (c + 2)
    refine (kraft_gen F (kr P K (.cmp o1 o2 next)) I f wt (fun x => kr P K (next (nx x)))
      (fun x => by cases x <;> positivity) (fun _ _ => kr_nonneg _ _) (fun x _ G => ih _ G) ?_).trans ?_
    · intro t _ hk
      obtain ⟨obs, bits, h⟩ := kr_ne_zero hk
      rcases inv_cmp h with ⟨rest, obs', bits', rfl, h1, -, rfl⟩ |
        ⟨j, b1, rest, obs', bits', rfl, hj1, hj2, h1, -, rfl⟩
      · refine ⟨none, mem_insert_self _ _, rest, rfl, ?_⟩
        rw [kr_of h, kr_of h1, pow_add, mul_comm]
      · refine ⟨some (j, b1), mem_insert_of_mem (mem_map.2 ⟨(j, b1), by
          simp only [mem_product, mem_Icc, mem_univ, and_true]; exact ⟨hj1, hj2⟩, rfl⟩),
          rest, rfl, ?_⟩
        rw [kr_of h, kr_of h1]; apply le_of_eq; simp only [wt, c, w, pow_add]; ring
    · rw [sum_insert (by simp), sum_map]
      simp only [wt, Function.Embedding.coeFn_mk]
      rw [sum_const, card_product, Nat.card_Icc, card_univ, Fintype.card_bool, nsmul_eq_mul]
      have hc : 2 * w + 1 ≤ 2 ^ c := Nat.le_pow_clog (by norm_num) _
      have := half_pow_mul_le hc
      rw [pow_add]
      push_cast at this ⊢
      have hp : (0 : ℚ) ≤ (1 / 2) ^ c := by positivity
      nlinarith
  | .search o hm i next, F => by
    classical
    set w := o.desc.width P K
    set c1 := Nat.clog 2 (2 * P.t i + 2)
    set c2 := Nat.clog 2 (P.t i + 1)
    set cb := Nat.clog 2 (2 * w) + 1 + 2
    have ih := fun x => kraft (next x)
    let T := P.t i
    let I : Finset SIdx := (Icc 1 T).disjSum (({()} : Finset Unit).disjSum ((Icc 1 T ×ˢ Icc 1 w).disjSum
      ((Icc 1 T ×ˢ Icc 1 w).disjSum (((Icc 1 T ×ˢ Icc 1 T).filter fun x => x.1 < x.2) ×ˢ
        (Icc 1 w ×ˢ Icc 1 w)))))
    let f : SIdx → List TItem := fun x => match x with
      | .inl q => [.hit q]
      | .inr (.inl ()) => [.gap 0 0]
      | .inr (.inr (.inl (m, j))) => [.gap 0 m, .diff j false true]
      | .inr (.inr (.inr (.inl (q, j)))) => [.gap q q, .diff j true false]
      | .inr (.inr (.inr (.inr ((q, m), (j, j'))))) => [.gap q m, .diff j true false, .diff j' false true]
    let nx : SIdx → SrchRes := fun x => match x with
      | .inl q => .hit q
      | .inr (.inl ()) => .gap 0
      | .inr (.inr (.inl _)) => .gap 0
      | .inr (.inr (.inr (.inl (q, _)))) => .gap q
      | .inr (.inr (.inr (.inr ((q, _), _)))) => .gap q
    let A : ℚ := (1 / 2) ^ c1
    let B : ℚ := (1 / 2) ^ c2
    let y : ℚ := (1 / 2) ^ cb
    let wt : SIdx → ℚ := fun x => match x with
      | .inl _ => A
      | .inr (.inl ()) => A * B
      | .inr (.inr (.inl _)) => A * B * y
      | .inr (.inr (.inr (.inl _))) => A * B * y
      | .inr (.inr (.inr (.inr _))) => A * B * y * y
    have hA : 0 ≤ A := by positivity
    have hB : 0 ≤ B := by positivity
    have hy : 0 ≤ y := by positivity
    refine (kraft_gen F (kr P K (.search o hm i next)) I f wt (fun x => kr P K (next (nx x)))
      (fun x => by rcases x with _ | _ | _ | _ | _ <;> simp only [wt] <;> positivity)
      (fun _ _ => kr_nonneg _ _) (fun x _ G => ih _ G) ?_).trans ?_
    · intro t _ hk
      obtain ⟨obs, bits, h⟩ := kr_ne_zero hk
      rcases inv_search h with ⟨q, rest, obs', bits', rfl, hq1, hq2, h1, -, rfl⟩ |
        ⟨rest, obs', bits', rfl, h1, -, rfl⟩ |
        ⟨m, j, rest, obs', bits', rfl, hm1, hm2, hj1, hj2, h1, -, rfl⟩ |
        ⟨q, j, rest, obs', bits', rfl, hq1, hq2, hj1, hj2, h1, -, rfl⟩ |
        ⟨q, m, j, j', rest, obs', bits', rfl, hq1, hqm, hm2, hj1, hj2, hj1', hj2', h1, -, rfl⟩
      · refine ⟨.inl q, by simp [I, T, w, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum, hq1, hq2], rest, rfl, ?_⟩
        rw [kr_of h, kr_of h1, pow_add, mul_comm]
      · refine ⟨.inr (.inl ()), by simp [I, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum], rest, rfl, ?_⟩
        rw [kr_of h, kr_of h1]; apply le_of_eq; simp only [wt, A, B, c1, c2, pow_add]; ring
      · refine ⟨.inr (.inr (.inl (m, j))), by simp [I, T, w, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum, hm1, hm2, hj1, hj2], rest, rfl, ?_⟩
        rw [kr_of h, kr_of h1]; apply le_of_eq; simp only [wt, A, B, y, c1, c2, cb, w, pow_add]; ring
      · refine ⟨.inr (.inr (.inr (.inl (q, j)))), by simp [I, T, w, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum, hq1, hq2, hj1, hj2], rest, rfl, ?_⟩
        rw [kr_of h, kr_of h1]; apply le_of_eq; simp only [wt, A, B, y, c1, c2, cb, w, pow_add]; ring
      · refine ⟨.inr (.inr (.inr (.inr ((q, m), (j, j'))))), ?_, rest, rfl, ?_⟩
        · simp [I, T, hj1, hj2, hj1', hj2', hqm, hm2]; omega
        · rw [kr_of h, kr_of h1]; apply le_of_eq; simp only [wt, A, B, y, c1, c2, cb, w, pow_add]; ring
    · simp only [I, sum_disjSum, sum_singleton, wt, sum_const, nsmul_eq_mul, card_product,
        Nat.card_Icc]
      have hcard : (((Icc 1 T ×ˢ Icc 1 T).filter fun x : ℕ × ℕ => x.1 < x.2).card : ℚ) ≤ T * T := by
        have := card_filter_le (Icc 1 T ×ˢ Icc 1 T) (fun x : ℕ × ℕ => x.1 < x.2)
        rw [card_product, Nat.card_Icc] at this
        exact_mod_cast (show _ ≤ (T + 1 - 1) * (T + 1 - 1) from this).trans (by simp)
      have h1 : (2 * T + 2 : ℕ) ≤ 2 ^ c1 := Nat.le_pow_clog (by norm_num) _
      have h2 : (T + 1 : ℕ) ≤ 2 ^ c2 := Nat.le_pow_clog (by norm_num) _
      have h3 : w ≤ 2 ^ cb := by
        have : 2 * w ≤ 2 ^ Nat.clog 2 (2 * w) := Nat.le_pow_clog (by norm_num) _
        have : 2 ^ Nat.clog 2 (2 * w) ≤ 2 ^ cb := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      have eA := half_pow_mul_le h1
      have eB := half_pow_mul_le h2
      have ey := half_pow_mul_le h3
      change ((2 * T + 2 : ℕ) : ℚ) * A ≤ 1 at eA
      change ((T + 1 : ℕ) : ℚ) * B ≤ 1 at eB
      change (w : ℚ) * y ≤ 1 at ey
      push_cast at eA eB ey ⊢
      rw [card_singleton, Nat.cast_one, one_mul]
      set X := (((Icc 1 T ×ˢ Icc 1 T).filter fun x : ℕ × ℕ => x.1 < x.2).card : ℚ)
      have hT : (0 : ℚ) ≤ T := by positivity
      have hw0 : (0 : ℚ) ≤ w := by positivity
      have hwy : (w : ℚ) * y ≤ 1 := ey
      have hX0 : 0 ≤ X := by positivity
      -- the gap part is at most `A·B·(T+1)²`
      have hgap : A * B + (T * w) * (A * B * y) + (T * w) * (A * B * y) +
          X * (w * w) * (A * B * y * y) ≤ A * B * ((T + 1) * (T + 1)) := by
        have hAB : 0 ≤ A * B := mul_nonneg hA hB
        have e1 : (T * w) * (A * B * y) ≤ T * (A * B) := by
          have : (T * w) * (A * B * y) = T * (A * B) * (w * y) := by ring
          rw [this]; exact mul_le_of_le_one_right (mul_nonneg hT hAB) hwy
        have e2 : X * (w * w) * (A * B * y * y) ≤ T * T * (A * B) := by
          have : X * (w * w) * (A * B * y * y) = X * (A * B) * ((w * y) * (w * y)) := by ring
          rw [this]
          have hwy0 : 0 ≤ w * y := mul_nonneg hw0 hy
          calc X * (A * B) * ((w * y) * (w * y)) ≤ X * (A * B) * 1 :=
                mul_le_mul_of_nonneg_left (by nlinarith) (mul_nonneg hX0 hAB)
            _ ≤ T * T * (A * B) := by rw [mul_one]; exact mul_le_mul_of_nonneg_right hcard hAB
        nlinarith
      have hB' : A * B * ((T + 1) * (T + 1)) ≤ A * (T + 1) := by
        have : A * B * ((T + 1) * (T + 1)) = A * (T + 1) * ((T + 1) * B) := by ring
        rw [this]; exact mul_le_of_le_one_right (by positivity) eB
      nlinarith

/-- At most `2^B` transcripts of a program have at most `B` bits. -/
lemma card_le_of_bits {pr : Prog} {B : ℕ} (F : Finset (List TItem))
    (hF : ∀ t ∈ F, ∃ obs bits, replay P K pr t = some (obs, bits) ∧ bits ≤ B) :
    F.card ≤ 2 ^ B := by
  have h := kraft (P := P) (K := K) pr F
  have h2 : ∑ t ∈ F, (1 / 2 : ℚ) ^ B ≤ ∑ t ∈ F, kr P K pr t := by
    apply sum_le_sum; intro t ht
    obtain ⟨obs, bits, h1, h2⟩ := hF t ht
    rw [kr_of h1]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) h2
  rw [sum_const, nsmul_eq_mul] at h2
  have h3 : (F.card : ℚ) * (1 / 2) ^ B ≤ 1 := h2.trans h
  rw [one_div_pow, mul_one_div, div_le_one (by positivity)] at h3
  exact_mod_cast h3

/-- The transcripts of a program with at most `B` bits form a finite set of at most `2^B`
elements. -/
lemma finite_bits (pr : Prog) (B : ℕ) :
    {t : List TItem | ∃ obs bits, replay P K pr t = some (obs, bits) ∧ bits ≤ B}.Finite ∧
    {t : List TItem | ∃ obs bits, replay P K pr t = some (obs, bits) ∧ bits ≤ B}.ncard ≤ 2 ^ B := by
  set S := {t : List TItem | ∃ obs bits, replay P K pr t = some (obs, bits) ∧ bits ≤ B}
  have hfin : S.Finite := by
    by_contra hinf
    obtain ⟨F, hFS, hF⟩ := Set.Infinite.exists_subset_card_eq hinf (2 ^ B + 1)
    have := card_le_of_bits (P := P) (K := K) (pr := pr) F (fun t ht => hFS ht)
    omega
  refine ⟨hfin, ?_⟩
  rw [Set.ncard_eq_toFinset_card S hfin]
  exact card_le_of_bits _ (fun t ht => (Set.Finite.mem_toFinset hfin).1 ht)

/-! ### Positive widths of prefix tests -/

lemma prefTests_cons_sread {hm : Side × ℕ} {d : SDesc} {v : ℕ} {l : List Oblig} :
    prefTests (.sread hm d v :: l) = prefTests l := by simp [prefTests]

lemma prefTests_cons_pref {o1 o2 : Opnd} {L : ℕ} {l : List Oblig} :
    prefTests (.pref o1 o2 L :: l) = (o1, o2, L) :: prefTests l := by simp [prefTests]

lemma prefTests_append' (l1 l2 : List Oblig) : prefTests (l1 ++ l2) = prefTests l1 ++ prefTests l2 := by
  simp [prefTests, List.filterMap_append]

lemma diffObl_pos {o1 o2 : Opnd} {j : ℕ} {b1 b2 : Bool} :
    ∀ e ∈ prefTests (diffObl o1 o2 j b1 b2), 1 ≤ e.2.2 := by
  unfold diffObl; split_ifs with hj <;> simp [prefTests] <;> omega

/-- Every prefix test of a transcript has a positive width, if every operand has a positive
width. -/
theorem prefTests_pos (hW : ∀ o : Opnd, 1 ≤ o.desc.width P K) :
    ∀ (pr : Prog) (t : List TItem) (obs : List Oblig) (bits : ℕ),
      replay P K pr t = some (obs, bits) → ∀ e ∈ prefTests obs, 1 ≤ e.2.2
  | .out bit, t, obs, bits, h => by
    obtain ⟨-, -, rfl, -⟩ := inv_out h; simp [prefTests]
  | .read hm d next, t, obs, bits, h => by
    obtain ⟨v, rest, obs', bits', -, -, h1, rfl, -⟩ := inv_read h
    rw [prefTests_cons_sread]
    exact prefTests_pos hW _ _ _ _ h1
  | .cmp o1 o2 next, t, obs, bits, h => by
    rcases inv_cmp h with ⟨rest, obs', bits', -, h1, rfl, -⟩ |
      ⟨j, b1, rest, obs', bits', -, -, -, h1, rfl, -⟩
    · rw [prefTests_cons_pref]
      intro e he
      rcases List.mem_cons.1 he with rfl | he
      · exact hW o1
      · exact prefTests_pos hW _ _ _ _ h1 e he
    · rw [prefTests_append']
      intro e he
      rcases List.mem_append.1 he with he | he
      · exact diffObl_pos e he
      · exact prefTests_pos hW _ _ _ _ h1 e he
  | .search o hm i next, t, obs, bits, h => by
    rcases inv_search h with ⟨q, rest, obs', bits', -, -, -, h1, rfl, -⟩ |
        ⟨rest, obs', bits', -, h1, rfl, -⟩ |
        ⟨m, j, rest, obs', bits', -, -, -, -, -, h1, rfl, -⟩ |
        ⟨q, j, rest, obs', bits', -, -, -, -, -, h1, rfl, -⟩ |
        ⟨q, m, j, j', rest, obs', bits', -, -, -, -, -, -, -, -, h1, rfl, -⟩
    · rw [prefTests_cons_pref]
      intro e he
      rcases List.mem_cons.1 he with rfl | he
      · exact hW o
      · exact prefTests_pos hW _ _ _ _ h1 e he
    · rw [prefTests_cons_sread]; exact prefTests_pos hW _ _ _ _ h1
    · have hp := prefTests_pos hW _ _ _ _ h1
      intro e he
      simp only [prefTests_append', prefTests_cons_sread, List.mem_append] at he
      rcases he with he | he
      · exact diffObl_pos e he
      · exact hp e he
    · have hp := prefTests_pos hW _ _ _ _ h1
      intro e he
      simp only [prefTests_append', prefTests_cons_sread, List.mem_append] at he
      rcases he with he | he
      · exact diffObl_pos e he
      · exact hp e he
    · have hp := prefTests_pos hW _ _ _ _ h1
      intro e he
      simp only [prefTests_append', prefTests_cons_sread, List.mem_append, or_assoc] at he
      rcases he with he | he | he
      · exact diffObl_pos e he
      · exact diffObl_pos e he
      · exact hp e he

end PaperII.Batch8.G.Enc8Trial

#print axioms PaperII.Batch8.G.Enc8Trial.kraft
#print axioms PaperII.Batch8.G.Enc8Trial.finite_bits
#print axioms PaperII.Batch8.G.Enc8Trial.prefTests_pos
