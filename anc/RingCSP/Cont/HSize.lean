module

public import RingCSP.Cont.HDefs
public import RingCSP.Cont.HRank
public import RingCSP.Cont.WLex

@[expose] public section

namespace RingCSP.Cont

open Finset RingCSPSpecCont

/-! ## Arithmetic -/

private theorem pow_self_le (k : ℕ) : k ^ k ≤ 3 ^ k * k.factorial := by
  have h := Real.pow_div_factorial_le_exp (k : ℝ) (by positivity) k
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  have he : Real.exp (k : ℝ) ≤ 3 ^ k := by
    rw [← Real.exp_one_pow]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le k
  have : (k : ℝ) ^ k ≤ 3 ^ k * k.factorial := by
    rw [div_le_iff₀ hf] at h
    nlinarith
  exact_mod_cast this

private theorem choose_mono_half (N a d : ℕ) (h : a + d ≤ N / 2) :
    N.choose a ≤ N.choose (a + d) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

private theorem choose_le_bound (n ℓ j : ℕ) (hj : j ≤ ℓ) (hℓ : 1 ≤ ℓ) (hℓn : ℓ ≤ n) :
    n.choose j ≤ (3 * (n / ℓ + 1)) ^ ℓ := by
  set q := n / ℓ + 1 with hq
  have hq2 : 2 ≤ q := by have := Nat.div_pos hℓn (by omega); omega
  have hnN : n < q * ℓ := by
    have h1 := Nat.div_add_mod n ℓ
    have h2 := Nat.mod_lt n (show 0 < ℓ by omega)
    rw [hq]; nlinarith
  have hhalf : ℓ ≤ q * ℓ / 2 := by
    rw [Nat.le_div_iff_mul_le (by norm_num)]; nlinarith
  have h1 : n.choose j ≤ (q * ℓ).choose ℓ := by
    refine (Nat.choose_le_choose j hnN.le).trans ?_
    have := choose_mono_half (q * ℓ) j (ℓ - j) (by omega)
    rwa [Nat.add_sub_cancel' hj] at this
  refine h1.trans ?_
  have hd : (q * ℓ).choose ℓ * ℓ.factorial ≤ (3 * q) ^ ℓ * ℓ.factorial := by
    calc (q * ℓ).choose ℓ * ℓ.factorial = (q * ℓ).descFactorial ℓ := by
            rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
      _ ≤ (q * ℓ) ^ ℓ := Nat.descFactorial_le_pow _ _
      _ = q ^ ℓ * ℓ ^ ℓ := mul_pow _ _ _
      _ ≤ q ^ ℓ * (3 ^ ℓ * ℓ.factorial) := Nat.mul_le_mul_left _ (pow_self_le ℓ)
      _ = (3 * q) ^ ℓ * ℓ.factorial := by rw [mul_pow]; ring
  exact Nat.le_of_mul_le_mul_right hd ℓ.factorial_pos

private theorem geom4_lt (ℓ : ℕ) : ∑ j ∈ range (ℓ + 1), 4 ^ j < 2 * 4 ^ ℓ := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih => rw [sum_range_succ, pow_succ]; omega

/-! ## First-return paths (as in `HOrbit`) -/

/-- A first-hit path of `f` from `y` to `x` (length `k > 0`) avoiding `B` strictly inside. -/
private def FPath (f : ℕ → ℕ) (B : Finset ℕ) (y x k : ℕ) : Prop :=
  0 < k ∧ f^[k] y = x ∧ ∀ i, 0 < i → i < k → f^[i] y ∉ B

private theorem reach_bound (f : ℕ → ℕ) (V : Finset ℕ) (hV : ∀ v ∈ V, f v ∈ V) (v w : ℕ)
    (hv : v ∈ V) (h : ∃ j, f^[j] v = w) : ∃ j ≤ V.card, f^[j] v = w := by
  classical
  refine ⟨Nat.find h, ?_, Nat.find_spec h⟩
  have hmap : Set.MapsTo f (V : Set ℕ) V := fun x hx => hV x hx
  have hc := Finset.card_le_card_of_injOn (s := range (Nat.find h)) (t := V)
    (fun i => f^[i] v) (fun i _ => hmap.iterate i hv) ?_
  · simpa using hc
  intro a ha b hb hab
  simp only [coe_range, Set.mem_Iio] at ha hb
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have : f^[Nat.find h - b + a] v = w := by
      rw [Function.iterate_add_apply]; simp only at hab; rw [hab, ← Function.iterate_add_apply,
        Nat.sub_add_cancel hb.le]; exact Nat.find_spec h
    exact Nat.find_min h (by omega) this
  · have : f^[Nat.find h - a + b] v = w := by
      rw [Function.iterate_add_apply]; simp only at hab; rw [← hab, ← Function.iterate_add_apply,
        Nat.sub_add_cancel ha.le]; exact Nat.find_spec h
    exact Nat.find_min h (by omega) this

/-- First hit forward. -/
private theorem fpath_exists (f : ℕ → ℕ) (B : Finset ℕ) (y : ℕ) (h : ∃ j, 0 < j ∧ f^[j] y ∈ B) :
    ∃ k, FPath f B y (f^[k] y) k ∧ f^[k] y ∈ B := by
  classical
  refine ⟨Nat.find h, ⟨(Nat.find_spec h).1, rfl, fun i hi hik hB => ?_⟩, (Nat.find_spec h).2⟩
  exact Nat.find_min h hik ⟨hi, hB⟩

private theorem fpath_unique (f : ℕ → ℕ) (B : Finset ℕ) (y x x' k k' : ℕ)
    (h : FPath f B y x k) (h' : FPath f B y x' k') (hx : x ∈ B) (hx' : x' ∈ B) :
    x = x' ∧ k = k' := by
  obtain ⟨hk, rfl, hi⟩ := h
  obtain ⟨hk', rfl, hi'⟩ := h'
  rcases lt_trichotomy k k' with hlt | rfl | hlt
  · exact absurd hx (hi' k hk hlt)
  · exact ⟨rfl, rfl⟩
  · exact absurd hx' (hi k' hk' hlt)

/-- Last visit backward. -/
private theorem fpath_back (f : ℕ → ℕ) (B : Finset ℕ) (b j : ℕ) (hb : b ∈ B) (hj : 0 < j) :
    ∃ y ∈ B, ∃ k, FPath f B y (f^[j] b) k := by
  classical
  let P : ℕ → Prop := fun i => f^[i] b ∈ B
  let i0 := Nat.findGreatest P (j - 1)
  have hi0 : i0 ≤ j - 1 := Nat.findGreatest_le _
  refine ⟨f^[i0] b, Nat.findGreatest_spec (P := P) (Nat.zero_le _) (by simpa [P] using hb),
    j - i0, by omega, ?_, fun i hi hik hB => ?_⟩
  · rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]
  · rw [← Function.iterate_add_apply] at hB
    exact Nat.findGreatest_is_greatest (P := P) (n := j - 1) (k := i + i0) (by omega) (by omega) hB

private theorem fpath_inj (f : ℕ → ℕ) (V B : Finset ℕ) (hV : ∀ v ∈ V, f v ∈ V)
    (hinj : Set.InjOn f V) (y y' x k k' : ℕ) (hy : y ∈ B) (hy' : y' ∈ B) (hBV : B ⊆ V)
    (h : FPath f B y x k) (h' : FPath f B y' x k') : y = y' := by
  have hmap : Set.MapsTo f (V : Set ℕ) V := fun x hx => hV x hx
  wlog hkk : k ≤ k' generalizing y y' k k'
  · exact (this y' y k' k hy' hy h' h (by omega)).symm
  obtain ⟨hk, hx, hi⟩ := h
  obtain ⟨hk', hx', hi'⟩ := h'
  have e : f^[k] (f^[k' - k] y') = f^[k] y := by
    rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hkk, hx, hx']
  have := (hinj.iterate hmap k) (hmap.iterate _ (hBV hy')) (hBV hy) e
  rcases Nat.eq_zero_or_pos (k' - k) with h0 | hpos
  · rw [h0] at this; exact this.symm
  · exact absurd (this ▸ hy) (hi' _ hpos (by omega))

private theorem iter_agree (f f' : ℕ → ℕ) (C : Finset ℕ) (hag : ∀ v, v ∉ C → f' v = f v)
    (y k : ℕ) (h : ∀ i < k, f^[i] y ∉ C) : f'^[k] y = f^[k] y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      ih (fun i hi => h i (by omega)), hag _ (h k (by omega))]

private theorem fpath_agree (f f' : ℕ → ℕ) (B C : Finset ℕ) (hCB : C ⊆ B)
    (hag : ∀ v, v ∉ C → f' v = f v) (y x k : ℕ) (hy : y ∉ C) (h : FPath f B y x k) :
    FPath f' B y x k := by
  obtain ⟨hk, hx, hi⟩ := h
  have hall : ∀ i < k, f^[i] y ∉ C := by
    intro i hi'
    rcases Nat.eq_zero_or_pos i with rfl | hp
    · exact hy
    · exact fun hc => hi i hp hi' (hCB hc)
  refine ⟨hk, by rw [iter_agree f f' C hag y k hall, hx], fun i hi0 hik => ?_⟩
  rw [iter_agree f f' C hag y i (fun i' hi' => hall i' (by omega))]
  exact hi i hi0 hik

/-- `g` steps along `f`-first-hit paths: `g`-reachability from `f`-reachability inside `B`. -/
private theorem reach_of_fpath (f g : ℕ → ℕ) (B : Finset ℕ)
    (hg : ∀ v ∈ B, g v ∈ B ∧ ∃ k, FPath f B v (g v) k) :
    ∀ j v, v ∈ B → f^[j] v ∈ B → ∃ i, g^[i] v = f^[j] v := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro v hv hj
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · exact ⟨0, rfl⟩
    obtain ⟨hgv, k, hk, hfk, hint⟩ := hg v hv
    have hkj : k ≤ j := by
      by_contra hc; exact hint j hjpos (by omega) hj
    have e : f^[j] v = f^[j - k] (g v) := by
      rw [← hfk, ← Function.iterate_add_apply, Nat.sub_add_cancel hkj]
    obtain ⟨i, hi⟩ := ih (j - k) (by omega) (g v) hgv (e ▸ hj)
    exact ⟨i + 1, by rw [Function.iterate_succ_apply, hi, e]⟩

private theorem fiter_of_fpath (f g : ℕ → ℕ) (B : Finset ℕ)
    (hg : ∀ v ∈ B, g v ∈ B ∧ ∃ k, FPath f B v (g v) k) :
    ∀ i v, v ∈ B → ∃ J, f^[J] v = g^[i] v := by
  intro i
  induction i with
  | zero => intro v _; exact ⟨0, rfl⟩
  | succ i ih =>
    intro v hv
    obtain ⟨hgv, k, _, hfk, _⟩ := hg v hv
    obtain ⟨J, hJ⟩ := ih (g v) hgv
    exact ⟨J + k, by rw [Function.iterate_add_apply, hfk, hJ, Function.iterate_succ_apply]⟩

/-! ## The successor map of a linkage -/

private theorem mem_tailsOf {G : Digraph} {S : Finset ℕ} {v : ℕ} :
    v ∈ tailsOf G S ↔ ∃ i ∈ S, (arcAt G i).1 = v := mem_image

private theorem mem_headsOf {G : Digraph} {S : Finset ℕ} {v : ℕ} :
    v ∈ headsOf G S ↔ ∃ i ∈ S, (arcAt G i).2 = v := mem_image

private theorem mem_vertsOf {G : Digraph} {S : Finset ℕ} {v : ℕ} :
    v ∈ vertsOf G S ↔ v ∈ tailsOf G S ∨ v ∈ headsOf G S := mem_union

private theorem lkSucc_arc (G : Digraph) (S : Finset ℕ) (M : Finset (ℕ × ℕ))
    (hout : ∀ i ∈ S, ∀ j ∈ S, (arcAt G i).1 = (arcAt G j).1 → i = j) (i : ℕ) (hi : i ∈ S) :
    lkSucc G S M (arcAt G i).1 = (arcAt G i).2 := by
  have hfilt : (S.filter fun j => (arcAt G j).1 = (arcAt G i).1) = {i} := by
    ext j
    simp only [mem_filter, mem_singleton]
    exact ⟨fun ⟨hj, he⟩ => hout j hj i hi he, fun h => by subst h; exact ⟨hi, rfl⟩⟩
  unfold lkSucc
  rw [hfilt]
  simp

private theorem lkSucc_Y (G : Digraph) (S : Finset ℕ) (M : Finset (ℕ × ℕ)) (v : ℕ)
    (hv : v ∉ tailsOf G S) (hM : (M.filter fun p => p.1 = v).card = 1) :
    (v, lkSucc G S M v) ∈ M := by
  have hne : ¬ (S.filter fun i => (arcAt G i).1 = v).Nonempty := by
    rintro ⟨i, hi⟩
    rw [mem_filter] at hi
    exact hv (mem_tailsOf.2 ⟨i, hi.1, hi.2⟩)
  obtain ⟨p, hp⟩ := card_eq_one.1 hM
  have hpm : p ∈ M.filter fun p => p.1 = v := hp ▸ mem_singleton_self p
  rw [mem_filter] at hpm
  unfold lkSucc
  simp only [hne, ↓reduceIte, hp, sup_singleton]
  rw [← hpm.2]
  exact hpm.1

private theorem lk_maps (G : Digraph) (S : Finset ℕ) (M : Finset (ℕ × ℕ))
    (hout : ∀ i ∈ S, ∀ j ∈ S, (arcAt G i).1 = (arcAt G j).1 → i = j)
    (hM : IsPM (lkX G S) (lkY G S) M) :
    ∀ v ∈ vertsOf G S, lkSucc G S M v ∈ vertsOf G S := by
  intro v hv
  by_cases ht : v ∈ tailsOf G S
  · obtain ⟨i, hi, rfl⟩ := mem_tailsOf.1 ht
    rw [lkSucc_arc G S M hout i hi]
    exact mem_vertsOf.2 (Or.inr (mem_headsOf.2 ⟨i, hi, rfl⟩))
  · have hY : v ∈ lkY G S := mem_sdiff.2 ⟨(mem_vertsOf.1 hv).resolve_left ht, ht⟩
    have h := hM.1 (lkSucc_Y G S M v ht (hM.2.1 v hY))
    rw [mem_product] at h
    exact mem_vertsOf.2 (Or.inl (mem_sdiff.1 h.2).1)

private theorem lk_inj (G : Digraph) (S : Finset ℕ) (M : Finset (ℕ × ℕ))
    (hout : ∀ i ∈ S, ∀ j ∈ S, (arcAt G i).1 = (arcAt G j).1 → i = j)
    (hin : ∀ i ∈ S, ∀ j ∈ S, (arcAt G i).2 = (arcAt G j).2 → i = j)
    (hM : IsPM (lkX G S) (lkY G S) M) :
    Set.InjOn (lkSucc G S M) (vertsOf G S) := by
  have key : ∀ a ∈ vertsOf G S, a ∉ tailsOf G S →
      (a, lkSucc G S M a) ∈ M ∧ lkSucc G S M a ∈ lkX G S := by
    intro a ha ht
    have hY : a ∈ lkY G S := mem_sdiff.2 ⟨(mem_vertsOf.1 ha).resolve_left ht, ht⟩
    have h := lkSucc_Y G S M a ht (hM.2.1 a hY)
    exact ⟨h, (mem_product.1 (hM.1 h)).2⟩
  intro a ha b hb hab
  simp only [mem_coe] at ha hb
  by_cases hta : a ∈ tailsOf G S <;> by_cases htb : b ∈ tailsOf G S
  · obtain ⟨i, hi, rfl⟩ := mem_tailsOf.1 hta
    obtain ⟨j, hj, rfl⟩ := mem_tailsOf.1 htb
    rw [lkSucc_arc G S M hout i hi, lkSucc_arc G S M hout j hj] at hab
    rw [hin i hi j hj hab]
  · obtain ⟨i, hi, rfl⟩ := mem_tailsOf.1 hta
    have hk := (key b hb htb).2
    rw [← hab, lkSucc_arc G S M hout i hi] at hk
    exact absurd (mem_headsOf.2 ⟨i, hi, rfl⟩) (mem_sdiff.1 hk).2
  · obtain ⟨j, hj, rfl⟩ := mem_tailsOf.1 htb
    have hk := (key a ha hta).2
    rw [hab, lkSucc_arc G S M hout j hj] at hk
    exact absurd (mem_headsOf.2 ⟨j, hj, rfl⟩) (mem_sdiff.1 hk).2
  · obtain ⟨ha1, ha2⟩ := key a ha hta
    obtain ⟨hb1, -⟩ := key b hb htb
    obtain ⟨p, hp⟩ := card_eq_one.1 (hM.2.2 _ ha2)
    have e1 : (a, lkSucc G S M a) ∈ M.filter fun p => p.2 = lkSucc G S M a :=
      mem_filter.2 ⟨ha1, rfl⟩
    have e2 : (b, lkSucc G S M b) ∈ M.filter fun p => p.2 = lkSucc G S M a :=
      mem_filter.2 ⟨hb1, hab.symm⟩
    rw [hp, mem_singleton] at e1 e2
    have := e1.trans e2.symm
    exact (Prod.mk.inj this).1

private theorem iter_on (f f' : ℕ → ℕ) (D : Finset ℕ) (hag : ∀ v ∈ D, f' v = f v)
    (y k : ℕ) (h : ∀ i < k, f^[i] y ∈ D) : f'^[k] y = f^[k] y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      ih (fun i hi => h i (by omega)), hag _ (h k (by omega))]

/-! ## Matchings and path maps -/

/-- The partner of `y` in `M`. -/
private def mM (M : Finset (ℕ × ℕ)) (y : ℕ) : ℕ := (M.filter fun p => p.1 = y).sup Prod.snd

private theorem lkSucc_off (G : Digraph) (S : Finset ℕ) (M : Finset (ℕ × ℕ)) (v : ℕ)
    (hv : v ∉ tailsOf G S) : lkSucc G S M v = mM M v := by
  have hne : ¬ (S.filter fun i => (arcAt G i).1 = v).Nonempty := by
    rintro ⟨i, hi⟩
    rw [mem_filter] at hi
    exact hv (mem_tailsOf.2 ⟨i, hi.1, hi.2⟩)
  unfold lkSucc
  simp only [hne, ↓reduceIte, mM]

private theorem lkSucc_tail_eq (G : Digraph) (S : Finset ℕ) (M M' : Finset (ℕ × ℕ)) (v : ℕ)
    (hv : v ∈ tailsOf G S) : lkSucc G S M v = lkSucc G S M' v := by
  have hne : (S.filter fun i => (arcAt G i).1 = v).Nonempty := by
    obtain ⟨i, hi, he⟩ := mem_tailsOf.1 hv
    exact ⟨i, mem_filter.2 ⟨hi, he⟩⟩
  unfold lkSucc
  simp only [hne, ↓reduceIte]

private theorem mM_mem (M : Finset (ℕ × ℕ)) (y : ℕ) (h : (M.filter fun p => p.1 = y).card = 1) :
    (y, mM M y) ∈ M := by
  obtain ⟨p, hp⟩ := card_eq_one.1 h
  have hpm : p ∈ M.filter fun p => p.1 = y := hp ▸ mem_singleton_self p
  rw [mem_filter] at hpm
  unfold mM
  rw [hp, sup_singleton, ← hpm.2]
  exact hpm.1

private theorem mM_maps (X Y : Finset ℕ) (M : Finset (ℕ × ℕ)) (hM : IsPM X Y M) :
    ∀ y ∈ Y, mM M y ∈ X := fun y hy => (mem_product.1 (hM.1 (mM_mem M y (hM.2.1 y hy)))).2

private theorem mM_inj (X Y : Finset ℕ) (M : Finset (ℕ × ℕ)) (hM : IsPM X Y M) :
    ∀ y ∈ Y, ∀ y' ∈ Y, mM M y = mM M y' → y = y' := by
  intro a ha b hb hab
  have ha1 := mM_mem M a (hM.2.1 a ha)
  have hb1 := mM_mem M b (hM.2.1 b hb)
  obtain ⟨p, hp⟩ := card_eq_one.1 (hM.2.2 _ (mM_maps X Y M hM a ha))
  have e1 : (a, mM M a) ∈ M.filter fun p => p.2 = mM M a := mem_filter.2 ⟨ha1, rfl⟩
  have e2 : (b, mM M b) ∈ M.filter fun p => p.2 = mM M a := mem_filter.2 ⟨hb1, hab.symm⟩
  rw [hp, mem_singleton] at e1 e2
  exact (Prod.mk.inj (e1.trans e2.symm)).1

open Classical in
/-- The end of the path of `S` starting at `x` (first hit of `Y` along `lkSucc G S M0`). -/
private noncomputable def pS (G : Digraph) (S : Finset ℕ) (M0 : Finset (ℕ × ℕ)) (x : ℕ) : ℕ :=
  if h : ∃ k, 0 < k ∧ (lkSucc G S M0)^[k] x ∈ lkY G S then (lkSucc G S M0)^[Nat.find h] x else 0

open Classical in
private theorem pS_spec (G : Digraph) (S : Finset ℕ) (M0 : Finset (ℕ × ℕ)) (x : ℕ)
    (h : ∃ k, 0 < k ∧ (lkSucc G S M0)^[k] x ∈ lkY G S) :
    pS G S M0 x ∈ lkY G S ∧ ∃ k, FPath (lkSucc G S M0) (lkY G S) x (pS G S M0 x) k := by
  unfold pS
  simp only [h, ↓reduceDIte]
  exact ⟨(Nat.find_spec h).2, Nat.find h, (Nat.find_spec h).1, rfl,
    fun i hi hik hB => Nat.find_min h hik ⟨hi, hB⟩⟩

private theorem lkY_nonempty (G : Digraph) (S : Finset ℕ) (hlink : IsLinkage G S)
    (hne : S.Nonempty) : (lkY G S).Nonempty := by
  obtain ⟨y, hyh, hyt⟩ := not_subset.1 (hlink.2.2.2 S (mem_powerset_self S) hne)
  exact ⟨y, mem_sdiff.2 ⟨hyh, hyt⟩⟩

private theorem verts_cases (G : Digraph) (S : Finset ℕ) (v : ℕ) (hv : v ∈ vertsOf G S)
    (hY : v ∉ lkY G S) : v ∈ tailsOf G S := by
  rcases mem_vertsOf.1 hv with h | h
  · exact h
  · by_contra ht; exact hY (mem_sdiff.2 ⟨h, ht⟩)

/-- The facts about the paths of a compatible linkage. -/
private theorem pS_full (G : Digraph) (S : Finset ℕ) (M0 : Finset (ℕ × ℕ))
    (hlink : IsLinkage G S) (hPM0 : IsPM (lkX G S) (lkY G S) M0) (hC0 : Compat G S M0) :
    ∀ x ∈ lkX G S, pS G S M0 x ∈ lkY G S ∧ ∃ k, FPath (lkSucc G S M0) (lkY G S) x (pS G S M0 x) k ∧
      (∀ i < k, (lkSucc G S M0)^[i] x ∈ tailsOf G S) ∧
      (∀ i, 0 < i → i ≤ k → (lkSucc G S M0)^[i] x ∈ headsOf G S) := by
  intro x hx
  set f0 := lkSucc G S M0
  have hxT : x ∈ tailsOf G S := (mem_sdiff.1 hx).1
  have hxV : x ∈ vertsOf G S := mem_vertsOf.2 (Or.inl hxT)
  have hfV := lk_maps G S M0 hlink.2.1 hPM0
  have hSne : S.Nonempty := by obtain ⟨i, hi, -⟩ := mem_tailsOf.1 hxT; exact ⟨i, hi⟩
  obtain ⟨y0, hy0⟩ := lkY_nonempty G S hlink hSne
  have hy0V : y0 ∈ vertsOf G S := mem_vertsOf.2 (Or.inr (mem_sdiff.1 hy0).1)
  obtain ⟨j, -, hj⟩ := hC0 (f0 x) (hfV x hxV) y0 hy0V
  obtain ⟨hpY, k, hp⟩ := pS_spec G S M0 x ⟨j + 1, by omega,
    by rw [Function.iterate_succ_apply, hj]; exact hy0⟩
  have hmap : Set.MapsTo f0 (vertsOf G S : Set ℕ) (vertsOf G S) := fun v hv => hfV v hv
  have hT : ∀ i < k, f0^[i] x ∈ tailsOf G S := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · exact hxT
    · exact verts_cases G S _ (hmap.iterate i hxV) (hp.2.2 i hpos hi)
  refine ⟨hpY, k, hp, hT, fun i hi hik => ?_⟩
  obtain ⟨a, ha, hae⟩ := mem_tailsOf.1 (hT (i - 1) (by omega))
  have : f0^[i] x = f0 (f0^[i - 1] x) := by
    rw [← Function.iterate_succ_apply' f0 (i - 1), Nat.succ_eq_add_one, Nat.sub_add_cancel hi]
  rw [this, ← hae, show f0 = lkSucc G S M0 from rfl, lkSucc_arc G S M0 hlink.2.1 a ha]
  exact mem_headsOf.2 ⟨a, ha, rfl⟩

private theorem pS_inj (G : Digraph) (S : Finset ℕ) (M0 : Finset (ℕ × ℕ))
    (hlink : IsLinkage G S) (hPM0 : IsPM (lkX G S) (lkY G S) M0) (hC0 : Compat G S M0) :
    ∀ x ∈ lkX G S, ∀ x' ∈ lkX G S, pS G S M0 x = pS G S M0 x' → x = x' := by
  have hfull := pS_full G S M0 hlink hPM0 hC0
  set f0 := lkSucc G S M0
  have hfV := lk_maps G S M0 hlink.2.1 hPM0
  have hinj := lk_inj G S M0 hlink.2.1 hlink.2.2.1 hPM0
  have hmap : Set.MapsTo f0 (vertsOf G S : Set ℕ) (vertsOf G S) := fun v hv => hfV v hv
  have hXV : ∀ x ∈ lkX G S, x ∈ vertsOf G S := fun x hx => mem_vertsOf.2 (Or.inl (mem_sdiff.1 hx).1)
  intro x hx x' hx' he
  wlog hkk : (Classical.choose (hfull x hx).2) ≤ Classical.choose (hfull x' hx').2 generalizing x x'
  · exact (this x' hx' x hx he.symm (by omega)).symm
  set k := Classical.choose (hfull x hx).2
  set k' := Classical.choose (hfull x' hx').2
  have hk := Classical.choose_spec (hfull x hx).2
  have hk' := Classical.choose_spec (hfull x' hx').2
  have e : f0^[k] (f0^[k' - k] x') = f0^[k] x := by
    rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hkk, hk.1.2.1, hk'.1.2.1, he]
  have := (hinj.iterate hmap k) (hmap.iterate _ (hXV x' hx')) (hXV x hx) e
  rcases Nat.eq_zero_or_pos (k' - k) with h0 | hpos
  · rw [h0] at this; exact this.symm
  · exact absurd (hk'.2.2 (k' - k) hpos (by omega)) (this ▸ (mem_sdiff.1 hx).2)

/-- Compatibility of a linkage with a matching, through the first-return map to `X`. -/
private theorem compat_iff (G : Digraph) (S : Finset ℕ) (M0 M : Finset (ℕ × ℕ))
    (hlink : IsLinkage G S) (hPM0 : IsPM (lkX G S) (lkY G S) M0) (hC0 : Compat G S M0)
    (hPM : IsPM (lkX G S) (lkY G S) M) :
    Compat G S M ↔ ∀ x ∈ lkX G S, ∀ x' ∈ lkX G S,
      ∃ j, (fun x => mM M (pS G S M0 x))^[j] x = x' := by
  have hfull := pS_full G S M0 hlink hPM0 hC0
  set f0 := lkSucc G S M0 with hf0
  set f := lkSucc G S M with hf
  set g := fun x => mM M (pS G S M0 x) with hg
  set X := lkX G S
  set Y := lkY G S
  set T := tailsOf G S
  set V := vertsOf G S
  have hag : ∀ v ∈ T, f v = f0 v := fun v hv => lkSucc_tail_eq G S M M0 v hv
  have hfV : ∀ v ∈ V, f v ∈ V := lk_maps G S M hlink.2.1 hPM
  have hf0V : ∀ v ∈ V, f0 v ∈ V := lk_maps G S M0 hlink.2.1 hPM0
  have hmap0 : Set.MapsTo f0 (V : Set ℕ) V := fun v hv => hf0V v hv
  have hYT : ∀ y ∈ Y, y ∉ T := fun y hy => (mem_sdiff.1 hy).2
  have hfY : ∀ y ∈ Y, f y = mM M y := fun y hy => lkSucc_off G S M y (hYT y hy)
  have hf0Y : ∀ y ∈ Y, f0 y ∈ X := fun y hy => by
    rw [hf0, lkSucc_off G S M0 y (hYT y hy)]; exact mM_maps X Y M0 hPM0 y hy
  have hXT : ∀ x ∈ X, x ∈ T := fun x hx => (mem_sdiff.1 hx).1
  have hXV : ∀ x ∈ X, x ∈ V := fun x hx => mem_vertsOf.2 (Or.inl (hXT x hx))
  have hYV : ∀ y ∈ Y, y ∈ V := fun y hy => mem_vertsOf.2 (Or.inr (mem_sdiff.1 hy).1)
  have horb0 : ∀ v ∈ V, ∀ w ∈ V, ∃ j, f0^[j] v = w :=
    fun v hv w hw => (hC0 v hv w hw).imp fun j h => h.2
  -- `g` is the first-return map of `f` to `X`
  have hgX : ∀ x ∈ X, g x ∈ X ∧ ∃ K, FPath f X x (g x) K := by
    intro x hx
    obtain ⟨hpY, k, hp, hT, hH⟩ := hfull x hx
    have hagr : ∀ i ≤ k, f^[i] x = f0^[i] x :=
      fun i hi => iter_on f0 f T hag x i (fun i' hi' => hT i' (by omega))
    refine ⟨mM_maps X Y M hPM _ hpY, k + 1, by omega, ?_, fun i hi hik => ?_⟩
    · rw [Function.iterate_succ_apply', hagr k le_rfl, hp.2.1, hfY _ hpY]
    · rw [hagr i (by omega)]
      exact (mem_sdiff.1 · |>.2 (hH i hi (by omega)))
  constructor
  · intro hC x hx x' hx'
    obtain ⟨j, -, hj⟩ := hC x (hXV x hx) x' (hXV x' hx')
    obtain ⟨i, hi⟩ := reach_of_fpath f g X hgX j x hx (hj ▸ hx')
    exact ⟨i, hi.trans hj⟩
  · intro horbg u hu w hw
    refine reach_bound f V hfV u w hu ?_
    have hSne : S.Nonempty := by
      rcases mem_vertsOf.1 hu with h | h
      · obtain ⟨i, hi, -⟩ := mem_tailsOf.1 h; exact ⟨i, hi⟩
      · obtain ⟨i, hi, -⟩ := mem_headsOf.1 h; exact ⟨i, hi⟩
    obtain ⟨y0, hy0⟩ := lkY_nonempty G S hlink hSne
    have toX : ∀ u ∈ V, ∃ x ∈ X, ∃ kk, f^[kk] u = x := by
      intro u hu
      by_cases huY : u ∈ Y
      · exact ⟨f u, by rw [hfY u huY]; exact mM_maps X Y M hPM u huY, 1, rfl⟩
      obtain ⟨j, -, hj⟩ := hC0 (f0 u) (hf0V u hu) y0 (hYV y0 hy0)
      obtain ⟨kk, hp, hyY⟩ := fpath_exists f0 Y u ⟨j + 1, by omega,
        by rw [Function.iterate_succ_apply, hj]; exact hy0⟩
      have hT : ∀ i < kk, f0^[i] u ∈ T := by
        intro i hi
        rcases Nat.eq_zero_or_pos i with rfl | hpos
        · exact verts_cases G S u hu huY
        · exact verts_cases G S _ (hmap0.iterate i hu) (hp.2.2 i hpos hi)
      have e := iter_on f0 f T hag u kk hT
      refine ⟨f (f0^[kk] u), ?_, kk + 1, by rw [Function.iterate_succ_apply', e]⟩
      rw [hfY _ hyY]; exact mM_maps X Y M hPM _ hyY
    have fromX : ∀ w ∈ V, ∃ x ∈ X, ∃ kk, f^[kk] x = w := by
      intro w hw
      by_cases hwX : w ∈ X
      · exact ⟨w, hwX, 0, rfl⟩
      have hx0 := hf0Y y0 hy0
      obtain ⟨j, -, hj⟩ := hC0 (f0 y0) (hXV _ hx0) w hw
      have hj0 : 0 < j := by
        rcases Nat.eq_zero_or_pos j with h0 | h0
        · rw [h0] at hj; exact absurd (hj ▸ hx0) hwX
        · exact h0
      obtain ⟨x, hxX, kk, hp⟩ := fpath_back f0 X (f0 y0) j hx0 hj0
      rw [hj] at hp
      have hT : ∀ i < kk, f0^[i] x ∈ T := by
        intro i hi
        rcases Nat.eq_zero_or_pos i with rfl | hpos
        · exact hXT x hxX
        · refine verts_cases G S _ (hmap0.iterate i (hXV x hxX)) fun hY => ?_
          have h1 : f0^[i + 1] x ∈ X := by rw [Function.iterate_succ_apply']; exact hf0Y _ hY
          rcases Nat.lt_or_ge (i + 1) kk with h2 | h2
          · exact hp.2.2 (i + 1) (by omega) h2 h1
          · have : i + 1 = kk := by omega
            rw [this, hp.2.1] at h1
            exact hwX h1
      exact ⟨x, hxX, kk, (iter_on f0 f T hag x kk hT).trans hp.2.1⟩
    obtain ⟨x, hx, k1, hk1⟩ := toX u hu
    obtain ⟨x', hx', k2, hk2⟩ := fromX w hw
    obtain ⟨i, hi⟩ := horbg x hx x' hx'
    obtain ⟨J, hJ⟩ := fiter_of_fpath f g X hgX i x hx
    refine ⟨k2 + (J + k1), ?_⟩
    rw [Function.iterate_add_apply, Function.iterate_add_apply, hk1, hJ, hi, hk2]

/-! ## Permutations of `Fin s` -/

/-- The permutation of `Fin s` induced by a bijection `F : P → Q` (identity otherwise). -/
private noncomputable def permOf (P Q : Finset ℕ) (s : ℕ) (hP : P.card = s) (hQ : Q.card = s)
    (F : ℕ → ℕ) : Equiv.Perm (Fin s) := by
  classical
  exact if h : (∀ x ∈ P, F x ∈ Q) ∧ (∀ x ∈ P, ∀ x' ∈ P, F x = F x' → x = x') then
    Equiv.ofBijective (fun i => (Q.orderIsoOfFin hQ).symm
        ⟨F (P.orderIsoOfFin hP i), h.1 _ (P.orderIsoOfFin hP i).2⟩)
      (Finite.injective_iff_bijective.mp (by
        intro i i' hii
        have h2 := congrArg Subtype.val ((Q.orderIsoOfFin hQ).symm.injective hii)
        have := h.2 _ (P.orderIsoOfFin hP i).2 _ (P.orderIsoOfFin hP i').2 h2
        exact (P.orderIsoOfFin hP).injective (Subtype.ext this)))
  else 1

private theorem permOf_spec (P Q : Finset ℕ) (s : ℕ) (hP : P.card = s) (hQ : Q.card = s)
    (F : ℕ → ℕ) (h1 : ∀ x ∈ P, F x ∈ Q) (h2 : ∀ x ∈ P, ∀ x' ∈ P, F x = F x' → x = x')
    (i : Fin s) :
    ((Q.orderIsoOfFin hQ) (permOf P Q s hP hQ F i) : ℕ) = F (P.orderIsoOfFin hP i) := by
  unfold permOf
  split_ifs with h
  · simp
  · exact absurd ⟨h1, h2⟩ h

private theorem oneOrbit_iff (X Y : Finset ℕ) (s : ℕ) (hX : X.card = s) (hY : Y.card = s)
    (p mm : ℕ → ℕ) (hp1 : ∀ x ∈ X, p x ∈ Y) (hp2 : ∀ x ∈ X, ∀ x' ∈ X, p x = p x' → x = x')
    (hm1 : ∀ y ∈ Y, mm y ∈ X) (hm2 : ∀ y ∈ Y, ∀ y' ∈ Y, mm y = mm y' → y = y') :
    OneOrbit ((permOf X Y s hX hY p).symm.symm.trans (permOf Y X s hY hX mm)) ↔
      ∀ x ∈ X, ∀ x' ∈ X, ∃ j, (fun x => mm (p x))^[j] x = x' := by
  set π := (permOf X Y s hX hY p).symm.symm.trans (permOf Y X s hY hX mm)
  set eX := X.orderIsoOfFin hX
  have hstep : ∀ i, (eX (π i) : ℕ) = mm (p (eX i)) := by
    intro i
    simp only [π, Equiv.symm_symm, Equiv.trans_apply]
    rw [permOf_spec Y X s hY hX mm hm1 hm2, permOf_spec X Y s hX hY p hp1 hp2]
  have hiter : ∀ j i, (eX ((π ^ j) i) : ℕ) = (fun x => mm (p x))^[j] (eX i) := by
    intro j
    induction j with
    | zero => intro i; rfl
    | succ j ih =>
      intro i
      rw [pow_succ, Equiv.Perm.mul_apply, ih, hstep, Function.iterate_succ_apply]
  constructor
  · intro h x hx x' hx'
    obtain ⟨j, hj⟩ := h (eX.symm ⟨x, hx⟩) (eX.symm ⟨x', hx'⟩)
    refine ⟨j, ?_⟩
    have := hiter j (eX.symm ⟨x, hx⟩)
    rw [hj] at this
    simpa using this.symm
  · intro h i i'
    obtain ⟨j, hj⟩ := h (eX i) (eX i).2 (eX i') (eX i').2
    refine ⟨j, eX.injective (Subtype.ext ?_)⟩
    rw [hiter, hj]

/-! ## One fiber: the triangular argument -/

private theorem fiber_le (G : Digraph) (A B : Finset ℕ) (j : ℕ) (F : Finset (Finset ℕ))
    (hF : ∀ S ∈ F, S ⊆ range G.arcs.length ∧ tailsOf G S = A ∧ headsOf G S = B ∧
      A.card = j ∧ ∃ k : HClass, IsCanon (LinkElig G) (hWt G) k S) (hj : 0 < j) :
    F.card ≤ 4 ^ j := by
  classical
  rcases F.eq_empty_or_nonempty with hF0 | ⟨S0, hS0⟩
  · simp [hF0]
  set X := A \ B with hXdef
  set Y := B \ A with hYdef
  set I := A ∩ B with hIdef
  have hlk : ∀ S ∈ F, lkX G S = X ∧ lkI G S = I ∧ lkY G S = Y := by
    intro S hS
    obtain ⟨-, hA, hB, -⟩ := hF S hS
    unfold lkX lkI lkY
    rw [hA, hB]
    exact ⟨rfl, rfl, rfl⟩
  have hk : ∀ S ∈ F, ∃ M : Finset (ℕ × ℕ), IsLinkage G S ∧ IsPM X Y M ∧ Compat G S M ∧
      ∀ S', LinkElig G (X, I, Y, M) S' → setWt (hWt G) S ≤ setWt (hWt G) S' := by
    intro S hS
    obtain ⟨-, -, -, -, ⟨⟨k1, k2, k3, M⟩, ⟨hl, hX, hI, hY, hPM, hC⟩, hmin⟩⟩ := hF S hS
    obtain ⟨hX', hI', hY'⟩ := hlk S hS
    dsimp only at hX hI hY hPM hC
    rw [hX'] at hX; rw [hI'] at hI; rw [hY'] at hY
    subst hX hI hY
    exact ⟨M, hl, hPM, hC, hmin⟩
  choose! Mf hMf using hk
  -- sizes
  obtain ⟨-, hA0, hB0, hAj, -⟩ := hF S0 hS0
  have hl0 := (hMf S0 hS0).1
  have hS0ne : S0.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    have hA : A = ∅ := by rw [← hA0, h]; rfl
    rw [hA, card_empty] at hAj
    omega
  have hYne : Y.Nonempty := (hlk S0 hS0).2.2 ▸ lkY_nonempty G S0 hl0 hS0ne
  have hAB : A.card = B.card := by
    rw [← hA0, ← hB0, tailsOf, headsOf,
      card_image_of_injOn (fun a ha b hb hab => hl0.2.1 a ha b hb hab),
      card_image_of_injOn (fun a ha b hb hab => hl0.2.2.1 a ha b hb hab)]
  have hXY : X.card = Y.card := by
    have h1 : X.card + I.card = A.card := card_sdiff_add_card_inter A B
    have h2 : Y.card + I.card = B.card := by
      rw [hYdef, hIdef, inter_comm]; exact card_sdiff_add_card_inter B A
    omega
  obtain ⟨t, ht⟩ : ∃ t, Y.card = t + 1 := ⟨Y.card - 1, by have := hYne.card_pos; omega⟩
  have hXc : X.card = t + 1 := hXY.trans ht
  have hXj : t + 1 ≤ j := by
    rw [← hXc, ← hAj]; exact card_le_card sdiff_subset
  -- path maps and matchings
  have hPMS : ∀ S ∈ F, ∀ M, IsPM X Y M → IsPM (lkX G S) (lkY G S) M := by
    intro S hS M hM; rw [(hlk S hS).1, (hlk S hS).2.2]; exact hM
  have hp1 : ∀ S ∈ F, ∀ x ∈ X, pS G S (Mf S) x ∈ Y := by
    intro S hS x hx
    obtain ⟨hl, hPM, hC, -⟩ := hMf S hS
    have := (pS_full G S (Mf S) hl (hPMS S hS _ hPM) hC x ((hlk S hS).1 ▸ hx)).1
    rwa [(hlk S hS).2.2] at this
  have hp2 : ∀ S ∈ F, ∀ x ∈ X, ∀ x' ∈ X, pS G S (Mf S) x = pS G S (Mf S) x' → x = x' := by
    intro S hS x hx x' hx'
    obtain ⟨hl, hPM, hC, -⟩ := hMf S hS
    exact pS_inj G S (Mf S) hl (hPMS S hS _ hPM) hC x ((hlk S hS).1 ▸ hx) x'
      ((hlk S hS).1 ▸ hx')
  let row : Finset ℕ → Equiv.Perm (Fin (t + 1)) := fun S =>
    (permOf X Y (t + 1) hXc ht (pS G S (Mf S))).symm
  let col : Finset ℕ → Equiv.Perm (Fin (t + 1)) := fun S =>
    permOf Y X (t + 1) ht hXc (mM (Mf S))
  have key : ∀ S ∈ F, ∀ S' ∈ F, (mcMatrix t (row S) (col S') ≠ 0 ↔ Compat G S (Mf S')) := by
    intro S hS S' hS'
    obtain ⟨hl, hPM, hC, -⟩ := hMf S hS
    obtain ⟨-, hPM', -, -⟩ := hMf S' hS'
    have e1 : mcMatrix t (row S) (col S') ≠ 0 ↔ OneOrbit ((row S).symm.trans (col S')) := by
      simp only [mcMatrix, Matrix.of_apply]
      split_ifs with h
      · exact ⟨fun _ => h, fun _ => by decide⟩
      · exact ⟨fun h' => absurd rfl h', fun h' => absurd h' h⟩
    rw [e1, oneOrbit_iff X Y (t + 1) hXc ht _ _ (hp1 S hS) (hp2 S hS)
      (mM_maps X Y _ hPM') (mM_inj X Y _ hPM'),
      compat_iff G S (Mf S) (Mf S') hl (hPMS S hS _ hPM) hC (hPMS S hS _ hPM'),
      (hlk S hS).1]
  -- enumeration by weight
  have hWinj : Set.InjOn (setWt (hWt G)) (F : Set (Finset ℕ)) := by
    intro S hS S' hS' he
    exact lexWt_inj _ _ _ le_rfl S S' (hF S hS).1 (hF S' hS').1 he
  set Wt := F.image (setWt (hWt G)) with hWt'
  have hWc : Wt.card = F.card := card_image_of_injOn hWinj
  set e := Wt.orderEmbOfFin hWc
  have hsel : ∀ i, ∃ S ∈ F, setWt (hWt G) S = e i := fun i => mem_image.1 (Wt.orderEmbOfFin_mem hWc i)
  choose Sel hSelF hSelW using hsel
  have htri := le_rank_of_triangular (mcMatrix t) F.card (fun i => row (Sel i))
    (fun i => col (Sel i)) (fun i => (key _ (hSelF i) _ (hSelF i)).2 (hMf _ (hSelF i)).2.2.1)
    (fun i i' hii => by
      by_contra hne
      have hC := (key _ (hSelF i) _ (hSelF i')).1 hne
      obtain ⟨hl, -, -, -⟩ := hMf _ (hSelF i)
      obtain ⟨-, hPM', -, hmin⟩ := hMf _ (hSelF i')
      obtain ⟨hX, hI, hY⟩ := hlk _ (hSelF i)
      have := hmin (Sel i) ⟨hl, hX, hI, hY, hPM', hC⟩
      rw [hSelW, hSelW] at this
      exact absurd (e.strictMono hii) (not_lt.2 this))
  calc F.card ≤ (mcMatrix t).rank := htri
    _ ≤ 2 ^ (2 * (t + 1)) := mcMatrix_rank_le t
    _ = 4 ^ (t + 1) := by rw [pow_mul]; norm_num
    _ ≤ 4 ^ j := Nat.pow_le_pow_right (by norm_num) hXj

theorem card_memH_size_le (G : Digraph) (hwf : G.WellFormed) (j : ℕ) :
    ((famLe G.arcs.length j (memH G)).filter fun S => S.card = j).card ≤
      4 ^ j * (G.n.choose j) ^ 2 := by
  classical
  set m := G.arcs.length with hm
  set Fam := (famLe m j (memH G)).filter fun S => S.card = j with hFam
  have hmemFam : ∀ S ∈ Fam, S ⊆ range m ∧ S.card = j ∧ (S = ∅ ∨
      ∃ k : HClass, IsCanon (LinkElig G) (hWt G) k S) := by
    intro S hS
    simp only [hFam, famLe, mem_filter, mem_powerset] at hS
    obtain ⟨⟨h1, -, h3⟩, h4⟩ := hS
    refine ⟨h1, h4, ?_⟩
    simpa [memH] using h3
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · have : Fam ⊆ {∅} := by
      intro S hS
      rw [mem_singleton]
      exact card_eq_zero.1 (hmemFam S hS).2.1
    simpa using card_le_card this
  -- every member is canonical
  have hcan : ∀ S ∈ Fam, S ⊆ range m ∧ S.card = j ∧ ∃ k : HClass,
      IsCanon (LinkElig G) (hWt G) k S := by
    intro S hS
    obtain ⟨h1, h2, h3 | h3⟩ := hmemFam S hS
    · subst h3; simp at h2; omega
    · exact ⟨h1, h2, h3⟩
  have hends : ∀ S ⊆ range m, tailsOf G S ⊆ range G.n ∧ headsOf G S ⊆ range G.n := by
    intro S hS
    have key : ∀ i ∈ S, (arcAt G i).1 < G.n ∧ (arcAt G i).2 < G.n := by
      intro i hi
      have him : i < m := mem_range.1 (hS hi)
      have hmem := List.getElem_mem him
      have := hwf.1 _ hmem
      simp only [arcAt, List.getD_eq_getElem _ _ him]
      exact ⟨this.1, this.2.1⟩
    constructor
    · intro v hv
      obtain ⟨i, hi, rfl⟩ := mem_tailsOf.1 hv
      exact mem_range.2 (key i hi).1
    · intro v hv
      obtain ⟨i, hi, rfl⟩ := mem_headsOf.1 hv
      exact mem_range.2 (key i hi).2
  have hcards : ∀ S ∈ Fam, (tailsOf G S).card = j ∧ (headsOf G S).card = j := by
    intro S hS
    obtain ⟨h1, h2, ⟨k, hk, -⟩⟩ := hcan S hS
    have hl := hk.1
    refine ⟨?_, ?_⟩
    · rw [tailsOf, card_image_of_injOn (fun a ha b hb hab => hl.2.1 a ha b hb hab), h2]
    · rw [headsOf, card_image_of_injOn (fun a ha b hb hab => hl.2.2.1 a ha b hb hab), h2]
  set φ : Finset ℕ → Finset ℕ × Finset ℕ := fun S => (tailsOf G S, headsOf G S) with hφ
  have himg : Fam.image φ ⊆ (powersetCard j (range G.n)) ×ˢ (powersetCard j (range G.n)) := by
    intro p hp
    obtain ⟨S, hS, rfl⟩ := mem_image.1 hp
    have he := hends S (hcan S hS).1
    exact mem_product.2 ⟨mem_powersetCard.2 ⟨he.1, (hcards S hS).1⟩,
      mem_powersetCard.2 ⟨he.2, (hcards S hS).2⟩⟩
  have hfib : ∀ b ∈ Fam.image φ, (Fam.filter fun S => φ S = b).card ≤ 4 ^ j := by
    rintro ⟨A, B⟩ -
    refine fiber_le G A B j (Fam.filter fun S => φ S = (A, B)) ?_ hj
    intro S hS
    rw [mem_filter] at hS
    obtain ⟨h1, h2, hk⟩ := hcan S hS.1
    have hAB := Prod.mk.inj hS.2
    refine ⟨h1, hAB.1, hAB.2, ?_, hk⟩
    rw [← hAB.1]; exact (hcards S hS.1).1
  calc Fam.card ≤ 4 ^ j * (Fam.image φ).card := card_le_mul_card_image Fam _ hfib
    _ ≤ 4 ^ j * (G.n.choose j) ^ 2 := by
      refine Nat.mul_le_mul_left _ ((card_le_card himg).trans ?_)
      rw [card_product, card_powersetCard, card_range, sq]

theorem hEll_pos_le (n : ℕ) (hn : 1 ≤ n) : 1 ≤ hEll n ∧ hEll n ≤ n := by
  refine ⟨Nat.le_add_left _ _, ?_⟩
  have hL : 2 ≤ hLog n := by
    unfold hLog
    exact (Nat.le_log_iff_pow_le (by norm_num) (by omega)).2 (by omega)
  have h4 : 4 ≤ hLog n ^ 2 := by nlinarith
  have : n / hLog n ^ 2 ≤ n / 4 := Nat.div_le_div_left h4 (by norm_num)
  unfold hEll
  omega

theorem famLe_memH_lt (G : Digraph) (hwf : G.WellFormed) (hn : 1 ≤ G.n) :
    (famLe G.arcs.length (hEll G.n) (memH G)).card < hD G.n ^ hEll G.n := by
  classical
  obtain ⟨hℓ1, hℓn⟩ := hEll_pos_le G.n hn
  set ℓ := hEll G.n with hℓ
  set n := G.n with hndef
  set m := G.arcs.length with hm
  set q := n / ℓ + 1 with hq
  have hsplit : (famLe m ℓ (memH G)).card =
      ∑ j ∈ range (ℓ + 1), ((famLe m ℓ (memH G)).filter fun S => S.card = j).card := by
    refine card_eq_sum_card_fiberwise (f := Finset.card) ?_
    intro S hS
    simp only [famLe, coe_filter, Set.mem_ofPred_eq] at hS
    simp only [coe_range, Set.mem_Iio]
    omega
  have hfib : ∀ j ∈ range (ℓ + 1), ((famLe m ℓ (memH G)).filter fun S => S.card = j) =
      ((famLe m j (memH G)).filter fun S => S.card = j) := by
    intro j hj
    rw [mem_range] at hj
    ext S
    simp only [famLe, mem_filter]
    constructor
    · rintro ⟨⟨h1, -, h3⟩, h4⟩; exact ⟨⟨h1, h4.le, h3⟩, h4⟩
    · rintro ⟨⟨h1, -, h3⟩, h4⟩; exact ⟨⟨h1, by omega, h3⟩, h4⟩
  have hX : 0 < (3 * q) ^ (2 * ℓ) := by positivity
  calc (famLe m ℓ (memH G)).card
      = ∑ j ∈ range (ℓ + 1), ((famLe m j (memH G)).filter fun S => S.card = j).card := by
        rw [hsplit]; exact sum_congr rfl fun j hj => by rw [hfib j hj]
    _ ≤ ∑ j ∈ range (ℓ + 1), 4 ^ j * (3 * q) ^ (2 * ℓ) := by
        refine sum_le_sum fun j hj => (card_memH_size_le G hwf j).trans ?_
        rw [mem_range] at hj
        refine Nat.mul_le_mul_left _ ?_
        rw [pow_mul']
        exact Nat.pow_le_pow_left (choose_le_bound n ℓ j (by omega) hℓ1 hℓn) 2
    _ = (∑ j ∈ range (ℓ + 1), 4 ^ j) * (3 * q) ^ (2 * ℓ) := by rw [sum_mul]
    _ < 2 * 4 ^ ℓ * (3 * q) ^ (2 * ℓ) := Nat.mul_lt_mul_of_pos_right (geom4_lt ℓ) hX
    _ ≤ 2 ^ ℓ * 4 ^ ℓ * (3 * q) ^ (2 * ℓ) := by
        refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ?_)
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by norm_num) hℓ1
    _ = hD n ^ ℓ := by
        rw [hD, ← hℓ, ← hq, pow_mul, ← mul_pow, ← mul_pow]; ring_nf

end RingCSP.Cont
