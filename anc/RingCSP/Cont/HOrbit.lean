module

public import RingCSP.Cont.HDefs

@[expose] public section

namespace RingCSP.Cont

open Finset RingCSPSpecCont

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

private theorem tails_eq_of {G : Digraph} {T T' : Finset ℕ} (hX : lkX G T' = lkX G T)
    (hI : lkI G T' = lkI G T) : tailsOf G T' = tailsOf G T := by
  rw [← sdiff_union_inter (tailsOf G T') (headsOf G T'),
    ← sdiff_union_inter (tailsOf G T) (headsOf G T)]
  exact congrArg₂ (· ∪ ·) hX hI

private theorem heads_eq_of {G : Digraph} {T T' : Finset ℕ} (hY : lkY G T' = lkY G T)
    (hI : lkI G T' = lkI G T) : headsOf G T' = headsOf G T := by
  rw [← sdiff_union_inter (headsOf G T') (tailsOf G T'),
    ← sdiff_union_inter (headsOf G T) (tailsOf G T), inter_comm (headsOf G T'),
    inter_comm (headsOf G T)]
  exact congrArg₂ (· ∪ ·) hY hI

theorem link_sub (G : Digraph) (hwf : G.WellFormed) (k : HClass) (S T : Finset ℕ)
    (hS : LinkElig G k S) (hTS : T ⊆ S) :
    ∃ MR : Finset (ℕ × ℕ), LinkElig G (lkX G T, lkI G T, lkY G T, MR) T ∧
      ∀ T', LinkElig G (lkX G T, lkI G T, lkY G T, MR) T' → LinkElig G k ((S \ T) ∪ T') := by
  classical
  obtain ⟨⟨hSr, hSo, hSi, hSa⟩, hX, hI, hY, hPM, hC⟩ := hS
  set M := k.2.2.2 with hMdef
  have hPMS : IsPM (lkX G S) (lkY G S) M := by rw [hX, hY]; exact hPM
  set f := lkSucc G S M with hfdef
  set V := vertsOf G S with hVdef
  set B := vertsOf G T with hBdef
  have hfV : ∀ v ∈ V, f v ∈ V := lk_maps G S M hSo hPMS
  have hfinj : Set.InjOn f V := lk_inj G S M hSo hSi hPMS
  have horb : ∀ v ∈ V, ∀ w ∈ V, ∃ j, f^[j] v = w :=
    fun v hv w hw => (hC v hv w hw).imp fun j h => h.2
  have htTS : tailsOf G T ⊆ tailsOf G S := image_subset_image hTS
  have hhTS : headsOf G T ⊆ headsOf G S := image_subset_image hTS
  have hBV : B ⊆ V := union_subset_union htTS hhTS
  have htB : tailsOf G T ⊆ B := subset_union_left
  have hhB : headsOf G T ⊆ B := subset_union_right
  have hXB : lkX G T ⊆ B := sdiff_subset.trans htB
  have hYB : lkY G T ⊆ B := sdiff_subset.trans hhB
  have hfarc : ∀ i ∈ S, f (arcAt G i).1 = (arcAt G i).2 := fun i hi => lkSucc_arc G S M hSo i hi
  -- the orbit returns
  have hret : ∀ v ∈ V, ∃ j, 0 < j ∧ f^[j] v = v := by
    intro v hv
    obtain ⟨j, hj⟩ := horb (f v) (hfV v hv) v hv
    exact ⟨j + 1, by omega, by rw [Function.iterate_succ_apply]; exact hj⟩
  -- forward first hits from `Y_T` land in `X_T`
  have hfwd : ∀ y ∈ lkY G T, ∃ x ∈ lkX G T, ∃ k, FPath f B y x k := by
    intro y hy
    obtain ⟨j, hj, hjy⟩ := hret y (hBV (hYB hy))
    obtain ⟨k, hp, hxB⟩ := fpath_exists f B y ⟨j, hj, by rw [hjy]; exact hYB hy⟩
    refine ⟨_, ?_, k, hp⟩
    refine mem_sdiff.2 ⟨(mem_vertsOf.1 hxB).resolve_right ?_, ?_⟩ <;>
    · intro hh
      obtain ⟨i, hi, hix⟩ := mem_headsOf.1 hh
      have hk := hp.1
      have e : f (f^[k - 1] y) = f (arcAt G i).1 := by
        rw [hfarc i (hTS hi), hix, ← Function.iterate_succ_apply' f (k - 1),
          Nat.succ_eq_add_one, Nat.sub_add_cancel hk]
      have htV : (arcAt G i).1 ∈ V := hBV (htB (mem_tailsOf.2 ⟨i, hi, rfl⟩))
      have hyV : f^[k - 1] y ∈ V :=
        (Set.MapsTo.iterate (f := f) (s := (V : Set ℕ)) (fun x hx => hfV x hx) (k - 1))
          (hBV (hYB hy))
      have e2 := hfinj hyV htV e
      rcases Nat.eq_zero_or_pos (k - 1) with h0 | hpos
      · rw [h0] at e2
        have e3 : y = (arcAt G i).1 := e2
        exact (mem_sdiff.1 hy).2 (e3 ▸ mem_tailsOf.2 ⟨i, hi, rfl⟩)
      · exact hp.2.2 (k - 1) hpos (by omega) (e2 ▸ htB (mem_tailsOf.2 ⟨i, hi, rfl⟩))
  -- backward last visits into `X_T` come from `Y_T`
  have hbwd : ∀ x ∈ lkX G T, ∃ y ∈ lkY G T, ∃ k, FPath f B y x k := by
    intro x hx
    obtain ⟨j, hj, hjx⟩ := hret x (hBV (hXB hx))
    obtain ⟨y, hyB, k, hp⟩ := fpath_back f B x j (hXB hx) hj
    rw [hjx] at hp
    refine ⟨y, mem_sdiff.2 ⟨(mem_vertsOf.1 hyB).resolve_left ?_, ?_⟩, k, hp⟩ <;>
    · intro ht
      obtain ⟨i, hi, rfl⟩ := mem_tailsOf.1 ht
      have hf1 : f^[1] (arcAt G i).1 ∈ B := by
        simp only [Function.iterate_one, hfarc i (hTS hi)]
        exact hhB (mem_headsOf.2 ⟨i, hi, rfl⟩)
      rcases Nat.lt_or_ge 1 k with h1 | h1
      · exact hp.2.2 1 one_pos h1 hf1
      · have hk1 : k = 1 := by have := hp.1; omega
        have hx' := hp.2.1
        rw [hk1, Function.iterate_one, hfarc i (hTS hi)] at hx'
        exact (mem_sdiff.1 hx).2 (hx' ▸ mem_headsOf.2 ⟨i, hi, rfl⟩)
  set MR := ((lkY G T) ×ˢ (lkX G T)).filter fun p => ∃ k, FPath f B p.1 p.2 k with hMR
  have hPMR : IsPM (lkX G T) (lkY G T) MR := by
    refine ⟨filter_subset _ _, fun y hy => ?_, fun x hx => ?_⟩
    · obtain ⟨x, hx, kk, hp⟩ := hfwd y hy
      refine card_eq_one.2 ⟨(y, x), ?_⟩
      ext ⟨a, b⟩
      simp only [hMR, mem_filter, mem_product, mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨ha, hb⟩, k', hp'⟩, rfl⟩
        exact ⟨rfl, (fpath_unique f B a b x k' kk hp' hp (hXB hb) (hXB hx)).1⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨⟨⟨hy, hx⟩, kk, hp⟩, rfl⟩
    · obtain ⟨y, hy, kk, hp⟩ := hbwd x hx
      refine card_eq_one.2 ⟨(y, x), ?_⟩
      ext ⟨a, b⟩
      simp only [hMR, mem_filter, mem_product, mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨ha, hb⟩, k', hp'⟩, rfl⟩
        exact ⟨fpath_inj f V B hfV hfinj a y b k' kk (hYB ha) (hYB hy) hBV hp' hp, rfl⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨⟨⟨hy, hx⟩, kk, hp⟩, rfl⟩
  have hTo : ∀ i ∈ T, ∀ j ∈ T, (arcAt G i).1 = (arcAt G j).1 → i = j :=
    fun i hi j hj => hSo i (hTS hi) j (hTS hj)
  have hTi : ∀ i ∈ T, ∀ j ∈ T, (arcAt G i).2 = (arcAt G j).2 → i = j :=
    fun i hi j hj => hSi i (hTS hi) j (hTS hj)
  have hTlink : IsLinkage G T :=
    ⟨hTS.trans hSr, hTo, hTi, fun U hU => hSa U (mem_powerset.2 ((mem_powerset.1 hU).trans hTS))⟩
  -- `lkSucc G T MR` is the first-return map of `f` to `B`
  have hgT : ∀ v ∈ B, lkSucc G T MR v ∈ B ∧ ∃ k, FPath f B v (lkSucc G T MR v) k := by
    intro v hv
    by_cases ht : v ∈ tailsOf G T
    · obtain ⟨i, hi, rfl⟩ := mem_tailsOf.1 ht
      rw [lkSucc_arc G T MR hTo i hi]
      refine ⟨hhB (mem_headsOf.2 ⟨i, hi, rfl⟩), 1, one_pos, ?_, fun i h1 h2 => by omega⟩
      rw [Function.iterate_one, hfarc i (hTS hi)]
    · have hY' : v ∈ lkY G T := mem_sdiff.2 ⟨(mem_vertsOf.1 hv).resolve_left ht, ht⟩
      have h := lkSucc_Y G T MR v ht (hPMR.2.1 v hY')
      rw [hMR, mem_filter, mem_product] at h
      exact ⟨hXB h.1.2, h.2⟩
  have hCT : Compat G T MR := by
    intro v hv w hw
    obtain ⟨j, hj⟩ := horb v (hBV hv) w (hBV hw)
    obtain ⟨i, hi⟩ := reach_of_fpath f _ B hgT j v hv (hj ▸ hw)
    exact reach_bound _ B (fun x hx => (hgT x hx).1) v w hv ⟨i, hi.trans hj⟩
  refine ⟨MR, ⟨hTlink, rfl, rfl, rfl, hPMR, hCT⟩, ?_⟩
  -- the replacement
  intro T' hT'
  obtain ⟨⟨hT'r, hT'o, hT'i, -⟩, hX', hI', hY', hPM', hC'⟩ := hT'
  dsimp only at hX' hI' hY' hPM' hC'
  have htT' : tailsOf G T' = tailsOf G T := tails_eq_of hX' hI'
  have hhT' : headsOf G T' = headsOf G T := heads_eq_of hY' hI'
  have hBT' : vertsOf G T' = B := by
    show tailsOf G T' ∪ headsOf G T' = _; rw [htT', hhT']; rfl
  set S' := (S \ T) ∪ T' with hS'
  have htS' : tailsOf G S' = tailsOf G S := by
    unfold tailsOf at htT' ⊢
    rw [hS', image_union, htT', ← image_union, sdiff_union_of_subset hTS]
  have hhS' : headsOf G S' = headsOf G S := by
    unfold headsOf at hhT' ⊢
    rw [hS', image_union, hhT', ← image_union, sdiff_union_of_subset hTS]
  have hVS' : vertsOf G S' = V := by
    show tailsOf G S' ∪ headsOf G S' = _; rw [htS', hhS']; rfl
  have hXS' : lkX G S' = lkX G S := by unfold lkX; rw [htS', hhS']
  have hIS' : lkI G S' = lkI G S := by unfold lkI; rw [htS', hhS']
  have hYS' : lkY G S' = lkY G S := by unfold lkY; rw [htS', hhS']
  have hS'r : S' ⊆ range G.arcs.length := union_subset (sdiff_subset.trans hSr) hT'r
  have hS'o : ∀ i ∈ S', ∀ j ∈ S', (arcAt G i).1 = (arcAt G j).1 → i = j := by
    have cross : ∀ i ∈ S \ T, ∀ j ∈ T', (arcAt G i).1 ≠ (arcAt G j).1 := by
      intro i hi j hj he
      have : (arcAt G j).1 ∈ tailsOf G T := htT' ▸ mem_tailsOf.2 ⟨j, hj, rfl⟩
      obtain ⟨t, ht, hte⟩ := mem_tailsOf.1 this
      have := hSo i (mem_sdiff.1 hi).1 t (hTS ht) (he.trans hte.symm)
      exact (mem_sdiff.1 hi).2 (this ▸ ht)
    intro i hi j hj he
    rcases mem_union.1 hi with hi | hi <;> rcases mem_union.1 hj with hj | hj
    · exact hSo i (mem_sdiff.1 hi).1 j (mem_sdiff.1 hj).1 he
    · exact absurd he (cross i hi j hj)
    · exact absurd he.symm (cross j hj i hi)
    · exact hT'o i hi j hj he
  have hS'i : ∀ i ∈ S', ∀ j ∈ S', (arcAt G i).2 = (arcAt G j).2 → i = j := by
    have cross : ∀ i ∈ S \ T, ∀ j ∈ T', (arcAt G i).2 ≠ (arcAt G j).2 := by
      intro i hi j hj he
      have : (arcAt G j).2 ∈ headsOf G T := hhT' ▸ mem_headsOf.2 ⟨j, hj, rfl⟩
      obtain ⟨t, ht, hte⟩ := mem_headsOf.1 this
      have := hSi i (mem_sdiff.1 hi).1 t (hTS ht) (he.trans hte.symm)
      exact (mem_sdiff.1 hi).2 (this ▸ ht)
    intro i hi j hj he
    rcases mem_union.1 hi with hi | hi <;> rcases mem_union.1 hj with hj | hj
    · exact hSi i (mem_sdiff.1 hi).1 j (mem_sdiff.1 hj).1 he
    · exact absurd he (cross i hi j hj)
    · exact absurd he.symm (cross j hj i hi)
    · exact hT'i i hi j hj he
  have hPMS' : IsPM (lkX G S') (lkY G S') M := by rw [hXS', hYS']; exact hPMS
  set f' := lkSucc G S' M with hf'def
  have hf'V : ∀ v ∈ V, f' v ∈ V := hVS' ▸ lk_maps G S' M hS'o hPMS'
  have hag : ∀ v, v ∉ tailsOf G T → f' v = f v := by
    intro v hv
    have hfilt : (S'.filter fun i => (arcAt G i).1 = v) = S.filter fun i => (arcAt G i).1 = v := by
      ext i
      simp only [mem_filter, hS', mem_union, mem_sdiff]
      constructor
      · rintro ⟨h | h, he⟩
        · exact ⟨h.1, he⟩
        · exact absurd (htT' ▸ mem_tailsOf.2 ⟨i, h, he⟩) hv
      · rintro ⟨h, he⟩
        exact ⟨Or.inl ⟨h, fun hT => hv (mem_tailsOf.2 ⟨i, hT, he⟩)⟩, he⟩
    rw [hf'def, hfdef]
    unfold lkSucc
    rw [hfilt]
  have hg' : ∀ v ∈ B, lkSucc G T' MR v ∈ B ∧ ∃ k, FPath f' B v (lkSucc G T' MR v) k := by
    intro v hv
    by_cases ht : v ∈ tailsOf G T
    · obtain ⟨i, hi, rfl⟩ := mem_tailsOf.1 (htT' ▸ ht)
      rw [lkSucc_arc G T' MR hT'o i hi]
      refine ⟨hhB (hhT' ▸ mem_headsOf.2 ⟨i, hi, rfl⟩), 1, one_pos, ?_, fun i h1 h2 => by omega⟩
      rw [Function.iterate_one, hf'def, lkSucc_arc G S' M hS'o i (mem_union_right _ hi)]
    · have hY' : v ∈ lkY G T := mem_sdiff.2 ⟨(mem_vertsOf.1 hv).resolve_left ht, ht⟩
      have h := lkSucc_Y G T' MR v (htT' ▸ ht) (hPM'.2.1 v hY')
      rw [hMR, mem_filter, mem_product] at h
      obtain ⟨kk, hp⟩ := h.2
      exact ⟨hXB h.1.2, kk, fpath_agree f f' B _ htB hag v _ kk ht hp⟩
  have hCS' : Compat G S' M := by
    rw [Compat, hVS']
    by_cases hBne : B.Nonempty
    swap
    · -- `T = ∅ = T'`
      have hT0 : tailsOf G T = ∅ := by
        rw [not_nonempty_iff_eq_empty] at hBne; exact subset_empty.1 (hBne ▸ htB)
      have hT'0 : T' = ∅ := by rw [← htT'] at hT0; exact image_eq_empty.1 hT0
      have hTT : T = ∅ := image_eq_empty.1 hT0
      have : S' = S := by rw [hS', hT'0, hTT]; simp
      rw [this]
      exact hC
    obtain ⟨b0, hb0⟩ := hBne
    have toB : ∀ u ∈ V, ∃ b ∈ B, ∃ kk, f'^[kk] u = b := by
      intro u hu
      by_cases huB : u ∈ B
      · exact ⟨u, huB, 0, rfl⟩
      obtain ⟨j, hj⟩ := horb (f u) (hfV u hu) b0 (hBV hb0)
      obtain ⟨kk, hp, hxB⟩ := fpath_exists f B u ⟨j + 1, by omega,
        by rw [Function.iterate_succ_apply, hj]; exact hb0⟩
      exact ⟨_, hxB, kk, (fpath_agree f f' B _ htB hag u _ kk (fun h => huB (htB h)) hp).2.1⟩
    have fromB : ∀ w ∈ V, ∃ b ∈ B, ∃ kk, f'^[kk] b = w := by
      intro w hw
      by_cases hwB : w ∈ B
      · exact ⟨w, hwB, 0, rfl⟩
      obtain ⟨j, hj⟩ := horb b0 (hBV hb0) w hw
      have hj0 : 0 < j := by
        rcases Nat.eq_zero_or_pos j with h0 | h0
        · rw [h0] at hj; exact absurd (hj ▸ hb0) hwB
        · exact h0
      obtain ⟨y, hyB, kk, hp⟩ := fpath_back f B b0 j hb0 hj0
      rw [hj] at hp
      have hyt : y ∉ tailsOf G T := by
        intro ht
        obtain ⟨i, hi, rfl⟩ := mem_tailsOf.1 ht
        have hf1 : f^[1] (arcAt G i).1 ∈ B := by
          simp only [Function.iterate_one, hfarc i (hTS hi)]
          exact hhB (mem_headsOf.2 ⟨i, hi, rfl⟩)
        rcases Nat.lt_or_ge 1 kk with h1 | h1
        · exact hp.2.2 1 one_pos h1 hf1
        · have hk1 : kk = 1 := by have := hp.1; omega
          have hx' := hp.2.1
          rw [hk1] at hx'
          exact hwB (hx' ▸ hf1)
      exact ⟨y, hyB, kk, (fpath_agree f f' B _ htB hag y w kk hyt hp).2.1⟩
    intro u hu w hw
    refine reach_bound f' V hf'V u w hu ?_
    obtain ⟨b, hb, k1, hk1⟩ := toB u hu
    obtain ⟨b', hb', k2, hk2⟩ := fromB w hw
    obtain ⟨i, -, hi⟩ := hC' b (hBT' ▸ hb) b' (hBT' ▸ hb')
    obtain ⟨J, hJ⟩ := fiter_of_fpath f' _ B hg' i b hb
    refine ⟨k2 + (J + k1), ?_⟩
    rw [Function.iterate_add_apply, Function.iterate_add_apply, hk1, hJ, hi, hk2]
  -- acyclicity of `S'`
  have hS'a : ∀ U ∈ S'.powerset, U.Nonempty → ¬ headsOf G U ⊆ tailsOf G U := by
    intro U hU hUne hcl
    have hUS' := mem_powerset.1 hU
    obtain ⟨i, hi⟩ := hUne
    have hstay : ∀ j, f'^[j] (arcAt G i).1 ∈ tailsOf G U := by
      intro j
      induction j with
      | zero => exact mem_tailsOf.2 ⟨i, hi, rfl⟩
      | succ j ih =>
        obtain ⟨u, hu, hue⟩ := mem_tailsOf.1 ih
        rw [Function.iterate_succ_apply', ← hue, hf'def, lkSucc_arc G S' M hS'o u (hUS' hu)]
        exact hcl (mem_headsOf.2 ⟨u, hu, rfl⟩)
    have hSne : S.Nonempty := by
      obtain ⟨t, ht, -⟩ := mem_tailsOf.1 (htS' ▸ (image_subset_image hUS')
        (mem_tailsOf.2 ⟨i, hi, rfl⟩) : (arcAt G i).1 ∈ tailsOf G S)
      exact ⟨t, ht⟩
    obtain ⟨y, hyh, hyt⟩ := not_subset.1 (hSa S (mem_powerset_self S) hSne)
    have hvV : (arcAt G i).1 ∈ vertsOf G S' :=
      mem_vertsOf.2 (Or.inl (mem_tailsOf.2 ⟨i, hUS' hi, rfl⟩))
    have hyV : y ∈ vertsOf G S' := hVS' ▸ mem_vertsOf.2 (Or.inr hyh)
    obtain ⟨j, -, hj⟩ := hCS' _ hvV y hyV
    have := hstay j
    rw [hj] at this
    exact hyt (htS' ▸ image_subset_image hUS' this)
  exact ⟨⟨hS'r, hS'o, hS'i, hS'a⟩, hXS'.trans hX, hIS'.trans hI, hYS'.trans hY, hPM, hCS'⟩

end RingCSP.Cont
