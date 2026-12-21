module

public import RingCSP.Cont.SCDefs

@[expose] public section

namespace RingCSP.Cont.SC

open Finset RingCSPSpecCont RingCSP.Cont

/-- The fold of `unrankSub` returns the last `a < E` satisfying `P` (or `0`). -/
private theorem foldl_last (P : ℕ → Prop) [DecidablePred P] (h0 : P 0) (E : ℕ) :
    P ((List.range E).foldl (fun acc a => if P a then a else acc) 0) ∧
      ((List.range E).foldl (fun acc a => if P a then a else acc) 0 < E ∨ E = 0) ∧
      ∀ b < E, P b → b ≤ (List.range E).foldl (fun acc a => if P a then a else acc) 0 := by
  induction E with
  | zero => simp [h0]
  | succ E ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    obtain ⟨h1, h2, h3⟩ := ih
    split_ifs with hE
    · exact ⟨hE, Or.inl (by omega), fun b hb _ => by omega⟩
    · refine ⟨h1, Or.inl (by rcases h2 with h | h <;> [omega; (subst h; simp)]), fun b hb hPb => ?_⟩
      have : b ≠ E := fun h => hE (h ▸ hPb)
      exact h3 b (by omega) hPb

/-- The head of `unrankSub E (r+1) c`. -/
private def uHead (E r c : ℕ) : ℕ :=
  (List.range E).foldl (fun acc a => if Nat.choose a (r + 1) ≤ c then a else acc) 0

private theorem unrankSub_succ (E r c : ℕ) :
    unrankSub E (r + 1) c = uHead E r c :: unrankSub (uHead E r c) r
      (c - Nat.choose (uHead E r c) (r + 1)) := rfl

/-- `C(a, r+1) ≤ c < C(a+1, r+1)`, `a < E` for the head `a`. -/
private theorem head_spec (E r c : ℕ) (hc : c < Nat.choose E (r + 1)) :
    Nat.choose (uHead E r c) (r + 1) ≤ c ∧ uHead E r c < E ∧
      c - Nat.choose (uHead E r c) (r + 1) < Nat.choose (uHead E r c) r := by
  obtain ⟨h1, h2, h3⟩ := foldl_last (fun a => Nat.choose a (r + 1) ≤ c) (by simp) E
  rw [← uHead] at h1 h2 h3
  generalize uHead E r c = a at h1 h2 h3 ⊢
  have hE : 0 < E := by
    rcases Nat.eq_zero_or_pos E with h | h
    · subst h; simp at hc
    · exact h
  have haE : a < E := by rcases h2 with h | h <;> [exact h; omega]
  have hnext : c < Nat.choose (a + 1) (r + 1) := by
    by_contra hcon
    rw [not_lt] at hcon
    rcases Nat.lt_or_ge (a + 1) E with h | h
    · have := h3 (a + 1) h hcon; omega
    · have : a + 1 = E := by omega
      rw [this] at hcon; omega
  refine ⟨h1, haE, ?_⟩
  have := Nat.choose_succ_succ' a r
  omega

theorem unrankSub_spec (E r c : ℕ) (hc : c < Nat.choose E r) :
    (unrankSub E r c).length = r ∧ (unrankSub E r c).Pairwise (· > ·) ∧
      ∀ x ∈ unrankSub E r c, x < E := by
  induction r generalizing E c with
  | zero => simp [unrankSub]
  | succ r ih =>
    obtain ⟨h1, h2, h3⟩ := head_spec E r c hc
    obtain ⟨i1, i2, i3⟩ := ih _ _ h3
    simp only [unrankSub_succ, List.length_cons, i1, List.pairwise_cons, List.mem_cons,
      forall_eq_or_imp]
    exact ⟨trivial, ⟨fun x hx => i3 x hx, i2⟩, h2, fun x hx => by have := i3 x hx; omega⟩

private theorem unrankSub_inj (E r c c' : ℕ) (hc : c < Nat.choose E r) (hc' : c' < Nat.choose E r)
    (h : unrankSub E r c = unrankSub E r c') : c = c' := by
  induction r generalizing E c c' with
  | zero => simp at hc hc'; omega
  | succ r ih =>
    obtain ⟨h1, h2, h3⟩ := head_spec E r c hc
    obtain ⟨h1', h2', h3'⟩ := head_spec E r c' hc'
    simp only [unrankSub_succ, List.cons.injEq] at h
    obtain ⟨ha, ht⟩ := h
    rw [← ha] at ht h1' h3'
    have := ih _ _ _ h3 h3' ht
    omega

theorem unrankSub_bijOn (E r : ℕ) :
    Set.BijOn (fun c => (unrankSub E r c).toFinset) (Set.Iio (Nat.choose E r))
      ((range E).powersetCard r : Set (Finset ℕ)) := by
  have hmaps : Set.MapsTo (fun c => (unrankSub E r c).toFinset) (Set.Iio (Nat.choose E r))
      ((range E).powersetCard r : Set (Finset ℕ)) := by
    intro c hc
    obtain ⟨h1, h2, h3⟩ := unrankSub_spec E r c hc
    simp only [Finset.mem_coe, Finset.mem_powersetCard]
    refine ⟨fun x hx => by simpa using h3 x (by simpa using hx), ?_⟩
    rw [List.toFinset_card_of_nodup h2.nodup, h1]
  have hinj : Set.InjOn (fun c => (unrankSub E r c).toFinset) (Set.Iio (Nat.choose E r)) := by
    intro c hc c' hc' h
    obtain ⟨_, h2, _⟩ := unrankSub_spec E r c hc
    obtain ⟨_, h2', _⟩ := unrankSub_spec E r c' hc'
    have hp := List.perm_of_nodup_nodup_toFinset_eq h2.nodup h2'.nodup h
    have := hp.eq_of_pairwise (fun a b _ _ hab hba => by omega) h2 h2'
    exact unrankSub_inj E r c c' hc hc' this
  refine ⟨hmaps, hinj, ?_⟩
  -- surjectivity by counting
  classical
  have hsub : (Finset.range (Nat.choose E r)).image (fun c => (unrankSub E r c).toFinset) ⊆
      (range E).powersetCard r := by
    intro s hs
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hs
    exact hmaps (by simpa using hc)
  have hcard : ((Finset.range (Nat.choose E r)).image
      (fun c => (unrankSub E r c).toFinset)).card = Nat.choose E r := by
    have hinj' : Set.InjOn (fun c => (unrankSub E r c).toFinset)
        ((Finset.range (Nat.choose E r) : Finset ℕ) : Set ℕ) := by
      intro a ha b hb hab
      exact hinj (by simpa using ha) (by simpa using hb) hab
    rw [Finset.card_image_of_injOn hinj', Finset.card_range]
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hcard, Finset.card_powersetCard,
    Finset.card_range])
  intro s hs
  have : s ∈ (Finset.range (Nat.choose E r)).image (fun c => (unrankSub E r c).toFinset) := by
    rw [heq]; exact hs
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 this
  exact ⟨c, by simpa using hc, rfl⟩

theorem choose_le_two_pow_blkBits (E r : ℕ) : Nat.choose E r ≤ 2 ^ blkBits E r :=
  Nat.le_pow_clog (by norm_num) _

private theorem ofBitsL_lt (vs : List ℕ) : ofBitsL vs < 2 ^ vs.length := by
  induction vs with
  | nil => simp [ofBitsL]
  | cons v vs ih =>
    simp only [ofBitsL, List.length_cons, pow_succ]
    split_ifs <;> omega

theorem ofBitsL_bijOn (b : ℕ) :
    Set.BijOn ofBitsL {vs : List ℕ | vs.length = b ∧ ∀ v ∈ vs, v < 2} (Set.Iio (2 ^ b)) := by
  refine ⟨fun vs hvs => ?_, fun vs hvs ws hws h => ?_, fun n hn => ?_⟩
  · have := ofBitsL_lt vs
    rw [hvs.1] at this
    exact this
  · obtain ⟨hl, hv⟩ := hvs
    obtain ⟨hl', hw⟩ := hws
    induction vs generalizing ws b with
    | nil => cases ws with
      | nil => rfl
      | cons _ _ => simp at hl hl'; omega
    | cons v vs ih =>
      cases ws with
      | nil => simp at hl hl'; omega
      | cons w ws =>
        simp only [ofBitsL] at h
        have hv0 := hv v (by simp)
        have hw0 := hw w (by simp)
        have hvw : v = w := by split_ifs at h <;> omega
        have hrest : ofBitsL vs = ofBitsL ws := by split_ifs at h <;> omega
        subst hvw
        simp only [List.length_cons] at hl hl'
        rw [ih (b - 1) ws hrest (by omega) (fun x hx => hv x (by simp [hx])) (by omega)
          (fun x hx => hw x (by simp [hx]))]
  · induction b generalizing n with
    | zero =>
      simp at hn; subst hn
      exact ⟨[], ⟨rfl, by simp⟩, rfl⟩
    | succ b ih =>
      have hn' : n / 2 < 2 ^ b := by
        simp only [Set.mem_Iio, pow_succ] at hn; omega
      obtain ⟨vs, ⟨hl, hv⟩, hval⟩ := ih (n / 2) hn'
      refine ⟨(n % 2) :: vs, ⟨by simp [hl], ?_⟩, ?_⟩
      · intro v hv'
        simp only [List.mem_cons] at hv'
        rcases hv' with h | h
        · omega
        · exact hv v h
      · simp only [ofBitsL, hval]
        split_ifs <;> omega

end RingCSP.Cont.SC
