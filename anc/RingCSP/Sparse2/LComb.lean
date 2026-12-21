module

public import RingCSP.Sparse2.LDefs
public import RingCSP.Sparse.LopBinom

@[expose] public section

namespace RingCSP.Sparse2

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecSpace2 RingCSPSpecSparsify RingCSPSpecSparsify2 RingCSP.ContSp RingCSP.WFree

/-! ### Helpers -/

/-- The valid lists: strictly decreasing, elements in `[c]`, length `≤ a`. -/
def LComb_V (c a : ℕ) (R : List ℕ) : Prop :=
  R.length ≤ a ∧ R.Pairwise (· > ·) ∧ ∀ x ∈ R, 1 ≤ x ∧ x ≤ c

/-- A numeric key, strictly increasing along `combNextR`. -/
def LComb_K (c : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: R => LComb_K c R + x * (c + 2) ^ (c - (R.length + 1))

theorem LComb_orbitL_none {τ : Type} (nxt : τ → Option τ) (k : ℕ) : orbitL nxt k none = [] := by
  cases k <;> rfl

theorem LComb_orbitL_or {τ : Type} (nxt : τ → Option τ) (k : ℕ) (o : Option τ) :
    Stepped.Orbit nxt o (orbitL nxt k o) ∨ (orbitL nxt k o).length = k := by
  induction k generalizing o with
  | zero => right; rfl
  | succ k ih =>
    cases o with
    | none => left; exact Stepped.Orbit.nil
    | some x =>
      rcases ih (nxt x) with h | h
      · left; exact Stepped.Orbit.cons h
      · right; simp [orbitL, h]

theorem LComb_orbitL_inv {τ : Type} (nxt : τ → Option τ) (P : τ → Prop) (f : τ → ℕ)
    (hP : ∀ x, P x → ∀ x', nxt x = some x' → P x' ∧ f x < f x') (k : ℕ) (y : τ) (hy : P y) :
    (∀ z ∈ orbitL nxt k (some y), P z ∧ f y ≤ f z) ∧
      (orbitL nxt k (some y)).Pairwise (fun u v => f u < f v) := by
  induction k generalizing y with
  | zero => simp [orbitL]
  | succ k ih =>
    simp only [orbitL]
    cases h : nxt y with
    | none =>
      simp [LComb_orbitL_none, hy]
    | some y' =>
      obtain ⟨hy', hlt⟩ := hP y hy y' h
      obtain ⟨h1, h2⟩ := ih y' hy'
      refine ⟨?_, ?_⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact ⟨hy, le_rfl⟩
        · exact ⟨(h1 z hz).1, hlt.le.trans (h1 z hz).2⟩
      · refine List.Pairwise.cons ?_ h2
        intro z hz
        exact lt_of_lt_of_le hlt (h1 z hz).2

theorem LComb_iter_none {τ : Type} (nxt : τ → Option τ) (n : ℕ) :
    (fun o : Option τ => o.bind nxt)^[n] none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply']; simp [ih]

theorem LComb_orbit_mem {τ : Type} (nxt : τ → Option τ) {o : Option τ} {L : List τ}
    (hL : Stepped.Orbit nxt o L) (n : ℕ) (R : τ)
    (hR : (fun o : Option τ => o.bind nxt)^[n] o = some R) : R ∈ L := by
  induction hL generalizing n with
  | nil => rw [LComb_iter_none] at hR; cases hR
  | @cons x xs _ ih =>
    cases n with
    | zero => simp at hR; simp [hR]
    | succ n =>
      rw [Function.iterate_succ_apply] at hR
      exact List.mem_cons_of_mem _ (ih n hR)

theorem LComb_le_head {R : List ℕ} (hR : R.Pairwise (· > ·)) {y : ℕ} (hy : y ∈ R) :
    y ≤ R.headD 0 := by
  cases R with
  | nil => cases hy
  | cons z R =>
    rcases List.mem_cons.mp hy with rfl | hy
    · simp
    · exact (List.rel_of_pairwise_cons hR hy).le

theorem LComb_up_valid (c : ℕ) (R R' : List ℕ) (hp : R.Pairwise (· > ·))
    (he : ∀ x ∈ R, 1 ≤ x ∧ x ≤ c) (h : combUp c R = some R') :
    R'.Pairwise (· > ·) ∧ (∀ x ∈ R', 1 ≤ x ∧ x ≤ c) ∧ R'.length ≤ R.length := by
  induction R with
  | nil => simp [combUp] at h
  | cons x R ih =>
    simp only [combUp] at h
    split_ifs at h with hx
    · cases h
      refine ⟨?_, ?_, by simp⟩
      · refine List.Pairwise.cons ?_ (List.pairwise_cons.mp hp).2
        intro y hy
        have := (List.pairwise_cons.mp hp).1 y hy
        omega
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · have := he x (by simp); omega
        · exact he y (by simp [hy])
    · obtain ⟨a1, a2, a3⟩ := ih (List.pairwise_cons.mp hp).2
        (fun y hy => he y (by simp [hy])) h
      exact ⟨a1, a2, by simp; omega⟩

theorem LComb_next_valid (c a : ℕ) (R R' : List ℕ) (hR : LComb_V c a R)
    (h : combNextR c a R = some R') : LComb_V c a R' := by
  obtain ⟨hl, hp, he⟩ := hR
  unfold combNextR at h
  split_ifs at h with hc
  · cases h
    refine ⟨by simp; omega, ?_, ?_⟩
    · refine List.Pairwise.cons ?_ hp
      intro y hy
      have := LComb_le_head hp hy
      omega
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · omega
      · exact he y hy
  · obtain ⟨a1, a2, a3⟩ := LComb_up_valid c R R' hp he h
    exact ⟨by omega, a1, a2⟩

theorem LComb_up_K (c : ℕ) (R R' : List ℕ) (he : ∀ x ∈ R, x ≤ c) (hl : R.length ≤ c)
    (h : combUp c R = some R') : LComb_K c R + (c + 2) ^ (c - R.length) ≤ LComb_K c R' := by
  induction R with
  | nil => simp [combUp] at h
  | cons x R ih =>
    simp only [combUp] at h
    simp only [List.length_cons] at hl
    split_ifs at h with hx
    · cases h
      simp only [LComb_K, List.length_cons]
      rw [add_mul]
      omega
    · have := ih (fun y hy => he y (by simp [hy])) (by omega) h
      simp only [LComb_K, List.length_cons]
      have he' : c - R.length = c - (R.length + 1) + 1 := by omega
      rw [he', pow_succ] at this
      have hx' : x + 1 ≤ c + 2 := by have := he x (by simp); omega
      have : (x + 1) * (c + 2) ^ (c - (R.length + 1)) ≤
          (c + 2) ^ (c - (R.length + 1)) * (c + 2) := by
        rw [mul_comm]; exact Nat.mul_le_mul_left _ hx'
      rw [add_mul] at this
      omega

theorem LComb_next_K (c a : ℕ) (hac : a ≤ c) (R R' : List ℕ) (hR : LComb_V c a R)
    (h : combNextR c a R = some R') : LComb_K c R < LComb_K c R' := by
  obtain ⟨hl, hp, he⟩ := hR
  unfold combNextR at h
  split_ifs at h with hc
  · cases h
    simp only [LComb_K]
    have : 0 < (R.headD 0 + 1) * (c + 2) ^ (c - (R.length + 1)) := by positivity
    omega
  · have := LComb_up_K c R R' (fun x hx => (he x hx).2) (by omega) h
    have : 0 < (c + 2) ^ (c - R.length) := by positivity
    omega

theorem LComb_pred (c a : ℕ) (T : List ℕ) (hT : LComb_V c a T) (hne : T ≠ []) :
    ∃ P, LComb_V c a P ∧ combNextR c a P = some T := by
  obtain ⟨hl, hp, he⟩ := hT
  cases T with
  | nil => exact absurd rfl hne
  | cons x T0 =>
    have hp0 := (List.pairwise_cons.mp hp).2
    have hgt := (List.pairwise_cons.mp hp).1
    have hx := he x (by simp)
    have he0 : ∀ y ∈ T0, 1 ≤ y ∧ y ≤ c := fun y hy => he y (by simp [hy])
    simp only [List.length_cons] at hl
    have hh : T0.headD 0 < x := by
      cases T0 with
      | nil => simp; omega
      | cons z T1 => simpa using hgt z (by simp)
    by_cases hxe : x = T0.headD 0 + 1
    · refine ⟨T0, ⟨by omega, hp0, he0⟩, ?_⟩
      unfold combNextR
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨by omega, by omega⟩), hxe]
    · have hP1 : LComb_V c a ((x - 1) :: T0) := by
        refine ⟨by simp; omega, List.Pairwise.cons ?_ hp0, ?_⟩
        · intro y hy
          have := LComb_le_head hp0 hy
          omega
        · intro y hy
          rcases List.mem_cons.mp hy with rfl | hy
          · omega
          · exact he0 y hy
      by_cases hla : T0.length + 1 < a
      · refine ⟨c :: (x - 1) :: T0, ⟨by simp; omega, List.Pairwise.cons ?_ hP1.2.1, ?_⟩, ?_⟩
        · intro y hy
          rcases List.mem_cons.mp hy with rfl | hy
          · omega
          · have := he0 y hy; have := hgt y hy; omega
        · intro y hy
          rcases List.mem_cons.mp hy with rfl | hy
          · omega
          · exact hP1.2.2 y hy
        · unfold combNextR
          rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp))]
          simp only [combUp]
          rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
            ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
          congr 2
          omega
      · refine ⟨(x - 1) :: T0, hP1, ?_⟩
        unfold combNextR
        rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp; omega))]
        simp only [combUp]
        rw [ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
        congr 2
        omega

theorem LComb_reach (c a : ℕ) (hac : a ≤ c) (T : List ℕ) (hT : LComb_V c a T) :
    ∃ n, (fun o : Option (List ℕ) => o.bind (combNextR c a))^[n] (some []) = some T := by
  induction hk : LComb_K c T using Nat.strong_induction_on generalizing T with
  | _ k ih =>
    by_cases hne : T = []
    · exact ⟨0, by simp [hne]⟩
    · obtain ⟨P, hP, hPT⟩ := LComb_pred c a T hT hne
      have hlt := LComb_next_K c a hac P T hP hPT
      obtain ⟨n, hn⟩ := ih (LComb_K c P) (hk ▸ hlt) P hP rfl
      exact ⟨n + 1, by rw [Function.iterate_succ_apply', hn]; exact hPT⟩

theorem LComb_inv (c a : ℕ) (hac : a ≤ c) :
    (∀ z ∈ combList c a, LComb_V c a z) ∧
      (combList c a).Pairwise (fun u v => LComb_K c u < LComb_K c v) := by
  have h := LComb_orbitL_inv (combNextR c a) (LComb_V c a) (LComb_K c)
    (fun x hx x' h => ⟨LComb_next_valid c a x x' hx h, LComb_next_K c a hac x x' hx h⟩)
    (2 ^ c + 1) [] ⟨by simp, by simp, by simp⟩
  exact ⟨fun z hz => (h.1 z hz).1, h.2⟩

theorem LComb_nodup' (c a : ℕ) (hac : a ≤ c) : (combList c a).Nodup :=
  (LComb_inv c a hac).2.imp fun {u v} huv heq => by subst heq; exact lt_irrefl _ huv

theorem LComb_card (c a : ℕ) (hac : a ≤ c) :
    (combList c a).length ≤ ((Finset.Icc 1 c).powerset.filter fun C => C.card ≤ a).card := by
  have hinv := (LComb_inv c a hac).1
  have hinj : ∀ x ∈ combList c a, ∀ y ∈ combList c a, x.toFinset = y.toFinset → x = y := by
    intro x hx y hy hxy
    have hvx := hinv x hx
    have hvy := hinv y hy
    refine List.Perm.eq_of_pairwise (le := (· > ·)) ?_ hvx.2.1 hvy.2.1
      (List.perm_of_nodup_nodup_toFinset_eq hvx.2.1.nodup hvy.2.1.nodup hxy)
    intro u v _ _ h1 h2
    exact absurd (lt_trans h1 h2) (lt_irrefl _)
  have hnd : ((combList c a).map List.toFinset).Nodup := (LComb_nodup' c a hac).map_on hinj
  rw [← List.length_map (f := List.toFinset), ← List.toFinset_card_of_nodup hnd]
  apply Finset.card_le_card
  intro C hC
  simp only [List.mem_toFinset, List.mem_map] at hC
  obtain ⟨R, hR, rfl⟩ := hC
  have hv := hinv R hR
  simp only [Finset.mem_filter, Finset.mem_powerset]
  refine ⟨?_, (List.toFinset_card_le R).trans hv.1⟩
  intro x hx
  have := hv.2.2 x (List.mem_toFinset.mp hx)
  simp; omega

theorem LComb_orbit (c a : ℕ) (ha : 1 ≤ a) (hac : a ≤ c) :
    Stepped.Orbit (combNextR c a) (some []) (combList c a) := by
  rcases LComb_orbitL_or (combNextR c a) (2 ^ c + 1) (some []) with h | h
  · exact h
  · exfalso
    have h1 := LComb_card c a hac
    have h2 : ((Finset.Icc 1 c).powerset.filter fun C => C.card ≤ a).card ≤ 2 ^ c := by
      refine (Finset.card_filter_le _ _).trans ?_
      simp
    unfold combList at h1
    omega

theorem LComb_mem (c a : ℕ) (ha : 1 ≤ a) (hac : a ≤ c) (R : List ℕ) :
    R ∈ combList c a ↔ R.length ≤ a ∧ R.Pairwise (· > ·) ∧ ∀ x ∈ R, 1 ≤ x ∧ x ≤ c := by
  constructor
  · intro h
    exact (LComb_inv c a hac).1 R h
  · intro h
    obtain ⟨n, hn⟩ := LComb_reach c a hac R h
    exact LComb_orbit_mem _ (LComb_orbit c a ha hac) n R hn

theorem LComb_nodup (c a : ℕ) (ha : 1 ≤ a) (hac : a ≤ c) : (combList c a).Nodup :=
  LComb_nodup' c a hac

theorem LComb_length (c a : ℕ) (ha : 1 ≤ a) (hac : a ≤ c) :
    ((combList c a).length : ℝ) ≤ (Real.exp 1 * c / a) ^ a := by
  refine le_trans ?_ (RingCSP.Sparse.LopBinom_le a c ha hac)
  exact_mod_cast LComb_card c a hac

end RingCSP.Sparse2
