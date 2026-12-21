module

public import RingCSP.HS.Basic
public import RingCSP.Cont.HRank

@[expose] public section

namespace RingCSPSpecHamSparse.ZDigraph

open Classical

variable {G : ZDigraph}

/-! Generic facts on iterates of a map restricted to a finite set. -/

theorem A04_iter_mem (f : ℕ → ℕ) (X : Finset ℕ) (hmaps : Set.MapsTo f X X) {a : ℕ}
    (ha : a ∈ X) (k : ℕ) : f^[k] a ∈ X := by
  induction k with
  | zero => simpa using ha
  | succ k ih => rw [Function.iterate_succ_apply']; exact hmaps ih

theorem A04_iter_inj (f : ℕ → ℕ) (X : Finset ℕ) (hinj : Set.InjOn f X)
    (hmaps : Set.MapsTo f X X) (i : ℕ) :
    ∀ a b : ℕ, a ∈ X → b ∈ X → f^[i] a = f^[i] b → a = b := by
  induction i with
  | zero => intro a b _ _ h; simpa using h
  | succ i ih =>
    intro a b ha hb h
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply] at h
    exact hinj ha hb (ih _ _ (hmaps ha) (hmaps hb) h)

theorem A04_period (f : ℕ → ℕ) (X : Finset ℕ) (hinj : Set.InjOn f X)
    (hmaps : Set.MapsTo f X X) {x : ℕ} (hx : x ∈ X) : ∃ p, 0 < p ∧ f^[p] x = x := by
  obtain ⟨i, j, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun k : ℕ => (⟨f^[k] x, A04_iter_mem f X hmaps hx k⟩ : X))
  have heq' : f^[i] x = f^[j] x := congrArg Subtype.val heq
  have key : ∀ a b : ℕ, a < b → f^[a] x = f^[b] x → ∃ p, 0 < p ∧ f^[p] x = x := by
    intro a b hab h
    refine ⟨b - a, by omega, ?_⟩
    have hba : a + (b - a) = b := by omega
    have hx2 : f^[a] x = f^[a] (f^[b - a] x) := by
      rw [← Function.iterate_add_apply, hba]
      exact h
    exact (A04_iter_inj f X hinj hmaps a x (f^[b - a] x) hx (A04_iter_mem f X hmaps hx _) hx2).symm
  rcases lt_or_gt_of_ne hne with h1 | h1
  · exact key i j h1 heq'
  · exact key j i h1 heq'.symm

theorem A04_reach_iff (f : ℕ → ℕ) (X : Finset ℕ) (hinj : Set.InjOn f X)
    (hmaps : Set.MapsTo f X X) {x0 : ℕ} (hx0 : x0 ∈ X) {z : ℕ} (hz : z ∈ X) :
    (∃ k, f^[k] x0 = z) ↔ ∃ k, f^[k] x0 = f z := by
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k + 1, by rw [Function.iterate_succ_apply']⟩
  · rintro ⟨k, hk⟩
    obtain ⟨p, hp, hfix⟩ := A04_period f X hinj hmaps hx0
    cases k with
    | zero =>
      have hk' : f z = x0 := by simpa using hk.symm
      have h1 : f (f^[p] z) = f z := by
        calc f (f^[p] z) = f^[p.succ] z := (Function.iterate_succ_apply' f p z).symm
          _ = f^[p] (f z) := Function.iterate_succ_apply f p z
          _ = x0 := by rw [hk', hfix]
          _ = f z := hk'.symm
      have h2 : f^[p] z = z := hinj (A04_iter_mem f X hmaps hz p) hz h1
      refine ⟨p - 1, ?_⟩
      have hp1 : (p - 1).succ = p := by omega
      calc f^[p - 1] x0 = f^[p - 1] (f z) := by rw [hk']
        _ = f^[(p - 1).succ] z := (Function.iterate_succ_apply f (p - 1) z).symm
        _ = f^[p] z := congrArg (fun n => f^[n] z) hp1
        _ = z := h2
    | succ m =>
      rw [Function.iterate_succ_apply'] at hk
      exact ⟨m, hinj (A04_iter_mem f X hmaps hx0 m) hz hk⟩

theorem A04_complete_of_reach (f : ℕ → ℕ) (X : Finset ℕ) (hinj : Set.InjOn f X)
    (hmaps : Set.MapsTo f X X) {x0 : ℕ} (hx0 : x0 ∈ X) (hR : ∀ x ∈ X, ∃ k, f^[k] x0 = x) :
    ∀ x ∈ X, ∀ x' ∈ X, ∃ k, f^[k] x = x' := by
  intro x hx x' hx'
  obtain ⟨p, hp, hfix⟩ := A04_period f X hinj hmaps hx0
  obtain ⟨a, ha⟩ := hR x hx
  obtain ⟨b, hb⟩ := hR x' hx'
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  have hmul : ∀ c : ℕ, f^[(q + 1) * c] x0 = x0 := by
    intro c
    induction c with
    | zero => simp
    | succ c ih =>
      rw [Nat.mul_succ, Function.iterate_add_apply, hfix]
      exact ih
  have hc : f^[q * a] x = x0 := by
    rw [← ha, ← Function.iterate_add_apply, show q * a + a = (q + 1) * a by ring]
    exact hmul a
  refine ⟨b + q * a, ?_⟩
  rw [Function.iterate_add_apply, hc, hb]

/-! Connector facts. -/

theorem A04_card_tails {r : ℕ} {N : Finset ℕ} (hN : G.IsConn r N) :
    (G.tails N).card = r := by
  unfold tails
  rw [Finset.card_image_of_injOn hN.2.2.1, hN.1]

theorem A04_card_heads {r : ℕ} {N : Finset ℕ} (hN : G.IsConn r N) :
    (G.heads N).card = r := by
  unfold heads
  rw [Finset.card_image_of_injOn hN.2.2.2, hN.1]

theorem A04_headOf_of_mem {r : ℕ} {N : Finset ℕ} (hN : G.IsConn r N) {j : ℕ} (hj : j ∈ N) :
    G.headOf N (G.tl j) = G.hd j := by
  unfold headOf
  have h : ∃ j' ∈ N, G.tl j' = G.tl j := ⟨j, hj, rfl⟩
  rw [dif_pos h]
  have hc := h.choose_spec
  have he : h.choose = j := hN.2.2.1 hc.1 hj hc.2
  rw [he]

theorem A04_headOf_spec {r : ℕ} {N : Finset ℕ} (hN : G.IsConn r N) {x : ℕ}
    (hx : x ∈ G.tails N) : ∃ j ∈ N, G.tl j = x ∧ G.headOf N x = G.hd j := by
  obtain ⟨j, hj, hjx⟩ := Finset.mem_image.1 hx
  refine ⟨j, hj, hjx, ?_⟩
  rw [← hjx]
  exact A04_headOf_of_mem hN hj

theorem A04_headOf_mem_heads {r : ℕ} {N : Finset ℕ} (hN : G.IsConn r N) {x : ℕ}
    (hx : x ∈ G.tails N) : G.headOf N x ∈ G.heads N := by
  obtain ⟨j, hj, _, he⟩ := A04_headOf_spec hN hx
  rw [he]
  exact Finset.mem_image_of_mem G.hd hj

theorem A04_headOf_inj {r : ℕ} {N : Finset ℕ} (hN : G.IsConn r N) {x x' : ℕ}
    (hx : x ∈ G.tails N) (hx' : x' ∈ G.tails N) (h : G.headOf N x = G.headOf N x') :
    x = x' := by
  obtain ⟨j, hj, hjx, he⟩ := A04_headOf_spec hN hx
  obtain ⟨j', hj', hjx', he'⟩ := A04_headOf_spec hN hx'
  have hd : G.hd j = G.hd j' := by rw [← he, ← he']; exact h
  have hjj : j = j' := hN.2.2.2 hj hj' hd
  rw [← hjx, ← hjx', hjj]

/-- The predicate on `S ⊆ X ∪ Y` (as the set of `χ = 1`): consistent with `ρ` on `Y`, avoids
`x0`, and consistent with the arcs of `N` on `X`. -/
def A04_Pred (G : ZDigraph) (X Y N : Finset ℕ) (ρ : ℕ → ℕ) (x0 : ℕ) (S : Finset ℕ) : Prop :=
  (∀ y ∈ Y, (y ∈ S ↔ ρ y ∈ S)) ∧ x0 ∉ S ∧ (∀ x ∈ X, (x ∈ S ↔ G.headOf N x ∈ S))

theorem A04_iter_step (f : ℕ → ℕ) (X : Finset ℕ) (hmaps : Set.MapsTo f X X) (S : Finset ℕ)
    (hstep : ∀ x ∈ X, (x ∈ S ↔ f x ∈ S)) :
    ∀ k : ℕ, ∀ x ∈ X, (x ∈ S ↔ f^[k] x ∈ S) := by
  intro k
  induction k with
  | zero => intro x _; simp
  | succ k ih =>
    intro x hx
    rw [Function.iterate_succ_apply']
    exact (ih x hx).trans (hstep _ (A04_iter_mem f X hmaps hx k))

theorem A04_symmDiff_cancel (S F : Finset ℕ) : symmDiff (symmDiff S F) F = S := by
  ext u
  simp only [Finset.mem_symmDiff]
  tauto

/-- The parity lemma: the number of consistent colourings avoiding `x0`, mod 2, is the
indicator of `Completes N ρ`. -/
theorem A04_parity {r : ℕ} {X Y N : Finset ℕ} {ρ : ℕ → ℕ} (hN : G.IsConn r N)
    (hT : G.tails N = X) (hH : G.heads N = Y) (hρ : IsRouting X Y ρ) {x0 : ℕ} (hx0 : x0 ∈ X) :
    (∑ S ∈ (X ∪ Y).powerset, if A04_Pred G X Y N ρ x0 S then (1 : ZMod 2) else 0) =
      if G.Completes N ρ then 1 else 0 := by
  obtain ⟨hBij, hfix⟩ := hρ
  have hρX : ∀ y ∈ Y, ρ y ∈ X := fun y hy => hBij.mapsTo hy
  have hρinj : ∀ y ∈ Y, ∀ y' ∈ Y, ρ y = ρ y' → y = y' :=
    fun y hy y' hy' h => hBij.injOn hy hy' h
  have hXt : ∀ x ∈ X, x ∈ G.tails N := fun x hx => by rw [hT]; exact hx
  have hHmem : ∀ x ∈ X, G.headOf N x ∈ Y := fun x hx => by
    have := A04_headOf_mem_heads hN (hXt x hx)
    rw [hH] at this
    exact this
  have hmapsf : Set.MapsTo (fun v => ρ (G.headOf N v)) (X : Set ℕ) (X : Set ℕ) :=
    fun x hx => hρX _ (hHmem x hx)
  have hinjf : Set.InjOn (fun v => ρ (G.headOf N v)) (X : Set ℕ) := by
    intro x hx x' hx' h
    exact A04_headOf_inj hN (hXt x hx) (hXt x' hx')
      (hρinj _ (hHmem x hx) _ (hHmem x' hx') h)
  by_cases hC : G.Completes N ρ
  · rw [if_pos hC]
    have hfC : ∀ x ∈ X, ∀ x' ∈ X, ∃ k, (fun v => ρ (G.headOf N v))^[k] x = x' := by
      unfold Completes at hC
      rw [hT] at hC
      exact hC
    rw [Finset.sum_eq_single_of_mem (∅ : Finset ℕ) (Finset.empty_mem_powerset _)]
    · rw [if_pos]
      unfold A04_Pred
      exact ⟨by simp, by simp, by simp⟩
    · intro S hS hne
      rw [if_neg]
      intro hP
      apply hne
      unfold A04_Pred at hP
      obtain ⟨hPy, hD, hQ⟩ := hP
      have hstep : ∀ x ∈ X, (x ∈ S ↔ (fun v => ρ (G.headOf N v)) x ∈ S) := fun x hx =>
        (hQ x hx).trans (hPy _ (hHmem x hx))
      have hempty : ∀ s, s ∉ S := by
        intro s hs
        have hsU : s ∈ X ∪ Y := Finset.mem_powerset.1 hS hs
        rcases Finset.mem_union.1 hsU with hsX | hsY
        · obtain ⟨k, hk⟩ := hfC s hsX x0 hx0
          have hit := A04_iter_step _ X hmapsf S hstep k s hsX
          rw [hk] at hit
          exact hD (hit.1 hs)
        · have hr : ρ s ∈ S := (hPy s hsY).1 hs
          have hrX := hρX s hsY
          obtain ⟨k, hk⟩ := hfC (ρ s) hrX x0 hx0
          have hit := A04_iter_step _ X hmapsf S hstep k (ρ s) hrX
          rw [hk] at hit
          exact hD (hit.1 hr)
      exact Finset.eq_empty_iff_forall_notMem.2 hempty
  · rw [if_neg hC]
    have hO : ∃ z ∈ X, ∀ k, (fun v => ρ (G.headOf N v))^[k] x0 ≠ z := by
      by_contra hcon
      push_neg at hcon
      apply hC
      unfold Completes
      rw [hT]
      exact A04_complete_of_reach _ X hinjf hmapsf hx0 hcon
    obtain ⟨z0, hz0X, hz0⟩ := hO
    obtain ⟨O, hOdef⟩ : ∃ O : Finset ℕ,
        O = X.filter (fun z => ∀ k, (fun v => ρ (G.headOf N v))^[k] x0 ≠ z) := ⟨_, rfl⟩
    have hmemO : ∀ u, u ∈ O ↔ u ∈ X ∧ ∀ k, (fun v => ρ (G.headOf N v))^[k] x0 ≠ u := by
      intro u
      rw [hOdef, Finset.mem_filter]
    have hOX : ∀ u ∈ O, u ∈ X := fun u hu => ((hmemO u).1 hu).1
    have hOne : ∃ o, o ∈ O := ⟨z0, (hmemO z0).2 ⟨hz0X, hz0⟩⟩
    have hOx0 : x0 ∉ O := fun h => ((hmemO x0).1 h).2 0 rfl
    have hOinv : ∀ x ∈ X, (x ∈ O ↔ ρ (G.headOf N x) ∈ O) := by
      intro x hx
      have hfx : ρ (G.headOf N x) ∈ X := hρX _ (hHmem x hx)
      have hr := A04_reach_iff _ X hinjf hmapsf hx0 hx
      have key1 : (∀ k, (fun v => ρ (G.headOf N v))^[k] x0 ≠ x) ↔
          (∀ k, (fun v => ρ (G.headOf N v))^[k] x0 ≠ ρ (G.headOf N x)) := by
        constructor
        · intro h k hk
          obtain ⟨k', hk'⟩ := hr.2 ⟨k, hk⟩
          exact h k' hk'
        · intro h k hk
          obtain ⟨k', hk'⟩ := hr.1 ⟨k, hk⟩
          exact h k' hk'
      constructor
      · intro h
        exact (hmemO _).2 ⟨hfx, key1.1 ((hmemO x).1 h).2⟩
      · intro h
        exact (hmemO x).2 ⟨hx, key1.2 ((hmemO _).1 h).2⟩
    obtain ⟨F, hFdef⟩ : ∃ F : Finset ℕ, F = O ∪ Y.filter (fun y => ρ y ∈ O) := ⟨_, rfl⟩
    have hmemF : ∀ u, u ∈ F ↔ u ∈ O ∨ (u ∈ Y ∧ ρ u ∈ O) := by
      intro u
      rw [hFdef, Finset.mem_union, Finset.mem_filter]
    have hfixX : ∀ x ∈ X, x ∈ Y → ρ x = x := fun x hx hxY => hfix x (Finset.mem_inter.2 ⟨hx, hxY⟩)
    have hF1 : ∀ y ∈ Y, (y ∈ F ↔ ρ y ∈ O) := by
      intro y hy
      rw [hmemF]
      constructor
      · rintro (h | ⟨_, h⟩)
        · rw [hfixX y (hOX y h) hy]
          exact h
        · exact h
      · intro h
        exact Or.inr ⟨hy, h⟩
    have hF2 : ∀ x ∈ X, (x ∈ F ↔ x ∈ O) := by
      intro x hx
      rw [hmemF]
      constructor
      · rintro (h | ⟨hxY, h⟩)
        · exact h
        · rw [hfixX x hx hxY] at h
          exact h
      · intro h
        exact Or.inl h
    have hFsub : ∀ u ∈ F, u ∈ X ∪ Y := by
      intro u hu
      rw [hmemF] at hu
      rcases hu with h | ⟨h, _⟩
      · exact Finset.mem_union_left _ (hOX u h)
      · exact Finset.mem_union_right _ h
    have hFx0 : x0 ∉ F := fun h => hOx0 ((hF2 x0 hx0).1 h)
    have hFne : ∃ o, o ∈ F := by
      obtain ⟨o, ho⟩ := hOne
      exact ⟨o, (hmemF o).2 (Or.inl ho)⟩
    have hPy' : ∀ y ∈ Y, (y ∈ F ↔ ρ y ∈ F) := fun y hy =>
      (hF1 y hy).trans (hF2 (ρ y) (hρX y hy)).symm
    have hpres : ∀ S : Finset ℕ, A04_Pred G X Y N ρ x0 S →
        A04_Pred G X Y N ρ x0 (symmDiff S F) := by
      intro S hS
      unfold A04_Pred at hS ⊢
      obtain ⟨hP, hD, hQ⟩ := hS
      refine ⟨?_, ?_, ?_⟩
      · intro y hy
        have h1 := hP y hy
        have h2 := hPy' y hy
        simp only [Finset.mem_symmDiff]
        tauto
      · simp only [Finset.mem_symmDiff]
        rintro (⟨h1, _⟩ | ⟨h1, _⟩)
        · exact hD h1
        · exact hFx0 h1
      · intro x hx
        have h1 := hQ x hx
        have h2 : x ∈ F ↔ G.headOf N x ∈ F :=
          (hF2 x hx).trans ((hOinv x hx).trans (hF1 _ (hHmem x hx)).symm)
        simp only [Finset.mem_symmDiff]
        tauto
    have hpres_iff : ∀ S : Finset ℕ, A04_Pred G X Y N ρ x0 (symmDiff S F) →
        A04_Pred G X Y N ρ x0 S := by
      intro S h
      have := hpres _ h
      rwa [A04_symmDiff_cancel] at this
    have hgmem : ∀ S ∈ (X ∪ Y).powerset, symmDiff S F ∈ (X ∪ Y).powerset := by
      intro S hS
      rw [Finset.mem_powerset] at hS ⊢
      intro u hu
      rcases Finset.mem_symmDiff.1 hu with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hS h1
      · exact hFsub u h1
    have hsum : (∑ S ∈ (X ∪ Y).powerset,
        if A04_Pred G X Y N ρ x0 S then (1 : ZMod 2) else 0) = 0 := by
      refine Finset.sum_involution (fun S _ => symmDiff S F) ?_ ?_ hgmem ?_
      · intro S _
        by_cases h : A04_Pred G X Y N ρ x0 S
        · rw [if_pos h, if_pos (hpres S h)]
          decide
        · rw [if_neg h, if_neg (fun h' => h (hpres_iff S h'))]
          simp
      · intro S _ _ heq
        obtain ⟨o, ho⟩ := hFne
        have h1 : o ∈ symmDiff S F ↔ o ∈ S := by rw [heq]
        rw [Finset.mem_symmDiff] at h1
        tauto
      · intro S _
        exact A04_symmDiff_cancel S F
    exact hsum

theorem A04_conn {r : ℕ} {N : Finset ℕ} (h : G.InF r N) : G.IsConn r N := by
  unfold InF at h
  exact h.1

theorem A04_routing {r : ℕ} {N : Finset ℕ} (h : G.InF r N) :
    ∃ ρ, IsRouting (G.tails N) (G.heads N) ρ ∧ G.Completes N ρ ∧
      ∀ N', G.SameEnds r N' N → G.Prec N' N → ¬ G.Completes N' ρ := by
  unfold InF at h
  exact h.2

theorem A04_map_eq (f g : ℕ → ℕ) (l : List ℕ) (h : l.map f = l.map g) :
    ∀ x ∈ l, f x = g x := by
  induction l with
  | nil => intro x hx; simp at hx
  | cons a t ih =>
    intro x hx
    simp only [List.map_cons, List.cons.injEq] at h
    rcases List.mem_cons.1 hx with rfl | hx'
    · exact h.1
    · exact ih h.2 x hx'

/-- The order key: cost, then the heads in the order of the tails. -/
noncomputable def A04_key (G : ZDigraph) (N : Finset ℕ) : ℤ ×ₗ List ℕ :=
  toLex (G.cost N, G.headList N)

theorem A04_mem_of (hG : G.WellFormed) {r : ℕ} {N N' : Finset ℕ} (hN : G.IsConn r N)
    (hN' : G.IsConn r N') (hT : G.tails N = G.tails N')
    (hpt : ∀ x ∈ G.tails N, G.headOf N x = G.headOf N' x) {j : ℕ} (hj : j ∈ N) : j ∈ N' := by
  have hxt : G.tl j ∈ G.tails N' := by
    rw [← hT]
    exact Finset.mem_image_of_mem G.tl hj
  obtain ⟨j', hj', hjt⟩ := Finset.mem_image.1 hxt
  have hd : G.hd j = G.hd j' := by
    rw [← A04_headOf_of_mem hN hj, hpt _ (Finset.mem_image_of_mem G.tl hj), ← hjt,
      A04_headOf_of_mem hN' hj']
  have hjj : j = j' := idx_inj hG (hN.2.1 j hj) (hN'.2.1 j' hj') hjt.symm hd
  rw [hjj]
  exact hj'

theorem A04_key_inj (hG : G.WellFormed) {r : ℕ} {N N' : Finset ℕ} (hN : G.IsConn r N)
    (hN' : G.IsConn r N') (hT : G.tails N = G.tails N') (hk : A04_key G N = A04_key G N') :
    N = N' := by
  unfold A04_key at hk
  have hk2 := (Prod.mk.inj (toLex.injective hk)).2
  have hpt : ∀ x ∈ G.tails N, G.headOf N x = G.headOf N' x := by
    intro x hx
    have hl := hk2
    unfold headList at hl
    rw [hT] at hl
    exact A04_map_eq _ _ _ hl x (by rw [← hT]; exact (Finset.mem_sort _).2 hx)
  ext j
  constructor
  · exact A04_mem_of hG hN hN' hT hpt
  · exact A04_mem_of hG hN' hN hT.symm (fun x hx => (hpt x (by rw [hT]; exact hx)).symm)

theorem A04_enum {α : Type} (L : Finset α) (key : α → ℤ ×ₗ List ℕ)
    (hinj : Set.InjOn key L) :
    ∃ g : Fin L.card → α, (∀ i, g i ∈ L) ∧ (∀ i j, i < j → key (g i) < key (g j)) := by
  have hcard : (L.image key).card = L.card := Finset.card_image_of_injOn hinj
  have hmem : ∀ i : Fin L.card, ∃ N ∈ L, key N = (L.image key).orderEmbOfFin hcard i := by
    intro i
    obtain ⟨N, hN, hk⟩ := Finset.mem_image.1 (Finset.orderEmbOfFin_mem (L.image key) hcard i)
    exact ⟨N, hN, hk⟩
  choose g hgL hgk using hmem
  refine ⟨g, hgL, fun i j hij => ?_⟩
  rw [hgk, hgk]
  exact ((L.image key).orderEmbOfFin hcard).strictMono hij

theorem A04_prec_of_key {N' N : Finset ℕ} (h : A04_key G N' < A04_key G N) : G.Prec N' N := by
  unfold A04_key at h
  rw [Prod.Lex.toLex_lt_toLex] at h
  rcases h with h | ⟨h1, h2⟩
  · exact Or.inl h
  · exact Or.inr ⟨h1, (List.lt_iff_lex_lt _ _).1 h2⟩

theorem A04_ite_mul_ite (p q r : Prop) [Decidable p] [Decidable q] [Decidable r]
    (h : r ↔ p ∧ q) :
    (if p then (1 : ZMod 2) else 0) * (if q then 1 else 0) = if r then 1 else 0 := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq, h]

set_option maxHeartbeats 1000000 in
/-- The rank bound: a triangular family of routings and connector sets has at most `2^|X ∪ Y|`
members. -/
theorem A04_main_bound {r : ℕ} {X Y : Finset ℕ} (x0 : ℕ) (hx0 : x0 ∈ X) {t : ℕ}
    (gg : Fin t → Finset ℕ) (ρ : Finset ℕ → ℕ → ℕ)
    (hconn : ∀ i, G.IsConn r (gg i)) (htail : ∀ i, G.tails (gg i) = X)
    (hhead : ∀ i, G.heads (gg i) = Y) (hrout : ∀ i, IsRouting X Y (ρ (gg i)))
    (hcompl : ∀ i, G.Completes (gg i) (ρ (gg i)))
    (htri : ∀ i j : Fin t, i < j → ¬ G.Completes (gg j) (ρ (gg i))) :
    t ≤ 2 ^ (X ∪ Y).card := by
  obtain ⟨A, hA⟩ : ∃ A : Matrix (Fin t) (Fin t) (ZMod 2),
      A = Matrix.of fun i j => if G.Completes (gg j) (ρ (gg i)) then 1 else 0 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Matrix (Fin t) ↥((X ∪ Y).powerset) (ZMod 2),
      B = Matrix.of fun i S =>
        if ((∀ y ∈ Y, (y ∈ S.1 ↔ ρ (gg i) y ∈ S.1)) ∧ x0 ∉ S.1) then 1 else 0 := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C : Matrix ↥((X ∪ Y).powerset) (Fin t) (ZMod 2),
      C = Matrix.of fun S j => if (∀ x ∈ X, (x ∈ S.1 ↔ G.headOf (gg j) x ∈ S.1)) then 1 else 0 :=
    ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin t) (Fin t) (ZMod 2), M = HMul.hMul B C := ⟨_, rfl⟩
  have hfac : A = M := by
    funext i j
    rw [hM, Matrix.mul_apply, hA, hB, hC]
    simp only [Matrix.of_apply]
    have hprod : ∀ S : ↥((X ∪ Y).powerset),
        (if ((∀ y ∈ Y, (y ∈ S.1 ↔ ρ (gg i) y ∈ S.1)) ∧ x0 ∉ S.1) then (1 : ZMod 2) else 0) *
          (if (∀ x ∈ X, (x ∈ S.1 ↔ G.headOf (gg j) x ∈ S.1)) then 1 else 0) =
        (fun S : Finset ℕ => if A04_Pred G X Y (gg j) (ρ (gg i)) x0 S then (1 : ZMod 2) else 0)
          S.1 := by
      intro S
      exact A04_ite_mul_ite _ _ _ (by unfold A04_Pred; tauto)
    rw [Finset.sum_congr rfl (fun S _ => hprod S)]
    rw [Finset.sum_coe_sort (X ∪ Y).powerset
      (fun S : Finset ℕ => if A04_Pred G X Y (gg j) (ρ (gg i)) x0 S then (1 : ZMod 2) else 0)]
    exact (A04_parity (ρ := ρ (gg i)) (hconn j) (htail j) (hhead j) (hrout i) hx0).symm
  have hdiag : ∀ i : Fin t, A i i ≠ 0 := by
    intro i
    rw [hA]
    simp only [Matrix.of_apply]
    rw [if_pos (hcompl i)]
    exact one_ne_zero
  have hup : ∀ i j : Fin t, i < j → A i j = 0 := by
    intro i j hij
    rw [hA]
    simp only [Matrix.of_apply]
    rw [if_neg (htri i j hij)]
  have htriR := RingCSP.Cont.le_rank_of_triangular A t (fun k => k) (fun k => k) hdiag hup
  have hrank : M.rank ≤ 2 ^ (X ∪ Y).card := by
    rw [hM]
    refine (Matrix.rank_mul_le_left B C).trans ((Matrix.rank_le_card_width _).trans ?_)
    rw [Fintype.card_coe, Finset.card_powerset]
  rw [hfac] at htriR
  exact htriR.trans hrank

set_option synthInstance.maxHeartbeats 400000 in
theorem card_Fam_ends_le (hG : G.WellFormed) (r : ℕ) (X Y : Finset ℕ) :
    ((G.Fam r).filter fun N => G.tails N = X ∧ G.heads N = Y).card ≤ 4 ^ r := by
  have h4 : 1 ≤ 4 ^ r := Nat.one_le_pow _ _ (by norm_num)
  obtain ⟨L, hLdef⟩ : ∃ L : Finset (Finset ℕ),
      L = (G.Fam r).filter fun N => G.tails N = X ∧ G.heads N = Y := ⟨_, rfl⟩
  rw [← hLdef]
  have hmemL : ∀ N ∈ L, G.InF r N ∧ G.tails N = X ∧ G.heads N = Y := by
    intro N hN
    rw [hLdef, Finset.mem_filter] at hN
    refine ⟨?_, hN.2⟩
    have h1 := hN.1
    unfold Fam at h1
    exact (Finset.mem_filter.1 h1).2
  rcases Finset.eq_empty_or_nonempty X with hX0 | ⟨x0, hx0⟩
  · have h1 : L.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro N hN N' hN'
      have e : ∀ M ∈ L, M = ∅ := by
        intro M hM
        have hT : G.tails M = ∅ := (hmemL M hM).2.1.trans hX0
        unfold tails at hT
        exact Finset.image_eq_empty.1 hT
      rw [e N hN, e N' hN']
    exact h1.trans h4
  rcases L.eq_empty_or_nonempty with hLe | ⟨N0, hN0⟩
  · rw [hLe]
    simp
  have hrX : X.card = r := by
    rw [← (hmemL N0 hN0).2.1]
    exact A04_card_tails (A04_conn (hmemL N0 hN0).1)
  have hrY : Y.card = r := by
    rw [← (hmemL N0 hN0).2.2]
    exact A04_card_heads (A04_conn (hmemL N0 hN0).1)
  have hex : ∀ N : Finset ℕ, ∃ ρ : ℕ → ℕ, N ∈ L →
      (IsRouting X Y ρ ∧ G.Completes N ρ ∧
        ∀ N', G.SameEnds r N' N → G.Prec N' N → ¬ G.Completes N' ρ) := by
    intro N
    by_cases hN : N ∈ L
    · obtain ⟨hI, hT, hH⟩ := hmemL N hN
      obtain ⟨ρ, hr, hc, hm⟩ := A04_routing hI
      rw [hT, hH] at hr
      exact ⟨ρ, fun _ => ⟨hr, hc, hm⟩⟩
    · exact ⟨fun x => x, fun h => absurd h hN⟩
  choose ρ hρ using hex
  have hkinj : Set.InjOn (A04_key G) (L : Set (Finset ℕ)) := by
    intro N hN N' hN' hk
    have hN1 := hmemL N hN
    have hN2 := hmemL N' hN'
    exact A04_key_inj hG (A04_conn hN1.1) (A04_conn hN2.1) (hN1.2.1.trans hN2.2.1.symm) hk
  obtain ⟨g, hgL, hgord⟩ := A04_enum L (A04_key G) hkinj
  have hfacts : ∀ M ∈ L, G.IsConn r M ∧ G.tails M = X ∧ G.heads M = Y := fun M hM =>
    ⟨A04_conn (hmemL M hM).1, (hmemL M hM).2⟩
  have hggL : ∀ i : Fin L.card, g (Fin.rev i) ∈ L := fun i => hgL _
  have hbound := A04_main_bound (r := r) x0 hx0 (fun i : Fin L.card => g (Fin.rev i)) ρ
    (fun i => (hfacts _ (hggL i)).1)
    (fun i => (hfacts _ (hggL i)).2.1)
    (fun i => (hfacts _ (hggL i)).2.2)
    (fun i => (hρ _ (hggL i)).1)
    (fun i => (hρ _ (hggL i)).2.1)
    (fun i j hij => (hρ (g (Fin.rev i)) (hggL i)).2.2 (g (Fin.rev j))
      ⟨(hfacts _ (hggL j)).1, (hfacts _ (hggL j)).2.1.trans (hfacts _ (hggL i)).2.1.symm,
        (hfacts _ (hggL j)).2.2.trans (hfacts _ (hggL i)).2.2.symm⟩
      (A04_prec_of_key (hgord (Fin.rev j) (Fin.rev i) (Fin.rev_lt_rev.2 hij))))
  have hU : (X ∪ Y).card ≤ 2 * r := by
    have := Finset.card_union_le X Y
    omega
  calc L.card ≤ 2 ^ (X ∪ Y).card := hbound
    _ ≤ 2 ^ (2 * r) := Nat.pow_le_pow_right (by norm_num) hU
    _ = 4 ^ r := by rw [pow_mul]; norm_num

end RingCSPSpecHamSparse.ZDigraph
