module

public import RingCSP.Zamir.ZDefsM

@[expose] public section

namespace RingCSP.Zamir

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecCont RingCSPSpecZamir RingCSP.Cont RingCSP.Cont.SC

/-- Following `f` from `o` visits `l` and then reaches `e`. -/
private def ZOrbit_OrbE {τ : Type} (f : τ → Option τ) : Option τ → List τ → Option τ → Prop
  | o, [], e => o = e
  | o, x :: l, e => o = some x ∧ ZOrbit_OrbE f (f x) l e

private theorem ZOrbit_orbE_append {τ : Type} (f : τ → Option τ) {o m e : Option τ}
    {l₁ l₂ : List τ} (h₁ : ZOrbit_OrbE f o l₁ m) (h₂ : ZOrbit_OrbE f m l₂ e) :
    ZOrbit_OrbE f o (l₁ ++ l₂) e := by
  induction l₁ generalizing o with
  | nil => simp only [ZOrbit_OrbE] at h₁; subst h₁; exact h₂
  | cons x l ih => exact ⟨h₁.1, ih h₁.2⟩

private theorem ZOrbit_orbit_of_orbE {τ : Type} (f : τ → Option τ) {o : Option τ} {l : List τ}
    (h : ZOrbit_OrbE f o l none) : Stepped.Orbit f o l := by
  induction l generalizing o with
  | nil => simp only [ZOrbit_OrbE] at h; subst h; exact .nil
  | cons x l ih => obtain ⟨rfl, h⟩ := h; exact .cons (ih h)

/-- Transport along `g`, the end `none` becoming `E`. -/
private theorem ZOrbit_orbE_map_end {τ τ' : Type} (f : τ → Option τ) (F : τ' → Option τ')
    (g : τ → τ') (E : Option τ')
    (hF : ∀ r, F (g r) = (f r).elim E fun t => some (g t)) :
    ∀ (l : List τ) (a : τ), ZOrbit_OrbE f (f a) l none → ZOrbit_OrbE F (F (g a)) (l.map g) E := by
  intro l
  induction l with
  | nil =>
    intro a h; simp only [ZOrbit_OrbE] at h
    simp only [List.map_nil, ZOrbit_OrbE, hF, h, Option.elim]
  | cons x l ih =>
    intro a h
    obtain ⟨h1, h2⟩ := h
    exact ⟨by rw [hF, h1]; rfl, ih x h2⟩

private theorem ZOrbit_orbE_map {τ τ' : Type} (f : τ → Option τ) (F : τ' → Option τ')
    (g : τ → τ') (hF : ∀ r, F (g r) = (f r).map g) :
    ∀ (l : List τ) (o e : Option τ), ZOrbit_OrbE f o l e →
      ZOrbit_OrbE F (o.map g) (l.map g) (e.map g) := by
  intro l
  induction l with
  | nil => intro o e h; simp only [ZOrbit_OrbE] at h; subst h; rfl
  | cons x l ih =>
    intro o e h
    obtain ⟨rfl, h2⟩ := h
    refine ⟨rfl, ?_⟩
    rw [hF]; exact ih _ _ h2

private theorem ZOrbit_nextBL_cons (b : ℕ) (bs : List ℕ) (x : ℕ) (r : List ℕ) :
    nextBL (b :: bs) (x :: r) = (nextBL bs r).elim
      (if x < b then some ((x + 1) :: bs.map fun _ => 0) else none) fun t => some (x :: t) := by
  simp only [nextBL, List.tail_cons, List.headD_cons]
  cases nextBL bs r <;> rfl

private theorem ZOrbit_orbE_boundedLists (bs : List ℕ) :
    ZOrbit_OrbE (nextBL bs) (some (bs.map fun _ => 0)) (boundedLists bs) none := by
  induction bs with
  | nil => exact ⟨rfl, rfl⟩
  | cons b bs ih =>
    obtain ⟨l', hl'⟩ : ∃ l', boundedLists bs = (bs.map fun _ => 0) :: l' := by
      cases h : boundedLists bs with
      | nil => rw [h] at ih; simp [ZOrbit_OrbE] at ih
      | cons y l' => rw [h] at ih; exact ⟨l', by rw [Option.some.inj ih.1]⟩
    have hblk : ∀ x, ZOrbit_OrbE (nextBL (b :: bs)) (some (x :: bs.map fun _ => 0))
        ((boundedLists bs).map (x :: ·))
        (if x < b then some ((x + 1) :: bs.map fun _ => 0) else none) := by
      intro x
      rw [hl'] at ih ⊢
      refine ⟨rfl, ?_⟩
      exact ZOrbit_orbE_map_end (nextBL bs) (nextBL (b :: bs)) (x :: ·)
        (if x < b then some ((x + 1) :: bs.map fun _ => 0) else none)
        (fun r => ZOrbit_nextBL_cons b bs x r) l' (bs.map fun _ => 0) ih.2
    have key : ∀ k x, x + k = b + 1 → 0 < k →
        ZOrbit_OrbE (nextBL (b :: bs)) (some (x :: bs.map fun _ => 0))
          ((List.range' x k).flatMap fun x => (boundedLists bs).map (x :: ·)) none := by
      intro k
      induction k with
      | zero => intro x _ h; omega
      | succ k ihk =>
        intro x hx _
        rw [List.range'_succ, List.flatMap_cons]
        refine ZOrbit_orbE_append _ (hblk x) ?_
        by_cases hxb : x < b
        · rw [if_pos hxb]; exact ihk (x + 1) (by omega) (by omega)
        · rw [if_neg hxb]
          have : k = 0 := by omega
          subst this
          exact rfl
    have := key (b + 1) 0 (by omega) (by omega)
    rw [← List.range_eq_range'] at this
    exact this

/-- The loop `nextBL` from the zero list runs through `boundedLists`, with a fixed context. -/
theorem orbit_boundedLists {τ : Type} (B : τ → List ℕ) (a : τ) :
    Stepped.Orbit (fun x : τ × List ℕ => (nextBL (B x.1) x.2).map fun r => (x.1, r))
      (some (a, (B a).map fun _ => 0)) ((boundedLists (B a)).map fun r => (a, r)) := by
  have hE := ZOrbit_orbE_boundedLists (B a)
  have hM := ZOrbit_orbE_map (nextBL (B a))
    (fun x : τ × List ℕ => (nextBL (B x.1) x.2).map fun r => (x.1, r))
    (fun r => (a, r)) (fun r => rfl) (boundedLists (B a)) _ _ hE
  exact ZOrbit_orbit_of_orbE _ hM

end RingCSP.Zamir
