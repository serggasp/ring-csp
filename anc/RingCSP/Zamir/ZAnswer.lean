module

public import RingCSP.Zamir.ZCand
public import RingCSP.Zamir.ZHashExists
public import RingCSP.Zamir.ZParse

@[expose] public section

namespace RingCSP.Zamir

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecCont RingCSPSpecZamir RingCSP.Cont RingCSP.Cont.SC

/-- `optMin` of `acc = some a` with anything is `some b` for some `b ≤ a`. -/
private theorem ZAnswer_optMin_some_le (acc o : Option ℕ) (a : ℕ) (h : acc = some a) :
    ∃ b, optMin acc o = some b ∧ b ≤ a := by
  subst h
  cases o with
  | none => exact ⟨a, by simp [optMin], le_rfl⟩
  | some v => exact ⟨min a v, by simp [optMin], min_le_left _ _⟩

/-- `optMin` of anything with `some v` is `some b` for some `b ≤ v`. -/
private theorem ZAnswer_optMin_val_le (acc : Option ℕ) (v : ℕ) :
    ∃ b, optMin acc (some v) = some b ∧ b ≤ v := by
  cases acc with
  | none => exact ⟨v, by simp [optMin], le_rfl⟩
  | some a => exact ⟨min a v, by simp [optMin], min_le_right _ _⟩

/-- An `optMin` equal to `some w` comes from one of its two arguments. -/
private theorem ZAnswer_optMin_eq (acc o : Option ℕ) (w : ℕ) (h : optMin acc o = some w) :
    acc = some w ∨ o = some w := by
  cases acc with
  | none => right; simpa [optMin] using h
  | some a =>
    cases o with
    | none => left; simpa [optMin] using h
    | some v =>
      simp only [optMin, Option.some.injEq] at h
      rcases min_choice a v with hm | hm
      · left; rw [← h, hm]
      · right; rw [← h, hm]

/-- A left fold of `optMin` with value `some w` has its value at the start or at an element. -/
private theorem ZAnswer_foldl_some_mem {β : Type} (g : β → Option ℕ) (l : List β) :
    ∀ (acc : Option ℕ) (w : ℕ), l.foldl (fun c x => optMin c (g x)) acc = some w →
      acc = some w ∨ ∃ x ∈ l, g x = some w := by
  induction l with
  | nil => intro acc w h; exact Or.inl (by simpa using h)
  | cons b l ih =>
    intro acc w h
    rw [List.foldl_cons] at h
    rcases ih _ w h with h1 | ⟨x, hx, hgx⟩
    · rcases ZAnswer_optMin_eq acc (g b) w h1 with h2 | h2
      · exact Or.inl h2
      · exact Or.inr ⟨b, by simp, h2⟩
    · exact Or.inr ⟨x, List.mem_cons.2 (Or.inr hx), hgx⟩

/-- A left fold of `optMin` started at `some a` has a value `≤ a`. -/
private theorem ZAnswer_foldl_le {β : Type} (g : β → Option ℕ) (l : List β) :
    ∀ (acc : Option ℕ) (a : ℕ), acc = some a →
      ∃ u, l.foldl (fun c x => optMin c (g x)) acc = some u ∧ u ≤ a := by
  induction l with
  | nil => intro acc a h; exact ⟨a, by simpa using h, le_rfl⟩
  | cons b l ih =>
    intro acc a h
    rw [List.foldl_cons]
    obtain ⟨b', hb', hb'a⟩ := ZAnswer_optMin_some_le acc (g b) a h
    obtain ⟨u, hu, hua⟩ := ih (optMin acc (g b)) b' hb'
    exact ⟨u, hu, hua.trans hb'a⟩

/-- A left fold of `optMin` over a list containing `x` with `g x = some v` has a value `≤ v`. -/
private theorem ZAnswer_foldl_le_of_mem {β : Type} (g : β → Option ℕ) (l : List β) :
    ∀ (acc : Option ℕ) (x : β) (v : ℕ), x ∈ l → g x = some v →
      ∃ u, l.foldl (fun c y => optMin c (g y)) acc = some u ∧ u ≤ v := by
  induction l with
  | nil => intro _ _ _ hx; simp at hx
  | cons b l ih =>
    intro acc x v hx hgx
    rw [List.foldl_cons]
    rcases List.mem_cons.1 hx with hxb | hx'
    · rw [hxb] at hgx
      rw [hgx]
      obtain ⟨b', hb', hb'v⟩ := ZAnswer_optMin_val_le acc v
      rw [hb']
      obtain ⟨u, hu, huv⟩ := ZAnswer_foldl_le g l (some b') b' rfl
      exact ⟨u, hu, huv.trans hb'v⟩
    · obtain ⟨u, hu, huv⟩ := ih (optMin acc (g b)) x v hx' hgx
      exact ⟨u, hu, huv⟩

/-- **Correctness**: `zAns` is the least cost of a proper list edge colouring, `none` if there
is none. -/
theorem zAns_correct (I : LECInst) (hwf : I.WellFormed) (n0 : ℕ) :
    IsOptMin (zAns (ofLEC I) n0) I.IsProper I.cost := by
  -- every value of `zAns` is the cost of a proper colouring
  have hsome : ∀ w, zAns (ofLEC I) n0 = some w → ∃ χ, I.IsProper χ ∧ I.cost χ = w := by
    intro w hw
    unfold zAns at hw
    rcases ZAnswer_foldl_some_mem (fun r => zOuter (ofLEC I) r n0)
        (boundedLists (outB (ofLEC I))) none w hw with h | ⟨r, hr, hro⟩
    · exact absurd h (by simp)
    have hro' : zOuter (ofLEC I) r n0 = some w := hro
    have hinner : zInner (ofLEC I) r n0 = some w := by
      unfold zOuter at hro'
      split_ifs at hro' with hg
      exact hro'
    unfold zInner at hinner
    rcases ZAnswer_foldl_some_mem (fun r' => zCandV (ofLEC I) r r' n0)
        (boundedLists (inB (ofLEC I) r)) none w hinner with h | ⟨r', hr', hc⟩
    · exact absurd h (by simp)
    exact zCandV_sound (ofLEC I) hwf r hr r' n0 w hc
  -- every proper colouring bounds `zAns` from above, and `zAns` is attained
  have hbound : ∀ χ, I.IsProper χ → ∃ u, zAns (ofLEC I) n0 = some u ∧ u ≤ I.cost χ := by
    intro χ hχ
    obtain ⟨hX1, hX2⟩ := zX_card (ofLEC I) hwf χ hχ
    obtain ⟨r, hr, hg, r', hr', hinj⟩ := zHash_exists (ofLEC I) (zX (ofLEC I) χ) hX1 hX2
    obtain ⟨w', hw', hw'le⟩ := zCandV_complete (ofLEC I) hwf r hr r' n0 χ hχ hinj
    have hw'le' : w' ≤ I.cost χ := hw'le
    obtain ⟨u, hu, hule⟩ := ZAnswer_foldl_le_of_mem (fun r' => zCandV (ofLEC I) r r' n0)
      (boundedLists (inB (ofLEC I) r)) none r' w' hr' hw'
    have hO : zOuter (ofLEC I) r n0 = some u := by
      unfold zOuter
      rw [if_pos hg]
      exact hu
    obtain ⟨u2, hu2, hu2le⟩ := ZAnswer_foldl_le_of_mem (fun r => zOuter (ofLEC I) r n0)
      (boundedLists (outB (ofLEC I))) none r u hr hO
    refine ⟨u2, ?_, by omega⟩
    unfold zAns
    exact hu2
  unfold IsOptMin
  refine ⟨⟨fun h χ hχ => ?_, fun h => ?_⟩, fun w hw => ⟨hsome w hw, fun χ hχ => ?_⟩⟩
  · obtain ⟨u, hu, _⟩ := hbound χ hχ
    rw [h] at hu
    exact absurd hu (by simp)
  · cases hz : zAns (ofLEC I) n0 with
    | none => rfl
    | some w =>
      obtain ⟨χ, hχ, _⟩ := hsome w hz
      exact absurd hχ (h χ)
  · obtain ⟨u, hu, hule⟩ := hbound χ hχ
    have hwu : w = u := Option.some.inj (hw.symm.trans hu)
    omega

end RingCSP.Zamir
