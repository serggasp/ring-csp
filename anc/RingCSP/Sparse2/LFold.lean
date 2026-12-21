module

public import RingCSP.Sparse2.LDefs
public import RingCSP.Sparse2.LIdx

@[expose] public section

namespace RingCSP.Sparse2

open Groundwork RingCSPSpec RingCSPSpecUniform RingCSPSpecSpace2 RingCSPSpecSparsify RingCSPSpecSparsify2 RingCSP.ContSp RingCSP.WFree

/-- Mapping an orbit along `f`, when `nxt'` moves `f y` as `nxt` moves `y`. -/
theorem LFold_orbit_map {τ σ : Type} {nxt : τ → Option τ} {nxt' : σ → Option σ} {f : τ → σ}
    (hn : ∀ y, nxt' (f y) = (nxt y).map f) {o : Option τ} {L : List τ}
    (h : Stepped.Orbit nxt o L) : Stepped.Orbit nxt' (o.map f) (L.map f) := by
  induction h with
  | nil => exact .nil
  | @cons x xs _ ih =>
    refine .cons ?_
    rw [hn x]
    exact ih

/-- A prefix of a mapped list is the image of a prefix. -/
theorem LFold_prefix_map {α σ : Type} (L : List α) (h : α → σ) (l : List σ)
    (hl : l <+: L.map h) : ∃ l0, l0 <+: L ∧ l = l0.map h := by
  rw [List.prefix_iff_eq_take] at hl
  refine ⟨L.take l.length, List.take_prefix _ _, ?_⟩
  calc l = (L.map h).take l.length := hl
    _ = (L.take l.length).map h := by rw [List.map_take]

theorem LFold_runs : ∃ C : ℕ, ∀ {X β γ : Type} [HasSize X] [HasSize β] [HasSize γ]
    (lcOf : X → LCtx) (B : Stepped (X × List ℕ) β) (g : γ → β → γ) (c₀ : X → γ) (x : X)
    (tB SB Sc : ℕ) (vB : List ℕ → β),
    1 ≤ lcA (lcOf x) → lcA (lcOf x) ≤ lcC (lcOf x) →
    (∀ i ∈ lopIdxList (lcOf x),
      B.Runs (x, lopEntry (lcOf x) i) tB SB (vB (lopEntry (lcOf x) i))) →
    (∀ l, l <+: lopListC (lcOf x) → size (l.foldl (fun a e => g a (vB e)) (c₀ x)) ≤ Sc) →
    ∃ T S : ℕ, (lopFoldM lcOf B g c₀).Runs x T S
        ((lopListC (lcOf x)).foldl (fun a e => g a (vB e)) (c₀ x)) ∧
      T ≤ (lopIdxList (lcOf x)).length * (tB + C) + C ∧
      S ≤ C * (size x + Sc + SB + size (lHL (lcOf x)) + size (lQ (lcOf x)) +
        (lcA (lcOf x) + 1) * (size (lcC (lcOf x)) + 2) + 1) := by
  refine ⟨2, ?_⟩
  intro X β γ _ _ _ lcOf B g c₀ x tB SB Sc vB ha hac hB hc
  have horb := LIdx_orbit (lcOf x) ha hac
  have ho : Stepped.Orbit
      (fun p : X × LIdx => (lopNext (lcOf p.1) p.2).map fun i => (p.1, i))
      ((lopStart (lcOf x)).map fun i => (x, i)) ((lopIdxList (lcOf x)).map fun i => (x, i)) :=
    LFold_orbit_map (nxt := lopNext (lcOf x)) (f := fun i : LIdx => (x, i))
      (nxt' := fun p : X × LIdx => (lopNext (lcOf p.1) p.2).map fun i => (p.1, i))
      (fun _ => rfl) horb
  have hM : ∀ y ∈ (lopIdxList (lcOf x)).map (fun i : LIdx => (x, i)),
      (Stepped.mapIn (fun p : X × LIdx => (p.1, lopEntry (lcOf p.1) p.2)) B).Runs y tB SB
        (vB (lopEntry (lcOf y.1) y.2)) := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
    exact Stepped.mapIn_runs (f := fun p : X × LIdx => (p.1, lopEntry (lcOf p.1) p.2))
      (a := (x, i)) (hB i hi)
  have hX : ∀ y ∈ (lopIdxList (lcOf x)).map (fun i : LIdx => (x, i)),
      size y ≤ size x + (size (lHL (lcOf x)) + size (lQ (lcOf x)) +
        (lcA (lcOf x) + 1) * (size (lcC (lcOf x)) + 2) + 1) := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
    rw [size_prod]
    exact Nat.add_le_add_left (LIdx_size (lcOf x) ha hac i hi) _
  have hC : ∀ l, l <+: (lopIdxList (lcOf x)).map (fun i : LIdx => (x, i)) →
      size (l.foldl (fun c p => g c (vB (lopEntry (lcOf p.1) p.2))) (c₀ x)) ≤ Sc := by
    intro l hl
    obtain ⟨l0, hl0, rfl⟩ := LFold_prefix_map (lopIdxList (lcOf x)) (fun i : LIdx => (x, i)) l hl
    have := hc (l0.map (lopEntry (lcOf x))) (List.IsPrefix.map _ hl0)
    simpa [List.foldl_map] using this
  have hR := Stepped.foldWhile_runs (a := x)
    (start := fun x : X => (lopStart (lcOf x)).map fun i => (x, i))
    (nxt := fun p : X × LIdx => (lopNext (lcOf p.1) p.2).map fun i => (p.1, i))
    (M := Stepped.mapIn (fun p : X × LIdx => (p.1, lopEntry (lcOf p.1) p.2)) B)
    (g := fun acc _ b => g acc b) (c₀ := c₀) ho (fun _ => tB)
    (fun p => vB (lopEntry (lcOf p.1) p.2))
    (size x + (size (lHL (lcOf x)) + size (lQ (lcOf x)) +
        (lcA (lcOf x) + 1) * (size (lcC (lcOf x)) + 2) + 1)) Sc SB hM hX hC
  have hv : ((lopIdxList (lcOf x)).map (fun i : LIdx => (x, i))).foldl
      (fun c p => g c (vB (lopEntry (lcOf p.1) p.2))) (c₀ x) =
      (lopListC (lcOf x)).foldl (fun a e => g a (vB e)) (c₀ x) := by
    simp [lopListC, List.foldl_map]
  have hT : (((lopIdxList (lcOf x)).map (fun i : LIdx => (x, i))).map
      fun p => (fun _ => tB) p + 1).sum = (lopIdxList (lcOf x)).length * (tB + 1) := by
    simp [List.map_map, Function.comp_def]
  refine ⟨(lopIdxList (lcOf x)).length * (tB + 1), size x + (size (lHL (lcOf x)) +
      size (lQ (lcOf x)) + (lcA (lcOf x) + 1) * (size (lcC (lcOf x)) + 2) + 1) + (Sc + SB) + 1,
    ?_, ?_, ?_⟩
  · have hR' := hR
    rw [hT, hv] at hR'
    exact hR'
  · have : (lopIdxList (lcOf x)).length * (tB + 1) ≤ (lopIdxList (lcOf x)).length * (tB + 2) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  · have : size x + (size (lHL (lcOf x)) + size (lQ (lcOf x)) +
        (lcA (lcOf x) + 1) * (size (lcC (lcOf x)) + 2) + 1) + (Sc + SB) + 1 ≤
        2 * (size x + Sc + SB + size (lHL (lcOf x)) + size (lQ (lcOf x)) +
          (lcA (lcOf x) + 1) * (size (lcC (lcOf x)) + 2) + 1) := by
      generalize (lcA (lcOf x) + 1) * (size (lcC (lcOf x)) + 2) = K
      omega
    exact this

end RingCSP.Sparse2
