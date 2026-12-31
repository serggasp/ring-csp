/-
Paper II, `cor:directed-colourings`, reduction form: proof of
`PaperII.Batch4.CorDirectedColouringsR`. Does not depend on `TandonHyp`.

Informal proof (main.tex, proof of cor:directed-colourings): for a colouring `χ`, `D_χ` has the arcs
of `H°` inside the colour classes; `Z(𝓘_{k,q}) = Σ_χ Ω̄_{D_χ}(q)` and
`Z(𝓘_{k,q,p}) = Σ_χ p^{k(D_χ)} Ω_{D_χ}(q)`; their values at `q = -1` follow from lem:reciprocity
(Reciprocity.lean, DirectedScalar.lean), and the sums over colourings become sums over partitions
with `k(k-1)⋯(k-|π|+1)` colourings each.
-/
import PaperII.Proofs.DirectedScalar
import PaperII.Proofs.ConnCommon
import PaperII.Proofs.OrderEnc
import PaperII.Proofs.ConnTools

namespace PaperII.Batch4.Proofs.DColProof

open PaperII PaperII.Batch1 PaperII.Batch2 PaperII.Batch3 PaperII.Batch4 Finset
open PaperII.Proofs.Reciprocity (adjIn_coe cls comps self_mem_cls cls_eq)
open scoped Classical

set_option linter.unusedSectionVars false

/-! ### Arcs inside the classes of a labelling -/

section lab

variable {V : Type} [Fintype V] (E : Digraph V) {β : Type} (f : V → β)

/-- The arcs of `E` whose ends have the same label. -/
def Dl : Digraph V where
  Adj u v := E.Adj u v ∧ f u = f v

lemma dl_trans {u v : V} (h : Relation.TransGen (adjIn (Dl E f) (↑(univ : Finset V) : Set V)) u v) :
    f v = f u ∧ Relation.TransGen (adjIn E {w | f w = f u}) u v := by
  induction h with
  | single h =>
    obtain ⟨-, -, h1, h2⟩ := h
    exact ⟨h2.symm, Relation.TransGen.single ⟨rfl, h2.symm, h1⟩⟩
  | tail _ h ih =>
    obtain ⟨-, -, h1, h2⟩ := h
    exact ⟨h2.symm.trans ih.1, ih.2.tail ⟨ih.1, h2.symm.trans ih.1, h1⟩⟩

lemma dl_trans' {b : β} {u v : V} (h : Relation.TransGen (adjIn E {w | f w = b}) u v) :
    Relation.TransGen (adjIn (Dl E f) (↑(univ : Finset V) : Set V)) u v := by
  induction h with
  | single h =>
    obtain ⟨h1, h2, h3⟩ := h
    exact Relation.TransGen.single ⟨Finset.mem_coe.2 (mem_univ _), Finset.mem_coe.2 (mem_univ _), h3, h1.trans h2.symm⟩
  | tail _ h ih =>
    obtain ⟨h1, h2, h3⟩ := h
    exact ih.tail ⟨Finset.mem_coe.2 (mem_univ _), Finset.mem_coe.2 (mem_univ _), h3, h1.trans h2.symm⟩

lemma dl_refl {u v : V} (h : ReachIn (Dl E f) (↑(univ : Finset V) : Set V) u v) :
    f v = f u ∧ ReachIn E {w | f w = f u} u v := by
  rcases Relation.reflTransGen_iff_eq_or_transGen.1 h with h | h
  · subst h; exact ⟨rfl, Relation.ReflTransGen.refl⟩
  · exact ⟨(dl_trans E f h).1, (dl_trans E f h).2.to_reflTransGen⟩

lemma dl_refl' {b : β} {u v : V} (h : ReachIn E {w | f w = b} u v) :
    ReachIn (Dl E f) (↑(univ : Finset V) : Set V) u v := by
  rcases Relation.reflTransGen_iff_eq_or_transGen.1 h with h | h
  · subst h; exact Relation.ReflTransGen.refl
  · exact (dl_trans' E f h).to_reflTransGen

theorem acyclic_dl : AcyclicOn (Dl E f) (↑(univ : Finset V) : Set V) ↔ ∀ b, AcyclicOn E {w | f w = b} := by
  constructor
  · intro h b u hu
    exact h u (dl_trans' E f hu)
  · intro h u hu
    exact h (f u) u (dl_trans E f hu).2

end lab

/-! ### Partitions: strongly connected blocks -/

section part

variable {n : ℕ} (E : Digraph (Fin n)) (P : Part n)

lemma part_set (u : Fin n) : {w | P.part w = P.part u} = (↑(P.part u) : Set (Fin n)) := by
  ext w
  simp only [Set.mem_ofPred_eq, Finset.mem_coe]
  exact (P.mem_part_iff_part_eq_part (Finset.mem_univ _) (Finset.mem_univ _)).symm

lemma comps_eq : comps (Dl E P.part) univ =
    (univ : Finset (Fin n)).image (cls (Dl E P.part) univ) := by
  unfold comps; congr; exact Subsingleton.elim _ _

lemma cls_sub (u : Fin n) : cls (Dl E P.part) univ u ⊆ P.part u := by
  intro w hw
  have h := (Finset.mem_filter.1 hw).2.2
  have := (dl_refl E P.part h).1
  rw [P.mem_part_iff_part_eq_part (Finset.mem_univ _) (Finset.mem_univ _)]
  exact this

/-- The block of a strong component. -/
lemma cls_mem_iff {u w : Fin n} : w ∈ cls (Dl E P.part) univ u ↔
    ReachIn (Dl E P.part) (↑(univ : Finset (Fin n)) : Set (Fin n)) w u ∧ ReachIn (Dl E P.part) (↑(univ : Finset (Fin n)) : Set (Fin n)) u w := by
  simp [cls]

theorem parts_le_comps : P.parts.card ≤ (comps (Dl E P.part) univ).card := by
  by_cases hne : P.parts.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne]; simp
  obtain ⟨p0, hp0⟩ := hne
  have : Nonempty (Fin n) := ⟨(P.nonempty_of_mem_parts hp0).choose⟩
  have hrep : ∀ p ∈ P.parts, ∃ v, v ∈ p := fun p hp => P.nonempty_of_mem_parts hp
  choose! rep hrep using hrep
  rw [comps_eq]
  refine Finset.card_le_card_of_injOn (fun p => cls (Dl E P.part) univ (rep p))
    (fun p _ => Finset.mem_image_of_mem _ (Finset.mem_univ _)) ?_
  intro p hp p' hp' h
  simp only at h
  have h1 : rep p ∈ cls (Dl E P.part) univ (rep p') := h ▸ self_mem_cls _ (Finset.mem_univ _)
  have h2 := cls_sub E P (rep p') h1
  rw [P.part_eq_of_mem hp' (hrep p' hp')] at h2
  have := P.part_eq_of_mem hp (hrep p hp)
  rw [← this, ← P.part_eq_of_mem hp' h2]

theorem strong_blocks_iff :
    (CyclicOn (Dl E P.part) (↑(univ : Finset (Fin n)) : Set (Fin n)) ∧ (comps (Dl E P.part) univ).card = P.parts.card) ↔
      ∀ p ∈ P.parts, StrongOn E (↑p : Set (Fin n)) := by
  constructor
  · rintro ⟨-, hc⟩ p hp
    rw [comps_eq] at hc
    have : Nonempty (Fin n) := ⟨(P.nonempty_of_mem_parts hp).choose⟩
    have hrep : ∀ p ∈ P.parts, ∃ v, v ∈ p := fun p hp => P.nonempty_of_mem_parts hp
    choose! rep hrep using hrep
    set g := fun p => cls (Dl E P.part) univ (rep p)
    have hinj : Set.InjOn g P.parts := by
      intro p hp p' hp' h
      simp only [g] at h
      have h1 : rep p ∈ cls (Dl E P.part) univ (rep p') := h ▸ self_mem_cls _ (Finset.mem_univ _)
      have h2 := cls_sub E P (rep p') h1
      rw [P.part_eq_of_mem hp' (hrep p' hp')] at h2
      rw [← P.part_eq_of_mem hp (hrep p hp), ← P.part_eq_of_mem hp' h2]
    have himg : P.parts.image g = (univ : Finset (Fin n)).image (cls (Dl E P.part) univ) := by
      refine Finset.eq_of_subset_of_card_le (fun C hC => ?_) ?_
      · obtain ⟨p, _, rfl⟩ := Finset.mem_image.1 hC
        exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      · rw [Finset.card_image_of_injOn hinj, hc]
    have key : ∀ u, cls (Dl E P.part) univ u = g (P.part u) := by
      intro u
      have : cls (Dl E P.part) univ u ∈ P.parts.image g := by
        rw [himg]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      obtain ⟨p', hp', he⟩ := Finset.mem_image.1 this
      have hu : u ∈ g p' := he ▸ self_mem_cls _ (Finset.mem_univ _)
      have := cls_sub E P _ hu
      rw [P.part_eq_of_mem hp' (hrep p' hp')] at this
      rw [← he, P.part_eq_of_mem hp' this]
    refine ⟨P.nonempty_of_mem_parts hp, fun u hu v hv => ?_⟩
    have hpu := P.part_eq_of_mem hp hu
    have hpv := P.part_eq_of_mem hp hv
    have hvu : v ∈ cls (Dl E P.part) univ u := by
      rw [key, hpu, ← hpv, ← key]; exact self_mem_cls _ (Finset.mem_univ _)
    have := (dl_refl E P.part ((cls_mem_iff E P).1 hvu).2).2
    rwa [part_set, hpu] at this
  · intro h
    have hcls : ∀ u, cls (Dl E P.part) univ u = P.part u := by
      intro u
      refine Finset.Subset.antisymm (cls_sub E P u) fun w hw => ?_
      have hs := h (P.part u) (P.part_mem.2 (Finset.mem_univ _))
      have hu : u ∈ P.part u := P.mem_part (Finset.mem_univ _)
      rw [cls_mem_iff]
      have e1 : (↑(P.part u) : Set (Fin n)) = {x | P.part x = P.part w} := by
        rw [part_set, (P.mem_part_iff_part_eq_part (Finset.mem_univ _) (Finset.mem_univ _)).1 hw]
      have e2 : (↑(P.part u) : Set (Fin n)) = {x | P.part x = P.part u} := by rw [part_set]
      exact ⟨dl_refl' E P.part (e1 ▸ hs.2 w hw u hu), dl_refl' E P.part (e2 ▸ hs.2 u hu w hw)⟩
    refine ⟨fun u v huv => ?_, ?_⟩
    · obtain ⟨-, -, h1, h2⟩ := huv
      have hs := h (P.part u) (P.part_mem.2 (Finset.mem_univ _))
      have hu : u ∈ P.part u := P.mem_part (Finset.mem_univ _)
      have hv : v ∈ P.part u := by
        rw [P.mem_part_iff_part_eq_part (Finset.mem_univ _) (Finset.mem_univ _)]; exact h2.symm
      have e2 : (↑(P.part u) : Set (Fin n)) = {x | P.part x = P.part u} := by rw [part_set]
      exact dl_refl' E P.part (e2 ▸ hs.2 v hv u hu)
    · have : comps (Dl E P.part) univ = P.parts := by
        rw [comps_eq, show cls (Dl E P.part) univ = P.part from funext hcls]
        ext p
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨u, rfl⟩; exact P.part_mem.2 (Finset.mem_univ _)
        · intro hp
          obtain ⟨v, hv⟩ := P.nonempty_of_mem_parts hp
          exact ⟨v, P.part_eq_of_mem hp hv⟩
      rw [this]

theorem acyclic_blocks_iff :
    AcyclicOn (Dl E P.part) (↑(univ : Finset (Fin n)) : Set (Fin n)) ↔ ∀ p ∈ P.parts, AcyclicOn E (↑p : Set (Fin n)) := by
  rw [acyclic_dl]
  constructor
  · intro h p hp
    obtain ⟨v, hv⟩ := P.nonempty_of_mem_parts hp
    have := h (P.part v)
    rwa [part_set, P.part_eq_of_mem hp hv] at this
  · intro h b u hu
    have hb : P.part u = b := by
      cases hu with
      | single h => exact h.1
      | tail _ h => exact h.2.1
    subst hb
    have := h (P.part u) (P.part_mem.2 (Finset.mem_univ _))
    rw [← part_set] at this
    exact this u hu

end part

/-! ### Colourings and partitions (after Partitions.lean) -/

section count

variable {n : ℕ}

/-- The partition of `Fin n` into the fibres of a labelling. -/
def ofLab {β : Type} [DecidableEq β] (a : Fin n → β) : Part n :=
  @Finpartition.ofSetoid _ _ _ (Setoid.ker a) (fun x y => decEq (a x) (a y))

lemma mem_part_ofLab {β : Type} [DecidableEq β] (a : Fin n → β) (u v : Fin n) :
    u ∈ (ofLab a).part v ↔ a u = a v := by
  unfold ofLab
  rw [Finpartition.mem_part_ofSetoid_iff_rel]
  exact eq_comm

lemma part_ofLab_eq {β : Type} [DecidableEq β] (a : Fin n → β) (u v : Fin n) :
    (ofLab a).part u = (ofLab a).part v ↔ a u = a v := by
  rw [← (ofLab a).mem_part_iff_part_eq_part (Finset.mem_univ _) (Finset.mem_univ _),
    mem_part_ofLab]

lemma dl_ofLab (E : Digraph (Fin n)) {β : Type} [DecidableEq β] (a : Fin n → β) :
    Dl E (ofLab a).part = Dl E a := by
  ext u v
  simp only [Dl, part_ofLab_eq]

/-- The block of `v` as an element of the parts. -/
def blk (P : Part n) (v : Fin n) : ↥P.parts := ⟨P.part v, P.part_mem.2 (Finset.mem_univ v)⟩

lemma blk_eq_iff (P : Part n) (u v : Fin n) : blk P u = blk P v ↔ P.part u = P.part v := by
  rw [blk, blk, Subtype.mk.injEq]

lemma blk_surj (P : Part n) : Function.Surjective (blk P) := by
  rintro ⟨b, hb⟩
  obtain ⟨v, hv⟩ := P.nonempty_of_mem_parts hb
  exact ⟨v, Subtype.ext (P.part_eq_of_mem hb hv)⟩

lemma part_ext (P Q : Part n) (h : ∀ u v, P.part u = P.part v ↔ Q.part u = Q.part v) : P = Q := by
  have hpart : ∀ u, P.part u = Q.part u := fun u => by
    ext w
    rw [P.mem_part_iff_part_eq_part (Finset.mem_univ _) (Finset.mem_univ _),
      Q.mem_part_iff_part_eq_part (Finset.mem_univ _) (Finset.mem_univ _)]
    exact h w u
  have key : ∀ (P Q : Part n), (∀ u, P.part u = Q.part u) → ∀ p ∈ P.parts, p ∈ Q.parts := by
    intro P Q hpq p hp
    obtain ⟨u, hu⟩ := P.nonempty_of_mem_parts hp
    rw [← P.part_eq_of_mem hp hu, hpq u]
    exact Q.part_mem.2 (Finset.mem_univ u)
  exact Finpartition.ext (Finset.ext fun p =>
    ⟨key P Q hpart p, key Q P (fun u => (hpart u).symm) p⟩)

lemma ofLab_eq_iff {k : ℕ} (a : Fin n → Fin k) (P : Part n) :
    ofLab a = P ↔ ∀ u v, a u = a v ↔ P.part u = P.part v := by
  constructor
  · rintro rfl u v; exact (part_ofLab_eq a u v).symm
  · intro h; exact part_ext _ _ fun u v => (part_ofLab_eq a u v).trans (h u v)

/-- `k(k-1)⋯(k-|P|+1)` colourings have the partition `P`. -/
theorem card_fiber (k : ℕ) (P : Part n) :
    (univ.filter fun a : Fin n → Fin k => ofLab a = P).card = k.descFactorial P.parts.card := by
  have himg : (univ.filter fun a : Fin n → Fin k => ofLab a = P) =
      (univ : Finset (↥P.parts ↪ Fin k)).image fun e => fun v => e (blk P v) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, ofLab_eq_iff]
    constructor
    · intro hf
      choose rep hrep using blk_surj P
      refine ⟨⟨fun b => a (rep b), fun b b' h => ?_⟩, ?_⟩
      · rw [← hrep b, ← hrep b']
        exact (blk_eq_iff P _ _).2 ((hf _ _).1 h)
      · funext v
        exact (hf _ _).2 ((blk_eq_iff P _ _).1 (hrep _))
    · rintro ⟨e, rfl⟩ u v
      rw [e.injective.eq_iff, blk_eq_iff]
  rw [himg, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_embedding_eq]
  · simp
  · intro e e' h
    ext b
    obtain ⟨v, rfl⟩ := blk_surj P b
    exact congrArg Fin.val (congrFun h v)

/-- Sums over colourings as sums over partitions. -/
theorem sum_colourings (k : ℕ) (g : Part n → ℚ) :
    ∑ a : Fin n → Fin k, g (ofLab a) = ∑ P : Part n, (k.descFactorial P.parts.card : ℚ) * g P := by
  rw [← Finset.sum_fiberwise univ ofLab]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.1 ha).2], Finset.sum_const,
    card_fiber, nsmul_eq_mul]

end count

/-! ### The instances: assignments as triples -/

section inst

variable {n : ℕ} (H : DiMultigraph n)

/-- The assignment of a triple `(χ, a, γ)` (values `χ_v`, `a_v + 1`, `γ_v + 1`). -/
def T {k q p : ℕ} (χ : Fin n → Fin k) (a : Fin n → Fin q) (γ : Fin n → Fin p) :
    Fin (3 * n) → ℤ := fun x =>
  if h : (x : ℕ) < n then (χ ⟨x, h⟩ : ℤ)
  else if h2 : (x : ℕ) < 2 * n then (a ⟨x - n, by omega⟩ : ℤ) + 1
  else (γ ⟨x - 2 * n, by have := x.isLt; omega⟩ : ℤ) + 1

variable {k q p : ℕ} (χ : Fin n → Fin k) (a : Fin n → Fin q) (γ : Fin n → Fin p)

lemma T_ix (v : Fin n) : T χ a γ (DCol.ix v) = χ v := by
  simp [T, DCol.ix]

lemma T_ia (v : Fin n) : T χ a γ (DCol.ia v) = (a v : ℤ) + 1 := by
  have h1 : ¬ (n + (v : ℕ) < n) := by omega
  have h2 : n + (v : ℕ) < 2 * n := by omega
  simp [T, DCol.ia, h1, h2]

lemma T_ig (v : Fin n) : T χ a γ (DCol.ig v) = (γ v : ℤ) + 1 := by
  have h1 : ¬ (2 * n + (v : ℕ) < n) := by omega
  have h2 : ¬ (2 * n + (v : ℕ) < 2 * n) := by omega
  simp [T, DCol.ig, h1, h2]

/-- The domain bound of `γ`. -/
def pw (weak : Bool) (p : ℕ) : ℕ := if weak then p else 1

lemma lo_eq (weak : Bool) (x : Fin (3 * n)) : (DCol.inst H weak k q p).lo x =
    if (x : ℕ) < n then (if k = 0 then 1 else 0) else 1 := rfl

lemma hi_eq (weak : Bool) (x : Fin (3 * n)) : (DCol.inst H weak k q p).hi x =
    if (x : ℕ) < n then k - 1 else if (x : ℕ) < 2 * n then q else pw weak p := rfl

lemma n0_eq (weak : Bool) : (DCol.inst H weak k q p).n0 = 3 * n := rfl

lemma mem_box (weak : Bool) (A : Fin (3 * n) → ℤ) :
    A ∈ (DCol.inst H weak k q p).assignments ↔ ∀ x : Fin (3 * n),
      ((DCol.inst H weak k q p).lo x : ℤ) ≤ A x ∧
      A x ≤ (DCol.inst H weak k q p).hi x := by
  show A ∈ Fintype.piFinset (fun x : Fin (3 * n) =>
    Finset.Icc ((DCol.inst H weak k q p).lo x : ℤ) ((DCol.inst H weak k q p).hi x)) ↔ _
  rw [Fintype.mem_piFinset]
  simp only [Finset.mem_Icc]

theorem sum_box (weak : Bool) (hk : 1 ≤ k) (f : (Fin (3 * n) → ℤ) → ℚ) :
    ∑ A ∈ (DCol.inst H weak k q p).assignments, f A =
      ∑ t : (Fin n → Fin k) × (Fin n → Fin q) × (Fin n → Fin (pw weak p)),
        f (T t.1 t.2.1 t.2.2) := by
  symm
  refine Finset.sum_bij' (fun t _ => T t.1 t.2.1 t.2.2)
    (fun A hA => (fun v => ⟨(A (DCol.ix v)).toNat, ?_⟩, fun v => ⟨(A (DCol.ia v)).toNat - 1, ?_⟩,
      fun v => ⟨(A (DCol.ig v)).toNat - 1, ?_⟩)) ?_ (fun _ _ => Finset.mem_univ _) ?_ ?_
      (fun _ _ => rfl)
  · have h := (mem_box H weak A).1 hA (DCol.ix v)
    rw [lo_eq, hi_eq] at h
    have h1 : ((DCol.ix v : Fin (3 * n)) : ℕ) < n := by simp [DCol.ix]
    simp only [h1, ite_true, show k ≠ 0 by omega, ite_false] at h
    omega
  · have h := (mem_box H weak A).1 hA (DCol.ia v)
    rw [lo_eq, hi_eq] at h
    have h1 : ¬ ((DCol.ia v : Fin (3 * n)) : ℕ) < n := by simp [DCol.ia]
    have h2 : ((DCol.ia v : Fin (3 * n)) : ℕ) < 2 * n := by simp [DCol.ia]; omega
    simp only [h1, h2, ite_true, ite_false] at h
    omega
  · have h := (mem_box H weak A).1 hA (DCol.ig v)
    rw [lo_eq, hi_eq] at h
    have h1 : ¬ ((DCol.ig v : Fin (3 * n)) : ℕ) < n := by simp [DCol.ig]; omega
    have h2 : ¬ ((DCol.ig v : Fin (3 * n)) : ℕ) < 2 * n := by simp [DCol.ig]
    simp only [h1, h2, ite_false] at h
    omega
  · intro t _
    refine (mem_box H weak _).2 fun x => ?_
    rw [lo_eq, hi_eq]
    simp only [T]
    split_ifs with h1 h2 h3 h3 <;> push_cast <;> omega
  · intro t _
    obtain ⟨χ, a, γ⟩ := t
    simp only [T_ix, T_ia, T_ig]
    refine Prod.ext (funext fun v => Fin.ext ?_) (Prod.ext (funext fun v => Fin.ext ?_)
      (funext fun v => Fin.ext ?_)) <;> simp
  · intro A hA
    funext x
    have h := (mem_box H weak A).1 hA x
    rw [lo_eq, hi_eq] at h
    simp only [T]
    split_ifs with h1 h2
    · simp only [h1, ite_true, show k ≠ 0 by omega, ite_false] at h
      have e : DCol.ix ⟨x, h1⟩ = x := Fin.ext rfl
      simp only [e]; omega
    · simp only [h1, h2, ite_true, ite_false] at h
      have e : DCol.ia ⟨x - n, by omega⟩ = x := Fin.ext (by simp [DCol.ia]; omega)
      simp only [e]; omega
    · simp only [h1, h2, ite_false] at h
      have e : DCol.ig ⟨x - 2 * n, by have := x.isLt; omega⟩ = x :=
        Fin.ext (by simp [DCol.ig]; omega)
      simp only [e]; omega

end inst

/-! ### The weights -/

section weight

variable {n : ℕ} (H : DiMultigraph n)

lemma eqOn_val {N : ℕ} (s : Finset (Fin N)) (A : Fin N → ℤ) {u w : Fin N} (hu : u ∈ s)
    (hw : w ∈ s) : eqOn (fun u v => if u ∈ s ∧ v ∈ s then decide (A u < A v) else false) u w =
      decide (A u = A w) := by
  simp only [eqOn, hu, hw, and_self, ite_true]
  by_cases h : A u = A w
  · simp [h]
  · rcases lt_or_gt_of_ne h with h' | h' <;> simp [h, h', not_lt.2 h'.le]

lemma mem_arcList {N : ℕ} (D : Digraph (Fin N)) [DecidableRel D.Adj] (x : Fin N × Fin N) :
    x ∈ arcList D ↔ D.Adj x.1 x.2 := by
  obtain ⟨u, v⟩ := x
  simp [arcList, List.mem_filter, List.pair_mem_product]

/-- The condition of an arc `(u, v)` at a triple. -/
def Ok (weak : Bool) {k q p : ℕ} (χ : Fin n → Fin k) (a : Fin n → Fin q) (γ : Fin n → Fin p)
    (e : Fin n × Fin n) : Prop :=
  χ e.1 = χ e.2 → if weak then a e.1 ≤ a e.2 ∧ γ e.1 = γ e.2 else a e.1 < a e.2

variable {k q p : ℕ} (χ : Fin n → Fin k) (a : Fin n → Fin q) (γ : Fin n → Fin p)

lemma arc_val_false (e : Fin n × Fin n) :
    (ocOfLt {DCol.ix e.1, DCol.ix e.2, DCol.ia e.1, DCol.ia e.2}
          fun lt => if eqOn lt (DCol.ix e.1) (DCol.ix e.2) && !lt (DCol.ia e.1) (DCol.ia e.2)
            then (0 : ℚ) else 1).f (fun x => T χ a γ x) =
      if Ok false χ a γ e then 1 else 0 := by
  rw [OrderEnc.ocOfLt_f, eqOn_val _ _ (by simp) (by simp)]
  simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, and_self, ite_true,
    T_ix, T_ia, Ok]
  by_cases h1 : χ e.1 = χ e.2
  · by_cases h2 : a e.1 < a e.2
    · have : ((a e.1 : ℕ) : ℤ) + 1 < (a e.2 : ℤ) + 1 := by
        rw [Fin.lt_def] at h2; omega
      simp [h1, h2, this]
    · have : ¬ ((a e.1 : ℕ) : ℤ) + 1 < (a e.2 : ℤ) + 1 := by
        rw [Fin.lt_def] at h2; omega
      simp [h1, h2, this]
  · have : ¬ ((χ e.1 : ℕ) : ℤ) = (χ e.2 : ℤ) := fun h => h1 (Fin.ext (by exact_mod_cast h))
    simp [h1, this]

lemma arc_val_true (e : Fin n × Fin n) :
    (ocOfLt {DCol.ix e.1, DCol.ix e.2, DCol.ia e.1, DCol.ia e.2, DCol.ig e.1, DCol.ig e.2}
          fun lt => if eqOn lt (DCol.ix e.1) (DCol.ix e.2) &&
            (lt (DCol.ia e.2) (DCol.ia e.1) || !eqOn lt (DCol.ig e.1) (DCol.ig e.2))
            then (0 : ℚ) else 1).f (fun x => T χ a γ x) =
      if Ok true χ a γ e then 1 else 0 := by
  rw [OrderEnc.ocOfLt_f, eqOn_val _ _ (by simp) (by simp), eqOn_val _ _ (by simp) (by simp)]
  simp only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, and_self, ite_true,
    T_ix, T_ia, T_ig, Ok]
  by_cases h1 : χ e.1 = χ e.2
  · have e1 : ((χ e.1 : ℕ) : ℤ) = (χ e.2 : ℤ) := by rw [h1]
    by_cases h2 : a e.1 ≤ a e.2
    · have : ¬ ((a e.2 : ℕ) : ℤ) + 1 < (a e.1 : ℤ) + 1 := by
        rw [Fin.le_def] at h2; omega
      by_cases h3 : γ e.1 = γ e.2
      · have : ((γ e.1 : ℕ) : ℤ) + 1 = (γ e.2 : ℤ) + 1 := by rw [h3]
        simp [h1, h2, h3, *]
      · have : ¬ ((γ e.1 : ℕ) : ℤ) + 1 = (γ e.2 : ℤ) + 1 := fun h =>
          h3 (Fin.ext (by omega))
        simp [h1, h2, h3, *]
    · have : ((a e.2 : ℕ) : ℤ) + 1 < (a e.1 : ℤ) + 1 := by
        rw [Fin.le_def] at h2; omega
      simp [h1, h2, this]
  · have : ¬ ((χ e.1 : ℕ) : ℤ) = (χ e.2 : ℤ) := fun h => h1 (Fin.ext (by exact_mod_cast h))
    simp [h1, this]

lemma prod_ite {α : Type} (L : List α) (P : α → Prop) [DecidablePred P] :
    (L.map fun e => if P e then (1 : ℚ) else 0).prod = if ∀ e ∈ L, P e then 1 else 0 := by
  induction L with
  | nil => simp
  | cons e L ih =>
    simp only [List.map_cons, List.prod_cons, ih, List.forall_mem_cons]
    by_cases h : P e <;> simp [h]

theorem weight_T (weak : Bool) : (DCol.inst H weak k q p).weight (T χ a γ) =
    if ∀ e ∈ arcList (DCol.circ H), Ok weak χ a γ e then 1 else 0 := by
  unfold OrderInst.weight
  have h0 : (DCol.inst H weak k q p).cmp = [] := rfl
  rw [h0, List.map_nil, List.prod_nil, one_mul]
  refine Eq.trans ?_ ((prod_ite (arcList (DCol.circ H)) (Ok weak χ a γ)).trans ?_)
  swap
  · by_cases h : ∀ e ∈ arcList (DCol.circ H), Ok weak χ a γ e <;> simp [h]
  refine (congrArg List.prod List.map_map).trans ?_
  refine congrArg List.prod (List.map_congr_left fun e _ => ?_)
  cases weak
  · exact arc_val_false χ a γ e
  · exact arc_val_true χ a γ e

end weight

/-! ### The partition functions -/

section Z

open PaperII.Batch2.DirectedScalar
open PaperII.Proofs.Reciprocity (rel)

variable {n : ℕ} (H : DiMultigraph n)

/-- Colourings `U → [p]` constant along the arcs (as in `card_const`). -/
noncomputable def Gam (D : Digraph (Fin n)) (p : ℕ) : ℕ :=
  (univ.filter (fun c : ↥(univ : Finset (Fin n)) → Fin p =>
    ∀ u v : ↥(univ : Finset (Fin n)), D.Adj u v → c u = c v)).card

lemma card_mono {k q : ℕ} (χ : Fin n → Fin k) (s : Bool) :
    (univ.filter fun a : Fin n → Fin q => ∀ e ∈ arcList (DCol.circ H),
      χ e.1 = χ e.2 → rel s (a e.1) (a e.2)).card = cntAll (Dl (DCol.circ H) χ) s univ q := by
  unfold cntAll
  refine Finset.card_bij' (fun a _ => fun (u : ↥(univ : Finset (Fin n))) => a u.1)
    (fun b _ => fun v => b ⟨v, mem_univ v⟩)
    ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    rintro u v ⟨h1, h2⟩
    exact ha (u.1, v.1) ((mem_arcList _ _).2 h1) h2
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    intro e he h2
    exact hb ⟨e.1, mem_univ _⟩ ⟨e.2, mem_univ _⟩ ⟨(mem_arcList _ _).1 he, h2⟩

lemma card_gam {k p : ℕ} (χ : Fin n → Fin k) :
    (univ.filter fun c : Fin n → Fin p => ∀ e ∈ arcList (DCol.circ H),
      χ e.1 = χ e.2 → c e.1 = c e.2).card = Gam (Dl (DCol.circ H) χ) p := by
  unfold Gam
  refine Finset.card_bij' (fun a _ => fun (u : ↥(univ : Finset (Fin n))) => a u.1)
    (fun b _ => fun v => b ⟨v, mem_univ v⟩)
    ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    rintro u v ⟨h1, h2⟩
    exact ha (u.1, v.1) ((mem_arcList _ _).2 h1) h2
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    intro e he h2
    exact hb ⟨e.1, mem_univ _⟩ ⟨e.2, mem_univ _⟩ ⟨(mem_arcList _ _).1 he, h2⟩

lemma ite_and_mul (A P Q : Prop) [Decidable A] [Decidable P] [Decidable Q] (h : A ↔ P ∧ Q) :
    (if A then (1 : ℚ) else 0) = (if P then (1 : ℚ) else 0) * (if Q then (1 : ℚ) else 0) := by
  by_cases hp : P <;> by_cases hq : Q <;> simp [hp, hq, h]

theorem Z_false {k q p : ℕ} (hk : 1 ≤ k) : (DCol.inst H false k q p).Z =
    ∑ χ : Fin n → Fin k, (cntAll (Dl (DCol.circ H) χ) true univ q : ℚ) := by
  unfold OrderInst.Z
  refine (sum_box H false hk _).trans ?_
  refine (Finset.sum_congr rfl fun t _ => weight_T H t.1 t.2.1 t.2.2 false).trans ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun χ _ => ?_
  rw [Fintype.sum_prod_type, ← card_mono H χ true, Finset.card_eq_sum_ones, Nat.cast_sum,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h1 : Fintype.card (Fin n → Fin (pw false p)) = 1 := by simp [pw]
  have hc : ∀ γ : Fin n → Fin (pw false p),
      (if ∀ e ∈ arcList (DCol.circ H), Ok false χ a γ e then (1 : ℚ) else 0) =
        if ∀ e ∈ arcList (DCol.circ H), χ e.1 = χ e.2 → rel true (a e.1) (a e.2) then 1 else 0 :=
    fun γ => if_congr (by simp [Ok, rel]) rfl rfl
  rw [Finset.sum_congr rfl fun γ _ => hc γ, Finset.sum_const, Finset.card_univ, h1, one_smul]
  exact if_congr Iff.rfl rfl rfl

theorem Z_true {k q p : ℕ} (hk : 1 ≤ k) : (DCol.inst H true k q p).Z =
    ∑ χ : Fin n → Fin k, (cntAll (Dl (DCol.circ H) χ) false univ q : ℚ) *
      (Gam (Dl (DCol.circ H) χ) p : ℚ) := by
  unfold OrderInst.Z
  refine (sum_box H true hk _).trans ?_
  refine (Finset.sum_congr rfl fun t _ => weight_T H t.1 t.2.1 t.2.2 true).trans ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun χ _ => ?_
  rw [Fintype.sum_prod_type, ← card_mono H χ false, ← card_gam H χ, Finset.card_eq_sum_ones,
    Nat.cast_sum, Finset.sum_filter, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  simp only [Ok, if_true, rel, Nat.cast_one]
  exact ite_and_mul _ _ _ ⟨fun h => ⟨fun e he h' => (h e he h').1, fun e he h' => (h e he h').2⟩,
    fun h e he h' => ⟨h.1 e he h', h.2 e he h'⟩⟩

end Z

/-! ### (i) and (ii) -/

section partI

open PaperII.Batch2.DirectedScalar
open PaperII.Proofs.Reciprocity (F F_strict)

variable {n : ℕ} (H : DiMultigraph n)

lemma card_nodes : (DCol.nodes (n := n)).card = n + 1 := by simp [DCol.nodes]

lemma lag_val (D : Digraph (Fin n)) (s : Bool) :
    ∑ q ∈ DCol.nodes (n := n), lagAt (DCol.nodes (n := n)) q (-1) * (cntAll D s univ q : ℚ) =
      (F D s univ : ℚ) := by
  rw [← ordPoly_neg_one, lag_exact (DCol.nodes (n := n)) (ordPoly D s univ) ?_ (-1)]
  · refine Finset.sum_congr rfl fun q _ => ?_
    rw [ordPoly_nat]
  · rw [card_nodes]
    have := ordPoly_degree D s (univ : Finset (Fin n))
    simp only [Finset.card_univ, Fintype.card_fin] at this
    omega

lemma acyc_count (k : ℕ) : (DCol.acycCount H k : ℚ) = ∑ χ : Fin n → Fin k,
    if AcyclicOn (Dl (DCol.circ H) χ) (↑(univ : Finset (Fin n)) : Set (Fin n)) then 1 else 0 := by
  unfold DCol.acycCount
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun χ _ => ?_
  exact if_congr (acyclic_dl _ χ).symm Nat.cast_one rfl

theorem valA_eq {k : ℕ} (hk : 1 ≤ k) : DCol.valA H k = DCol.acycCount H k := by
  unfold DCol.valA
  have hz : ∀ q, (DCol.inst H false k q 1).Z =
      ∑ χ : Fin n → Fin k, (cntAll (Dl (DCol.circ H) χ) true univ q : ℚ) := fun q => Z_false H hk
  simp_rw [hz, Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [acyc_count]
  refine Finset.sum_congr rfl fun χ _ => ?_
  rw [← Finset.mul_sum, lag_val]
  by_cases h : AcyclicOn (Dl (DCol.circ H) χ) (↑(univ : Finset (Fin n)) : Set (Fin n))
  · rw [F_strict _ _ h, if_pos h]
    push_cast
    rw [Finset.card_univ, Fintype.card_fin, ← pow_add, ← two_mul, pow_mul]; norm_num
  · rw [F_strict_cyc _ _ h, if_neg h]; simp

theorem AH_eval (k : ℕ) : (DCol.AH H).eval (k : ℚ) = DCol.acycCount H k := by
  unfold DCol.AH
  rw [Polynomial.eval_finsetSum, Finset.sum_filter, acyc_count]
  have : ∀ P : Part n, (if ∀ p ∈ P.parts, AcyclicOn (DCol.circ H) (↑p : Set (Fin n)) then
      (descPochhammer ℚ P.parts.card).eval (k : ℚ) else 0) = (k.descFactorial P.parts.card : ℚ) *
      (if AcyclicOn (Dl (DCol.circ H) P.part) (↑(univ : Finset (Fin n)) : Set (Fin n)) then 1
        else 0) := by
    intro P
    rw [descPochhammer_eval_eq_descFactorial]
    by_cases h : ∀ p ∈ P.parts, AcyclicOn (DCol.circ H) (↑p : Set (Fin n))
    · rw [if_pos h, if_pos ((acyclic_blocks_iff _ P).2 h), mul_one]
    · rw [if_neg h, if_neg (fun h' => h ((acyclic_blocks_iff _ P).1 h')), mul_zero]
  rw [Finset.sum_congr rfl fun P _ => this P, ← sum_colourings k (fun P =>
    if AcyclicOn (Dl (DCol.circ H) P.part) (↑(univ : Finset (Fin n)) : Set (Fin n)) then 1 else 0)]
  refine Finset.sum_congr rfl fun χ _ => ?_
  rw [dl_ofLab]

lemma AH_natDegree : (DCol.AH H).natDegree ≤ n := by
  unfold DCol.AH
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun P _ => ?_
  rw [descPochhammer_natDegree]
  calc P.parts.card ≤ (univ : Finset (Fin n)).card := P.card_parts_le_card
    _ = n := by simp

theorem partI_interp : DCol.AH H = Lagrange.interpolate (DCol.nodes (n := n))
    (fun k : ℕ => (k : ℚ)) (DCol.valA H) := by
  refine Lagrange.eq_interpolate_of_eval_eq _ (fun a _ b _ h => by exact_mod_cast h) ?_ ?_
  · rw [card_nodes]
    refine lt_of_le_of_lt Polynomial.degree_le_natDegree ?_
    have := AH_natDegree H
    exact_mod_cast Nat.lt_succ_of_le this
  · intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.1 hk).1
    rw [AH_eval, valA_eq H hk1]

lemma circ_adj (u v : Fin n) : (DCol.circ H).Adj u v ↔ (u, v) ∈ H.arcs := by
  simp [DCol.circ]

theorem partII (hn : 1 ≤ n) (hl : ∀ v, (v, v) ∉ H.arcs) :
    DCol.dichromatic H = sInf {k | 1 ≤ k ∧ k ≤ n ∧ (DCol.AH H).eval (k : ℚ) ≠ 0} := by
  set A := {k | 1 ≤ k ∧ DCol.acycCount H k ≠ 0} with hA
  set B := {k | 1 ≤ k ∧ k ≤ n ∧ (DCol.AH H).eval (k : ℚ) ≠ 0} with hB
  have hnA : n ∈ A := by
    refine ⟨hn, ?_⟩
    unfold DCol.acycCount
    rw [← Nat.pos_iff_ne_zero, Finset.card_pos]
    refine ⟨id, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun i u hu => ?_⟩⟩
    have key : ∀ x y, adjIn (DCol.circ H) {v | id v = i} x y → False := by
      rintro x y ⟨hx, hy, hxy⟩
      simp only [id, Set.mem_ofPred_eq] at hx hy
      have hxy' : x = y := hx.trans hy.symm
      subst hxy'
      exact hl x ((circ_adj H x x).1 hxy)
    cases hu with
    | single h => exact key _ _ h
    | tail _ h => exact key _ _ h
  have hBA : B ⊆ A := by
    rintro k ⟨h1, -, h3⟩
    refine ⟨h1, fun h0 => h3 ?_⟩
    rw [AH_eval, h0]; simp
  have hAne : A.Nonempty := ⟨n, hnA⟩
  have hmA := Nat.sInf_mem hAne
  have hle : sInf A ≤ n := Nat.sInf_le hnA
  have hmB : sInf A ∈ B := by
    refine ⟨hmA.1, hle, ?_⟩
    rw [AH_eval]; exact_mod_cast hmA.2
  show sInf A = sInf B
  refine le_antisymm (Nat.sInf_le (hBA (Nat.sInf_mem ⟨_, hmB⟩))) (Nat.sInf_le hmB)

end partI

/-! ### (iii) -/

section partIII

open PaperII.Batch2.DirectedScalar
open PaperII.Proofs.Reciprocity (F F_weak_cyclic F_weak_not_cyclic)
open PaperII.Batch3.ConnCommon (interp1)

variable {n : ℕ} (H : DiMultigraph n)

lemma gam_F (D : Digraph (Fin n)) (p : ℕ) : (Gam D p : ℚ) * (F D false univ : ℚ) =
    (if CyclicOn D (↑(univ : Finset (Fin n)) : Set (Fin n)) then
      (-1 : ℚ) ^ (comps D univ).card else 0) * (p : ℚ) ^ (comps D univ).card := by
  by_cases h : CyclicOn D (↑(univ : Finset (Fin n)) : Set (Fin n))
  · rw [F_weak_cyclic _ _ h, if_pos h]
    have hg : Gam D p = p ^ (comps D univ).card := by
      unfold Gam; convert card_const D univ h p
    rw [hg]; push_cast; ring
  · rw [F_weak_not_cyclic _ _ h, if_neg h]; simp

lemma comps_le (D : Digraph (Fin n)) : (comps D univ).card ≤ n := by
  have := comps_card_le D (univ : Finset (Fin n))
  simpa using this

theorem valN_eq {i k : ℕ} (hk : 1 ≤ k) : DCol.valN H i k = ∑ χ : Fin n → Fin k,
    if CyclicOn (Dl (DCol.circ H) χ) (↑(univ : Finset (Fin n)) : Set (Fin n)) ∧
      (comps (Dl (DCol.circ H) χ) univ).card = i then 1 else 0 := by
  unfold DCol.valN
  have hz : ∀ q p, (DCol.inst H true k q p).Z = ∑ χ : Fin n → Fin k,
      (cntAll (Dl (DCol.circ H) χ) false univ q : ℚ) * (Gam (Dl (DCol.circ H) χ) p : ℚ) :=
    fun q p => Z_true H hk
  have hq : ∀ p : ℕ, ∑ q ∈ DCol.nodes (n := n), lagAt (DCol.nodes (n := n)) q (-1) *
      (DCol.inst H true k q p).Z = ∑ χ : Fin n → Fin k,
        (if CyclicOn (Dl (DCol.circ H) χ) (↑(univ : Finset (Fin n)) : Set (Fin n)) then
          (-1 : ℚ) ^ (comps (Dl (DCol.circ H) χ) univ).card else 0) *
          (p : ℚ) ^ (comps (Dl (DCol.circ H) χ) univ).card := by
    intro p
    simp_rw [hz, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun χ _ => ?_
    rw [← gam_F, ← lag_val, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => by ring
  simp_rw [hq]
  rw [show DCol.nodes (n := n) = Finset.Icc 1 (n + 1) from rfl,
    interp1 _ _ _ n i (fun χ _ => comps_le _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun χ _ => ?_
  by_cases h1 : (comps (Dl (DCol.circ H) χ) univ).card = i
  · by_cases h2 : CyclicOn (Dl (DCol.circ H) χ) (↑(univ : Finset (Fin n)) : Set (Fin n))
    · rw [if_pos h1, if_pos h2, if_pos ⟨h2, h1⟩, h1, ← pow_add, ← two_mul, pow_mul]; norm_num
    · rw [if_pos h1, if_neg h2, if_neg (fun h => h2 h.1)]; simp
  · rw [if_neg h1, if_neg (fun h => h1 h.2)]; simp

lemma nu_eval (P : Polynomial ℚ) (hP : P.natDegree ≤ n) (i : ℕ) (hi : i ≤ n) :
    ∑ k ∈ DCol.nodes (n := n), nu n i k * P.eval (k : ℚ) = P.coeff i := by
  rw [Finset.sum_congr rfl fun k _ => by
    rw [Polynomial.eval_eq_sum_range' (p := P) (n := n + 1) (by omega)]]
  unfold DCol.nodes
  rw [interp1 _ _ _ n i (fun x hx => by simpa [Nat.lt_succ_iff] using hx)]
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; simp at h; omega

lemma coeff_desc (m i : ℕ) (hm : m ≤ i) :
    (descPochhammer ℚ m).coeff i = if m = i then 1 else 0 := by
  by_cases h : m = i
  · subst h
    rw [if_pos rfl]
    have := monic_descPochhammer ℚ m
    rwa [Polynomial.Monic, Polynomial.leadingCoeff, descPochhammer_natDegree] at this
  · rw [if_neg h]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [descPochhammer_natDegree]; omega)

theorem partIII {i : ℕ} (_hi1 : 1 ≤ i) (hin : i ≤ n) :
    (DCol.strongPart H i : ℚ) = ∑ k ∈ DCol.nodes (n := n), nu n i k * DCol.valN H i k := by
  have hv : ∀ k ∈ DCol.nodes (n := n), DCol.valN H i k = ∑ P : Part n,
      (k.descFactorial P.parts.card : ℚ) *
        (if CyclicOn (Dl (DCol.circ H) P.part) (↑(univ : Finset (Fin n)) : Set (Fin n)) ∧
          (comps (Dl (DCol.circ H) P.part) univ).card = i then 1 else 0) := by
    intro k hk
    rw [valN_eq H (Finset.mem_Icc.1 hk).1, ← sum_colourings k (fun P =>
      if CyclicOn (Dl (DCol.circ H) P.part) (↑(univ : Finset (Fin n)) : Set (Fin n)) ∧
        (comps (Dl (DCol.circ H) P.part) univ).card = i then 1 else 0)]
    refine Finset.sum_congr rfl fun χ _ => ?_
    rw [dl_ofLab]
  rw [Finset.sum_congr rfl fun k hk => by rw [hv k hk]]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hP : ∀ P : Part n, ∑ k ∈ DCol.nodes (n := n), nu n i k *
      ((k.descFactorial P.parts.card : ℚ) *
        (if CyclicOn (Dl (DCol.circ H) P.part) (↑(univ : Finset (Fin n)) : Set (Fin n)) ∧
          (comps (Dl (DCol.circ H) P.part) univ).card = i then 1 else 0)) =
      if P.parts.card = i ∧ ∀ p ∈ P.parts, StrongOn (DCol.circ H) (↑p : Set (Fin n)) then 1
        else 0 := by
    intro P
    by_cases hc : CyclicOn (Dl (DCol.circ H) P.part) (↑(univ : Finset (Fin n)) : Set (Fin n)) ∧
        (comps (Dl (DCol.circ H) P.part) univ).card = i
    · have hle : P.parts.card ≤ i := hc.2 ▸ parts_le_comps _ P
      simp_rw [if_pos hc, mul_one]
      have e : ∀ k : ℕ, (k.descFactorial P.parts.card : ℚ) =
          (descPochhammer ℚ P.parts.card).eval (k : ℚ) := fun k =>
        (descPochhammer_eval_eq_descFactorial ℚ k _).symm
      simp_rw [e]
      rw [nu_eval _ (by rw [descPochhammer_natDegree]; exact hle.trans hin) i hin,
        coeff_desc _ _ hle]
      refine if_congr ⟨fun h => ⟨h, (strong_blocks_iff _ P).1 ⟨hc.1, hc.2.trans h.symm⟩⟩,
        fun h => h.1⟩ rfl rfl
    · simp_rw [if_neg hc, mul_zero, Finset.sum_const_zero]
      refine (if_neg fun h => hc ?_).symm
      have := (strong_blocks_iff _ P).2 h.2
      exact ⟨this.1, this.2.trans h.1⟩
  rw [Finset.sum_congr rfl fun P _ => hP P]
  unfold DCol.strongPart
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun P _ => ?_
  exact if_congr Iff.rfl Nat.cast_one rfl

end partIII

/-! ### (iv) The instances -/

section bounds

variable {n : ℕ} (H : DiMultigraph n)

lemma ratBits_oc {N : ℕ} (s : Finset (Fin N)) (g : (Fin N → Fin N → Bool) → ℚ)
    (hg : ∀ lt, g lt = 0 ∨ g lt = 1) (a : s → ℤ) : ratBits ((ocOfLt s g).f a) ≤ 3 := by
  show ratBits (g _) ≤ 3
  rcases hg (ltOn s a) with h | h <;> rw [h] <;> decide

lemma further_facts (weak : Bool) (k q p : ℕ) {c : OrderConstraint (DCol.inst H weak k q p).n0 ℚ}
    (hc : c ∈ (DCol.inst H weak k q p).further) :
    c.scope.card ≤ 6 ∧ ∀ a, ratBits (c.f a) ≤ 3 := by
  unfold DCol.inst at hc
  obtain ⟨e, -, he⟩ := List.mem_map.1 hc
  cases weak
  · simp only [Bool.false_eq_true, ite_false] at he
    subst he
    exact ⟨(Finset.card_le_four).trans (by norm_num),
      ratBits_oc _ _ fun lt => by split_ifs <;> simp⟩
  · simp only [ite_true] at he
    subst he
    exact ⟨Finset.card_le_six, ratBits_oc _ _ fun lt => by split_ifs <;> simp⟩

lemma r_eq (weak : Bool) (k q p : ℕ) :
    (DCol.inst H weak k q p).r = (arcList (DCol.circ H)).length := by
  unfold OrderInst.r
  exact List.length_map _

lemma arcList_nodup {N : ℕ} (D : Digraph (Fin N)) [DecidableRel D.Adj] : (arcList D).Nodup :=
  List.Nodup.filter _ (List.Nodup.product (List.nodup_finRange N) (List.nodup_finRange N))

lemma arcs_le_m : (arcList (DCol.circ H)).length ≤ DCol.m H := by
  classical
  rw [← List.toFinset_card_of_nodup (arcList_nodup _)]
  refine (Finset.card_le_card fun x hx => ?_).trans (List.toFinset_card_le _)
  rw [List.mem_toFinset, mem_arcList] at hx
  rw [List.mem_toFinset]
  exact (circ_adj H _ _).1 hx

lemma arcs_le_sq : (arcList (DCol.circ H)).length ≤ n ^ 2 := by
  unfold arcList
  refine (List.length_filter_le _ _).trans ?_
  rw [show ((List.finRange n).product (List.finRange n)).length = n * n by
    show (List.finRange n ×ˢ List.finRange n).length = n * n
    rw [List.length_product]; simp]
  rw [sq]

theorem inst_facts (hn : 1 ≤ n) (weak : Bool) {k q p : ℕ} (hk : k ∈ DCol.nodes (n := n))
    (hq : q ∈ DCol.nodes (n := n)) (hp : p ∈ DCol.nodes (n := n)) :
    (DCol.inst H weak k q p).InClass 6 2 ∧
      (DCol.inst H weak k q p).encLen ≤ (DCol.inst H weak k q p).n0 ^ (8 + 20) ∧
      (DCol.inst H weak k q p).n0 = 3 * n ∧ (DCol.inst H weak k q p).m0 = 0 ∧
      (DCol.inst H weak k q p).r ≤ min (DCol.m H) (n ^ 2) := by
  simp only [DCol.nodes, Finset.mem_Icc] at hk hq hp
  have hhi : ∀ x, (DCol.inst H weak k q p).hi x ≤ n + 1 := by
    intro (x : Fin (3 * n)); rw [hi_eq]; unfold pw; split_ifs <;> omega
  have hlo : ∀ x, (DCol.inst H weak k q p).lo x ≤ 1 := by
    intro (x : Fin (3 * n)); rw [lo_eq]; split_ifs <;> omega
  have hN : n + 2 ≤ 3 * n := by omega
  refine ⟨⟨fun x => ?_, fun c hc => (further_facts H weak k q p hc).1⟩, ?_, rfl, rfl, ?_⟩
  · rw [n0_eq]
    have := hhi x
    nlinarith
  · rw [n0_eq]
    set N := 3 * n with hNdef
    unfold OrderInst.encLen
    have hm0 : (DCol.inst H weak k q p).m0 = 0 := rfl
    rw [hm0, zero_mul, add_zero]
    have h1 : ∑ x, (Nat.size ((DCol.inst H weak k q p).lo x) +
        Nat.size ((DCol.inst H weak k q p).hi x)) ≤ N * N := by
      refine (Finset.sum_le_card_nsmul _ _ N fun x _ => ?_).trans
        (by rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul]; exact le_rfl)
      have := (ConnTools.size_le_self _).trans (hlo x)
      have := (ConnTools.size_le_self _).trans (hhi x)
      omega
    have h2 : ((DCol.inst H weak k q p).further.map
        fun (c : OrderConstraint (DCol.inst H weak k q p).n0 ℚ) => c.scope.card *
        (Nat.size (DCol.inst H weak k q p).n0 + 1) +
        ∑ a ∈ Fintype.piFinset (fun x : ↥c.scope => Finset.Icc ((DCol.inst H weak k q p).lo x : ℤ)
          ((DCol.inst H weak k q p).hi x)), ratBits (c.f a)).sum ≤
        (n ^ 2) * (6 * (N + 1) + N ^ 6 * 3) := by
      refine (ConnTools.sum_map_le _ _ (6 * (N + 1) + N ^ 6 * 3) fun c hc => ?_).trans ?_
      · have hf := further_facts H weak k q p hc
        have hs : Nat.size (DCol.inst H weak k q p).n0 ≤ N := ConnTools.size_le_self _
        refine add_le_add (Nat.mul_le_mul hf.1 (by omega)) ?_
        refine (Finset.sum_le_card_nsmul _ _ 3 fun a _ => hf.2 a).trans ?_
        rw [smul_eq_mul]
        refine Nat.mul_le_mul_right _ ?_
        rw [Fintype.card_piFinset]
        refine (Finset.prod_le_pow_card _ _ (n + 2) fun x _ => ?_).trans ?_
        · rw [Int.card_Icc]
          have := hhi x
          omega
        · rw [Finset.card_univ, Fintype.card_coe]
          calc (n + 2) ^ c.scope.card ≤ N ^ c.scope.card := Nat.pow_le_pow_left hN _
            _ ≤ N ^ 6 := Nat.pow_le_pow_right (by omega) hf.1
      · have h3 : (DCol.inst H weak k q p).further.length ≤ n ^ 2 := by
          have := r_eq H weak k q p
          unfold OrderInst.r at this
          rw [this]; exact arcs_le_sq H
        exact Nat.mul_le_mul_right _ h3
    refine ConnTools.absorb (by omega) ?_
    have hN1 : 1 ≤ N := by omega
    have hn2 : n ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have e1 : N ≤ N ^ 8 := by
      calc N = N ^ 1 := (pow_one N).symm
        _ ≤ N ^ 8 := Nat.pow_le_pow_right hN1 (by omega)
    have e2 : N * N ≤ N ^ 8 := by
      rw [← sq]; exact Nat.pow_le_pow_right hN1 (by omega)
    have e3 : n ^ 2 * (6 * (N + 1) + N ^ 6 * 3) ≤ 18 * N ^ 8 := by
      have : 6 * (N + 1) ≤ 12 * N ^ 6 := by
        have : N ≤ N ^ 6 := by
          calc N = N ^ 1 := (pow_one N).symm
            _ ≤ N ^ 6 := Nat.pow_le_pow_right hN1 (by omega)
        omega
      calc n ^ 2 * (6 * (N + 1) + N ^ 6 * 3) ≤ N ^ 2 * (15 * N ^ 6) :=
            Nat.mul_le_mul hn2 (by omega)
        _ = 15 * N ^ 8 := by ring
        _ ≤ 18 * N ^ 8 := by omega
    have : (DCol.inst H weak k q p).n0 = N := rfl
    refine le_trans (add_le_add (add_le_add (le_of_eq this) h1) h2) ?_
    omega
  · rw [r_eq]
    exact le_min (arcs_le_m H) (arcs_le_sq H)

end bounds

/-- **cor:directed-colourings**, reduction. -/
theorem corDirectedColouringsR : CorDirectedColouringsR := by
  refine ⟨8 + 20, fun n H hn => ⟨⟨partI_interp H, fun k hk => AH_eval H k⟩,
    fun hl => partII H hn hl, fun i hi1 hin => partIII H hi1 hin,
    fun weak k q p hk hq hp => inst_facts H hn weak hk hq hp⟩⟩

end PaperII.Batch4.Proofs.DColProof

#print axioms PaperII.Batch4.Proofs.DColProof.corDirectedColouringsR
