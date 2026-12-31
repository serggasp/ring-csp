/-
Links of batch 5.

* `thmTandonWidthFullImpliesT`: `ThmTandonWidthFull M → ThmTandonWidthT M` for every time model
  (projection onto the first conjunct).
* `not_forall_lemVertexEncodingIIIFullImpliesT`: the link `LemVertexEncodingIIIFullImpliesT M` is
  *not* provable for an abstract `TimeModel`: in the vacuous model `emptyModel` (`Within P F T` iff
  `F = ∅`) the full (iii) holds (its hypotheses force the domain of descriptions to be empty) but the
  table form fails (its family is nonempty). So that link needs closure laws of a concrete machine
  model, as its docstring says.
-/
import PaperII.Spec.Batch5

namespace PaperII.Batch5.LinksTandon

open PaperII PaperII.Batch2 PaperII.VEWide PaperII.Batch5

theorem thmTandonWidthFullImpliesT : PaperII.Batch5.ThmTandonWidthFullImpliesT :=
  fun _ h B C c hB hC K' => (h B C c hB hC K').1

/-- The vacuous time model: a problem is computable on `F` only if `F` is empty. -/
def emptyModel : TimeModel where
  Within _ F _ := F = ∅
  mono _ F F' _ _ hF _ h := by subst h; exact Set.subset_empty_iff.1 hF

/-- A small datum of (iii): one Boolean variable, one graph with one vertex, nothing else. -/
def tinyData : WVEData 1 where
  nX := 1
  na := 0
  adom := Fin.elim0
  wide := []
  clauses := []
  nv := fun _ => 1
  G := fun _ => ⊥
  dec := fun _ _ _ => isFalse id
  var := fun _ _ => 0
  nV := 0
  xV := Fin.elim0
  θ := true
  F := []
  κ := Fin.elim0

lemma tinyData_encLen : tinyData.encLen = 7 := by decide

lemma tinyData_mem : (⟨1, tinyData, 0, 0, fun _ => 0⟩ : wveProblem.Inp) ∈ wveFamily 1 2 := by
  refine ⟨⟨le_rfl, fun x => Or.inl ⟨0, ⟨0, Nat.one_pos⟩,
    Fin.ext (by have := x.isLt; change x.val < 1 at this; change 0 = x.val; omega)⟩, fun v => v.elim0,
    fun _ _ _ _ _ y => y.elim0, fun y => y.elim0, fun v => v.elim0, ?_⟩, ?_⟩
  · rw [tinyData_encLen]
    have hS : tinyData.S = 2 := by decide
    have hL : tinyData.L = 0 := by simp [WVEData.L, tinyData]
    rw [hS, hL]; norm_num
  · simp [tinyData]

theorem emptyModel_lemVertexEncodingIIIFull : LemVertexEncodingIIIFull emptyModel := by
  intro C c _ K'
  refine ⟨1, one_pos, fun D _ hskel _ => ?_⟩
  have hdom : D.dom = ∅ := hskel
  have hfam : D.family C = ∅ := by
    ext e; simp only [Set.mem_empty_iff_false, iff_false]
    intro he; have := he.1; rw [hdom] at this; exact this
  exact ⟨hfam, hfam⟩

theorem not_emptyModel_lemVertexEncodingIIIT : ¬ LemVertexEncodingIIIT emptyModel := by
  intro h
  obtain ⟨⟨K, _, hK⟩, _⟩ := h 1 2 le_rfl
  have hK' : wveFamily 1 2 = ∅ := hK
  have := tinyData_mem
  rw [hK'] at this
  exact this

theorem not_forall_lemVertexEncodingIIIFullImpliesT :
    ¬ ∀ M : TimeModel, LemVertexEncodingIIIFullImpliesT M := fun h =>
  not_emptyModel_lemVertexEncodingIIIT (h emptyModel emptyModel_lemVertexEncodingIIIFull)

end PaperII.Batch5.LinksTandon

#print axioms PaperII.Batch5.LinksTandon.thmTandonWidthFullImpliesT
#print axioms PaperII.Batch5.LinksTandon.not_forall_lemVertexEncodingIIIFullImpliesT
