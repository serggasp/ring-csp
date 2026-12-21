module

public import RingCSP.Cont.PDefs

@[expose] public section

namespace RingCSP.Cont.Pack

variable {K M α : Type} [Field K] [AddCommGroup M] [Module K M]

open Classical in
/-- The step of `greedy`. -/
private noncomputable def gStep (K : Type) {M α : Type} [Field K] [AddCommGroup M] [Module K M]
    (V : α → M) (kept : List α) (x : α) : List α :=
  if V x ∈ Submodule.span K {v | ∃ y ∈ kept, V y = v} then kept else kept ++ [x]

private theorem greedy_eq (V : α → M) (C : List α) : greedy K V C = C.foldl (gStep K V) [] := rfl

private theorem fold_eq (V : α → M) (C acc : List α) :
    ∃ t, t.Sublist C ∧ C.foldl (gStep K V) acc = acc ++ t := by
  induction C generalizing acc with
  | nil => exact ⟨[], List.Sublist.slnil, by simp⟩
  | cons x C ih =>
    simp only [List.foldl_cons]
    obtain ⟨t, ht, he⟩ := ih (gStep K V acc x)
    unfold gStep at he ⊢
    split_ifs at he ⊢ with h
    · exact ⟨t, ht.cons x, he⟩
    · exact ⟨x :: t, ht.cons_cons x, by simpa using he⟩

omit [AddCommGroup M] in
private theorem span_set_eq (V : α → M) (l : List α) :
    {v | ∃ y ∈ l, V y = v} = Set.range (fun i : Fin l.length => V (l.get i)) := by
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_range, List.get_eq_getElem]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
    exact ⟨⟨i, hi⟩, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨_, List.getElem_mem _, rfl⟩

private theorem li_snoc (V : α → M) (l : List α) (x : α)
    (hl : LinearIndependent K (fun i : Fin l.length => V (l.get i)))
    (hx : V x ∉ Submodule.span K (Set.range (fun i : Fin l.length => V (l.get i)))) :
    LinearIndependent K (fun i : Fin (l ++ [x]).length => V ((l ++ [x]).get i)) := by
  have hlen : l.length + 1 = (l ++ [x]).length := by simp
  rw [← linearIndependent_equiv (finCongr hlen)]
  have : ((fun i : Fin (l ++ [x]).length => V ((l ++ [x]).get i)) ∘ finCongr hlen) =
      Fin.snoc (fun i : Fin l.length => V (l.get i)) (V x) := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [finCongr_apply]
    · simp [finCongr_apply, List.getElem_append_left]
  rw [this]
  exact hl.finSnoc hx

private theorem fold_li (V : α → M) (C acc : List α)
    (h : LinearIndependent K (fun i : Fin acc.length => V (acc.get i))) :
    LinearIndependent K (fun i : Fin (C.foldl (gStep K V) acc).length =>
      V ((C.foldl (gStep K V) acc).get i)) := by
  induction C generalizing acc with
  | nil => simpa using h
  | cons x C ih =>
    simp only [List.foldl_cons]
    apply ih
    by_cases hx : V x ∈ Submodule.span K {v | ∃ y ∈ acc, V y = v}
    · have hs : gStep K V acc x = acc := by unfold gStep; simp [hx]
      rw [hs]; exact h
    · have hs : gStep K V acc x = acc ++ [x] := by unfold gStep; simp [hx]
      rw [hs]
      rw [span_set_eq] at hx
      exact li_snoc V acc x h hx

theorem greedy_sublist (V : α → M) (C : List α) : (greedy K V C).Sublist C := by
  obtain ⟨t, ht, he⟩ := fold_eq (K := K) V C []
  rw [greedy_eq, he]
  simpa using ht

theorem greedy_linearIndependent (V : α → M) (C : List α) :
    LinearIndependent K (fun i : Fin (greedy K V C).length => V ((greedy K V C).get i)) := by
  rw [greedy_eq]
  exact fold_li V C [] (by
    have : IsEmpty (Fin ([] : List α).length) := inferInstanceAs (IsEmpty (Fin 0))
    exact linearIndependent_empty_type)

theorem greedy_length_le (V : α → M) (C : List α) (S : Submodule K M) [FiniteDimensional K S]
    (hS : ∀ x ∈ C, V x ∈ S) : (greedy K V C).length ≤ Module.finrank K S := by
  have hmem : ∀ i : Fin (greedy K V C).length, V ((greedy K V C).get i) ∈ S := fun i =>
    hS _ ((greedy_sublist V C).subset (List.get_mem _ _))
  have hli : LinearIndependent K
      (fun i : Fin (greedy K V C).length => (⟨V ((greedy K V C).get i), hmem i⟩ : S)) :=
    LinearIndependent.of_comp S.subtype (greedy_linearIndependent V C)
  simpa using hli.fintype_card_le_finrank

theorem greedy_first (V : α → M) (f : M →ₗ[K] K) (l₁ l₂ : List α) (x : α)
    (h₁ : ∀ y ∈ l₁, f (V y) = 0) (hx : f (V x) ≠ 0) : x ∈ greedy K V (l₁ ++ x :: l₂) := by
  obtain ⟨t₁, ht₁, he₁⟩ := fold_eq (K := K) V l₁ []
  simp only [List.nil_append] at he₁
  have hns : V x ∉ Submodule.span K {v | ∃ y ∈ t₁, V y = v} := by
    intro hin
    have hle : Submodule.span K {v | ∃ y ∈ t₁, V y = v} ≤ LinearMap.ker f := by
      rw [Submodule.span_le]
      rintro v ⟨y, hy, rfl⟩
      exact h₁ y (ht₁.subset hy)
    exact hx (hle hin)
  have hstep : gStep K V t₁ x = t₁ ++ [x] := by
    unfold gStep; simp [hns]
  obtain ⟨t, -, he⟩ := fold_eq (K := K) V l₂ (t₁ ++ [x])
  rw [greedy_eq, List.foldl_append, List.foldl_cons, he₁, hstep, he]
  simp

end RingCSP.Cont.Pack
