module

public import RingCSP.SpaceLogW4.W4Defs

@[expose] public section

namespace RingCSP.SpaceLogW4

open RingCSPSpec RingCSPSpecSpace RingCSPSpecSpace2 RingCSPSpecSpaceLogW RingCSPSpecSpaceLogW2 RingCSPSpecSpaceLogW4
  RingCSPSpecWRate

variable {n s : ℕ}

theorem mem_allBools (L : ℕ) (l : List Bool) : l ∈ allBools L ↔ l.length = L := by
  induction L generalizing l with
  | zero => simp [allBools]
  | succ L ih =>
    cases l with
    | nil => simp [allBools]
    | cons b l =>
      simp only [allBools, List.mem_flatMap, List.mem_cons,
        List.cons.injEq, List.length_cons, List.not_mem_nil, or_false]
      constructor
      · rintro ⟨a, ha, h⟩
        have ha' := (ih a).1 ha
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all
      · intro h
        exact ⟨l, (ih l).2 (by omega), by cases b <;> simp⟩

theorem PMCount_zip (φ : Fin n → Bool) (sc : List (Fin n)) :
    ∀ α : List Bool, α.length = sc.length →
      ((∃ vb ∈ sc.zip α, φ vb.1 = !vb.2) ↔ sc.map φ ≠ α) := by
  induction sc with
  | nil =>
    intro α h
    cases α with
    | nil => simp
    | cons _ _ => simp at h
  | cons x xs ih =>
    intro α h
    cases α with
    | nil => simp at h
    | cons b bs =>
      have h' : bs.length = xs.length := by simpa using h
      have key := ih bs h'
      clear ih
      simp only [List.zip_cons_cons, List.map_cons, ne_eq, List.cons.injEq, List.mem_cons,
        exists_eq_or_imp]
      rw [key]
      cases hφ : φ x <;> cases b <;> simp

theorem PMCount_block' {n s : ℕ} (ψ : Fin (n + s) → Bool) (sc : List (Fin n)) (α : List Bool)
    (j : Fin s) (b : Bool) :
    (∃ l ∈ pmBlock sc α j b, ψ l.1 = l.2) ↔
      ((∃ vb ∈ sc.zip α, ψ (Fin.castAdd s vb.1) = !vb.2) ∨ ψ (Fin.natAdd n j) = b) := by
  unfold pmBlock
  constructor
  · rintro ⟨l, hl, hψ⟩
    rcases List.mem_append.1 hl with hl | hl
    · obtain ⟨vb, hvb, rfl⟩ := List.mem_map.1 hl
      exact Or.inl ⟨vb, hvb, hψ⟩
    · rw [List.mem_singleton] at hl
      subst hl
      exact Or.inr hψ
  · rintro (⟨vb, hvb, hψ⟩ | hψ)
    · exact ⟨(Fin.castAdd s vb.1, !vb.2), List.mem_append_left _ (List.mem_map.2 ⟨vb, hvb, rfl⟩), hψ⟩
    · exact ⟨(Fin.natAdd n j, b), List.mem_append_right _ (List.mem_singleton.2 rfl), hψ⟩

theorem PMCount_block {n s : ℕ} (ψ : Fin (n + s) → Bool) (sc : List (Fin n)) (α : List Bool)
    (j : Fin s) (b : Bool) (hα : α.length = sc.length) :
    (∃ l ∈ pmBlock sc α j b, ψ l.1 = l.2) ↔
      (sc.map (fun k => ψ (Fin.castAdd s k)) ≠ α ∨ ψ (Fin.natAdd n j) = b) := by
  have hz : (∃ vb ∈ sc.zip α, ψ (Fin.castAdd s vb.1) = !vb.2) ↔
      sc.map (fun k => ψ (Fin.castAdd s k)) ≠ α :=
    PMCount_zip (fun k => ψ (Fin.castAdd s k)) sc α hα
  rw [PMCount_block', hz]

theorem PMCount_mem {n s : ℕ} (H : Clauses n) (sc : Fin s → List (Fin n))
    (tab : Fin s → List Bool → Bool) (ψ : Fin (n + s) → Bool) :
    (∀ cl ∈ pmClauses H sc tab, ∃ l ∈ cl, ψ l.1 = l.2) ↔
      (∀ cl ∈ H, ∃ l ∈ cl, ψ (Fin.castAdd s l.1) = l.2) ∧
        ∀ j, ψ (Fin.natAdd n j) = softSat sc tab (fun k => ψ (Fin.castAdd s k)) j := by
  constructor
  · intro h
    refine ⟨fun cl hcl => ?_, fun j => ?_⟩
    · have hc : cl.map (fun l => (Fin.castAdd s l.1, l.2)) ∈ pmClauses H sc tab := by
        unfold pmClauses
        exact List.mem_append_left _ (List.mem_map.2 ⟨cl, hcl, rfl⟩)
      obtain ⟨l, hl, hψ⟩ := h _ hc
      obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
      exact ⟨l', hl', hψ⟩
    · have hα : (sc j).map (fun k => ψ (Fin.castAdd s k)) ∈ allBools (sc j).length :=
        (mem_allBools _ _).2 (by simp)
      have hc : pmBlock (sc j) ((sc j).map (fun k => ψ (Fin.castAdd s k))) j
          (tab j ((sc j).map (fun k => ψ (Fin.castAdd s k)))) ∈ pmClauses H sc tab := by
        unfold pmClauses
        apply List.mem_append_right
        exact List.mem_flatMap.2 ⟨j, List.mem_finRange j, List.mem_map.2 ⟨_, hα, rfl⟩⟩
      have hb := (PMCount_block ψ (sc j) _ j _ (by simp)).1 (h _ hc)
      exact hb.resolve_left (fun h' => h' rfl)
  · rintro ⟨hH, hsoft⟩ cl hcl
    unfold pmClauses at hcl
    rcases List.mem_append.1 hcl with hcl | hcl
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hcl
      obtain ⟨l, hl, hψ⟩ := hH c hc
      exact ⟨(Fin.castAdd s l.1, l.2), List.mem_map.2 ⟨l, hl, rfl⟩, hψ⟩
    · obtain ⟨j, _, hj⟩ := List.mem_flatMap.1 hcl
      obtain ⟨α, hα, rfl⟩ := List.mem_map.1 hj
      have hlen : α.length = (sc j).length := (mem_allBools _ _).1 hα
      rw [PMCount_block ψ (sc j) α j (tab j α) hlen]
      by_cases hm : (sc j).map (fun k => ψ (Fin.castAdd s k)) = α
      · exact Or.inr ((hsoft j).trans (congrArg (tab j) hm))
      · exact Or.inl hm

theorem PMCount_wsum {n s W : ℕ} (sc : Fin s → List (Fin n))
    (tab : Fin s → List Bool → Bool) (wt : Fin s → Fin (W + 1)) (ψ : Fin (n + s) → Bool)
    (hsoft : ∀ j, ψ (Fin.natAdd n j) = softSat sc tab (fun k => ψ (Fin.castAdd s k)) j) :
    (∑ i, if ψ i then ((pmWt wt i : Fin (W + 1)) : ℕ) else 0) =
      softW sc tab wt (fun k => ψ (Fin.castAdd s k)) := by
  rw [Fin.sum_univ_add]
  simp only [pmWt, Fin.append_left, Fin.append_right, Fin.val_zero, ite_self,
    Finset.sum_const_zero, zero_add]
  unfold softW
  exact Finset.sum_congr rfl fun j _ => by rw [hsoft j]

theorem pm_width (k : ℕ) (H : Clauses n) (sc : Fin s → List (Fin n))
    (tab : Fin s → List Bool → Bool) (hH : ∀ cl ∈ H, cl.length ≤ k)
    (hsc : ∀ j, (sc j).length ≤ k) : ∀ cl ∈ pmClauses H sc tab, cl.length ≤ k + 1 := by
  intro cl hcl
  unfold pmClauses at hcl
  rcases List.mem_append.1 hcl with h | h
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 h
    simp only [List.length_map]
    exact le_trans (hH c hc) (Nat.le_succ k)
  · obtain ⟨j, _, hj⟩ := List.mem_flatMap.1 h
    obtain ⟨α, hα, rfl⟩ := List.mem_map.1 hj
    have hlen : α.length = (sc j).length := (mem_allBools _ _).1 hα
    have hsj := hsc j
    simp only [pmBlock, List.length_append, List.length_map, List.length_zip,
      List.length_singleton]
    omega

theorem pm_count {W : ℕ} (H : Clauses n) (sc : Fin s → List (Fin n))
    (tab : Fin s → List Bool → Bool) (wt : Fin s → Fin (W + 1)) (a : ℕ) :
    moCount (pmClauses H sc tab) (pmWt (n := n) wt) a = pmCount H sc tab wt a := by
  classical
  unfold moCount pmCount
  refine Finset.card_nbij' (fun ψ k => ψ (Fin.castAdd s k))
    (fun φ => Fin.append φ (fun t => softSat sc tab φ t)) ?_ ?_ ?_ ?_
  · intro ψ hψ
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hψ ⊢
    obtain ⟨hS, hw⟩ := hψ
    obtain ⟨hH, hsoft⟩ := (PMCount_mem H sc tab ψ).1 hS
    refine ⟨hH, ?_⟩
    rw [← PMCount_wsum sc tab wt ψ hsoft]
    exact hw
  · intro φ hφ
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hφ ⊢
    obtain ⟨hH, hw⟩ := hφ
    have hr : (fun k => Fin.append φ (fun t => softSat sc tab φ t) (Fin.castAdd s k)) = φ :=
      funext fun k => Fin.append_left _ _ _
    have hsoft : ∀ j, Fin.append φ (fun t => softSat sc tab φ t) (Fin.natAdd n j) =
        softSat sc tab (fun k => Fin.append φ (fun t => softSat sc tab φ t) (Fin.castAdd s k)) j := by
      intro j
      rw [hr, Fin.append_right]
    refine ⟨(PMCount_mem H sc tab _).2 ⟨fun cl hcl => ?_, hsoft⟩, ?_⟩
    · simpa [Fin.append_left] using hH cl hcl
    · rw [PMCount_wsum sc tab wt _ hsoft, hr]
      exact hw
  · intro ψ hψ
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hψ
    obtain ⟨hS, _⟩ := hψ
    obtain ⟨_, hsoft⟩ := (PMCount_mem H sc tab ψ).1 hS
    dsimp only
    funext i
    induction i using Fin.addCases with
    | left k => simp [Fin.append_left]
    | right t =>
      rw [Fin.append_right]
      exact (hsoft t).symm
  · intro φ _
    dsimp only
    funext k
    exact Fin.append_left _ _ _

end RingCSP.SpaceLogW4
