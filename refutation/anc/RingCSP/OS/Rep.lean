module

public import RingCSP.OS.Abs

@[expose] public section

namespace RingCSP.OS

open RingCSPSpecOaiSparsify

theorem Rep_mem (G : CNF) (C : FCl) : C ∈ rep G ↔ ∃ C' ∈ G, C'.toFinset = C := by
  unfold rep
  simp only [List.mem_toFinset, List.mem_map]

theorem Rep_mem_of (G : CNF) {C : Clause} (hC : C ∈ G) : C.toFinset ∈ rep G :=
  (Rep_mem G _).2 ⟨C, hC, rfl⟩

theorem sat_rep (a : ℕ → Bool) (G : CNF) : Sat a G ↔ SatF a (rep G) := by
  constructor
  · intro h D hD
    obtain ⟨C, hC, rfl⟩ := (Rep_mem G D).1 hD
    obtain ⟨l, hl, hs⟩ := h C hC
    exact ⟨l, List.mem_toFinset.2 hl, hs⟩
  · intro h C hC
    obtain ⟨l, hl, hs⟩ := h _ (Rep_mem_of G hC)
    exact ⟨l, List.mem_toFinset.1 hl, hs⟩

theorem onVars_rep (n : ℕ) (G : CNF) : OnVars n G ↔ ∀ C ∈ rep G, ∀ l ∈ C, l.1 < n := by
  constructor
  · intro h D hD l hl
    obtain ⟨C, hC, rfl⟩ := (Rep_mem G D).1 hD
    exact h C hC l (List.mem_toFinset.1 hl)
  · intro h C hC l hl
    exact h _ (Rep_mem_of G hC) l (List.mem_toFinset.2 hl)

theorem isK_rep (k : ℕ) (G : CNF) (hG : ∀ C ∈ G, C.Nodup) :
    IsK k G ↔ ∀ C ∈ rep G, C.card ≤ k := by
  constructor
  · intro h D hD
    obtain ⟨C, hC, rfl⟩ := (Rep_mem G D).1 hD
    rw [List.toFinset_card_of_nodup (hG C hC)]
    exact h C hC
  · intro h C hC
    have := h _ (Rep_mem_of G hC)
    rw [List.toFinset_card_of_nodup (hG C hC)] at this
    exact this

theorem card_rep (G : CNF) (hG : NormalL G) : (rep G).card = G.length := by
  unfold rep
  rw [List.toFinset_card_of_nodup hG.2.1, List.length_map]

theorem occ_rep (G : CNF) (hG : NormalL G) (v : ℕ) :
    occ G v = ((rep G).filter fun C => ∃ l ∈ C, l.1 = v).card := by
  have hN : ((G.filter fun C => C.any fun l => l.1 == v).map List.toFinset).Nodup :=
    (hG.2.1.sublist ((List.filter_sublist).map _))
  have h1 : occ G v = ((G.filter fun C => C.any fun l => l.1 == v).map List.toFinset).length := by
    unfold occ
    rw [List.length_map]
  have h2 : (rep G).filter (fun C => ∃ l ∈ C, l.1 = v) =
      ((G.filter fun C => C.any fun l => l.1 == v).map List.toFinset).toFinset := by
    ext D
    simp only [Finset.mem_filter, List.mem_toFinset, List.mem_map, List.mem_filter,
      Rep_mem, List.any_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨⟨C, hC, rfl⟩, l, hl, hv⟩
      exact ⟨C, ⟨hC, l, List.mem_toFinset.1 hl, hv⟩, rfl⟩
    · rintro ⟨C, ⟨hC, l, hl, hv⟩, rfl⟩
      exact ⟨⟨C, hC, rfl⟩, l, List.mem_toFinset.2 hl, hv⟩
  rw [h1, ← List.toFinset_card_of_nodup hN, ← h2]

theorem good_rep {n k : ℕ} {G : CNF} (hG : NormalL G) (hn : OnVars n G) (hk : IsK k G) :
    Good n k (rep G) := by
  refine ⟨hG.2.2.1, hG.2.2.2, (onVars_rep n G).1 hn, ?_⟩
  exact (isK_rep k G hG.1).1 hk

end RingCSP.OS
