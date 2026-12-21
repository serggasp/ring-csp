module

public import RingCSP.Sparse3.ALit

@[expose] public section

namespace RingCSP.Sparse3

open Finset RingCSPSpecOaiSparsify

/-- The numbers of the literals on the variables `< n` that are false under `a`. -/
def APair_fs (n : ℕ) (a : ℕ → Bool) : Finset ℕ :=
  (range (2 * n)).filter fun m => a (m / 2) ≠ (m % 2 == 1)

theorem APair_mem_iff (n : ℕ) (a : ℕ → Bool) (m : ℕ) :
    m ∈ APair_fs n a ↔ m < 2 * n ∧ ¬ satLit a (natLit m) := by
  unfold APair_fs satLit natLit
  simp [Finset.mem_filter, Finset.mem_range]

theorem APair_b2 (x y : Bool) : ¬ x = y → ¬ x = !y → False := by
  cases x <;> cases y <;> simp_all

theorem APair_b3 (x y : Bool) : x = !y → ¬ x = y := by
  cases x <;> cases y <;> simp_all

theorem APair_b4 (x y : Bool) : ¬ x = y → x = !y := by
  cases x <;> cases y <;> simp_all

theorem APair_fs_neg (n : ℕ) (a : ℕ → Bool) (m : ℕ) (h1 : m ∈ APair_fs n a)
    (h2 : negL m ∈ APair_fs n a) : False := by
  rw [APair_mem_iff] at h1 h2
  obtain ⟨-, h1⟩ := h1
  obtain ⟨-, h2⟩ := h2
  rw [(ALit_negL m).1] at h2
  unfold satLit at h1 h2
  exact APair_b2 _ _ h1 h2

theorem APair_neg (n m : ℕ) (hm : m < 2 * n) (a : ℕ → Bool) :
    satLit a (natLit (negL m)) ↔ m ∈ APair_fs n a := by
  rw [APair_mem_iff, (ALit_negL m).1]
  unfold satLit
  exact ⟨fun hs => ⟨hm, APair_b3 _ _ hs⟩, fun h => APair_b4 _ _ h.2⟩

theorem APair_fs_sub (n : ℕ) (a : ℕ → Bool) : APair_fs n a ⊆ range (2 * n) := by
  unfold APair_fs
  exact Finset.filter_subset _ _

theorem APair_satF (n : ℕ) (F : CNF) (hF : OnVars n F) (a : ℕ → Bool) :
    Sat a F ↔ ∀ e ∈ litHG n F, ¬ e.toFinset ⊆ APair_fs n a := by
  have hlit : ∀ l : Lit, l.1 < n → (litNat l ∈ APair_fs n a ↔ ¬ satLit a l) := by
    intro l hl
    rw [APair_mem_iff, ALit_natLit]
    constructor
    · rintro ⟨-, h⟩
      exact h
    · intro h
      refine ⟨?_, h⟩
      unfold litNat
      split_ifs <;> omega
  have hclause : ∀ C ∈ F,
      ((∃ l ∈ C, satLit a l) ↔ ¬ (C.map litNat).toFinset ⊆ APair_fs n a) := by
    intro C hC
    have hsub : (C.map litNat).toFinset ⊆ APair_fs n a ↔
        ∀ l ∈ C, litNat l ∈ APair_fs n a := by
      constructor
      · intro h l hl
        exact h (List.mem_toFinset.mpr (List.mem_map_of_mem hl))
      · intro h x hx
        obtain ⟨l, hl, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
        exact h l hl
    rw [hsub]
    constructor
    · rintro ⟨l, hl, hs⟩ h
      exact ((hlit l (hF C hC l hl)).mp (h l hl)) hs
    · intro h
      by_contra hne
      apply h
      intro l hl
      exact (hlit l (hF C hC l hl)).mpr (fun hs => hne ⟨l, hl, hs⟩)
  unfold Sat
  constructor
  · intro hS e he
    unfold litHG at he
    rcases List.mem_append.mp he with he | he
    · obtain ⟨C, hC, rfl⟩ := List.mem_map.mp he
      exact (hclause C hC).mp (hS C hC)
    · obtain ⟨v, _, rfl⟩ := List.mem_map.mp he
      intro h
      have h1 : 2 * v ∈ APair_fs n a := h (by simp)
      have hneg : negL (2 * v) = 2 * v + 1 := by
        unfold negL
        split_ifs <;> omega
      have h2 : negL (2 * v) ∈ APair_fs n a := by
        rw [hneg]
        exact h (by simp)
      exact APair_fs_neg n a (2 * v) h1 h2
  · intro h C hC
    exact (hclause C hC).mpr (h (C.map litNat) (by
      unfold litHG
      exact List.mem_append_left _ (List.mem_map_of_mem hC)))

theorem APair_satPair (n : ℕ) (x : List ℕ × List (List ℕ)) (hx1 : ∀ m ∈ x.1, m < 2 * n)
    (hx2 : ∀ E ∈ x.2, ∀ m ∈ E, m < 2 * n)
    (hdisj : ∀ E ∈ x.2, Disjoint E.toFinset x.1.toFinset) (a : ℕ → Bool) :
    Sat a (cnfOfPair x) ↔
      x.1.toFinset ⊆ APair_fs n a ∧ ∀ E ∈ x.2, ¬ E.toFinset ⊆ APair_fs n a \ x.1.toFinset := by
  unfold Sat
  constructor
  · intro hS
    have hU : ∀ m ∈ x.1, m ∈ APair_fs n a := by
      intro m hm
      rw [← APair_neg n m (hx1 m hm) a]
      obtain ⟨l, hl, hs⟩ := hS [natLit (negL m)] (by
        unfold cnfOfPair
        exact List.mem_append_left _ (List.mem_map_of_mem hm))
      rw [List.mem_singleton] at hl
      rw [hl] at hs
      exact hs
    refine ⟨fun m hm => hU m (List.mem_toFinset.mp hm), ?_⟩
    intro E hE hsub
    by_cases hc : complL E = true
    · obtain ⟨m, hm, hnm⟩ : ∃ m ∈ E, negL m ∈ E := by
        simpa [complL, List.any_eq_true] using hc
      have h1 := Finset.mem_sdiff.mp (hsub (List.mem_toFinset.mpr hm))
      have h2 := Finset.mem_sdiff.mp (hsub (List.mem_toFinset.mpr hnm))
      exact APair_fs_neg n a m h1.1 h2.1
    · have hc' : (!complL E) = true := by simpa using hc
      have hmemC : E.map natLit ∈ cnfOfPair x := by
        unfold cnfOfPair
        exact List.mem_append_right _
          (List.mem_map.mpr ⟨E, List.mem_filter.mpr ⟨hE, hc'⟩, rfl⟩)
      obtain ⟨l, hl, hs⟩ := hS _ hmemC
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hl
      have h1 := Finset.mem_sdiff.mp (hsub (List.mem_toFinset.mpr hm))
      exact ((APair_mem_iff n a m).mp h1.1).2 hs
  · rintro ⟨h1, h2⟩ C hC
    unfold cnfOfPair at hC
    rcases List.mem_append.mp hC with hC | hC
    · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hC
      exact ⟨natLit (negL m), List.mem_singleton_self _,
        (APair_neg n m (hx1 m hm) a).mpr (h1 (List.mem_toFinset.mpr hm))⟩
    · obtain ⟨E, hE, rfl⟩ := List.mem_map.mp hC
      obtain ⟨hEx, -⟩ := List.mem_filter.mp hE
      by_contra hne
      apply h2 E hEx
      intro m hm
      have hmE := List.mem_toFinset.mp hm
      refine Finset.mem_sdiff.mpr ⟨(APair_mem_iff n a m).mpr
        ⟨hx2 E hEx m hmE, fun hs => hne ⟨natLit m, List.mem_map_of_mem hmE, hs⟩⟩,
        fun h => Finset.disjoint_left.mp (hdisj E hEx) hm h⟩

end RingCSP.Sparse3
