module

public import RingCSP.RA.RADefs

@[expose] public section

namespace RingCSP.RA

open RingCSP.Front

theorem kOf_pos (G : RCNF) : 1 ≤ kOf G := by
  unfold kOf
  induction G with
  | nil => simp
  | cons cl G ih =>
    rw [List.foldr_cons]
    exact le_trans ih (le_max_right _ _)

theorem le_kOf (G : RCNF) : ∀ cl ∈ G, cl.length ≤ kOf G := by
  unfold kOf
  induction G with
  | nil => intro cl hcl; simp at hcl
  | cons d G ih =>
    intro cl hcl
    rw [List.foldr_cons]
    rcases List.mem_cons.mp hcl with h | h
    · rw [h]; exact le_max_left _ _
    · exact le_trans (ih cl h) (le_max_right _ _)

theorem kOf_le (G : RCNF) (k : ℕ) (hk : 1 ≤ k) (h : ∀ cl ∈ G, cl.length ≤ k) : kOf G ≤ k := by
  unfold kOf
  induction G with
  | nil => simpa using hk
  | cons cl G ih =>
    rw [List.foldr_cons]
    apply max_le
    · exact h cl (by simp)
    · exact ih (fun d hd => h d (List.mem_cons_of_mem _ hd))

end RingCSP.RA
