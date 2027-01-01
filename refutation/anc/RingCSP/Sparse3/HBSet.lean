module

public import RingCSP.Sparse3.HLDefs

@[expose] public section

namespace RingCSP.Sparse3

theorem HBSet_oi_pw (x : ℕ) : ∀ (l : List ℕ), l.Pairwise (· < ·) → x ∉ l →
    (l.orderedInsert (· ≤ ·) x).Pairwise (· < ·)
  | [], _, _ => by simp
  | b :: l, hl, hx => by
    rw [List.pairwise_cons] at hl
    have hxb : x ≠ b := fun h => hx (by simp [h])
    have hxl : x ∉ l := fun h => hx (by simp [h])
    rw [List.orderedInsert_cons]
    split_ifs with hle
    · rw [List.pairwise_cons]
      refine ⟨fun y hy => ?_, List.pairwise_cons.mpr hl⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact lt_of_le_of_ne hle hxb
      · exact lt_of_le_of_lt hle (hl.1 y hy)
    · rw [List.pairwise_cons]
      refine ⟨fun y hy => ?_, HBSet_oi_pw x l hl.2 hxl⟩
      have hy' : y = x ∨ y ∈ l := by simpa using hy
      rcases hy' with rfl | hy
      · exact lt_of_not_ge hle
      · exact hl.1 y hy

theorem HBSet_oi_mem (x : ℕ) (l : List ℕ) (y : ℕ) :
    y ∈ l.orderedInsert (· ≤ ·) x ↔ y ∈ insert x l.toFinset := by
  simp

theorem HBSet_rangeP_aux (p : List Unit) : ∀ (k : ℕ) (acc : List ℕ), acc = List.range k →
    p.foldl (fun acc _ => acc ++ [acc.length]) acc = List.range (k + p.length) := by
  induction p with
  | nil => intro k acc h; simpa using h
  | cons u p ih =>
    intro k acc h
    have h' : acc ++ [acc.length] = List.range (k + 1) := by
      rw [h, List.range_succ]
      simp
    have := ih (k + 1) _ h'
    rw [List.foldl_cons, this]
    congr 1
    simp
    omega

theorem HBSet_powP_aux (b : ℕ) : ∀ (p : List Unit) (a : ℕ),
    p.foldl (fun a _ => a * b) a = a * b ^ p.length := by
  intro p
  induction p with
  | nil => intro a; simp
  | cons u p ih =>
    intro a
    rw [List.foldl_cons, ih]
    simp [pow_succ]
    ring

theorem HBSet_lins (x : ℕ) (a : List ℕ) (ha : a.Pairwise (· < ·)) :
    (lins x a).Pairwise (· < ·) ∧ (lins x a).toFinset = insert x a.toFinset := by
  unfold lins
  split_ifs with hc
  · have hx : x ∈ a := by simpa using hc
    refine ⟨ha, ?_⟩
    rw [Finset.insert_eq_of_mem (List.mem_toFinset.mpr hx)]
  · have hx : x ∉ a := by simpa using hc
    refine ⟨HBSet_oi_pw x a ha hx, ?_⟩
    ext y
    rw [List.mem_toFinset, HBSet_oi_mem]

theorem HBSet_lunion (a b : List ℕ) (ha : a.Pairwise (· < ·)) :
    (lunion a b).Pairwise (· < ·) ∧ (lunion a b).toFinset = a.toFinset ∪ b.toFinset := by
  unfold lunion
  induction b generalizing a with
  | nil => simp [ha]
  | cons x b ih =>
    simp only [List.foldl_cons]
    obtain ⟨h1, h2⟩ := HBSet_lins x a ha
    obtain ⟨ih1, ih2⟩ := ih (lins x a) h1
    refine ⟨ih1, ?_⟩
    rw [ih2, h2]
    ext y
    simp only [Finset.mem_union, Finset.mem_insert, List.mem_toFinset, List.mem_cons]
    tauto

theorem HBSet_canonL (e : List ℕ) : (canonL e).Pairwise (· < ·) ∧ (canonL e).toFinset = e.toFinset := by
  unfold canonL
  obtain ⟨h1, h2⟩ := HBSet_lunion [] e (List.Pairwise.nil)
  exact ⟨h1, by rw [h2]; simp⟩

theorem HBSet_ldiff (a b : List ℕ) (ha : a.Pairwise (· < ·)) :
    (ldiff a b).Pairwise (· < ·) ∧ (ldiff a b).toFinset = a.toFinset \ b.toFinset := by
  unfold ldiff
  refine ⟨ha.filter _, ?_⟩
  ext y
  simp

theorem HBSet_lsub (a b : List ℕ) : lsub a b = true ↔ a.toFinset ⊆ b.toFinset := by
  unfold lsub
  simp [List.all_eq_true, Finset.subset_iff]

theorem HBSet_ext (a b : List ℕ) (ha : a.Pairwise (· < ·)) (hb : b.Pairwise (· < ·)) :
    a = b ↔ a.toFinset = b.toFinset := by
  constructor
  · rintro rfl; rfl
  · intro h
    have hn1 : a.Nodup := ha.imp ne_of_lt
    have hn2 : b.Nodup := hb.imp ne_of_lt
    have hp := List.perm_of_nodup_nodup_toFinset_eq hn1 hn2 h
    exact List.Perm.eq_of_pairwise' (ha.imp le_of_lt) (hb.imp le_of_lt) hp

theorem HBSet_rangeP (pad : List Unit) (n : ℕ) (h : n ≤ pad.length) : rangeP pad n = List.range n := by
  unfold rangeP
  rw [HBSet_rangeP_aux (pad.take n) 0 [] (by simp)]
  simp [List.length_take]
  congr 1
  omega

theorem HBSet_powP (pad : List Unit) (b e : ℕ) (h : e ≤ pad.length) : powP pad b e = b ^ e := by
  unfold powP
  rw [HBSet_powP_aux b (pad.take e) 1]
  simp [List.length_take]
  rw [min_eq_left h]

theorem HBSet_vertsL_aux (h : List (List ℕ)) : ∀ (acc : List ℕ), acc.Pairwise (· < ·) →
    (h.foldl lunion acc).Pairwise (· < ·) ∧
      ∀ v, v ∈ h.foldl lunion acc ↔ v ∈ acc ∨ ∃ e ∈ h, v ∈ e := by
  induction h with
  | nil => intro acc hacc; exact ⟨hacc, fun v => by simp⟩
  | cons e h ih =>
    intro acc hacc
    obtain ⟨h1, h2⟩ := HBSet_lunion acc e hacc
    obtain ⟨ih1, ih2⟩ := ih (lunion acc e) h1
    refine ⟨ih1, fun v => ?_⟩
    have hm : v ∈ lunion acc e ↔ v ∈ acc ∨ v ∈ e := by
      have := Finset.ext_iff.mp h2 v
      simpa using this
    rw [List.foldl_cons, ih2 v, hm]
    simp only [List.mem_cons, exists_eq_or_imp]
    tauto

theorem HBSet_vertsL (h : List (List ℕ)) :
    (vertsL h).Pairwise (· < ·) ∧ ∀ v, v ∈ vertsL h ↔ ∃ e ∈ h, v ∈ e := by
  unfold vertsL
  obtain ⟨h1, h2⟩ := HBSet_vertsL_aux h [] List.Pairwise.nil
  exact ⟨h1, fun v => by rw [h2 v]; simp⟩

theorem HBSet_degL (v : ℕ) (h : List (List ℕ)) : degL v h = (h.filter fun e => decide (v ∈ e)).length := by
  unfold degL
  congr 1

end RingCSP.Sparse3
