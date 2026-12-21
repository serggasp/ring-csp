module

public import RingCSP.HSM.Defs
public import RingCSP.HS.Index

@[expose] public section

namespace RingCSP.HSM

open RingCSPSpecHamSparse RingCSPSpecUniform Groundwork

variable {G : ZDigraph}

theorem B02_digs_snoc (B k t : ℕ) : digs B (k + 1) t = digs B k t ++ [t / B ^ k % B] := by
  simp [digs, List.range_succ]

theorem B02_digs_length (B k t : ℕ) : (digs B k t).length = k := by
  simp [digs]

theorem B02_digs_lt (B : ℕ) (hB : 0 < B) (k t : ℕ) : ∀ x ∈ digs B k t, x < B := by
  intro x hx
  unfold digs at hx
  obtain ⟨p, _, rfl⟩ := List.mem_map.1 hx
  exact Nat.mod_lt _ hB

theorem B02_ofDigits_digs (B k t : ℕ) : Nat.ofDigits B (digs B k t) = t % B ^ k := by
  induction k with
  | zero => simp [digs, Nat.mod_one]
  | succ k ih =>
    rw [B02_digs_snoc, Nat.ofDigits_append, ih, B02_digs_length, Nat.ofDigits_singleton,
      Nat.mod_pow_succ]

theorem B02_digs_ofDigits (B : ℕ) (hB : 1 < B) (k : ℕ) {L : List ℕ} (hlen : L.length = k)
    (hL : ∀ x ∈ L, x < B) : digs B k (Nat.ofDigits B L) = L := by
  have hlt : Nat.ofDigits B L < B ^ k := by
    rw [← hlen]
    exact Nat.ofDigits_lt_base_pow_length hB hL
  refine Nat.ofDigits_inj_of_len_eq hB ((B02_digs_length _ _ _).trans hlen.symm)
    (B02_digs_lt B (by omega) k _) hL ?_
  rw [B02_ofDigits_digs, Nat.mod_eq_of_lt hlt]

theorem B02_incr_iff : ∀ l : List ℕ, incrB l = true ↔ l.Pairwise (· < ·)
  | [] => by simp [incrB]
  | [_] => by simp [incrB]
  | a :: b :: t => by
    have ih := B02_incr_iff (b :: t)
    simp only [incrB, List.tail_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true,
      decide_eq_true_eq] at ih ⊢
    constructor
    · rintro ⟨h1, h2⟩
      have h3 := ih.1 h2
      refine List.pairwise_cons.2 ⟨?_, h3⟩
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact h1
      · exact lt_trans h1 ((List.pairwise_cons.1 h3).1 x hx)
    · intro h
      obtain ⟨h4, h5⟩ := List.pairwise_cons.1 h
      exact ⟨h4 b List.mem_cons_self, ih.2 h5⟩

theorem decZ_sound (hG : G.WellFormed) (h2 : 2 ≤ G.n) {r : ℕ} (hrm : r ≤ G.m) {i : ℕ}
    {Zl : List ℕ} (h : decZ (hsI G r) i = some Zl) :
    G.IsZ r Zl.toFinset ∧ G.encZ r Zl.toFinset = i ∧ Zl.Pairwise (· < ·) := by
  have hB := Nat.mul_le_mul h2 h2
  have hB1 : 1 < G.n * G.n := lt_of_lt_of_le (by norm_num) hB
  have hm := ZDigraph.m_le hG
  have e : hRc (hsI G r) = r := Nat.min_eq_left hrm
  unfold decZ at h
  rw [e] at h
  dsimp only [hsI] at h
  set ds := digs (G.n * G.n) r i with hds
  set Zl' := ds.takeWhile (fun d => d != G.n * G.n - 1) with hZl'
  split_ifs at h with hc
  have hZeq : Zl' = Zl := Option.some.inj h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨hrest, hincr⟩, hlt⟩, hlen⟩, hiB⟩ := hc
  have hlds : ds.length = r := by rw [hds, B02_digs_length]
  have hofd : Nat.ofDigits (G.n * G.n) ds = i := by
    rw [hds, B02_ofDigits_digs, Nat.mod_eq_of_lt hiB]
  have hsplit : Zl' ++ ds.dropWhile (fun d => d != G.n * G.n - 1) = ds :=
    List.takeWhile_append_dropWhile
  have hlen' : Zl'.length + (ds.dropWhile (fun d => d != G.n * G.n - 1)).length = r := by
    have := congrArg List.length hsplit
    rw [List.length_append, hlds] at this
    exact this
  have hrep : ds.dropWhile (fun d => d != G.n * G.n - 1) =
      List.replicate (r - Zl'.length) (G.n * G.n - 1) := by
    rw [List.eq_replicate_iff]
    refine ⟨by omega, fun b hb => hrest b hb⟩
  have hdsEq : ds = Zl' ++ List.replicate (r - Zl'.length) (G.n * G.n - 1) := by
    rw [← hrep]
    exact hsplit.symm
  have hofd' : Nat.ofDigits (G.n * G.n) (Zl' ++ List.replicate (r - Zl'.length) (G.n * G.n - 1))
      = i := by
    rw [← hdsEq]
    exact hofd
  have hpw : Zl.Pairwise (· < ·) := by
    rw [← hZeq]
    exact (B02_incr_iff Zl').1 hincr
  have hlenZ : Zl.length < r := by
    rw [← hZeq]
    exact hlen
  have hsubZ : ∀ j ∈ Zl, j < G.m := by
    intro j hj
    rw [← hZeq] at hj
    exact of_decide_eq_true (hlt j hj)
  have hofdZ : Nat.ofDigits (G.n * G.n) (Zl ++ List.replicate (r - Zl.length) (G.n * G.n - 1))
      = i := by
    rw [← hZeq]
    exact hofd'
  have hnd : Zl.Nodup := by
    apply hpw.imp
    intro a b hab
    exact ne_of_lt hab
  have hcard : Zl.toFinset.card = Zl.length := List.toFinset_card_of_nodup hnd
  have hF : G.IsZ r Zl.toFinset :=
    ⟨by rw [hcard]; exact hlenZ, fun j hj => hsubZ j (List.mem_toFinset.1 hj)⟩
  have hsort : Zl.toFinset.sort (· ≤ ·) = Zl := by
    have hperm : (Zl.toFinset.sort (· ≤ ·)).Perm Zl :=
      (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) hnd).2
        (fun a => by simp [Finset.mem_sort])
    have hle : Zl.Pairwise (· ≤ ·) := by
      apply hpw.imp
      intro a b hab
      exact le_of_lt hab
    exact List.Perm.eq_of_pairwise' (Finset.pairwise_sort _ _) hle hperm
  refine ⟨hF, ?_, hpw⟩
  rw [ZDigraph.A08_encZ_eq, hsort, hcard]
  exact hofdZ

theorem decZ_complete (hG : G.WellFormed) (h2 : 2 ≤ G.n) {r : ℕ} (hrm : r ≤ G.m)
    {Z : Finset ℕ} (hZ : G.IsZ r Z) :
    decZ (hsI G r) (G.encZ r Z) = some (Z.sort (· ≤ ·)) := by
  have hB := Nat.mul_le_mul h2 h2
  have hB1 : 1 < G.n * G.n := lt_of_lt_of_le (by norm_num) hB
  have hm := ZDigraph.m_le hG
  have e : hRc (hsI G r) = r := Nat.min_eq_left hrm
  have hlenZ : Z.card < r := hZ.1
  have hLlen : (Z.sort (· ≤ ·) ++ List.replicate (r - Z.card) (G.n * G.n - 1)).length = r := by
    simp only [List.length_append, Finset.length_sort, List.length_replicate]
    omega
  have hdig : digs (G.n * G.n) r (G.encZ r Z) =
      Z.sort (· ≤ ·) ++ List.replicate (r - Z.card) (G.n * G.n - 1) := by
    rw [ZDigraph.A08_encZ_eq]
    exact B02_digs_ofDigits _ hB1 r hLlen (ZDigraph.A08_dig G hG h2 hZ)
  have hpos : ∀ a ∈ Z.sort (· ≤ ·), (a != G.n * G.n - 1) = true := by
    intro a ha
    have h1 := hZ.2 a ((Finset.mem_sort (· ≤ ·)).1 ha)
    simp only [bne_iff_ne, ne_eq]
    omega
  have hTW : (Z.sort (· ≤ ·) ++ List.replicate (r - Z.card) (G.n * G.n - 1)).takeWhile
      (fun d => d != G.n * G.n - 1) = Z.sort (· ≤ ·) := by
    rw [List.takeWhile_append_of_pos hpos, List.takeWhile_replicate]
    simp
  have hDW : (Z.sort (· ≤ ·) ++ List.replicate (r - Z.card) (G.n * G.n - 1)).dropWhile
      (fun d => d != G.n * G.n - 1) = List.replicate (r - Z.card) (G.n * G.n - 1) := by
    rw [List.dropWhile_append_of_pos hpos, List.dropWhile_replicate]
    simp
  have hsl : (Z.sort (· ≤ ·)).Pairwise (· < ·) :=
    ((Finset.pairwise_sort Z (· ≤ ·)).sortedLE.sortedLT_of_nodup
      (Finset.sort_nodup Z (· ≤ ·))).pairwise
  dsimp only [decZ]
  rw [e]
  dsimp only [hsI]
  simp only [hdig, hTW, hDW]
  split_ifs with hc
  · rfl
  · exfalso
    apply hc
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq]
    refine ⟨⟨⟨⟨fun x hx => List.eq_of_mem_replicate hx, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · exact (B02_incr_iff _).2 hsl
    · intro x hx
      exact decide_eq_true (hZ.2 x ((Finset.mem_sort (· ≤ ·)).1 hx))
    · rw [Finset.length_sort]
      exact hlenZ
    · exact decide_eq_true (ZDigraph.encZ_lt hG h2 hZ)

end RingCSP.HSM
