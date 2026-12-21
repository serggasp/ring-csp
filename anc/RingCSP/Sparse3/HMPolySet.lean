module

public import RingCSP.Sparse3.HLDefs
public import RingCSP.Sparse2.LPolyT

@[expose] public section

namespace RingCSP.Sparse3

open Groundwork

open Groundwork.PolyT

/-! ### Helpers -/

private theorem HMPolySet_len_le_of_mem' {α : Type} [Enc α] {a : α} {l : List α} (h : a ∈ l) :
    len a + 2 ≤ len l := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    rw [len_cons]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := ih h; omega

private theorem HMPolySet_len_orderedInsert (x : ℕ) (a : List ℕ) :
    len (a.orderedInsert (· ≤ ·) x) = len a + len x + 2 := by
  rw [len_list, len_list, ((List.perm_orderedInsert (· ≤ ·) x a).map _).sum_eq]
  simp only [List.map_cons, List.sum_cons]
  omega

private theorem HMPolySet_len_lins (x : ℕ) (a : List ℕ) : len (lins x a) ≤ len a + len x + 2 := by
  unfold lins
  split
  · omega
  · rw [HMPolySet_len_orderedInsert]

private theorem HMPolySet_len_lunion (a b : List ℕ) : len (lunion a b) ≤ len a + len b := by
  induction b generalizing a with
  | nil => simp [lunion, len_nil]
  | cons x b ih =>
    unfold lunion at ih ⊢
    rw [List.foldl_cons, len_cons]
    have h1 := ih (lins x a)
    have h2 := HMPolySet_len_lins x a
    omega

private theorem HMPolySet_len_hins (e : List ℕ) (h : List (List ℕ)) :
    len (hins e h) ≤ len h + len e + 2 := by
  unfold hins
  split
  · omega
  · have := len_append h [e]
    rw [len_cons, len_nil] at this
    omega

private theorem HMPolySet_len_hunion (a b : List (List ℕ)) : len (hunion a b) ≤ len a + len b := by
  induction b generalizing a with
  | nil => simp [hunion, len_nil]
  | cons x b ih =>
    unfold hunion at ih ⊢
    rw [List.foldl_cons, len_cons]
    have h1 := ih (hins x a)
    have h2 := HMPolySet_len_hins x a
    omega

private theorem HMPolySet_len_fst {α β : Type} [Enc α] [Enc β] (x : α × β) : len x.1 ≤ len x := by
  rw [len_pair]; omega

private theorem HMPolySet_len_snd {α β : Type} [Enc α] [Enc β] (x : α × β) : len x.2 ≤ len x := by
  rw [len_pair]; omega

/-! ### Sets -/

theorem HMPolySet_lins : PolyT fun p : ℕ × List ℕ => lins p.1 p.2 := by
  have h : PolyT fun p : ℕ × List ℕ => if p.2.contains p.1 = true then p.2 else
      (p.2.takeWhile fun b => !decide (p.1 ≤ b)) ++ p.1 :: p.2.dropWhile fun b => !decide (p.1 ≤ b) := by
    fun_prop
  refine h.congr fun p => ?_
  unfold lins
  rw [List.orderedInsert_eq_take_drop]
  simp only [_root_.decide_not]

@[fun_prop] theorem HMPolySet_lins' {α : Type} [Enc α] {f : α → ℕ} {g : α → List ℕ}
    (hf : PolyT f) (hg : PolyT g) : PolyT fun x => lins (f x) (g x) :=
  HMPolySet_lins.comp (prodMk hf hg)

theorem HMPolySet_lunion : PolyT fun p : List ℕ × List ℕ => lunion p.1 p.2 := by
  unfold lunion
  exact foldl_add (l := fun p : List ℕ × List ℕ => p.2) (a := fun p => p.1)
    (g := fun _ acc x => lins x acc) (by fun_prop) (by fun_prop) (by fun_prop)
    ⟨fun n => n + 2, PB.id'.add (PB.const 2), fun x c e he => by
      dsimp only
      have h1 := HMPolySet_len_lins e c
      have h2 := len_le_of_mem he
      have h3 := HMPolySet_len_snd x
      omega⟩

@[fun_prop] theorem HMPolySet_lunion' {α : Type} [Enc α] {f g : α → List ℕ}
    (hf : PolyT f) (hg : PolyT g) : PolyT fun x => lunion (f x) (g x) :=
  HMPolySet_lunion.comp (prodMk hf hg)

theorem HMPolySet_canonL : PolyT canonL := by
  unfold canonL; fun_prop

theorem HMPolySet_ldiff : PolyT fun p : List ℕ × List ℕ => ldiff p.1 p.2 := by
  unfold ldiff; fun_prop

@[fun_prop] theorem HMPolySet_ldiff' {α : Type} [Enc α] {f g : α → List ℕ}
    (hf : PolyT f) (hg : PolyT g) : PolyT fun x => ldiff (f x) (g x) :=
  HMPolySet_ldiff.comp (prodMk hf hg)

theorem HMPolySet_lsub : PolyT fun p : List ℕ × List ℕ => lsub p.1 p.2 := by
  unfold lsub; fun_prop

@[fun_prop] theorem HMPolySet_lsub' {α : Type} [Enc α] {f g : α → List ℕ}
    (hf : PolyT f) (hg : PolyT g) : PolyT fun x => lsub (f x) (g x) :=
  HMPolySet_lsub.comp (prodMk hf hg)

private theorem HMPolySet_foldl_range (m : List Unit) (j : ℕ) :
    m.foldl (fun (acc : List ℕ) _ => acc ++ [acc.length]) (List.range j) = List.range (j + m.length) := by
  induction m generalizing j with
  | nil => simp
  | cons u m ih =>
    rw [List.foldl_cons, List.length_range, ← List.range_succ, ih, List.length_cons]
    congr 1; omega

theorem HMPolySet_rangeP : PolyT fun p : List Unit × ℕ => rangeP p.1 p.2 := by
  have hu : Unary fun p : List Unit × ℕ => (p.1.take p.2).length :=
    Unary.of_length (by fun_prop)
  refine (range hu).congr fun p => ?_
  have := HMPolySet_foldl_range (p.1.take p.2) 0
  simp only [List.range_zero, zero_add] at this
  exact this.symm

theorem HMPolySet_powP : PolyT fun p : List Unit × ℕ × ℕ => powP p.1 p.2.1 p.2.2 := by
  unfold powP
  exact foldl_add (l := fun p : List Unit × ℕ × ℕ => p.1.take p.2.2) (a := fun _ => 1)
    (g := fun p (a : ℕ) _ => a * p.2.1) (by fun_prop) (const 1) (by fun_prop)
    ⟨fun n => n, PB.id', fun x c e _ => by
      dsimp only
      have h1 := len_mul_le c x.2.1
      have h2 := HMPolySet_len_snd x
      have h3 := HMPolySet_len_fst x.2
      omega⟩

/-! ### Hypergraphs -/

theorem HMPolySet_hins : PolyT fun p : List ℕ × List (List ℕ) => hins p.1 p.2 := by
  unfold hins; fun_prop

@[fun_prop] theorem HMPolySet_hins' {α : Type} [Enc α] {f : α → List ℕ} {g : α → List (List ℕ)}
    (hf : PolyT f) (hg : PolyT g) : PolyT fun x => hins (f x) (g x) :=
  HMPolySet_hins.comp (prodMk hf hg)

theorem HMPolySet_hunion : PolyT fun p : List (List ℕ) × List (List ℕ) => hunion p.1 p.2 := by
  unfold hunion
  exact foldl_add (l := fun p : List (List ℕ) × List (List ℕ) => p.2) (a := fun p => p.1)
    (g := fun _ acc e => hins e acc) (by fun_prop) (by fun_prop) (by fun_prop)
    ⟨fun n => n + 2, PB.id'.add (PB.const 2), fun x c e he => by
      dsimp only
      have h1 := HMPolySet_len_hins e c
      have h2 := len_le_of_mem he
      have h3 := HMPolySet_len_snd x
      omega⟩

@[fun_prop] theorem HMPolySet_hunion' {α : Type} [Enc α] {f g : α → List (List ℕ)}
    (hf : PolyT f) (hg : PolyT g) : PolyT fun x => hunion (f x) (g x) :=
  HMPolySet_hunion.comp (prodMk hf hg)

theorem HMPolySet_hdedup : PolyT hdedup := by
  unfold hdedup; fun_prop

@[fun_prop] theorem HMPolySet_hdedup' {α : Type} [Enc α] {f : α → List (List ℕ)}
    (hf : PolyT f) : PolyT fun x => hdedup (f x) :=
  HMPolySet_hdedup.comp hf

theorem HMPolySet_hmin : PolyT hmin := by
  unfold hmin; fun_prop

theorem HMPolySet_hlink : PolyT fun p : List ℕ × List (List ℕ) => hlink p.1 p.2 := by
  unfold hlink; fun_prop

theorem HMPolySet_hslink : PolyT fun p : List ℕ × List (List ℕ) × ℕ => hslink p.1 p.2.1 p.2.2 := by
  unfold hslink; fun_prop

theorem HMPolySet_hbig : PolyT hbig := by
  unfold hbig; fun_prop

theorem HMPolySet_hcsetCard : PolyT fun p : ℕ × List (List ℕ) => hcsetCard p.1 p.2 := by
  unfold hcsetCard; fun_prop

theorem HMPolySet_vertsL : PolyT vertsL := by
  unfold vertsL
  exact foldl_add (l := fun h : List (List ℕ) => h) (a := fun _ => [])
    (g := fun _ acc e => lunion acc e) id' (const []) (by fun_prop)
    ⟨fun n => n, PB.id', fun x c e he => by
      dsimp only
      have h1 := HMPolySet_len_lunion c e
      have h2 := len_le_of_mem he
      omega⟩

theorem HMPolySet_degL : PolyT fun p : ℕ × List (List ℕ) => degL p.1 p.2 := by
  unfold degL; fun_prop

theorem HMPolySet_subOfIdx : PolyT fun p : List ℕ × ℕ => subOfIdx p.1 p.2 := by
  unfold subOfIdx
  have h : PolyT fun p : List ℕ × ℕ =>
      p.1.foldl (fun (acc : List ℕ × ℕ) v =>
        (if acc.2 % 2 = 1 then acc.1 ++ [v] else acc.1, acc.2 / 2)) ([], p.2) :=
    foldl_add (l := fun p : List ℕ × ℕ => p.1) (a := fun p => ([], p.2))
      (g := fun _ (acc : List ℕ × ℕ) v => (if acc.2 % 2 = 1 then acc.1 ++ [v] else acc.1, acc.2 / 2))
      (by fun_prop) (by fun_prop) (by fun_prop)
      ⟨fun n => n + 4, PB.id'.add (PB.const 4), fun x c e he => by
        dsimp only
        have h2 := len_le_of_mem he
        have h3 := HMPolySet_len_fst x
        have h4 : len (c.2 / 2) ≤ len c.2 := len_nat_mono (Nat.div_le_self _ _)
        rw [len_pair, len_pair c.1 c.2]
        split
        · have := len_append c.1 [e]
          rw [len_cons, len_nil] at this
          omega
        · omega⟩
  exact (fst h).congr fun _ => rfl

theorem HMPolySet_candOfR : PolyT candOfR := by
  unfold candOfR; fun_prop

end RingCSP.Sparse3
