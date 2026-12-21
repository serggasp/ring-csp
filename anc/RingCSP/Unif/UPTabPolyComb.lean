module

public import RingCSP.Unif.UPDefs
public import RingCSP.Unif.UPTabDefs
public import ToTuring.Lib.Nat2
public import ToTuring.Lib.List2
public import ToTuring.Lib.List3
public import ToTuring.Lib.Unary
public import ToTuring.Lib.Int

@[expose] public section

namespace RingCSP.Unif

open RingCSP.Rcsp RingCSP.Rcsp.Pc Groundwork Groundwork.PolyT

variable {β : Type} [Enc β]

private theorem UPTabPolyComb_prodN {l : β → List ℕ} (hl : PolyT l) : PolyT fun x => (l x).prod := by
  obtain ⟨b, hb, hfb⟩ := len_bound_mem (f := fun _ (e : ℕ) => e) (by fun_prop) hl
  have h : PolyT fun x => (l x).foldr (fun e c => e * c) 1 :=
    foldr_add (g := fun _ e c => e * c) hl (by fun_prop) (by fun_prop)
      ⟨b, hb, fun x c e he => (len_mul_le e c).trans (by have := hfb x e he; omega)⟩
  exact h.congr fun x => by rw [List.prod_eq_foldr]

private theorem UPTabPolyComb_len_tdw (q : ℕ → Bool) (c : List ℕ) (e : ℕ) :
    len (c.takeWhile q ++ e :: c.dropWhile q) = len c + len e + 2 := by
  have h1 := len_append (c.takeWhile q) (e :: c.dropWhile q)
  have h2 := len_append (c.takeWhile q) (c.dropWhile q)
  rw [List.takeWhile_append_dropWhile] at h2
  have h3 := len_cons e (c.dropWhile q)
  omega

private theorem UPTabPolyComb_len_erase {γ : Type} [Enc γ] [BEq γ] (c : List γ) (e : γ) :
    len (c.erase e) ≤ len c := by
  induction c with
  | nil => simp
  | cons b c ih =>
    rw [List.erase_cons]
    split
    · rw [len_cons]; omega
    · rw [len_cons, len_cons]; omega

private theorem UPTabPolyComb_erase {γ : Type} [Enc γ] [DecidableEq γ] [EqT γ] [BEq γ] [LawfulBEq γ]
    {l : β → List γ} {a : β → γ} (hl : PolyT l) (ha : PolyT a) :
    PolyT fun x => (l x).erase (a x) := by
  have h : PolyT fun x => (l x).take ((l x).idxOf (a x)) ++ (l x).drop ((l x).idxOf (a x) + 1) := by
    fun_prop
  refine h.congr fun x => ?_
  generalize l x = c
  induction c with
  | nil => simp
  | cons b c ih =>
    by_cases hb : b = a x
    · subst hb; simp
    · have : (b == a x) = false := by simpa using hb
      simp [List.idxOf_cons, this, ih]

private theorem UPTabPolyComb_descF {n m : β → ℕ} (hn : PolyT n) (hm : Unary m) :
    PolyT fun x => (n x).descFactorial (m x) := by
  have h : PolyT fun x => ((List.range (m x)).map fun i => n x - i).prod :=
    UPTabPolyComb_prodN (PolyT.map (f := fun x i => n x - i) (by fun_prop) (PolyT.range hm))
  refine h.congr fun x => ?_
  generalize m x = k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.prod_append, ih, Nat.descFactorial_succ]
    simp [mul_comm]

/-- **P10h.** -/
@[fun_prop] theorem polyT_msort {l : β → List ℕ} (hl : PolyT l) : PolyT fun x => msort (l x) := by
  obtain ⟨b, hb, hfb⟩ := len_bound_mem (f := fun _ (e : ℕ) => e) (by fun_prop) hl
  have hg : PolyT fun p : β × ℕ × List ℕ =>
      p.2.2.takeWhile (fun c => decide ¬(c ≤ p.2.1)) ++ p.2.1 :: p.2.2.dropWhile (fun c => decide ¬(c ≤ p.2.1)) := by
    fun_prop
  have h : PolyT fun x => (l x).foldr (fun e c => List.orderedInsert (fun a b : ℕ => b ≤ a) e c) [] := by
    refine foldr_add (g := fun _ e c => List.orderedInsert (fun a b : ℕ => b ≤ a) e c) hl (by fun_prop)
      (hg.congr fun p => by rw [List.orderedInsert_eq_take_drop]) ⟨fun n => b n + 2, hb.add (PB.const 2), fun x c e he => ?_⟩
    rw [List.orderedInsert_eq_take_drop, UPTabPolyComb_len_tdw]
    have := hfb x e he
    show _ ≤ _ + (b (len x) + 2)
    omega
  refine h.congr fun x => ?_
  unfold msort
  induction l x with
  | nil => simp
  | cons e r ih => rw [List.foldr_cons, ih, List.insertionSort_cons]

/-- **P10h.** -/
@[fun_prop] theorem polyT_erase {l : β → List ℕ} {a : β → ℕ} (hl : PolyT l) (ha : PolyT a) :
    PolyT fun x => (l x).erase (a x) := by
  exact UPTabPolyComb_erase hl ha

/-- **P10h.** -/
@[fun_prop] theorem polyT_diff {l m : β → List ℕ} (hl : PolyT l) (hm : PolyT m) :
    PolyT fun x => (l x).diff (m x) := by
  have h : PolyT fun x => (m x).foldl (fun c e => c.erase e) (l x) :=
    foldl_add (g := fun _ c e => c.erase e) hm hl
      (UPTabPolyComb_erase (l := fun p : β × List ℕ × ℕ => p.2.1) (by fun_prop) (by fun_prop))
      ⟨fun _ => 0, PB.const 0, fun x c e _ => by have := UPTabPolyComb_len_erase c e; omega⟩
  exact h.congr fun x => (List.diff_eq_foldl _ _).symm

/-- **P10h.** -/
@[fun_prop] theorem polyT_eraseP {l : β → List (List ℕ)} {a : β → List ℕ} (hl : PolyT l) (ha : PolyT a) :
    PolyT fun x => (l x).erase (a x) := by
  exact UPTabPolyComb_erase hl ha

/-- **P10h.** -/
theorem polyT_factorial {n : β → ℕ} (hn : Unary n) : PolyT fun x => (n x).factorial := by
  have h : PolyT fun x => (n x).descFactorial (n x) := UPTabPolyComb_descF (Unary.poly hn) hn
  exact h.congr fun x => Nat.descFactorial_self _

/-- **P10h.** -/
@[fun_prop] theorem polyT_zC {μ : β → List ℕ} (hμ : PolyT μ) : PolyT fun x => zC (μ x) := by
  have hc : Unary fun p : β × ℕ => (μ p.1).count p.2 :=
    Unary.of_le (Unary.of_length (w := fun p : β × ℕ => μ p.1) (by fun_prop)) (by fun_prop)
      (fun p => List.count_le_length)
  unfold zC
  refine UPTabPolyComb_prodN (PolyT.map (f := fun x k => k ^ (μ x).count k * ((μ x).count k).factorial) ?_ (by fun_prop))
  exact PolyT.mul (pow_unary (by fun_prop) hc) (polyT_factorial hc)

/-- **P10h.** -/
@[fun_prop] theorem polyT_fallC {σ b : β → List ℕ} (hσ : PolyT σ) (hb : PolyT b) :
    PolyT fun x => fallC (σ x) (b x) := by
  have hc : Unary fun p : β × ℕ => (b p.1).count p.2 :=
    Unary.of_le (Unary.of_length (w := fun p : β × ℕ => b p.1) (by fun_prop)) (by fun_prop)
      (fun p => List.count_le_length)
  unfold fallC
  refine UPTabPolyComb_prodN (PolyT.map (f := fun x k => ((σ x).count k).descFactorial ((b x).count k)) ?_ (by fun_prop))
  exact UPTabPolyComb_descF (by fun_prop) hc

/-- **P10h.** -/
theorem polyT_clog {n : β → ℕ} (hn : Unary n) : PolyT fun x => Nat.clog 2 (n x) := by
  have h : PolyT fun x => Nat.size (n x - 1) := by
    have := Unary.poly hn
    fun_prop
  refine h.congr fun x => ?_
  have key : ∀ y, Nat.clog 2 (n x) ≤ y ↔ Nat.size (n x - 1) ≤ y := fun y => by
    rw [Nat.clog_le_iff_le_pow (by norm_num), Nat.size_le]
    have := Nat.one_le_two_pow (n := y)
    omega
  exact le_antisymm ((key _).1 le_rfl) ((key _).2 le_rfl)

end RingCSP.Unif
