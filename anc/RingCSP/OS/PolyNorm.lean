module

public import RingCSP.OS.Defs
public import RingCSP.Group3.Decode
public import ToTuring.Poly.Sparsify
public import ToTuring.Lib.List3
public import ToTuring.Lib.Unary
public import ToTuring.Lib.Nat2

@[expose] public section

namespace RingCSP.OS

open RingCSPSpecOaiSparsify RingCSPSpecUniform Groundwork

open Groundwork.PolyT in
theorem PolyNorm_encNat_polyT : PolyT encNat := by
  unfold encNat
  exact append (flatMap (f := fun _ (b : Bool) => [true, b]) (by fun_prop) (bits id'))
    (by fun_prop)

open Groundwork.PolyT in
theorem encNats_polyT : PolyT encNats := by
  unfold encNats
  exact flatMap (f := fun _ (k : ℕ) => encNat k) (PolyNorm_encNat_polyT.comp (by fun_prop))
    (by fun_prop)

theorem PolyNorm_litNat_toNat : ∀ l : Lit, litNat l = 2 * l.1 + l.2.toNat := by
  intro l
  unfold litNat
  cases l.2 <;> simp

open Groundwork.PolyT in
theorem PolyNorm_litNat_polyT : PolyT fun l : Lit => litNat l := by
  have : (fun l : Lit => litNat l) = fun l : Lit => 2 * l.1 + l.2.toNat := by
    funext l; exact PolyNorm_litNat_toNat l
  rw [this]
  fun_prop

open Groundwork.PolyT in
theorem cnfNats_polyT : PolyT fun x : ℕ × CNF => cnfNats x.1 x.2 := by
  unfold cnfNats
  have hn : PolyT fun x : ℕ × CNF => x.1 := by fun_prop
  have hlen : PolyT fun x : ℕ × CNF => x.2.length := by fun_prop
  have hrow : PolyT fun p : (ℕ × CNF) × Clause => p.2.length :: p.2.map litNat :=
    cons' (length (by fun_prop))
      (map (f := fun (_ : (ℕ × CNF) × Clause) (l : Lit) => litNat l)
        (PolyNorm_litNat_polyT.comp (by fun_prop)) (by fun_prop))
  have hrows : PolyT fun x : ℕ × CNF =>
      x.2.map fun C => C.length :: C.map litNat :=
    map (f := fun (x : ℕ × CNF) (C : Clause) => C.length :: C.map litNat) hrow (by fun_prop)
  exact append (cons' hn (cons' hlen (const ([] : List ℕ)))) (flatten hrows)

open Groundwork.PolyT in
theorem PolyNorm_natLit_polyT : PolyT natLit := by
  unfold natLit
  exact prodMk (by fun_prop) (by fun_prop)

open Groundwork.PolyT in
theorem PolyNorm_parseCl_polyT : PolyT parseCl := by
  unfold parseCl
  have hs : PolyT fun r : List ℕ => r.drop 1 := by fun_prop
  have ht : PolyT fun r : List ℕ => (r.drop 1).take (r.headD 0) := by fun_prop
  have hc : PolyT fun r : List ℕ => ((r.drop 1).take (r.headD 0)).map natLit :=
    map (f := fun (_ : List ℕ) (x : ℕ) => natLit x) (PolyNorm_natLit_polyT.comp (by fun_prop)) ht
  have hr : PolyT fun r : List ℕ => (r.drop 1).drop (r.headD 0) := by fun_prop
  exact prodMk hc hr

theorem PolyNorm_natLit_len (x : ℕ) : len (natLit x) ≤ len x + 3 := by
  unfold natLit
  rw [len_pair, len_bool]
  have := len_nat_mono (Nat.div_le_self x 2)
  omega

theorem PolyNorm_map_len (l : List ℕ) : len (l.map natLit) + 2 ≤ 4 * len l := by
  induction l with
  | nil =>
    simp only [List.map_nil, len_nil]
    omega
  | cons a l ih =>
    have h1 := len_cons (natLit a) (l.map natLit)
    have h2 := len_cons a l
    have h3 := PolyNorm_natLit_len a
    rw [List.map_cons]
    omega

theorem PolyNorm_step_len (acc : CNF) (r : List ℕ) :
    len (acc ++ [(parseCl r).1]) + 4 * len (parseCl r).2 ≤ len acc + 4 * len r + 4 := by
  unfold parseCl
  have hA := len_append acc [((r.drop 1).take (r.headD 0)).map natLit]
  rw [len_cons, len_nil] at hA
  have hsplit := len_append ((r.drop 1).take (r.headD 0)) ((r.drop 1).drop (r.headD 0))
  rw [List.take_append_drop] at hsplit
  have hC := PolyNorm_map_len ((r.drop 1).take (r.headD 0))
  cases r with
  | nil =>
    have e1 : (([] : List ℕ).drop 1).take (([] : List ℕ).headD 0) = [] := rfl
    have e2 : (([] : List ℕ).drop 1).drop (([] : List ℕ).headD 0) = [] := rfl
    rw [e1] at hA hsplit hC ⊢
    rw [e2] at hsplit ⊢
    simp only [List.map_nil, len_nil] at hA hsplit hC ⊢
    omega
  | cons h0 s =>
    have e1 : (h0 :: s).drop 1 = s := rfl
    have e2 : (h0 :: s).headD 0 = h0 := rfl
    have hr := len_cons h0 s
    rw [e1, e2] at hA hsplit hC ⊢
    have hs : len s + 2 ≤ len (h0 :: s) := by rw [len_cons]; omega
    dsimp only
    omega

theorem PolyNorm_fold_len (L : List Unit) (st : CNF × List ℕ) :
    len (L.foldl (fun (s : CNF × List ℕ) (_ : Unit) =>
        (s.1 ++ [(parseCl s.2).1], (parseCl s.2).2)) st).1 +
      4 * len (L.foldl (fun (s : CNF × List ℕ) (_ : Unit) =>
        (s.1 ++ [(parseCl s.2).1], (parseCl s.2).2)) st).2 ≤
      len st.1 + 4 * len st.2 + 4 * L.length := by
  induction L generalizing st with
  | nil => simp
  | cons u L ih =>
    have h1 := ih (st.1 ++ [(parseCl st.2).1], (parseCl st.2).2)
    have h2 := PolyNorm_step_len st.1 st.2
    simp only [List.foldl_cons, List.length_cons] at h1 ⊢
    omega

theorem PolyNorm_len_pair_le (X : CNF × List ℕ) : len X ≤ len X.1 + 4 * len X.2 + 2 := by
  obtain ⟨a, b⟩ := X
  rw [len_pair]
  dsimp only
  omega

theorem PolyNorm_parseCls_bound (x : ℕ × List ℕ) (k : ℕ) :
    len (((List.replicate (min x.1 x.2.length) ()).take k).foldl (fun (st : CNF × List ℕ) (_ : Unit) =>
        (st.1 ++ [(parseCl st.2).1], (parseCl st.2).2)) ([], x.2)) ≤ 8 * len x + 4 := by
  have hL := PolyNorm_fold_len ((List.replicate (min x.1 x.2.length) ()).take k) ([], x.2)
  have hLlen : ((List.replicate (min x.1 x.2.length) ()).take k).length ≤ x.2.length :=
    by
      rw [List.length_take, List.length_replicate]
      exact (Nat.min_le_right _ _).trans (Nat.min_le_right _ _)
  have hX := PolyNorm_len_pair_le (((List.replicate (min x.1 x.2.length) ()).take k).foldl
    (fun (st : CNF × List ℕ) (_ : Unit) => (st.1 ++ [(parseCl st.2).1], (parseCl st.2).2)) ([], x.2))
  have h1 := length_le_len x.2
  have h2 : len x = len x.1 + len x.2 + 2 := len_pair x.1 x.2
  have h3 : len ([] : CNF) = 2 := len_nil
  dsimp only at hL hX
  rw [h3] at hL
  omega

open Groundwork.PolyT in
theorem PolyNorm_parseCls_polyT : PolyT fun x : ℕ × List ℕ => parseCls x.1 x.2 := by
  have hstep : PolyT fun p : (ℕ × List ℕ) × (CNF × List ℕ) × Unit =>
      (p.2.1.1 ++ [(parseCl p.2.1.2).1], (parseCl p.2.1.2).2) := by
    have := PolyNorm_parseCl_polyT
    fun_prop
  have hF : PolyT fun x : ℕ × List ℕ => (List.replicate (min x.1 x.2.length) ()).foldl
      (fun (st : CNF × List ℕ) (_ : Unit) => (st.1 ++ [(parseCl st.2).1], (parseCl st.2).2))
      (([] : CNF), x.2) := by
    refine PolyT.foldl (l := fun x : ℕ × List ℕ => List.replicate (min x.1 x.2.length) ())
      (a := fun x : ℕ × List ℕ => (([] : CNF), x.2))
      (g := fun _ (st : CNF × List ℕ) (_ : Unit) => (st.1 ++ [(parseCl st.2).1], (parseCl st.2).2))
      (PolyT.unary_min_length (by fun_prop) (by fun_prop)) (by fun_prop) hstep ?_
    refine ⟨fun n => 8 * n + 4, ((PB.const 8).mul PB.id').add (PB.const 4), fun x k => ?_⟩
    exact PolyNorm_parseCls_bound x k
  unfold parseCls
  exact PolyT.comp (f := fun s : CNF × List ℕ => s.1) (by fun_prop) hF

open Groundwork.PolyT in
theorem parseCNF_polyT : PolyT parseCNF := by
  unfold parseCNF
  have h2 : PolyT fun l : List ℕ => ((l.drop 1).headD 0, l.drop 2) := by fun_prop
  have h1 : PolyT fun l : List ℕ => l.headD 0 := by fun_prop
  exact prodMk h1 (PolyT.comp (f := fun x : ℕ × List ℕ => parseCls x.1 x.2)
    PolyNorm_parseCls_polyT h2)

@[fun_prop] theorem tautB_polyT {α : Type} [Enc α] {f : α → Clause} (hf : PolyT f) :
    PolyT fun x => tautB (f x) := by
  unfold tautB negL; fun_prop

@[fun_prop] theorem normF_polyT {α : Type} [Enc α] {f : α → CNF} (hf : PolyT f) :
    PolyT fun x => normF (f x) := by
  unfold normF; fun_prop

open Groundwork.PolyT in
theorem PolyNorm_norm_comp {α : Type} [Enc α] {p : α → ℕ × CNF} (hp : PolyT p) :
    PolyT fun x => encNats (cnfNats (p x).1 (normF (p x).2)) := by
  have hn : PolyT fun x => normF (p x).2 := normF_polyT (PolyT.snd hp)
  have h1 : PolyT fun x => ((p x).1, normF (p x).2) := PolyT.prodMk (PolyT.fst hp) hn
  have h2 : PolyT fun x => cnfNats ((p x).1, normF (p x).2).1 ((p x).1, normF (p x).2).2 :=
    cnfNats_polyT.comp h1
  exact encNats_polyT.comp h2

open Groundwork.PolyT in
theorem normW_polyT : PolyT normW := by
  unfold normW
  exact PolyNorm_norm_comp (α := List Bool) (p := fun w => parseCNF (RingCSP.Group3.decNats w))
    (parseCNF_polyT.comp RingCSP.Group3.decNats_polyT)

end RingCSP.OS
