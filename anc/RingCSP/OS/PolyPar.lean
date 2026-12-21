module

public import RingCSP.OS.PolyNorm

@[expose] public section

namespace RingCSP.OS

open RingCSPSpecOaiSparsify RingCSPSpecUniform Groundwork

private theorem M3_geo_polyT (j : ℕ) :
    ∀ {α : Type} [Enc α] {f : α → ℕ}, PolyT f → PolyT fun x => geo j (f x) := by
  induction j with
  | zero => intro α _ f _; simp only [geo]; fun_prop
  | succ j ih => intro α _ f hf; simp only [geo]; have := ih hf; fun_prop

@[fun_prop] theorem geo_polyT (j : ℕ) {α : Type} [Enc α] {f : α → ℕ} (hf : PolyT f) :
    PolyT fun x => geo j (f x) := M3_geo_polyT j hf

section
variable {α : Type} [Enc α]

@[fun_prop] private theorem M3_tBL (k : ℕ) {q : α → ℕ} (hq : PolyT q) :
    PolyT fun x => tBL k (q x) := by
  unfold tBL; fun_prop

@[fun_prop] private theorem M3_candM (k : ℕ) {q t : α → ℕ} (hq : PolyT q) (ht : PolyT t) :
    PolyT fun x => candM k (q x) (t x) := by
  unfold candM
  exact PolyT.pow_unary (PolyT.const 2) (PolyT.unary_min_length ht (M3_tBL k hq))

@[fun_prop] private theorem M3_okT (k : ℕ) {p q M : α → ℕ} (hp : PolyT p) (hq : PolyT q)
    (hM : PolyT M) : PolyT fun x => okT k (p x) (q x) (M x) := by
  unfold okT Cc Gam; fun_prop

end

theorem par_polyT (k : ℕ) : PolyT fun x : ℕ × ℕ => par k x.1 x.2 := by
  unfold par parM
  have hr : PolyT fun x : ℕ × ℕ => List.range (tBL k x.2).length :=
    PolyT.range (Unary.of_length (by fun_prop))
  fun_prop

theorem parW_polyT (k : ℕ) : PolyT (parW k) := by
  unfold parW
  have hd : PolyT fun w : List Bool => RingCSP.Group3.decNats w := RingCSP.Group3.decNats_polyT
  have hp : PolyT fun w : List Bool => (RingCSP.Group3.decNats w).headD 0 := by fun_prop
  have hq : PolyT fun w : List Bool => ((RingCSP.Group3.decNats w).drop 1).headD 0 := by fun_prop
  have hpq : PolyT fun w : List Bool =>
      ((RingCSP.Group3.decNats w).headD 0, ((RingCSP.Group3.decNats w).drop 1).headD 0) :=
    PolyT.prodMk hp hq
  have hpar := PolyT.comp (par_polyT k) hpq
  have hlist : PolyT fun x : ℕ × ℕ => [x.1, x.2] := by fun_prop
  have hl := PolyT.comp hlist hpar
  exact PolyT.comp encNats_polyT hl

end RingCSP.OS
