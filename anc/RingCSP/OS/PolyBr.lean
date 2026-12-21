module

public import RingCSP.OS.PolyNorm

@[expose] public section

namespace RingCSP.OS

open RingCSPSpecOaiSparsify RingCSPSpecUniform Groundwork Groundwork.Sparsify

section
variable {α : Type} [Enc α]

@[fun_prop] private theorem M4_subsK (k : ℕ) {f : α → Clause} (hf : PolyT f) :
    PolyT fun x => subsK k (f x) := by
  unfold subsK; fun_prop

@[fun_prop] private theorem M4_violB {M : α → ℕ} {G : α → CNF} {c : α → ℕ} {H : α → Clause}
    (hM : PolyT M) (hG : PolyT G) (hc : PolyT c) (hH : PolyT H) :
    PolyT fun x => violB (M x) (G x) (c x) (H x) := by
  unfold violB; fun_prop

@[fun_prop] private theorem M4_cands (k : ℕ) {G : α → CNF} (hG : PolyT G) :
    PolyT fun x => cands k (G x) := by
  unfold cands; fun_prop

@[fun_prop] private theorem M4_antiB {G : α → CNF} (hG : PolyT G) :
    PolyT fun x => antiB (G x) := by
  unfold antiB; fun_prop

@[fun_prop] private theorem M4_normalB {G : α → CNF} (hG : PolyT G) :
    PolyT fun x => normalB (G x) := by
  unfold normalB; fun_prop

@[fun_prop] private theorem M4_guardB (k : ℕ) {M : α → ℕ} {G : α → CNF} (hM : PolyT M)
    (hG : PolyT G) : PolyT fun x => guardB k (M x) (G x) := by
  unfold guardB; fun_prop

@[fun_prop] private theorem M4_pick (k : ℕ) {M : α → ℕ} {G : α → CNF} (hM : PolyT M)
    (hG : PolyT G) : PolyT fun x => pick k (M x) (G x) := by
  unfold pick; fun_prop

@[fun_prop] private theorem M4_kidAL {G : α → CNF} {c : α → ℕ} {H : α → Clause} (hG : PolyT G)
    (hc : PolyT c) (hH : PolyT H) : PolyT fun x => kidAL (G x) (c x) (H x) := by
  unfold kidAL restL; fun_prop

@[fun_prop] private theorem M4_kidBL {G : α → CNF} {c : α → ℕ} {H : α → Clause} (hG : PolyT G)
    (hc : PolyT c) (hH : PolyT H) : PolyT fun x => kidBL (G x) (c x) (H x) := by
  unfold kidBL restL negL; fun_prop

end

theorem br_polyT (k : ℕ) : PolyT fun x : ℕ × CNF => br k x.1 x.2 := by
  unfold br; fun_prop

/-- The output word of a branching step, as a polynomial function of the pair `(n, o)`. -/
private theorem PolyBr_brWord : PolyT fun x : ℕ × Option (CNF × CNF) => brWord x.1 x.2 := by
  have hc : PolyT fun q : ℕ × CNF => cnfNats q.1 q.2 := cnfNats_polyT
  have h1 : PolyT fun p : (ℕ × Option (CNF × CNF)) × (CNF × CNF) => cnfNats p.1.1 p.2.1 :=
    hc.comp (g := fun p : (ℕ × Option (CNF × CNF)) × (CNF × CNF) => (p.1.1, p.2.1))
      (by fun_prop)
  have h2 : PolyT fun p : (ℕ × Option (CNF × CNF)) × (CNF × CNF) => cnfNats p.1.1 p.2.2 :=
    hc.comp (g := fun p : (ℕ × Option (CNF × CNF)) × (CNF × CNF) => (p.1.1, p.2.2))
      (by fun_prop)
  have hf : PolyT fun p : (ℕ × Option (CNF × CNF)) × (CNF × CNF) =>
      true :: encNats (cnfNats p.1.1 p.2.1 ++ cnfNats p.1.1 p.2.2) :=
    PolyT.cons' (PolyT.const true) (encNats_polyT.comp (by fun_prop))
  have h : PolyT fun x : ℕ × Option (CNF × CNF) =>
      x.2.elim [false] (fun p : CNF × CNF => true :: encNats (cnfNats x.1 p.1 ++ cnfNats x.1 p.2)) :=
    PolyT.optionElim (o := fun x : ℕ × Option (CNF × CNF) => x.2)
      (d := fun _ : ℕ × Option (CNF × CNF) => [false])
      (f := fun (x : ℕ × Option (CNF × CNF)) (p : CNF × CNF) =>
        true :: encNats (cnfNats x.1 p.1 ++ cnfNats x.1 p.2))
      (by fun_prop) (by fun_prop) (by fun_prop)
  exact h.congr fun x => by cases x.2 <;> rfl

theorem brW_polyT (k : ℕ) : PolyT (brW k) := by
  have hD : PolyT fun w : List Bool => RingCSP.Group3.decNats w := RingCSP.Group3.decNats_polyT
  have hDr : PolyT fun w : List Bool => (RingCSP.Group3.decNats w).drop 1 := by fun_prop
  have hP : PolyT fun w : List Bool => parseCNF ((RingCSP.Group3.decNats w).drop 1) :=
    parseCNF_polyT.comp hDr
  have hM : PolyT fun w : List Bool => (RingCSP.Group3.decNats w).headD 0 := by fun_prop
  have hB : PolyT fun w : List Bool =>
      br k ((RingCSP.Group3.decNats w).headD 0) (parseCNF ((RingCSP.Group3.decNats w).drop 1)).2 :=
    (br_polyT k).comp (g := fun w : List Bool =>
      ((RingCSP.Group3.decNats w).headD 0, (parseCNF ((RingCSP.Group3.decNats w).drop 1)).2))
      (by fun_prop)
  unfold brW
  exact PolyBr_brWord.comp (g := fun w : List Bool =>
      ((parseCNF ((RingCSP.Group3.decNats w).drop 1)).1,
        br k ((RingCSP.Group3.decNats w).headD 0) (parseCNF ((RingCSP.Group3.decNats w).drop 1)).2))
    (by fun_prop)

end RingCSP.OS
