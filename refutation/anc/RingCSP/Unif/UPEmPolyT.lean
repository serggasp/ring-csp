module

public import RingCSP.Unif.UPDefs
public import RingCSP.Alg.EvalPolyT
public import ToTuring.Lib.Unary
public import ToTuring.Lib.Int

@[expose] public section

namespace RingCSP.Unif

open RingCSPSpec RingCSPSpecUniform RingCSP.Rcsp RingCSP.Alg Groundwork

variable {Node : Type} (T : UTree Node UO) (need : Node → ℕ) (wr : OInstr UO → List ℕ)

/-! ### Horner constants, non-recursively -/

/-- The numbers written for Horner step `i`. -/
private def UPEmPolyT_hsE (one : ℕ) (bs : List Bool) (cur b i : ℕ) : List ℕ :=
  if bs.getD i false = true then
    wr (.add (if i = 0 then cur else b + i + (bs.take i).countP (fun x => x) - 1)
        (if i = 0 then cur else b + i + (bs.take i).countP (fun x => x) - 1)) ++
      wr (.add (b + i + (bs.take i).countP (fun x => x)) one)
  else
    wr (.add (if i = 0 then cur else b + i + (bs.take i).countP (fun x => x) - 1)
        (if i = 0 then cur else b + i + (bs.take i).countP (fun x => x) - 1))

private theorem UPEmPolyT_horner_flat (one : ℕ) : ∀ (bs : List Bool) (cur b : ℕ),
    (hornerSteps (O := UO) one bs cur b).flatMap wr =
      (List.range bs.length).flatMap (UPEmPolyT_hsE wr one bs cur b)
  | [], _, _ => by simp [hornerSteps]
  | x :: bs, cur, b => by
    rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    have hrest : ∀ i, UPEmPolyT_hsE wr one (x :: bs) cur b (i + 1) =
        UPEmPolyT_hsE wr one bs (if x then b + 1 else b) (if x then b + 2 else b + 1) i := by
      intro i
      cases x <;> rcases i with _ | i <;>
        simp only [UPEmPolyT_hsE, List.take_succ_cons, List.countP_cons, List.getD_cons_succ,
          List.take_zero, List.countP_nil] <;>
        simp
      case false.succ =>
        generalize List.countP _ _ = c
        rw [show b + 1 + (i + 1) + c = b + (i + 1 + 1) + c by omega]
      case true.succ =>
        generalize List.countP _ _ = c
        rw [show b + 2 + (i + 1) + c - 1 = b + (i + 1 + 1) + c by omega,
          show b + 2 + (i + 1) + c = b + (i + 1 + 1) + (c + 1) by omega]
    simp only [Nat.succ_eq_add_one, hrest]
    rw [← UPEmPolyT_horner_flat one bs]
    cases x <;> simp [hornerSteps, UPEmPolyT_hsE]

private theorem UPEmPolyT_horner_len (one : ℕ) : ∀ (bs : List Bool) (cur b : ℕ),
    (hornerSteps (O := UO) one bs cur b).length = bs.length + bs.countP (fun x => x)
  | [], _, _ => by simp [hornerSteps]
  | x :: bs, cur, b => by
    cases x <;> simp [hornerSteps, UPEmPolyT_horner_len one bs] <;> omega

private theorem UPEmPolyT_hsW_polyT (hadd : PolyT fun p : ℕ × ℕ => wr (.add p.1 p.2)) :
    PolyT fun p : ℕ × List Bool × ℕ × ℕ =>
    (List.range p.2.1.length).flatMap (UPEmPolyT_hsE wr p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  open PolyT in
  have hbi : PolyT fun q : (ℕ × List Bool × ℕ × ℕ) × ℕ =>
      q.1.2.2.2 + q.2 + (q.1.2.1.take q.2).countP (fun x => x) :=
    add (by fun_prop) (countP (f := fun _ x => x) (by fun_prop) (take (by fun_prop) (by fun_prop)))
  have hc : PolyT fun q : (ℕ × List Bool × ℕ × ℕ) × ℕ =>
      if q.2 = 0 then q.1.2.2.1 else q.1.2.2.2 + q.2 + (q.1.2.1.take q.2).countP (fun x => x) - 1 :=
    ite' (decide_eq (by fun_prop) (by fun_prop)) (by fun_prop) (sub hbi (by fun_prop))
  have hcc : PolyT fun q : (ℕ × List Bool × ℕ × ℕ) × ℕ =>
      wr (.add (if q.2 = 0 then q.1.2.2.1 else
          q.1.2.2.2 + q.2 + (q.1.2.1.take q.2).countP (fun x => x) - 1)
        (if q.2 = 0 then q.1.2.2.1 else
          q.1.2.2.2 + q.2 + (q.1.2.1.take q.2).countP (fun x => x) - 1)) :=
    hadd.comp (prodMk hc hc)
  have he : PolyT fun q : (ℕ × List Bool × ℕ × ℕ) × ℕ =>
      UPEmPolyT_hsE wr q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2 := by
    unfold UPEmPolyT_hsE
    exact ite' (decide_eq (getD (by fun_prop) (by fun_prop) (by fun_prop)) (by fun_prop))
      (append hcc (hadd.comp (prodMk hbi (by fun_prop)))) hcc
  exact flatMap (f := fun (p : ℕ × List Bool × ℕ × ℕ) (i : ℕ) => UPEmPolyT_hsE wr p.1 p.2.1 p.2.2.1 p.2.2.2 i) he
    (range (Unary.of_length (by fun_prop)))

/-- The bits of a Horner run. -/
private def UPEmPolyT_bs (k : ℕ) : List Bool := (Nat.bits k).reverse.tail

private theorem UPEmPolyT_bs_polyT : PolyT UPEmPolyT_bs := by
  unfold UPEmPolyT_bs
  exact PolyT.tail (PolyT.reverse (PolyT.bits PolyT.id'))

/-- The numbers of `emitNat k b`. -/
private def UPEmPolyT_ENW (k b : ℕ) : List ℕ :=
  if k = 0 then wr .zero
  else wr .one ++ (List.range (UPEmPolyT_bs k).length).flatMap
    (UPEmPolyT_hsE wr b (UPEmPolyT_bs k) b (b + 1))

/-- The length of `emitNat k b`. -/
private def UPEmPolyT_ENL (k : ℕ) : ℕ :=
  if k = 0 then 1 else 1 + (UPEmPolyT_bs k).length + (UPEmPolyT_bs k).countP (fun x => x)

private theorem UPEmPolyT_emitNat_flat (k b : ℕ) :
    (emitNat (O := UO) k b).flatMap wr = UPEmPolyT_ENW wr k b := by
  unfold emitNat UPEmPolyT_ENW
  split_ifs
  · simp
  · rw [List.flatMap_cons, UPEmPolyT_horner_flat]; rfl

private theorem UPEmPolyT_emitNat_len (k b : ℕ) :
    (emitNat (O := UO) k b).length = UPEmPolyT_ENL k := by
  unfold emitNat UPEmPolyT_ENL
  split_ifs
  · rfl
  · rw [List.length_cons, UPEmPolyT_horner_len]; unfold UPEmPolyT_bs; omega

private theorem UPEmPolyT_emitConst_flat (z : ℤ) (b : ℕ) :
    (emitConst (O := UO) z b).flatMap wr =
      if z < 0 then UPEmPolyT_ENW wr z.natAbs b ++ wr (.neg (b + UPEmPolyT_ENL z.natAbs - 1))
      else UPEmPolyT_ENW wr z.toNat b := by
  unfold emitConst
  by_cases h : z < 0
  · rw [if_neg (by omega), if_pos h, List.flatMap_append, UPEmPolyT_emitNat_flat,
      UPEmPolyT_emitNat_len]
    simp
  · rw [if_pos (by omega), if_neg h, UPEmPolyT_emitNat_flat]

private theorem UPEmPolyT_emitConst_len (z : ℤ) (b : ℕ) :
    (emitConst (O := UO) z b).length =
      if z < 0 then UPEmPolyT_ENL z.natAbs + 1 else UPEmPolyT_ENL z.toNat := by
  unfold emitConst
  by_cases h : z < 0
  · rw [if_neg (by omega), if_pos h, List.length_append, UPEmPolyT_emitNat_len]; rfl
  · rw [if_pos (by omega), if_neg h, UPEmPolyT_emitNat_len]

private theorem UPEmPolyT_ENW_polyT (hadd : PolyT fun p : ℕ × ℕ => wr (.add p.1 p.2)) :
    PolyT fun p : ℕ × ℕ => UPEmPolyT_ENW wr p.1 p.2 := by
  open PolyT in
  unfold UPEmPolyT_ENW
  have hb : PolyT fun p : ℕ × ℕ => UPEmPolyT_bs p.1 := UPEmPolyT_bs_polyT.comp (by fun_prop)
  exact ite' (decide_eq (by fun_prop) (by fun_prop)) (by fun_prop)
    (append (by fun_prop) ((UPEmPolyT_hsW_polyT wr hadd).comp
      (g := fun p : ℕ × ℕ => (p.2, UPEmPolyT_bs p.1, p.2, p.2 + 1))
      (prodMk (by fun_prop) (prodMk hb (by fun_prop)))))

private theorem UPEmPolyT_ENL_polyT : PolyT UPEmPolyT_ENL := by
  open PolyT in
  unfold UPEmPolyT_ENL
  have hb : PolyT UPEmPolyT_bs := UPEmPolyT_bs_polyT
  exact ite' (decide_eq (by fun_prop) (by fun_prop)) (by fun_prop)
    (add (add (by fun_prop) (length hb)) (countP (f := fun _ x => x) (by fun_prop) hb))

private theorem UPEmPolyT_EW_polyT (hadd : PolyT fun p : ℕ × ℕ => wr (.add p.1 p.2))
    (hneg : PolyT fun i : ℕ => wr (.neg i)) :
    PolyT fun p : ℤ × ℕ => (emitConst (O := UO) p.1 p.2).flatMap wr := by
  open PolyT in
  have hW := UPEmPolyT_ENW_polyT wr hadd
  have h : PolyT fun p : ℤ × ℕ =>
      if p.1 < 0 then UPEmPolyT_ENW wr p.1.natAbs p.2 ++ wr (.neg (p.2 + UPEmPolyT_ENL p.1.natAbs - 1))
      else UPEmPolyT_ENW wr p.1.toNat p.2 :=
    ite' (decide_ltZ (by fun_prop) (by fun_prop))
      (append (hW.comp (g := fun p : ℤ × ℕ => (p.1.natAbs, p.2)) (by fun_prop))
        (hneg.comp (sub (add (by fun_prop) (UPEmPolyT_ENL_polyT.comp (by fun_prop))) (by fun_prop))))
      (hW.comp (g := fun p : ℤ × ℕ => (p.1.toNat, p.2)) (by fun_prop))
  exact h.congr fun p => (UPEmPolyT_emitConst_flat wr p.1 p.2).symm

private theorem UPEmPolyT_EL_polyT :
    PolyT fun p : ℤ × ℕ => (emitConst (O := UO) p.1 p.2).length := by
  open PolyT in
  have h : PolyT fun p : ℤ × ℕ =>
      if p.1 < 0 then UPEmPolyT_ENL p.1.natAbs + 1 else UPEmPolyT_ENL p.1.toNat :=
    ite' (decide_ltZ (by fun_prop) (by fun_prop))
      (add (UPEmPolyT_ENL_polyT.comp (by fun_prop)) (by fun_prop))
      (UPEmPolyT_ENL_polyT.comp (by fun_prop))
  exact h.congr fun p => (UPEmPolyT_emitConst_len p.1 p.2).symm

private theorem UPEmPolyT_encNats : PolyT encNats := by
  open PolyT in
  have h1 : PolyT encNat := by
    unfold encNat
    exact append (flatMap (f := fun _ (b : Bool) => [true, b]) (by fun_prop) (bits id'))
      (by fun_prop)
  unfold encNats
  exact flatMap (f := fun _ (k : ℕ) => encNat k) (h1.comp (by fun_prop)) (by fun_prop)

/-! ### The step, with the kind as an index -/

/-- Delivering to a nonempty stack. -/
private def UPEmPolyT_dBody (v : ℕ) (fr : EmFrame Node) (rest : List (EmFrame Node))
    (nums : List ℕ) (b : ℕ) (pad : List Unit) : EmState Node :=
  if (T.kind fr.1).idx = 0 then
    (if fr.2.1 = 0 then ((fr.1, 1, fr.2.2.1, v) :: rest, nums, b, pad, false)
      else ((fr.1, fr.2.1 + 1, fr.2.2.1, b) :: rest, nums ++ wr (.add fr.2.2.2 v), b + 1, pad, false))
  else if (T.kind fr.1).idx = 1 then
    (if fr.2.1 = 0 then ((fr.1, 1, fr.2.2.1, v) :: rest, nums, b, pad, false)
      else ((fr.1, fr.2.1 + 1, fr.2.2.1, b) :: rest, nums ++ wr (.mul fr.2.2.2 v), b + 1, pad, false))
  else ((fr.1, fr.2.1 + 1, fr.2.2.1, v) :: rest, nums, b, pad, false)

private theorem UPEmPolyT_deliver_eq (v : ℕ) (fr : EmFrame Node) (rest : List (EmFrame Node))
    (nums : List ℕ) (b : ℕ) (pad : List Unit) :
    T.deliverU wr v (fr :: rest) nums b pad = UPEmPolyT_dBody T wr v fr rest nums b pad := by
  rcases fr with ⟨n, k, best, r⟩
  simp only [UTree.deliverU, UPEmPolyT_dBody]
  cases T.kind n <;> simp [UKind.idx]

/-- Pushing a child, with the guarded child. -/
private def UPEmPolyT_PU (fr : EmFrame Node) (c : ℕ) (rest : List (EmFrame Node))
    (nums : List ℕ) (b : ℕ) (pad : List Unit) : EmState Node :=
  if need fr.1 ≤ pad.length then
    (((if need fr.1 ≤ pad.length then T.child fr.1 c else fr.1), 0, 0, 0) :: fr :: rest, nums, b,
      pad, false)
  else (fr :: rest, nums, b, () :: pad, false)

private theorem UPEmPolyT_push_eq (fr : EmFrame Node) (c : ℕ) (rest : List (EmFrame Node))
    (nums : List ℕ) (b : ℕ) (pad : List Unit) :
    T.pushU need fr c rest nums b pad = UPEmPolyT_PU T need fr c rest nums b pad := by
  unfold UTree.pushU UPEmPolyT_PU UTree.frame0
  split_ifs <;> rfl

/-- A step on a nonempty stack. -/
private def UPEmPolyT_sBody (fr : EmFrame Node) (rest : List (EmFrame Node))
    (nums : List ℕ) (b : ℕ) (pad : List Unit) : EmState Node :=
  if (T.kind fr.1).idx = 2 then
    T.deliverU wr (b + (emitConst (O := UO) (T.cval fr.1) b).length - 1) rest
      (nums ++ (emitConst (O := UO) (T.cval fr.1) b).flatMap wr)
      (b + (emitConst (O := UO) (T.cval fr.1) b).length) pad
  else if (T.kind fr.1).idx = 3 then T.deliverU wr b rest (nums ++ wr (.eval (T.ev fr.1))) (b + 1) pad
  else if (T.kind fr.1).idx = 4 then
    (if fr.2.1 < T.arity fr.1 then
        ((fr.1, fr.2.1 + 1, if T.score fr.1 fr.2.1 < T.score fr.1 fr.2.2.1 then fr.2.1 else fr.2.2.1,
          fr.2.2.2) :: rest, nums, b, pad, false)
      else if fr.2.1 = T.arity fr.1 then UPEmPolyT_PU T need fr fr.2.2.1 rest nums b pad
      else T.deliverU wr fr.2.2.2 rest nums b pad)
  else if fr.2.1 < T.arity fr.1 then UPEmPolyT_PU T need fr fr.2.1 rest nums b pad
  else if T.arity fr.1 = 0 then
    T.deliverU wr b rest (nums ++ (if (T.kind fr.1).idx = 0 then wr .zero else wr .one)) (b + 1) pad
  else T.deliverU wr fr.2.2.2 rest nums b pad

/-- A step on a running state. -/
private def UPEmPolyT_onStack (s : EmState Node) : List (EmFrame Node) → EmState Node
  | [] => ([], s.2.1, s.2.2.1, s.2.2.2.1, true)
  | fr :: rest => UPEmPolyT_sBody T need wr fr rest s.2.1 s.2.2.1 s.2.2.2.1

private theorem UPEmPolyT_step_eq (s : EmState Node) :
    T.emStep need wr s = if s.2.2.2.2 = true then s else UPEmPolyT_onStack T need wr s s.1 := by
  rcases s with ⟨st, nums, b, pad, _ | _⟩
  · rcases st with _ | ⟨⟨n, k, best, r⟩, rest⟩
    · rfl
    · simp only [UTree.emStep, UPEmPolyT_onStack, UPEmPolyT_sBody, UPEmPolyT_push_eq]
      cases T.kind n <;> simp [UKind.idx]
  · rfl

/-- **P04.** -/
theorem emitM_isPolyT [Enc Node] [HasSize Node] [Carried Node]
    (hkind : PolyT fun n : Node => (T.kind n).idx) (harity : PolyT T.arity)
    (hchild : PolyT fun p : Node × ℕ × List Unit =>
      if need p.1 ≤ p.2.2.length then T.child p.1 p.2.1 else p.1)
    (hcval : PolyT T.cval) (hev : PolyT fun n : Node => wr (.eval (T.ev n)))
    (hscore : PolyT fun p : Node × ℕ => T.score p.1 p.2) (hneed : PolyT need)
    (hneg : PolyT fun i : ℕ => wr (.neg i)) (hadd : PolyT fun p : ℕ × ℕ => wr (.add p.1 p.2))
    (hmul : PolyT fun p : ℕ × ℕ => wr (.mul p.1 p.2)) :
    Nonempty (IsPolyT (T.emitM need wr)) := by
  open PolyT in
  -- the delivery
  have hdB : PolyT fun q : ℕ × EmFrame Node × List (EmFrame Node) × List ℕ × ℕ × List Unit =>
      UPEmPolyT_dBody T wr q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2 := by
    unfold UPEmPolyT_dBody
    have hki : PolyT fun q : ℕ × EmFrame Node × List (EmFrame Node) × List ℕ × ℕ × List Unit =>
        (T.kind q.2.1.1).idx := hkind.comp (by fun_prop)
    exact ite' (decide_eq hki (by fun_prop))
      (ite' (decide_eq (by fun_prop) (by fun_prop)) (by fun_prop)
        (prodMk (cons' (by fun_prop) (by fun_prop)) (prodMk (append (by fun_prop)
          (hadd.comp (g := fun q : ℕ × EmFrame Node × List (EmFrame Node) × List ℕ × ℕ × List Unit =>
            (q.2.1.2.2.2, q.1)) (by fun_prop))) (by fun_prop))))
      (ite' (decide_eq hki (by fun_prop))
        (ite' (decide_eq (by fun_prop) (by fun_prop)) (by fun_prop)
          (prodMk (cons' (by fun_prop) (by fun_prop)) (prodMk (append (by fun_prop)
            (hmul.comp (g := fun q : ℕ × EmFrame Node × List (EmFrame Node) × List ℕ × ℕ × List Unit =>
              (q.2.1.2.2.2, q.1)) (by fun_prop))) (by fun_prop))))
        (by fun_prop))
  have hdel : PolyT fun q : ℕ × List (EmFrame Node) × List ℕ × ℕ × List Unit =>
      T.deliverU wr q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 := by
    have h := listCases (l := fun q : ℕ × List (EmFrame Node) × List ℕ × ℕ × List Unit => q.2.1)
      (d := fun q => (([], q.2.2.1, q.2.2.2.1, q.2.2.2.2, true) : EmState Node))
      (f := fun q fr rest => UPEmPolyT_dBody T wr q.1 fr rest q.2.2.1 q.2.2.2.1 q.2.2.2.2)
      (by fun_prop) (by fun_prop)
      (hdB.comp (g := fun r : (ℕ × List (EmFrame Node) × List ℕ × ℕ × List Unit) ×
          EmFrame Node × List (EmFrame Node) =>
        (r.1.1, r.2.1, r.2.2, r.1.2.2.1, r.1.2.2.2.1, r.1.2.2.2.2)) (by fun_prop))
    refine h.congr fun q => ?_
    rcases q with ⟨v, _ | ⟨fr, rest⟩, nums, b, pad⟩
    · rfl
    · exact (UPEmPolyT_deliver_eq T wr v fr rest nums b pad).symm
  -- pushing a child
  have hPU : PolyT fun q : EmFrame Node × ℕ × List (EmFrame Node) × List ℕ × ℕ × List Unit =>
      UPEmPolyT_PU T need q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2 := by
    unfold UPEmPolyT_PU
    have hc : PolyT fun q : EmFrame Node × ℕ × List (EmFrame Node) × List ℕ × ℕ × List Unit =>
        if need q.1.1 ≤ q.2.2.2.2.2.length then T.child q.1.1 q.2.1 else q.1.1 :=
      hchild.comp (g := fun q : EmFrame Node × ℕ × List (EmFrame Node) × List ℕ × ℕ × List Unit =>
        (q.1.1, q.2.1, q.2.2.2.2.2)) (by fun_prop)
    exact ite' (decide_le (hneed.comp (by fun_prop)) (by fun_prop))
      (prodMk (cons' (prodMk hc (by fun_prop)) (by fun_prop)) (by fun_prop)) (by fun_prop)
  -- the body of a step
  have hbody : PolyT fun x : EmFrame Node × List (EmFrame Node) × List ℕ × ℕ × List Unit =>
      UPEmPolyT_sBody T need wr x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 := by
    unfold UPEmPolyT_sBody
    have hki : PolyT fun x : EmFrame Node × List (EmFrame Node) × List ℕ × ℕ × List Unit =>
        (T.kind x.1.1).idx := hkind.comp (by fun_prop)
    have har : PolyT fun x : EmFrame Node × List (EmFrame Node) × List ℕ × ℕ × List Unit =>
        T.arity x.1.1 := harity.comp (by fun_prop)
    have hcv : PolyT fun x : EmFrame Node × List (EmFrame Node) × List ℕ × ℕ × List Unit =>
        (T.cval x.1.1, x.2.2.2.1) := prodMk (hcval.comp (by fun_prop)) (by fun_prop)
    have hEW : PolyT fun x : EmFrame Node × List (EmFrame Node) × List ℕ × ℕ × List Unit =>
        (emitConst (O := UO) (T.cval x.1.1) x.2.2.2.1).flatMap wr :=
      PolyT.comp (f := fun p : ℤ × ℕ => (emitConst (O := UO) p.1 p.2).flatMap wr)
        (g := fun x : EmFrame Node × List (EmFrame Node) × List ℕ × ℕ × List Unit => (T.cval x.1.1, x.2.2.2.1)) (UPEmPolyT_EW_polyT wr hadd hneg) hcv
    have hEL : PolyT fun x : EmFrame Node × List (EmFrame Node) × List ℕ × ℕ × List Unit =>
        (emitConst (O := UO) (T.cval x.1.1) x.2.2.2.1).length :=
      PolyT.comp (f := fun p : ℤ × ℕ => (emitConst (O := UO) p.1 p.2).length)
        (g := fun x : EmFrame Node × List (EmFrame Node) × List ℕ × ℕ × List Unit => (T.cval x.1.1, x.2.2.2.1)) UPEmPolyT_EL_polyT hcv
    have hsc1 : PolyT fun x : EmFrame Node × List (EmFrame Node) × List ℕ × ℕ × List Unit =>
        T.score x.1.1 x.1.2.1 :=
      hscore.comp (g := fun x : EmFrame Node × List (EmFrame Node) × List ℕ × ℕ × List Unit =>
        (x.1.1, x.1.2.1)) (by fun_prop)
    have hsc2 : PolyT fun x : EmFrame Node × List (EmFrame Node) × List ℕ × ℕ × List Unit =>
        T.score x.1.1 x.1.2.2.1 :=
      hscore.comp (g := fun x : EmFrame Node × List (EmFrame Node) × List ℕ × ℕ × List Unit =>
        (x.1.1, x.1.2.2.1)) (by fun_prop)
    have hev' : PolyT fun x : EmFrame Node × List (EmFrame Node) × List ℕ × ℕ × List Unit =>
        wr (.eval (T.ev x.1.1)) := hev.comp (by fun_prop)
    refine ite' (decide_eq hki (by fun_prop)) ?_ (ite' (decide_eq hki (by fun_prop)) ?_
      (ite' (decide_eq hki (by fun_prop)) (ite' (decide_lt (by fun_prop) har) ?_
        (ite' (decide_eq (by fun_prop) har) ?_ ?_))
        (ite' (decide_lt (by fun_prop) har) ?_ (ite' (decide_eq har (by fun_prop)) ?_ ?_))))
    · exact hdel.comp (g := fun x : EmFrame Node × List (EmFrame Node) × List ℕ × ℕ × List Unit =>
        (x.2.2.2.1 + (emitConst (O := UO) (T.cval x.1.1) x.2.2.2.1).length - 1, x.2.1,
          x.2.2.1 ++ (emitConst (O := UO) (T.cval x.1.1) x.2.2.2.1).flatMap wr,
          x.2.2.2.1 + (emitConst (O := UO) (T.cval x.1.1) x.2.2.2.1).length, x.2.2.2.2))
        (prodMk (sub (add (by fun_prop) hEL) (by fun_prop)) (prodMk (by fun_prop)
        (prodMk (append (by fun_prop) hEW) (prodMk (add (by fun_prop) hEL) (by fun_prop)))))
    · exact hdel.comp (g := fun x : EmFrame Node × List (EmFrame Node) × List ℕ × ℕ × List Unit =>
        (x.2.2.2.1, x.2.1, x.2.2.1 ++ wr (.eval (T.ev x.1.1)), x.2.2.2.1 + 1, x.2.2.2.2))
        (prodMk (by fun_prop) (prodMk (by fun_prop)
        (prodMk (append (by fun_prop) hev') (prodMk (by fun_prop) (by fun_prop)))))
    · exact prodMk (cons' (prodMk (by fun_prop) (prodMk (by fun_prop) (prodMk
        (ite' (decide_lt hsc1 hsc2) (by fun_prop) (by fun_prop)) (by fun_prop))))
        (by fun_prop)) (by fun_prop)
    · exact hPU.comp (g := fun x : EmFrame Node × List (EmFrame Node) × List ℕ × ℕ × List Unit =>
        (x.1, x.1.2.2.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2)) (by fun_prop)
    · exact hdel.comp (g := fun x : EmFrame Node × List (EmFrame Node) × List ℕ × ℕ × List Unit =>
        (x.1.2.2.2, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2)) (by fun_prop)
    · exact hPU.comp (g := fun x : EmFrame Node × List (EmFrame Node) × List ℕ × ℕ × List Unit =>
        (x.1, x.1.2.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2)) (by fun_prop)
    · exact hdel.comp (g := fun x : EmFrame Node × List (EmFrame Node) × List ℕ × ℕ × List Unit =>
        (x.2.2.2.1, x.2.1, x.2.2.1 ++ (if (T.kind x.1.1).idx = 0 then wr .zero else wr .one),
          x.2.2.2.1 + 1, x.2.2.2.2))
        (prodMk (by fun_prop) (prodMk (by fun_prop)
        (prodMk (append (by fun_prop) (ite' (decide_eq hki (by fun_prop)) (by fun_prop)
          (by fun_prop))) (prodMk (by fun_prop) (by fun_prop)))))
    · exact hdel.comp (g := fun x : EmFrame Node × List (EmFrame Node) × List ℕ × ℕ × List Unit =>
        (x.1.2.2.2, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2)) (by fun_prop)
  have hstep : PolyT (T.emStep need wr) := by
    have hL := listCases (l := fun p : EmState Node × List (EmFrame Node) => p.2)
      (d := fun p => (([], p.1.2.1, p.1.2.2.1, p.1.2.2.2.1, true) : EmState Node))
      (f := fun p fr rest => UPEmPolyT_sBody T need wr fr rest p.1.2.1 p.1.2.2.1 p.1.2.2.2.1)
      (by fun_prop) (by fun_prop)
      (hbody.comp (g := fun q : (EmState Node × List (EmFrame Node)) × EmFrame Node ×
          List (EmFrame Node) => (q.2.1, q.2.2, q.1.1.2.1, q.1.1.2.2.1, q.1.1.2.2.2.1))
        (by fun_prop))
    have hL' : PolyT fun s : EmState Node => UPEmPolyT_onStack T need wr s s.1 :=
      (hL.comp (g := fun s : EmState Node => (s, s.1)) (by fun_prop)).congr fun s => by
        rcases s with ⟨_ | ⟨e, r⟩, _⟩ <;> rfl
    have h : PolyT fun s : EmState Node =>
        if s.2.2.2.2 = true then s else UPEmPolyT_onStack T need wr s s.1 :=
      ite' (decide_eq_true (by fun_prop)) (by fun_prop) hL'
    exact h.congr fun s => (UPEmPolyT_step_eq T need wr s).symm
  refine ⟨@IsPolyT.mk _ _ _ _ (T.emitM need wr) (inferInstanceAs (Enc (EmState Node)))
    (inferInstanceAs (Carried (EmState Node))) ?_ ?_ ?_⟩
  · show PolyT fun n : Node => (([UTree.frame0 n], [], 0, [], false) : EmState Node)
    unfold UTree.frame0
    fun_prop
  · exact hstep
  · show PolyT fun s : EmState Node =>
      (if s.2.2.2.2 = true then some (encNats s.2.1) else none : Option (List Bool))
    exact ite' (decide_eq_true (by fun_prop)) (some' (UPEmPolyT_encNats.comp (by fun_prop)))
      (by fun_prop)

end RingCSP.Unif
