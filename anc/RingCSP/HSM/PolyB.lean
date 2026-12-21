module

public import RingCSP.HSM.PolyC
public import RingCSP.Cont.TMEvPolyT
public import RingCSP.Unif.UPTabPolyComb

@[expose] public section

namespace RingCSP.HSM

open RingCSPSpecHamSparse RingCSPSpecUniform Groundwork

section B11_perm
open Finset RingCSPSpecCont RingCSP.Cont RingCSP.Cont.TM Groundwork Groundwork.PolyT

private theorem B11_len_sub {β : Type} [Enc β] {l l' : List β} (h : l.Sublist l') : len l ≤ len l' := by
  rw [len_list, len_list]
  have := (h.map fun a : β => len a + 2).sum_le_sum (fun _ _ => Nat.zero_le _)
  omega

private def B11_pStep (K Mx : ℕ) (s : List ℕ × ℕ × List ℕ) (i : ℕ) : List ℕ × ℕ × List ℕ :=
  (s.1.eraseIdx (s.2.1 / (min i K).factorial), s.2.1 % (min i K).factorial,
    s.2.2 ++ [min (s.1.getD (s.2.1 / (min i K).factorial) 0) Mx])

private theorem B11_pFold (K Mx : ℕ) : ∀ k (L : List ℕ) j acc, k ≤ K → (∀ a ∈ L, a ≤ Mx) →
    ((List.range k).reverse.foldl (B11_pStep K Mx) (L, j, acc)).2.2 = acc ++ permUnrank k L j
  | 0, _, _, _, _, _ => by simp [permUnrank]
  | k + 1, L, j, acc, hk, hL => by
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.foldl_cons]
    have hm : min k K = k := min_eq_left (by omega)
    have hg : min (L.getD (j / k.factorial) 0) Mx = L.getD (j / k.factorial) 0 := by
      refine min_eq_left ?_
      rw [List.getD_eq_getElem?_getD]
      cases h : L[j / k.factorial]? with
      | none => simp
      | some a => exact hL a (List.mem_of_getElem? h)
    have e : B11_pStep K Mx (L, j, acc) k = (L.eraseIdx (j / k.factorial), j % k.factorial,
        acc ++ [L.getD (j / k.factorial) 0]) := by
      simp only [B11_pStep, hm, hg]
    rw [e, B11_pFold K Mx k _ _ _ (by omega)
      (fun a ha => hL a ((List.eraseIdx_sublist _ _).subset ha)), permUnrank]
    simp

private theorem B11_permUnrank_polyT {α : Type} [Enc α] {k : α → ℕ} {L : α → List ℕ} {j : α → ℕ}
    (hk : Unary k) (hL : PolyT L) (hj : PolyT j) : PolyT fun x => permUnrank (k x) (L x) (j x) := by
  obtain ⟨b, hb, -, hlb⟩ := len_bound (f := fun x => (L x).sum) (by fun_prop)
  have hf : PolyT fun y : α × (List ℕ × ℕ × List ℕ) × ℕ => (min y.2.2 (k y.1)).factorial :=
    RingCSP.Unif.polyT_factorial (Unary.of_le (hk.comp (h := fun y : α × (List ℕ × ℕ × List ℕ) × ℕ =>
      y.1) (by fun_prop)) (min' (by fun_prop) (hk.poly.comp (g := fun y : α × (List ℕ × ℕ × List ℕ) × ℕ =>
        y.1) (by fun_prop))) fun _ => min_le_right _ _)
  have hstep : PolyT fun y : α × (List ℕ × ℕ × List ℕ) × ℕ =>
      B11_pStep (k y.1) (L y.1).sum y.2.1 y.2.2 := by
    unfold B11_pStep
    simp only [List.eraseIdx_eq_take_drop_succ]
    have ha : PolyT fun y : α × (List ℕ × ℕ × List ℕ) × ℕ => y.2.1.2.1 / (min y.2.2 (k y.1)).factorial :=
      div (by fun_prop) hf
    have hS : PolyT fun y : α × (List ℕ × ℕ × List ℕ) × ℕ => (L y.1).sum :=
      sum (hL.comp (g := fun y : α × (List ℕ × ℕ × List ℕ) × ℕ => y.1) (by fun_prop))
    exact prodMk (append (take ha (by fun_prop)) (drop (add ha (const 1)) (by fun_prop)))
      (prodMk (mod (by fun_prop) hf) (append (by fun_prop) (cons' (min' (PolyT.getD (by fun_prop)
        ha (const 0)) hS) (const []))))
  have h := foldl_add (l := fun x => (List.range (k x)).reverse)
    (a := fun x => (L x, j x, ([] : List ℕ))) (g := fun x s i => B11_pStep (k x) (L x).sum s i)
    (PolyT.reverse (PolyT.range hk)) (by fun_prop) hstep
    ⟨fun n => b n + 8, hb.add (PB.const 8), fun x s i _ => ?_⟩
  · refine (PolyT.snd (PolyT.snd h)).congr fun x => ?_
    rw [B11_pFold (k x) (L x).sum (k x) (L x) (j x) [] le_rfl fun a ha => List.le_sum_of_mem ha]
    rfl
  · obtain ⟨L', j', acc⟩ := s
    have h1 : len (L'.eraseIdx (j' / (min i (k x)).factorial)) ≤ len L' :=
      B11_len_sub (List.eraseIdx_sublist _ _)
    have h2 : len (j' % (min i (k x)).factorial) ≤ len j' := len_nat_mono (Nat.mod_le _ _)
    have h3 : len (min (L'.getD (j' / (min i (k x)).factorial) 0) (L x).sum) ≤ b (len x) :=
      (len_nat_mono (min_le_right _ _)).trans (hlb x)
    have h4 := len_append acc [min (L'.getD (j' / (min i (k x)).factorial) 0) (L x).sum]
    simp only [B11_pStep, len_pair, len_cons, len_nil] at *
    omega

end B11_perm

private theorem B11_hM_polyT : PolyT hM := by
  unfold hM; fun_prop

private theorem B11_hMU : Unary hM :=
  Unary.of_length (w := fun I : HI => I.2.2) (by fun_prop)

private theorem B11_hRc_polyT : PolyT hRc := by
  unfold hRc
  exact PolyT.min' (by fun_prop) B11_hM_polyT

theorem mC_polyT : PolyT mC :=
  RingCSP.Cont.TM.TMEv_choose_polyT (E := hM) (k := hRc) B11_hMU B11_hRc_polyT

theorem candN_polyT : PolyT fun p : HI × ℕ => candN p.1 p.2 := by
  have hMp : PolyT fun p : HI × ℕ => hM p.1 :=
    B11_hM_polyT.comp (g := fun p : HI × ℕ => p.1) (by fun_prop)
  have hRp : PolyT fun p : HI × ℕ => hRc p.1 :=
    B11_hRc_polyT.comp (g := fun p : HI × ℕ => p.1) (by fun_prop)
  have hB : Unary fun p : HI × ℕ => hM p.1 :=
    Unary.of_length (w := fun p : HI × ℕ => p.1.2.2) (by fun_prop)
  have hr : Unary fun p : HI × ℕ => hRc p.1 :=
    Unary.of_le hB hRp fun p => min_le_right _ _
  exact RingCSP.Cont.TM.TMEv_unrank_polyT (c := fun p : HI × ℕ => p.2) hB hMp hr
    (by fun_prop) (fun _ => le_rfl)

theorem fact_polyT : PolyT fun a : HI × List ℕ => a.2.length.factorial :=
  RingCSP.Unif.polyT_factorial (n := fun a : HI × List ℕ => a.2.length)
    (Unary.of_length (w := fun a : HI × List ℕ => a.2) (by fun_prop))

/-- `nodupB` of a list-valued polynomial-time function. -/
private theorem B11_nodup {α : Type} [Enc α] {l : α → List ℕ} (hl : PolyT l) :
    PolyT fun x => nodupB (l x) := by
  unfold nodupB
  exact PolyT.decide_eq (PolyT.dedup hl) hl

/-- `subB` of list-valued polynomial-time functions. -/
private theorem B11_subB {α : Type} [Enc α] {a b : α → List ℕ} (ha : PolyT a) (hb : PolyT b) :
    PolyT fun x => subB (a x) (b x) := by
  have hc : PolyT fun p : α × ℕ => (b p.1).contains p.2 :=
    PolyT.contains (b := fun p : α × ℕ => p.2) (l := fun p : α × ℕ => b p.1) (by fun_prop)
      (hb.comp (g := fun p : α × ℕ => p.1) (by fun_prop))
  exact PolyT.all (f := fun x e => (b x).contains e) hc ha

/-- `connB` in context. -/
private theorem B11_connB {α : Type} [Enc α] {I : α → HI} {N : α → List ℕ} (hI : PolyT I)
    (hN : PolyT N) : PolyT fun x => connB (I x) (N x) := by
  have h1 : PolyT fun x => (N x).map (tlI (I x)) := by
    unfold tlI; fun_prop
  have h2 : PolyT fun x => (N x).map (hdI (I x)) := by
    unfold hdI; fun_prop
  unfold connB
  exact PolyT.and' (B11_nodup h1) (B11_nodup h2)

/-- `sameB` in context. -/
private theorem B11_sameB {α : Type} [Enc α] {I : α → HI} {N' N : α → List ℕ} (hI : PolyT I)
    (hN' : PolyT N') (hN : PolyT N) : PolyT fun x => sameB (I x) (N' x) (N x) := by
  have a1 : PolyT fun x => (N' x).map (tlI (I x)) := by
    unfold tlI; fun_prop
  have a2 : PolyT fun x => (N x).map (tlI (I x)) := by
    unfold tlI; fun_prop
  have a3 : PolyT fun x => (N' x).map (hdI (I x)) := by
    unfold hdI; fun_prop
  have a4 : PolyT fun x => (N x).map (hdI (I x)) := by
    unfold hdI; fun_prop
  unfold sameB
  exact PolyT.and' (PolyT.and' (PolyT.and' (B11_subB a1 a2) (B11_subB a2 a1))
    (B11_subB a3 a4)) (B11_subB a4 a3)

/-- `routeOK` in context. -/
private theorem B11_routeOK {α : Type} [Enc α] {I : α → HI} {N : α → List ℕ}
    {ρ : α → List (ℕ × ℕ)} (hI : PolyT I) (hN : PolyT N) (hρ : PolyT ρ) :
    PolyT fun x => routeOK (I x) (N x) (ρ x) := by
  have hM1 : PolyT fun q : α × (ℕ × ℕ) => (N q.1).map (tlI (I q.1)) := by
    unfold tlI; fun_prop
  have hc : PolyT fun q : α × (ℕ × ℕ) => ((N q.1).map (tlI (I q.1))).contains q.2.1 :=
    PolyT.contains (b := fun q : α × (ℕ × ℕ) => q.2.1)
      (l := fun q : α × (ℕ × ℕ) => (N q.1).map (tlI (I q.1))) (by fun_prop) hM1
  have hbeq : PolyT fun q : α × (ℕ × ℕ) => q.2.2 == q.2.1 := by fun_prop
  have hf : PolyT fun q : α × (ℕ × ℕ) =>
      (!((N q.1).map (tlI (I q.1))).contains q.2.1) || (q.2.2 == q.2.1) :=
    PolyT.or' (PolyT.not' hc) hbeq
  unfold routeOK
  exact PolyT.all (f := fun x e => (!((N x).map (tlI (I x))).contains e.1) || (e.2 == e.1)) hf hρ

theorem rhoL_polyT : PolyT fun p : (HI × List ℕ) × ℕ => rhoL p.1.1 p.1.2 p.2 := by
  have hT : PolyT fun p : (HI × List ℕ) × ℕ => p.1.2.map (RingCSP.HSM.tlI p.1.1) := by
    unfold tlI; fun_prop
  have hH : PolyT fun p : (HI × List ℕ) × ℕ => p.1.2.map (hdI p.1.1) := by
    unfold hdI; fun_prop
  have hj : PolyT fun p : (HI × List ℕ) × ℕ => p.2 := by fun_prop
  have hP : PolyT fun p : (HI × List ℕ) × ℕ =>
      RingCSP.Cont.TM.permUnrank p.1.2.length (p.1.2.map (tlI p.1.1)) p.2 :=
    B11_permUnrank_polyT (Unary.of_length (w := fun p : (HI × List ℕ) × ℕ => p.1.2) (by fun_prop))
      hT hj
  exact PolyT.zip hH hP

theorem candOK_polyT :
    PolyT fun p : (HI × List ℕ) × ℕ => candOK p.1.1 p.1.2 (candN p.1.1 p.2) := by
  have hN : PolyT fun p : (HI × List ℕ) × ℕ => candN p.1.1 p.2 :=
    candN_polyT.comp (g := fun p : (HI × List ℕ) × ℕ => (p.1.1, p.2)) (by fun_prop)
  have hI : PolyT fun p : (HI × List ℕ) × ℕ => p.1.1 := by fun_prop
  have hZ : PolyT fun p : (HI × List ℕ) × ℕ => p.1.2 := by fun_prop
  unfold candOK
  exact PolyT.and' (B11_connB hI hN) (B11_subB hZ hN)

theorem rtB_polyT : PolyT fun p : (HI × List ℕ) × ℕ => rtB p.1.1 p.1.2 p.2 := by
  have hI : PolyT fun p : (HI × List ℕ) × ℕ => p.1.1 := by fun_prop
  have hN : PolyT fun p : (HI × List ℕ) × ℕ => p.1.2 := by fun_prop
  have hR : PolyT fun p : (HI × List ℕ) × ℕ => rhoL p.1.1 p.1.2 p.2 := rhoL_polyT
  have hC : PolyT fun p : (HI × List ℕ) × ℕ => complB p.1.1 p.1.2 (rhoL p.1.1 p.1.2 p.2) :=
    complB_polyT.comp (g := fun p : (HI × List ℕ) × ℕ => (p.1.1, p.1.2, rhoL p.1.1 p.1.2 p.2))
      (PolyT.prodMk hI (PolyT.prodMk hN hR))
  unfold rtB
  exact PolyT.and' (B11_routeOK hI hN hR) hC

theorem badB_polyT :
    PolyT fun p : (HI × List ℕ × List (ℕ × ℕ)) × ℕ =>
      badB p.1.1 p.1.2.1 p.1.2.2 (candN p.1.1 p.2) := by
  have hI : PolyT fun p : (HI × List ℕ × List (ℕ × ℕ)) × ℕ => p.1.1 := by fun_prop
  have hN0 : PolyT fun p : (HI × List ℕ × List (ℕ × ℕ)) × ℕ => p.1.2.1 := by fun_prop
  have hρ : PolyT fun p : (HI × List ℕ × List (ℕ × ℕ)) × ℕ => p.1.2.2 := by fun_prop
  have hN : PolyT fun p : (HI × List ℕ × List (ℕ × ℕ)) × ℕ => candN p.1.1 p.2 :=
    candN_polyT.comp (g := fun p : (HI × List ℕ × List (ℕ × ℕ)) × ℕ => (p.1.1, p.2))
      (by fun_prop)
  have hPrec : PolyT fun p : (HI × List ℕ × List (ℕ × ℕ)) × ℕ =>
      precB p.1.1 (candN p.1.1 p.2) p.1.2.1 :=
    precB_polyT.comp (g := fun p : (HI × List ℕ × List (ℕ × ℕ)) × ℕ =>
      (p.1.1, candN p.1.1 p.2, p.1.2.1)) (PolyT.prodMk hI (PolyT.prodMk hN hN0))
  have hComp : PolyT fun p : (HI × List ℕ × List (ℕ × ℕ)) × ℕ =>
      complB p.1.1 (candN p.1.1 p.2) p.1.2.2 :=
    complB_polyT.comp (g := fun p : (HI × List ℕ × List (ℕ × ℕ)) × ℕ =>
      (p.1.1, candN p.1.1 p.2, p.1.2.2)) (PolyT.prodMk hI (PolyT.prodMk hN hρ))
  unfold badB
  exact PolyT.and' (PolyT.and' (PolyT.and' (B11_connB hI hN) (B11_sameB hI hN hN0)) hPrec) hComp

end RingCSP.HSM
