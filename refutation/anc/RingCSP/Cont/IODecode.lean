module

public import RingCSP.Cont.IODefs
public import RingCSP.Group3.Decode

@[expose] public section

namespace RingCSP.Cont

open RingCSPSpec RingCSPSpecUniform RingCSPSpecCont

private theorem IODecode_fold {α : Type} (p : List ℕ → α × List ℕ) (enc : α → List ℕ)
    (hp : ∀ a r', p (enc a ++ r') = (a, r')) (L : List α) (acc : List α) (rest : List ℕ) :
    (List.replicate L.length ()).foldl
      (fun (st : List α × List ℕ) (_ : Unit) => (st.1 ++ [(p st.2).1], (p st.2).2))
      (acc, (L.map enc).flatten ++ rest) = (acc ++ L, rest) := by
  induction L generalizing acc with
  | nil => simp
  | cons c L ih =>
    rw [List.length_cons, List.replicate_succ, List.foldl_cons]
    simp only [List.map_cons, List.flatten_cons, List.append_assoc]
    rw [hp, ih]
    simp

private theorem IODecode_loop {α : Type} (p : List ℕ → α × List ℕ) (enc : α → List ℕ)
    (hp : ∀ a r', p (enc a ++ r') = (a, r')) (hne : ∀ a, (enc a) ≠ []) (L : List α)
    (rest : List ℕ) : loopIO p L.length ((L.map enc).flatten ++ rest) = (L, rest) := by
  have hlen : L.length ≤ ((L.map enc).flatten ++ rest).length := by
    have : L.length ≤ ((L.map enc).flatten).length := by
      induction L with
      | nil => simp
      | cons c L ih =>
        simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons]
        have := List.length_pos_of_ne_nil (hne c)
        have ih' := ih
        omega
    simp only [List.length_append]; omega
  unfold loopIO
  rw [Nat.min_eq_left hlen, IODecode_fold p enc hp]
  simp

private theorem IODecode_group (F : List ℕ) (r : List ℕ) :
    parseGroup ((F.length :: F) ++ r) = (F, r) := by
  simp [parseGroup]

private theorem IODecode_arc (a : ℕ × ℕ × ℕ) (r : List ℕ) :
    parseArc ([a.1, a.2.1, a.2.2] ++ r) = (a, r) := by
  simp [parseArc]

private theorem IODecode_loopGroup (L : List (List ℕ)) (rest : List ℕ) :
    loopIO parseGroup L.length ((L.map fun F => F.length :: F).flatten ++ rest) = (L, rest) :=
  IODecode_loop parseGroup (fun F => F.length :: F) IODecode_group (fun _ => by simp) L rest

private theorem IODecode_loopArc (L : List (ℕ × ℕ × ℕ)) (rest : List ℕ) :
    loopIO parseArc L.length ((L.map fun a => [a.1, a.2.1, a.2.2]).flatten ++ rest) =
      (L, rest) :=
  IODecode_loop parseArc (fun a => [a.1, a.2.1, a.2.2]) IODecode_arc (fun _ => by simp) L rest

private theorem IODecode_sc (a W : ℕ) (sets : List (List ℕ)) (wt : List ℕ) :
    parseSC ([a, W, sets.length] ++ (sets.map fun F => F.length :: F).flatten ++ wt) =
      (a, W, sets, wt) := by
  have h := IODecode_loopGroup sets wt
  simp only [parseSC, List.append_assoc, List.cons_append, List.nil_append, List.headD_cons,
    List.drop_succ_cons, List.drop_zero]
  rw [h]

private theorem IODecode_digRest (G : Digraph) (rest : List ℕ) :
    parseDigRest (G.nats ++ rest) = ((G.n, G.W, G.arcs), rest) := by
  have h := IODecode_loopArc G.arcs rest
  simp only [parseDigRest, Digraph.nats, List.append_assoc, List.cons_append, List.nil_append,
    List.headD_cons, List.drop_succ_cons, List.drop_zero]
  rw [h]

theorem toSC_parseSC (I : SCInst) : toSC (parseSC I.nats) = I := by
  obtain ⟨n, W, sets, wt⟩ := I
  simp only [SCInst.nats]
  rw [IODecode_sc]; rfl

theorem toPack_parseSC (I : PackInst) : toPack (parseSC I.nats) = I := by
  obtain ⟨n, W, sets, wt⟩ := I
  simp only [PackInst.nats]
  rw [IODecode_sc]; rfl

theorem toCov_parseCov (I : CovInst) : toCov (parseCov I.nats) = I := by
  obtain ⟨k, W, u, sets⟩ := I
  have h := IODecode_loopGroup sets []
  rw [List.append_nil] at h
  have e1 : (u ++ [sets.length] ++ (sets.map fun A => A.length :: A).flatten).drop u.length =
      sets.length :: (sets.map fun A => A.length :: A).flatten := by
    rw [List.append_assoc, List.drop_left]; rfl
  have e2 : (u ++ [sets.length] ++ (sets.map fun A => A.length :: A).flatten).take u.length = u := by
    rw [List.append_assoc, List.take_left]
  simp only [CovInst.nats, parseCov, toCov, List.headD_cons, List.drop_succ_cons,
    List.drop_zero, List.cons_append, List.nil_append]
  rw [e1, e2]
  simp [h]

theorem toDig_parseDig (G : Digraph) : toDig (parseDig G.nats) = G := by
  have h := IODecode_digRest G []
  rw [List.append_nil] at h
  simp only [parseDig, toDig, h]

theorem toVDig_parseVDig (I : VDigraph) : toVDig (parseVDig I.nats) = I := by
  obtain ⟨G, vw, dep⟩ := I
  have h := IODecode_digRest G (vw ++ [dep])
  simp only [VDigraph.nats, List.append_assoc, parseVDig, toVDig, toDig]
  rw [h]
  simp

theorem parseOri_nats (b : ℕ) (I : VDigraph) :
    (parseOri (b :: I.nats)).1 = b ∧ toVDig (parseOri (b :: I.nats)).2 = I := by
  refine ⟨rfl, ?_⟩
  simpa [parseOri] using toVDig_parseVDig I

theorem decSC_enc (I : SCInst) : toSC (decSC (encNats I.nats)) = I := by
  simp only [decSC, RingCSP.Group3.decNats_encNats]; exact toSC_parseSC I

theorem decPack_enc (I : PackInst) : toPack (decSC (encNats I.nats)) = I := by
  simp only [decSC, RingCSP.Group3.decNats_encNats]; exact toPack_parseSC I

theorem decCov_enc (I : CovInst) : toCov (decCov (encNats I.nats)) = I := by
  simp only [decCov, RingCSP.Group3.decNats_encNats]; exact toCov_parseCov I

theorem decDig_enc (G : Digraph) : toDig (decDig (encNats G.nats)) = G := by
  simp only [decDig, RingCSP.Group3.decNats_encNats]; exact toDig_parseDig G

theorem decVDig_enc (I : VDigraph) : toVDig (decVDig (encNats I.nats)) = I := by
  simp only [decVDig, RingCSP.Group3.decNats_encNats]; exact toVDig_parseVDig I

theorem decOri_enc (b : ℕ) (I : VDigraph) :
    (decOri (encNats (b :: I.nats))).1 = b ∧ toVDig (decOri (encNats (b :: I.nats))).2 = I := by
  simp only [decOri, RingCSP.Group3.decNats_encNats]; exact parseOri_nats b I

end RingCSP.Cont
