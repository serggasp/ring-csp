import PaperII.Proofs.Enc8BijGMainS07

/-! `enc:bijection` (Part G), vertex part: **the assembly payloads of the encoded vertex part.**
The payloads received at `emb y` in `vpD` are those of the vertices `y'` with `ptr_{y'} = (y, k)`
(`mem_inA_vpD`), carrying the node word of `out_{emb y'}` with the stored records, which are the
record words on `out_{emb y'}` (`recs_compD`); such a node word is decoded back to `out_{emb y'}`
and these records (`decNode_compD`), as `S_{y'}` is connected in `T` and the edges of `T` are
listed in the records. -/

set_option linter.unusedSimpArgs false

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch5.Enc PaperII.Batch6 Enc8PotEmbed Enc8CopyGraph

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)} {r : ORec (keyData x C) (params x)}
  {hb : b ∈ extBranches (keyData x C) (params x)} {hr : r ∈ recs (P := params x) b}
  {𝔣 : (CG b r).Fields} {T : Finset (Fin (CG b r).M1)}
  {tc : (e : Fin (CG b r).M1) → e ∉ T → Codes.Code}

lemma SD_eq (y : Fin (CG b r).nV) : SD hb hr 𝔣 T y = Tr.sm (embO hb hr) ((asmA hb hr 𝔣 T).S y) := rfl

/-- `out` of `compD`. -/
lemma out_compD (hT : T ∈ CopyData.STC (CG b r)) (y : Fin (CG b r).nV) :
    (compD hb hr 𝔣 T tc y).out (emb hb hr y) = Tr.sm (embO hb hr) ((asmA hb hr 𝔣 T).S y) := by
  rw [compD_eq, asmData_out_S hT, compA_S]

/-- The stored records of `compD` are the record words on `S_y`. -/
lemma recs_compD (y : Fin (CG b r).nV) (z : PV x C b) :
    (compD hb hr 𝔣 T tc y).recs z = if z ∈ SD hb hr 𝔣 T y then recW hb hr 𝔣 T tc z else [] := by
  unfold CompG.recs compD
  simp only
  split_ifs
  · exact bwOf_toL (recW_le 𝔣 T tc z)
  · rfl

lemma ptr_compD (hT : T ∈ CopyData.STC (CG b r)) (y : Fin (CG b r).nV) {p : PV x C b}
    {kk : Fin (KmaxG x + 1)} :
    (compD hb hr 𝔣 T tc y).ptr = some (p, kk) ↔
      ∃ q, (asmA hb hr 𝔣 T).ptr y = some (q, (kk : ℕ)) ∧ emb hb hr q = p := by
  rw [compD_eq]; exact asmData_ptr hT _ _ y

/-- **The assembly payloads received at `emb y` in `vpD`.** -/
lemma mem_inA_vpD (hc : CodesOK T tc) (hT : T ∈ CopyData.STC (CG b r)) (z : PV x C b)
    (m : PV x C b × ℕ × List Bool) :
    m ∈ inA (vpD hb hr 𝔣 T tc) z ↔ ∃ y y', emb hb hr y = z ∧ ∃ kk : Fin (KmaxG x + 1),
      (asmA hb hr 𝔣 T).ptr y' = some (y, (kk : ℕ)) ∧
      m = (emb hb hr y', (kk : ℕ), nodeWordG b (emb hb hr y') ((compD hb hr 𝔣 T tc y').out (emb hb hr y'))
        (compD hb hr 𝔣 T tc y').recs) := by
  rw [mem_inA]
  constructor
  · rintro ⟨z', val, hv, kk, hp, rfl⟩
    obtain ⟨y', rfl, hval⟩ := vAt_vpD_some hc hT hv
    rw [hval] at hp ⊢
    obtain ⟨q, hq, rfl⟩ := (ptr_compD hT y').1 hp
    exact ⟨q, y', rfl, kk, hq, rfl⟩
  · rintro ⟨y, y', rfl, kk, hq, rfl⟩
    obtain ⟨val, hv, hval⟩ := vAt_vpD_emb hc hT y' (𝔣 := 𝔣) (tc := tc)
    refine ⟨_, val, hv, kk, ?_, ?_⟩
    · rw [hval]; exact (ptr_compD hT y').2 ⟨y, hq, rfl⟩
    · rw [hval]

/-- Connectivity of `S_y` in `T`. -/
lemma asm_reach (hT : T ∈ CopyData.STC (CG b r)) (y : Fin (CG b r).nV) :
    ∀ a0 ∈ (asmA hb hr 𝔣 T).S y, ∀ a1 ∈ (asmA hb hr 𝔣 T).S y,
      (Expo.restr ((CG b r).gr T) ((asmA hb hr 𝔣 T).S y)).Reachable a0 a1 := by
  obtain ⟨-, -, hA2, hA3, -, -⟩ := (asmData_facts hb hr 𝔣 hT).1
  intro a0 ha0 a1 ha1
  by_cases hact : (asmA hb hr 𝔣 T).act y = true
  · exact (hA3 y hact).2.2.2.1.1.2 a0 ha0 a1 ha1
  · rw [(hA2 y (by simpa using hact)).1, mem_singleton] at ha0 ha1
    rw [ha0, ha1]

/-- The neighbours listed by a genuine record. -/
lemma mem_nbrsW (hc : CodesOK T tc) {a c : Fin (CG b r).nV} {s : ESlot}
    (h : CG.cnb (CG b r) a s = some c) :
    emb hb hr c ∈ nbrsW (emb hb hr a) (recWordG (emb hb hr a) (recD hb hr 𝔣 T tc a)) := by
  unfold nbrsW
  rw [decRecG_recWordG (recD_WF hb hr hc a) (recD_full hb hr 𝔣 T tc a)]
  simp only [List.mem_filterMap]
  exact ⟨s, slot_mem hb hr (by rw [h]; rfl), by simp [recD, nbE, h]⟩

lemma gr_cnb {a c : Fin (CG b r).nV} (h : ((CG b r).gr T).Adj a c) :
    ∃ s, CG.cnb (CG b r) a s = some c := by
  rw [CG.gr_adj] at h
  obtain ⟨e, -, he⟩ := h
  obtain ⟨s, hs, -⟩ := exists_slot he.symm
  exact ⟨s, hs⟩

/-- Walks of `T[S']` are walks along the neighbours listed by the genuine records. -/
lemma reach_lift (hc : CodesOK T tc) (S' : Finset (Fin (CG b r).nV)) (rw : PV x C b → List Bool)
    (hrw : ∀ a ∈ S', rw (emb hb hr a) = recWordG (emb hb hr a) (recD hb hr 𝔣 T tc a))
    {a0 a1 : Fin (CG b r).nV} (w : (Expo.restr ((CG b r).gr T) S').Walk a0 a1) :
    Relation.ReflTransGen (fun a c => c ∈ Tr.sm (embO hb hr) S' ∧ c ∈ nbrsW a (rw a))
      (emb hb hr a0) (emb hb hr a1) := by
  induction w with
  | nil => exact Relation.ReflTransGen.refl
  | @cons u v w' hadj p ih =>
    rw [PaperII.Batch6.CentroidsProof.restr_adj] at hadj
    refine Relation.ReflTransGen.head ⟨(mem_smE S').2 hadj.2.2, ?_⟩ ih
    rw [hrw u hadj.2.1]
    obtain ⟨s, hs⟩ := gr_cnb hadj.1
    exact mem_nbrsW hc hs

/-- **The node word of `compD y` is decoded back.** -/
lemma decNode_compD (hc : CodesOK T tc) (hT : T ∈ CopyData.STC (CG b r)) (y : Fin (CG b r).nV) :
    decNodeG (emb hb hr y) (nodeWordG b (emb hb hr y) ((compD hb hr 𝔣 T tc y).out (emb hb hr y))
      (compD hb hr 𝔣 T tc y).recs) =
      some ((compD hb hr 𝔣 T tc y).out (emb hb hr y), (compD hb hr 𝔣 T tc y).recs) := by
  have hwf := ((asmData_facts hb hr 𝔣 hT).1.1 y).1
  rw [out_compD hT]
  have hrecs : ∀ a ∈ (asmA hb hr 𝔣 T).S y, (compD hb hr 𝔣 T tc y).recs (emb hb hr a) =
      recWordG (emb hb hr a) (recD hb hr 𝔣 T tc a) := by
    intro a ha
    rw [recs_compD, SD_eq, if_pos ((mem_smE _).2 ha), recW_emb]
  apply decNodeG_nodeWordG
  · exact (mem_smE _).2 hwf
  · intro z hz
    obtain ⟨a1, ha1, rfl⟩ := (mem_smE' _).1 hz
    obtain ⟨w⟩ := asm_reach (hb := hb) (hr := hr) (𝔣 := 𝔣) hT y y hwf a1 ha1
    exact reach_lift hc _ _ hrecs w
  · intro z hz
    obtain ⟨a, ha, rfl⟩ := (mem_smE' _).1 hz
    rw [hrecs a ha, decRecG_recWordG (recD_WF hb hr hc a) (recD_full hb hr 𝔣 T tc a)]; rfl
  · intro z hz
    rw [recs_compD, SD_eq, if_neg hz]

end

end PaperII.Batch8.G.BijG

#print axioms PaperII.Batch8.G.BijG.mem_inA_vpD
#print axioms PaperII.Batch8.G.BijG.decNode_compD
