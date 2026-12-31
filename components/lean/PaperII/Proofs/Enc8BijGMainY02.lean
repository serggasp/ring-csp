import PaperII.Proofs.Enc8BijGMainY01
import PaperII.Proofs.Enc7TreeII1
import PaperII.Proofs.Enc8BijGMainLenAsmB
import PaperII.Proofs.Enc8BijGMainZ01

/-! `enc:bijection` (Part G), vertex part: **the encoding of a vertex datum.** For `𝔯 ∈ 𝓡_𝔟`,
fields `𝔣`, an edge set `T` and codes, the canonical assembly data of `enc:assembly-fixed` on
`Γ(𝔟,𝔯)` for the frame `frD 𝔣` (ranks in `V^pot(𝔟)`), `T`, `ℓ_0 = 1` and `B_e` (`asmA`), and the
local values at the potential vertices: at `emb y` the primary fields `primD` and the computed
fields `compD` (copy of the incoming edge payload, the record, the assembly data mapped to
`V^pot(𝔟)`, the stored records, the local free count `F_loc` of the piece at a host); nothing at a
potential vertex outside the image. The vertex part `vpD` holds these values (where they have the
shapes of the local values), and the relations of the item edges of the test pairs of `U` at the
test cells. The encoding of a vertex datum is the candidate `XN 𝔣 T` with `vpD` (`encV`). -/

set_option linter.unusedSimpArgs false

namespace PaperII.Batch8.G.BijG

open Finset PaperII.Batch5.Enc PaperII.Batch6 Enc8PotEmbed Enc8CopyGraph

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ} {b : ExtBranch (keyData x C)} {r : ORec (keyData x C) (params x)}

/-! ### Bounded words -/

/-- A word as a bounded word (the empty word if it is too long). -/
def bwOf (m : ℕ) (l : List Bool) : Batch7.PF.BW m :=
  if h : l.length ≤ m then Batch7.Proofs.TreePart.BW.ofList l h else Batch7.PF.BW.nil m

lemma bwOf_toL {m : ℕ} {l : List Bool} (h : l.length ≤ m) : (bwOf m l).toL = l := by
  unfold bwOf; rw [dif_pos h]; exact Batch7.Proofs.TreePart.BW.toL_ofList l h

/-! ### Default values -/

variable (x C) in
/-- The default primary fields. -/
def primDflt : PrimG x C := ⟨EI.dflt x C, none, none⟩

/-- The default computed fields at `z`. -/
def compDflt (z : PV x C b) : CompG b :=
  ⟨none, Batch7.PF.BW.nil _, false, {z}, fun _ => Batch7.PF.BW.nil _, none, ⟨0, by omega⟩⟩

lemma primDflt_shape (z : PV x C b) : PrimShapeG z (primDflt x C) := by
  refine ⟨?_, fun _ => ⟨rfl, rfl⟩⟩
  cases desSlot z with
  | none => rfl
  | some s => exact ⟨by simp [EI.dflt, primDflt], fun _ => ⟨rfl, rfl⟩⟩

lemma compDflt_shape (z : PV x C b) (hm : pMass z ≤ (params x).Be) : CompShapeG z (compDflt z) := by
  refine ⟨fun _ => rfl, Finset.mem_singleton_self z, ?_, ?_, fun h => absurd h (by simp [compDflt]),
    fun w hw => rfl, fun p kk h => absurd h (by simp [compDflt])⟩
  · simp only [compDflt, massG, Finset.sum_singleton]; exact hm
  · intro a ha a' ha'
    simp only [compDflt, Finset.mem_singleton] at ha ha'
    subst ha ha'; exact SimpleGraph.Reachable.refl _

/-- The default local value of a vertex of mass at most `B_e`. -/
def valDflt (z : PV x C b) (hm : pMass z ≤ (params x).Be) : VValG b z :=
  ⟨(primDflt x C, compDflt z), primDflt_shape z, compDflt_shape z hm⟩

lemma pMass_kind1 {z : PV x C b} (hk : pKind z = 1) : pMass z = 1 := by
  unfold pMass potMass pcode keyCode
  have : (pkey z).getD 0 0 = 1 := hk
  simp only [this]; rfl

lemma pMass_port_le (z : PV x C b) (hk : pKind z = 1) : pMass z ≤ (params x).Be := by
  rw [pMass_kind1 hk]; exact Be_pos' x

/-! ### The assembly data and the computed fields -/

variable (hb : b ∈ extBranches (keyData x C) (params x)) (hr : r ∈ recs (P := params x) b)

variable (𝔣 : (CG b r).Fields) (T : Finset (Fin (CG b r).M1))
  (tc : (e : Fin (CG b r).M1) → e ∉ T → Codes.Code)

/-- The preimage of a potential vertex in `Γ(𝔟,𝔯)`. -/
def preE (z : PV x C b) : Option (Fin (CG b r).nV) := Tr.pre (embO hb hr) z

/-- The record word at a potential vertex (empty outside the image). -/
def recW (z : PV x C b) : List Bool :=
  (preE hb hr z).elim [] fun y => recWordG (emb hb hr y) (recD hb hr 𝔣 T tc y)

/-- `y` hosts a piece. -/
def HostY (y : Fin (CG b r).nV) : Prop :=
  ∃ Q, Expo.IsHost (frD hb hr 𝔣) ((CG b r).gr T) (params x).Be Q y

/-- The local free count at `y`: `F_loc` of its piece at a host, `0` elsewhere. -/
def FvY (y : Fin (CG b r).nV) : ℕ :=
  if HostY hb hr 𝔣 T y then
    Expo.Floc (frD hb hr 𝔣) ((CG b r).gr T) (params x).Be (CG b r).D
      (Expo.pieceOf (frD hb hr 𝔣) ((CG b r).gr T) (params x).Be y)
  else 0

/-- The stored set of `y`, in `V^pot(𝔟)`. -/
def SD (y : Fin (CG b r).nV) : Finset (PV x C b) := Tr.sm (embO hb hr) ((asmA hb hr 𝔣 T).S y)

/-- **The computed fields at `emb y`.** -/
def compD (y : Fin (CG b r).nV) : CompG b where
  copy := (incSlot (emb hb hr y)).map fun s =>
    bwOf _ (payWordG s ((recD hb hr 𝔣 T tc y).inc.getD (EI.dflt x C)))
  rcd := bwOf _ (recW hb hr 𝔣 T tc (emb hb hr y))
  act := (asmA hb hr 𝔣 T).act y
  S := SD hb hr 𝔣 T y
  srec := fun z => if z ∈ SD hb hr 𝔣 T y then bwOf _ (recW hb hr 𝔣 T tc z) else Batch7.PF.BW.nil _
  ptr := ((asmA hb hr 𝔣 T).ptr y).map fun q => (emb hb hr q.1, ⟨min q.2 (KmaxG x), by omega⟩)
  Fv := ⟨min (FvY hb hr 𝔣 T y) (DG x C * (params x).Be), by omega⟩

/-- The primary fields at a potential vertex. -/
def primAt (z : PV x C b) : PrimG x C := (preE hb hr z).elim (primDflt x C) (primD hb hr 𝔣 T tc)

/-- The computed fields at a potential vertex. -/
def compAt (z : PV x C b) : CompG b := (preE hb hr z).elim (compDflt z) (compD hb hr 𝔣 T tc)

/-- The local value at a potential vertex (if its fields have the shapes). -/
def valAt (z : PV x C b) : Option (VValG b z) :=
  if h : PrimShapeG z (primAt hb hr 𝔣 T tc z) ∧ CompShapeG z (compAt hb hr 𝔣 T tc z) then
    some ⟨(primAt hb hr 𝔣 T tc z, compAt hb hr 𝔣 T tc z), h⟩ else none

/-- The vertex slots of a task cell: the values of the vertices of `Γ(𝔟,𝔯)`. -/
def vsD (v : Fin (keyData x C).n) : VS b v := fun z =>
  if (preE hb hr z.1).isSome then valAt hb hr 𝔣 T tc z.1 else none

/-- The value of a port cell. -/
def pxD (p : ℕ) : PX b p := fun z =>
  match valAt hb hr 𝔣 T tc z.1 with
  | some v => v
  | none => valDflt z.1 (pMass_port_le z.1 z.2.1)

/-- The relation at a test cell `u`: that of the item edge of the test pair `r' - |U| + u`, from
the port cell of its first port. -/
def relD (u : Fin x.U.card) : Batch7.PF.Rel :=
  if _h : 2 * ((keyData x C).r' - x.U.card + (u : ℕ)) < 2 * (keyData x C).r' then
    match portV (b := b) (2 * ((keyData x C).r' - x.U.card + (u : ℕ))) with
    | some zz => ocG (pxD hb hr 𝔣 T tc (2 * ((keyData x C).r' - x.U.card + (u : ℕ))) zz).1.1.own
    | none => .eq
  else .eq

/-- **The vertex part of a vertex datum.** -/
def vpD : VP b :=
  (fun v => vsD hb hr 𝔣 T tc v, fun p => pxD hb hr 𝔣 T tc p, relD hb hr 𝔣 T tc)

/-! ### The encoding -/

variable {hb hr}

lemma preE_emb (y : Fin (CG b r).nV) : preE hb hr (emb hb hr y) = some y :=
  Tr.pre_e (e := embO hb hr) y

lemma preE_some {z : PV x C b} {y : Fin (CG b r).nV} (h : preE hb hr z = some y) : emb hb hr y = z := by
  unfold preE Tr.pre at h
  split_ifs at h with h1
  cases h; exact h1.choose_spec

lemma preE_none {z : PV x C b} (h : preE hb hr z = none) (y : Fin (CG b r).nV) : emb hb hr y ≠ z := by
  intro he; rw [← he, preE_emb] at h; cases h

lemma primAt_emb (y : Fin (CG b r).nV) : primAt hb hr 𝔣 T tc (emb hb hr y) = primD hb hr 𝔣 T tc y := by
  simp only [primAt, preE_emb, Option.elim_some]

lemma compAt_emb (y : Fin (CG b r).nV) : compAt hb hr 𝔣 T tc (emb hb hr y) = compD hb hr 𝔣 T tc y := by
  simp only [compAt, preE_emb, Option.elim_some]

lemma recW_emb (y : Fin (CG b r).nV) :
    recW hb hr 𝔣 T tc (emb hb hr y) = recWordG (emb hb hr y) (recD hb hr 𝔣 T tc y) := by
  simp only [recW, preE_emb, Option.elim_some]

variable (hb)

/-- A default candidate. -/
def candDflt : Expo.Cand (nPV x C b) := ⟨∅, fun _ => 0, fun _ => false, ∅, ∅, fun _ _ => .none⟩

/-- A default vertex part. -/
def vpDflt : VP b :=
  (fun _ _ => none, fun _ z => valDflt z.1 (pMass_port_le z.1 z.2.1), fun _ => .eq)

/-- **The encoding of a vertex datum**: the candidate `XN 𝔣 T` and the vertex part `vpD`. -/
def encV (d : VertD x C b) : Expo.Cand (nPV x C b) × VP b :=
  if hr : d.r ∈ recs (P := params x) b then (XN hb hr d.f d.T, vpD hb hr d.f d.T d.tc)
  else (candDflt, vpDflt)

lemma encV_eq (d : VertD x C b) (hr : d.r ∈ recs (P := params x) b) :
    encV hb d = (XN hb hr d.f d.T, vpD hb hr d.f d.T d.tc) := by
  unfold encV; rw [dif_pos hr]

end

end PaperII.Batch8.G.BijG
