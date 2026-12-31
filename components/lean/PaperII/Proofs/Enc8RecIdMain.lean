/-
Paper II, Appendix A, Part G: proof of `enc:record-identity` (`PaperII.Batch8.G.RecordIdentityM`),
final part: the contribution of a zero-error record is the field sum of its copy graph
`Γ(𝔟,𝔯)` (`stepD`, from the record identity of a general copy graph and the values `ϖ(𝔣)`,
`a_U(𝔣)` of an extending assignment), and the assembly with steps A-C of `Enc8RecId`. Does not
depend on `TandonHyp`.
-/
import PaperII.Proofs.Enc8RecId

namespace PaperII.Batch8

namespace G

namespace Enc8RecId

open Finset PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6

open Classical

noncomputable section

variable {x : RedInput} {B C : ℕ} {b : ExtBranch (keyData x C)}
  {r : ORec (keyData x C) (params x)}

/-! ### The items of `Γ(𝔟,𝔯)` -/

lemma tests_len : (keyData x C).tests.length = (Batch7.PF.tests x).length :=
  List.length_map _

lemma items_eq : (copyData x C b r).items =
    (keyData x C).tests ++ (retList x C b r).map (fun e => (e.tail, e.head)) := rfl

lemma nPerm_eq : (copyData x C b r).nPerm = (Batch7.PF.tests x).length := tests_len

lemma nI_eq : (copyData x C b r).nI = (keyData x C).tests.length + (retList x C b r).length := by
  show (copyData x C b r).items.length = _
  erw [items_eq, List.length_append]
  congr 1
  exact List.length_map _

lemma tests_le_nI : (Batch7.PF.tests x).length ≤ (copyData x C b r).nI := by
  have e := nI_eq (x := x) (C := C) (b := b) (r := r)
  have e2 := tests_len (x := x) (C := C)
  omega

lemma getElem_app_left {α : Type*} (l1 l2 : List α) (i : ℕ) (hi : i < l1.length)
    (h : i < (l1 ++ l2).length) : (l1 ++ l2)[i] = l1[i] := List.getElem_append_left hi

lemma getElem_app_map {α β : Type*} (l1 : List α) (l2 : List β) (f : β → α) (i : ℕ)
    (hi : l1.length ≤ i) (h : i < (l1 ++ l2.map f).length) :
    (l1 ++ l2.map f)[i] = f (l2[i - l1.length]'(by simp at h; omega)) := by
  rw [List.getElem_append_right hi]; simp

lemma getElem_app_map' {α β : Type*} (l1 : List α) (l2 : List β) (f : β → α) (j : ℕ)
    (hj : j < l2.length) (h : l1.length + j < (l1 ++ l2.map f).length) :
    (l1 ++ l2.map f)[l1.length + j] = f l2[j] := by
  rw [getElem_app_map l1 l2 f _ (by omega) h]; simp

lemma items_test (i : Fin (copyData x C b r).nI) (ht : (i : ℕ) < (Batch7.PF.tests x).length) :
    (copyData x C b r).items.get i =
      (((Batch7.PF.tests x).get ⟨i, ht⟩).1, ((Batch7.PF.tests x).get ⟨i, ht⟩).2.1) := by
  have h1 := getElem_app_left (keyData x C).tests
    ((retList x C b r).map fun e : RArc (keyData x C).n => (e.tail, e.head))
    i (lt_of_lt_of_eq ht tests_len.symm) (by have := i.2; exact this)
  have h2 : ((keyData x C).tests)[(i : ℕ)]'(lt_of_lt_of_eq ht tests_len.symm) =
      (((Batch7.PF.tests x).get ⟨i, ht⟩).1, ((Batch7.PF.tests x).get ⟨i, ht⟩).2.1) := by
    show ((testsD x).map fun t => (t.1, t.2.1))[(i : ℕ)]'(by rw [List.length_map]; exact ht) = _
    simp only [List.getElem_map]
    rfl
  exact h1.trans h2

lemma items_ret (i : Fin (copyData x C b r).nI) (hi : (copyData x C b r).nPerm ≤ i) :
    ∃ e ∈ retained (P := params x) b r, (copyData x C b r).items.get i = (e.tail, e.head) := by
  have hl : (keyData x C).tests.length ≤ i := hi
  have h' : (i : ℕ) < (keyData x C).tests.length + (retList x C b r).length := by
    have := i.2
    have e := nI_eq (x := x) (C := C) (b := b) (r := r)
    omega
  refine ⟨(retList x C b r)[(i : ℕ) - (keyData x C).tests.length]'(by omega),
    Enc8PotEmbed.mem_retList (List.getElem_mem _), ?_⟩
  exact getElem_app_map (keyData x C).tests (retList x C b r) (fun e => (e.tail, e.head)) i hl i.2

lemma ret_item {e : RArc (keyData x C).n} (he : e ∈ retained (P := params x) b r) :
    ∃ i : Fin (copyData x C b r).nI, (copyData x C b r).nPerm ≤ i ∧
      (copyData x C b r).items.get i = (e.tail, e.head) := by
  have hm : e ∈ retList x C b r := by
    unfold retList
    exact (List.mem_mergeSort).2 (Finset.mem_toList.2 he)
  obtain ⟨j, hj, hje⟩ := List.getElem_of_mem hm
  have hlen : (keyData x C).tests.length + j < (copyData x C b r).nI := by
    have e := nI_eq (x := x) (C := C) (b := b) (r := r)
    omega
  refine ⟨⟨(keyData x C).tests.length + j, hlen⟩, Nat.le_add_right _ _, ?_⟩
  have := getElem_app_map' (keyData x C).tests (retList x C b r) (fun e => (e.tail, e.head)) j hj hlen
  rw [hje] at this
  exact this

lemma mem_filter' {α : Type*} {s : Finset α} {p : α → Prop} {inst : DecidablePred p} {a : α} :
    a ∈ @Finset.filter α p inst s ↔ a ∈ s ∧ p a := @Finset.mem_filter α p inst s a

/-! ### Values of an extending assignment -/

lemma relG (hH : x.Hyp B C) {a : Fin (keyData x C).n → ℤ} (ha : a ∈ asgK x C)
    (𝔣 : (copyData x C b r).Fields) (hext : (copyData x C b r).Extends 𝔣 (Batch7.PF.κ x a))
    (i : Fin (copyData x C b r).nI)
    (hne : ((copyData x C b r).items.get i).1 ≠ ((copyData x C b r).items.get i).2) :
    Batch7.PF.relOf (a ((copyData x C b r).items.get i).1) (a ((copyData x C b r).items.get i).2) =
      CopyData.oc 𝔣 i := by
  have hf := FirstDiffProof.nfFirstDiffM x B C hH (NF.tieRank x) (Batch7.Proofs.tieRank_spec x)
    a ha _ _ hne
  obtain ⟨-, -, h3⟩ := hf
  obtain ⟨hfd, hb⟩ := hext.1 i
  obtain ⟨⟨r1, r2⟩, hne', hbef⟩ := fd_some.1 hfd
  have := h3 ((𝔣.j i : ℕ) + 1) (Finset.mem_Icc.2 ⟨r1, r2⟩) hne'
    (fun j' hj' hlt => hbef j' (Finset.mem_Icc.1 hj').1 hlt)
  obtain ⟨-, hlo, hhi⟩ := this
  have hb' : NF.digit (NF.D x C) (NF.key x (NF.tieRank x) a ((copyData x C b r).items.get i).1)
      ((𝔣.j i : ℕ) + 1) = 𝔣.b i := hb
  unfold CopyData.oc Batch7.PF.relOf
  by_cases hD : NF.Dval x C < (𝔣.j i : ℕ) + 1
  · have e := hhi hD
    have hD' : (copyData x C b r).Dval < (𝔣.j i : ℕ) + 1 := hD
    rw [if_pos hD', if_neg (by omega), if_pos e]
  · obtain ⟨hne'', hlt⟩ := hlo (by omega)
    have hD' : ¬ (copyData x C b r).Dval < (𝔣.j i : ℕ) + 1 := hD
    simp only [hD', if_false]
    rw [hb'] at hlt
    cases hbi : 𝔣.b i
    · rw [hbi] at hlt; rw [if_pos (hlt.2 rfl)]; simp
    · rw [hbi] at hlt
      have : ¬ a ((copyData x C b r).items.get i).1 < a ((copyData x C b r).items.get i).2 :=
        fun h => by simpa using hlt.1 h
      rw [if_neg this, if_neg hne'']; simp

lemma wcons_eqG (hH : x.Hyp B C) (hD : NF.Defined x)
    (hb : b ∈ extBranches (keyData x C) (params x)) (hr : r ∈ recs (P := params x) b)
    {a : Fin (keyData x C).n → ℤ} (ha : a ∈ asgK x C)
    (𝔣 : (copyData x C b r).Fields) (hext : (copyData x C b r).Extends 𝔣 (Batch7.PF.κ x a)) :
    Batch7.PF.wcons x a = varpiG x C b r 𝔣 := by
  have hI := Enc8Naming.items_ne hb hr
  have hrel : ∀ (t : Fin (Batch7.PF.tests x).length) (ht : (t : ℕ) < (copyData x C b r).nI),
      Batch7.PF.relOf (a ((Batch7.PF.tests x).get t).1) (a ((Batch7.PF.tests x).get t).2.1) =
        CopyData.oc 𝔣 ⟨t, ht⟩ := by
    intro t ht
    have h1 := items_test (b := b) (r := r) ⟨t, ht⟩ t.2
    have := relG hH ha 𝔣 hext ⟨t, ht⟩ (hI _ (List.get_mem _ _))
    rw [h1] at this
    exact this
  unfold Batch7.PF.wcons varpiG
  rw [← Fin.prod_univ_fun_getElem]
  apply Finset.prod_congr rfl
  intro c _
  dsimp only
  split_ifs with hex
  · obtain ⟨hm, hr2⟩ := hex.choose_spec
    symm
    apply Batch7.Proofs.varpiWellDefinedM x hD c
      (fun t => Batch7.PF.relOf (a ((Batch7.PF.tests x).get t).1) (a ((Batch7.PF.tests x).get t).2.1))
      _ hm _ (Batch7.Proofs.Count.scopeBox_mem (x := x) ha _)
    intro t ht h1 h2
    have htc := (Finset.mem_filter.1 ht).2
    have hlt : (t : ℕ) < (copyData x C b r).nI := lt_of_lt_of_le t.2 tests_le_nI
    refine ⟨?_, rfl⟩
    have := hr2 t (List.mem_filter.2 ⟨List.mem_finRange _, decide_eq_true htc⟩) h1 h2 hlt
    exact this.trans (hrel t hlt).symm
  · exfalso
    apply hex
    refine ⟨fun y => a y.1, Batch7.Proofs.Count.scopeBox_mem (x := x) ha _, fun t _ h1 h2 ht => ?_⟩
    exact hrel t ht

lemma restrU_eqG (hH : x.Hyp B C)
    (hb : b ∈ extBranches (keyData x C) (params x)) (hr : r ∈ recs (P := params x) b)
    {a : Fin (keyData x C).n → ℤ} (ha : a ∈ asgK x C)
    (𝔣 : (copyData x C b r).Fields) (hext : (copyData x C b r).Extends 𝔣 (Batch7.PF.κ x a)) :
    Batch7.PF.restrU x a = aUG x C b r 𝔣 := by
  have hI := Enc8Naming.items_ne hb hr
  funext i
  unfold Batch7.PF.restrU aUG
  have hlen : (Batch7.PF.tests x).length - Batch7.PF.k x + i < (Batch7.PF.tests x).length := by
    simp only [Batch7.PF.tests, List.length_append, List.length_ofFn]; omega
  have hr' : (keyData x C).r' = (Batch7.PF.tests x).length := tests_len
  have hlt : (keyData x C).r' - x.U.card + (i : ℕ) < (copyData x C b r).nI := by
    have := tests_le_nI (x := x) (C := C) (b := b) (r := r)
    rw [hr']; exact lt_of_lt_of_le hlen this
  rw [dif_pos hlt]
  have hrel := relG hH ha 𝔣 hext ⟨_, hlt⟩ (hI _ (List.get_mem _ _))
  have hti : ((keyData x C).r' - x.U.card + (i : ℕ)) < (Batch7.PF.tests x).length := by
    rw [hr']; exact hlen
  rw [items_test _ hti] at hrel
  have e : (⟨(keyData x C).r' - x.U.card + (i : ℕ), hti⟩ : Fin (Batch7.PF.tests x).length) =
      ⟨(Batch7.PF.tests x).length - Batch7.PF.k x + i, hlen⟩ := by
    ext; simp only; rw [hr']
  rw [e, Batch7.Proofs.Count.tests_get_U i hlen] at hrel
  simp only at hrel
  rw [← hrel]
  have ha' := Batch7.Proofs.Count.mem_asg.1 ha
  have hb0 := ha' (NF.bot x)
  have hu := ha' (Batch7.PF.uT x i)
  have hlb : NF.lo1 x (NF.bot x) = 0 := by unfold NF.lo1 NF.bot; simp
  have hhb : NF.hi1 x (NF.bot x) = 0 := by unfold NF.hi1 NF.bot; simp
  have hU := hH.2.2.2 _ (x.uIso i).2
  have hlu : NF.lo1 x (Batch7.PF.uT x i) = 0 := by
    unfold Batch7.PF.uT NF.lo1 NF.old; simp only [Fin.is_lt, dite_true]; exact hU.1
  have hhu : NF.hi1 x (Batch7.PF.uT x i) = 1 := by
    unfold Batch7.PF.uT NF.hi1 NF.old; simp only [Fin.is_lt, dite_true]; exact hU.2
  rw [hlb, hhb] at hb0
  rw [hlu, hhu] at hu
  have hb00 : a (NF.bot x) = 0 := by push_cast at hb0; omega
  rw [hb00]
  unfold Batch7.PF.relOf
  push_cast at hu
  rcases (show a (Batch7.PF.uT x i) = 0 ∨ a (Batch7.PF.uT x i) = 1 by omega) with h | h <;> simp [h]

/-! ### Key vectors and assignments -/

lemma key_props (hb : b ∈ extBranches (keyData x C) (params x))
    {k : Fin (keyData x C).n → ℕ} (hk : k ∈ keys (copyData x C b r))
    (hle : ∀ v, (αb (params x) b v).toNat ≤ k v ∧ k v ≤ (ωb (params x) b v).toNat) :
    Batch7.Proofs.Count.aOf k ∈ asgK x C ∧ Batch7.PF.κ x (Batch7.Proofs.Count.aOf k) = k ∧
      InFinal (params x) b (Batch7.Proofs.Count.aOf k) := by
  obtain ⟨hlt, htie⟩ := mem_keys.1 hk
  have hmod : ∀ v, k v % 2 ^ Batch7.PF.Di x = Batch7.PF.ι x v :=
    fun v => Batch7.Proofs.Count.mod_of_tie (C := C) v (fun i h1 h2 => htie v i h1 h2)
  have hkey := Batch7.Proofs.Count.key_aOf hmod
  have hint : ∀ v, ((k v : ℕ) : ℤ) ∈ endAllowed (params x) b v := by
    intro v
    have r1 := endAllowed_range (αb_mem hb v)
    have r2 := endAllowed_range (ωb_mem hb v)
    have ht : ((k v : ℕ) : ℤ) % 2 ^ (keyData x C).Dι = (keyData x C).ι v := by
      have := hmod v
      show ((k v : ℕ) : ℤ) % 2 ^ NF.Diota x = (NF.tieRank x v : ℤ)
      exact_mod_cast this
    have hl : ((k v : ℕ) : ℤ) < 2 ^ (keyData x C).D := by exact_mod_cast hlt v
    refine (inFinal_iff hb v _ (by positivity) hl ht).1 ⟨?_, ?_⟩
    · have := (hle v).1; omega
    · have := (hle v).2; omega
  have hle' : ∀ v, Batch7.PF.α x v ≤ k v ∧ k v ≤ Batch7.PF.ω x v := by
    intro v
    have := (endAllowed_init hb (hint v)).1
    unfold KeyData.α KeyData.ω at this
    unfold Batch7.PF.α Batch7.PF.ω
    change ((NF.lo1 x v : ℕ) : ℤ) * 2 ^ NF.Diota x + (NF.tieRank x v : ℤ) ≤ (k v : ℤ) ∧
      (k v : ℤ) ≤ ((NF.hi1 x v : ℕ) : ℤ) * 2 ^ NF.Diota x + (NF.tieRank x v : ℤ) at this
    constructor
    · have h := this.1; exact_mod_cast h
    · have h := this.2; exact_mod_cast h
  have ha := Batch7.Proofs.Count.aOf_mem hmod hle'
  refine ⟨ha, hkey, fun v => ?_⟩
  have hkv : (keyData x C).key (Batch7.Proofs.Count.aOf k) v = ((k v : ℕ) : ℤ) := by
    rw [key_eq ha, hkey]
  rw [hkv]
  have hlt' : ((k v : ℕ) : ℤ) < 2 ^ (keyData x C).D := by exact_mod_cast hlt v
  have ht : ((k v : ℕ) : ℤ) % 2 ^ (keyData x C).Dι = (keyData x C).ι v := by
    have := hmod v
    show ((k v : ℕ) : ℤ) % 2 ^ NF.Diota x = (NF.tieRank x v : ℤ)
    exact_mod_cast this
  exact (inFinal_iff hb v _ (by positivity) hlt' ht).2 (hint v)

lemma aOf_key {a : Fin (keyData x C).n → ℤ} (ha : a ∈ asgK x C) :
    Batch7.Proofs.Count.aOf (Batch7.PF.κ x a) = a := by
  funext v
  have h0 := Batch7.Proofs.Count.assign_nonneg' (x := x) ha v
  have hι := Batch7.Proofs.Count.ι_lt_Di (x := x) v
  unfold Batch7.Proofs.Count.aOf Batch7.PF.κ NF.key
  have hpos : 0 < 2 ^ NF.Diota x := by positivity
  have : ((a v).toNat * 2 ^ NF.Diota x + Batch7.PF.ι x v) / 2 ^ Batch7.PF.Di x = (a v).toNat := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hι, zero_add]
  show ((((a v).toNat * 2 ^ NF.Diota x + Batch7.PF.ι x v) / 2 ^ Batch7.PF.Di x : ℕ) : ℤ) = a v
  rw [this, Int.toNat_of_nonneg h0]

/-! ### Step D -/

lemma stepD (hH : x.Hyp B C) (hD : NF.Defined x) (A : (Fin x.U.card → Bool) → ℕ)
    (hb : b ∈ extBranches (keyData x C) (params x)) (hr : r ∈ recs (P := params x) b) :
    ∑ a ∈ (asgK x C).filter (fun a => InFinal (params x) b a ∧ SatRetained b r a), wt x C A a =
    ∑ 𝔣 ∈ (univ : Finset (copyData x C b r).Fields).filter (fun 𝔣 => 𝔣.Allowed ∧ 𝔣.Dir),
      ∑ T ∈ CopyData.STC (copyData x C b r),
        (if T = CopyData.Tstar 𝔣 then 1 else 0) * (if CopyData.PinCons 𝔣 T then 1 else 0) *
          (2 : ℚ) ^ CopyData.Fcount 𝔣 T * varpiG x C b r 𝔣 * (A (aUG x C b r 𝔣) : ℚ) := by
  have hI := Enc8Naming.items_ne hb hr
  have hn : 0 < (copyData x C b r).n := by show 0 < NF.nT x; unfold NF.nT; omega
  have hαω : ∀ v, (copyData x C b r).α v < 2 ^ (copyData x C b r).D ∧
      (copyData x C b r).ω v < 2 ^ (copyData x C b r).D := by
    intro v
    have r1 := endAllowed_range (αb_mem hb v)
    have r2 := endAllowed_range (ωb_mem hb v)
    show (αb (params x) b v).toNat < 2 ^ (keyData x C).D ∧
      (ωb (params x) b v).toNat < 2 ^ (keyData x C).D
    constructor
    · have : (((αb (params x) b v).toNat : ℕ) : ℤ) < 2 ^ (keyData x C).D := by
        rw [Int.toNat_of_nonneg r1.1]; exact r1.2
      exact_mod_cast this
    · have : (((ωb (params x) b v).toNat : ℕ) : ℤ) < 2 ^ (keyData x C).D := by
        rw [Int.toNat_of_nonneg r2.1]; exact r2.2
      exact_mod_cast this
  have hdist : ∀ k ∈ keys (copyData x C b r), ∀ p ∈ (copyData x C b r).items, k p.1 ≠ k p.2 := by
    intro k hk p hp he
    obtain ⟨-, htie⟩ := mem_keys.1 hk
    have m1 := Batch7.Proofs.Count.mod_of_tie (C := C) p.1 (fun i h1 h2 => htie p.1 i h1 h2)
    have m2 := Batch7.Proofs.Count.mod_of_tie (C := C) p.2 (fun i h1 h2 => htie p.2 i h1 h2)
    rw [he, m2] at m1
    exact hI p hp ((Batch7.Proofs.tieRank_spec x).1 m1.symm)
  have hV : ∀ 𝔣 : (copyData x C b r).Fields, 𝔣.Allowed → ∀ k ∈ keys (copyData x C b r),
      (copyData x C b r).Extends 𝔣 k →
        wt x C A (Batch7.Proofs.Count.aOf k) = varpiG x C b r 𝔣 * (A (aUG x C b r 𝔣) : ℚ) := by
    intro 𝔣 _ k hk he
    obtain ⟨ha, hkey, -⟩ := key_props (r := r) hb hk (fun v => ⟨(he.2 v).1, (he.2 v).2.1⟩)
    have he' : (copyData x C b r).Extends 𝔣 (Batch7.PF.κ x (Batch7.Proofs.Count.aOf k)) := by
      rw [hkey]; exact he
    unfold wt
    rw [restrU_eqG hH hb hr ha 𝔣 he', wcons_eqG hH hD hb hr ha 𝔣 he']
    push_cast; ring
  rw [sum_fields_trees hI hn hαω hdist (fun k => wt x C A (Batch7.Proofs.Count.aOf k))
    (varpiG x C b r) (fun 𝔣 => (A (aUG x C b r 𝔣) : ℚ)) hV]
  have hK := keyData_good hH
  apply Finset.sum_nbij' (fun a => Batch7.PF.κ x a) (fun k => Batch7.Proofs.Count.aOf k)
  · intro a ha
    obtain ⟨ha, hF, hS⟩ := mem_filter'.1 ha
    refine mem_filter'.2 ⟨mem_keys.2 ⟨fun v => Batch7.Proofs.Count.key_lt hH ha v,
      fun v i h1 h2 => Batch7.Proofs.Count.tie_key a v i h1 h2⟩, fun v => ?_, fun i hi => ?_⟩
    · have h := hF v
      erw [key_eq ha] at h
      show (αb (params x) b v).toNat ≤ _ ∧ _ ≤ (ωb (params x) b v).toNat
      omega
    · obtain ⟨e, he, hie⟩ := items_ret i hi
      rw [hie]
      have := hS e he
      erw [key_eq ha, key_eq ha] at this
      exact_mod_cast this
  · intro k hk
    obtain ⟨hk, hle, hdir⟩ := mem_filter'.1 hk
    obtain ⟨ha, hkey, hF⟩ := key_props (r := r) hb hk hle
    refine mem_filter'.2 ⟨ha, hF, fun e he => ?_⟩
    obtain ⟨i, hi, hie⟩ := ret_item he
    have := hdir i hi
    rw [hie] at this
    erw [key_eq ha, key_eq ha, hkey]
    exact_mod_cast this
  · intro a ha
    exact aOf_key (mem_filter'.1 ha).1
  · intro k hk
    obtain ⟨hk, hle, -⟩ := mem_filter'.1 hk
    exact (key_props (r := r) hb hk hle).2.1
  · intro a ha
    simp only [aOf_key (mem_filter'.1 ha).1]

end

/-! ### The record identity -/

/-- **enc:record-identity** (`RecordIdentityM`). -/
theorem recordIdentityM : RecordIdentityM := by
  intro x B C hH hD A
  rw [stepA hH hD A, stepB hH A]
  apply Finset.sum_congr rfl
  intro b hb
  rw [stepC hH A hb]
  apply Finset.sum_congr rfl
  intro r hr
  exact stepD hH hD A hb (mem_filter'.1 hr).1

end Enc8RecId

end G

end PaperII.Batch8

#print axioms PaperII.Batch8.G.Enc8RecId.recordIdentityM
