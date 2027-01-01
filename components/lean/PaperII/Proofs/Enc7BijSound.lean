import PaperII.Proofs.Enc7BijFcount
import PaperII.Proofs.Enc7BijLHS
import PaperII.Proofs.Enc7BijRHS

/-! `enc:bijection-fixed`: a locally valid term with kept outer data gives valid fixed data of the
class and case (soundness), and the term is determined by these fixed data (injectivity). -/

namespace PaperII.Batch7.Proofs.Bij

open PaperII.Batch1 PaperII.Batch5 PaperII.Batch5.Enc PaperII.Batch6 PaperII.Batch7 PaperII.Batch7.PF
open PaperII.Batch7.Proofs PaperII.Batch7.Proofs.TreePart PaperII.Batch6.Expo

open Classical

noncomputable section

variable {x : RedInput} {C : ℕ}

/-- The fixed data of a term (read from the primary fields). -/
def psi (p : Σ X : Expo.Cand (nV x), (Lsys x C X).Term) : FD x C :=
  fdOf fun w => (zOf (C := C) p.2 w).1

lemma chk_of_valid {X : Expo.Cand (nV x)} {t : (Lsys x C X).Term} (hv : (Lsys x C X).Valid t)
    (δ : Cell x) : Chk x C X δ (t δ) (rcOf (C := C) t δ) := by
  have h := hv δ
  simpa only [Lsys, decide_eq_true_eq] using h

lemma pass_of_valid {X : Expo.Cand (nV x)} {t : (Lsys x C X).Term} (hv : (Lsys x C X).Valid t) :
    Pass X (fun w => (zOf (C := C) t w).1) (fun w => (zOf (C := C) t w).2) := by
  intro v
  have h := (chk_of_valid hv (.inl v)).2
  erw [recvE_eq, recvA_eq] at h
  exact h

lemma v12_of_valid {X : Expo.Cand (nV x)} {t : (Lsys x C X).Term} (hv : (Lsys x C X).Valid t)
    (v : Fin (nV x)) : VChecks12 x C v (zOf (C := C) t v).1 :=
  (chk_of_valid hv (.inl v)).1

lemma isArcE_itemE (i : Fin (nI x)) (h : IsArc x i) : IsArcE x (itemE i) := by
  unfold IsArcE itemE; unfold IsArc at h; simp; omega

lemma isArc_of_isArcE (e : Fin (M1 x)) (hi : IsItemE x e) (h : IsArcE x e) :
    IsArc x (itemOf x e hi) := by
  unfold IsArc itemOf; unfold IsArcE at h; simp; omega

lemma allowed_of_v12 {pr : Fin (nV x) → Prim x C} (h : ∀ v, VChecks12 x C v (pr v)) :
    (primData pr).1.Allowed := by
  intro v
  exact (h (anchor x v)).c2 v.2

lemma dir_of_v12 {pr : Fin (nV x) → Prim x C} (h : ∀ v, VChecks12 x C v (pr v)) :
    (primData pr).1.Dir := by
  intro i hi
  exact ((h (port x i false)).c1 (itemE i) (desEdge_port i)).1 (isArcE_itemE i hi)

lemma copy_mem_primData (pr : Fin (nV x) → Prim x C) (e : Fin (M1 x)) (he : IsCopy x e) :
    e ∈ (primData pr).2.1 := by simp [primData, he]

lemma match_fdOf {pr : Fin (nV x) → Prim x C} (hP : ∀ v, PrimShape v (pr v)) :
    Match (fdOf pr).2.1 (fdOf pr).2.2 := by
  intro e
  simp only [fdOf]
  by_cases hT : e ∈ (primData pr).2.1
  · simp [hT]
  · rw [if_neg hT]
    simp only [hT, false_iff]
    have hc : ¬ IsCopy x e := fun hc => hT (copy_mem_primData pr e hc)
    have hmb : (pr (ends x e).1).own.mb = false := by
      simp only [primData, Finset.mem_filter, Finset.mem_univ, true_and, hc, false_or] at hT
      simpa using hT
    have hw := own_WF hP e hc
    have := hw.1.2 hmb
    simp only [primData]
    rw [Option.isSome_iff_ne_none] at this
    exact this

lemma sum_elim_cast (cf : Fin (M1 x) → Option (CodeT x)) (g : CodeT x → ℕ) :
    (((∑ e, (cf e).elim 0 g : ℕ)) : ℤ) = ∑ e, (cf e).elim 0 (fun cd => (g cd : ℤ)) := by
  push_cast
  refine Finset.sum_congr rfl fun e _ => ?_
  cases cf e <;> rfl

lemma rhoS_eq (cf : Fin (M1 x) → Option (CodeT x)) :
    ((rhoS cf : ℕ) : ℤ) = ∑ e, (cf e).elim 0 (cval 0) := by
  unfold rhoS; rw [sum_elim_cast]; rfl

lemma expS_eq (cf : Fin (M1 x) → Option (CodeT x)) :
    ((expS cf : ℕ) : ℤ) = ∑ e, (cf e).elim 0 (cval 1) := by
  unfold expS; rw [sum_elim_cast]; rfl

lemma negS_eq (cf : Fin (M1 x) → Option (CodeT x)) :
    ((negS cf : ℕ) : ℤ) = ∑ e, (cf e).elim 0 (cval 2) := by
  unfold negS
  rw [Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun e _ => ?_
  cases h : cf e with
  | none => simp
  | some cd =>
    simp only [Option.some.injEq, exists_eq_left', Option.elim_some, cval]
    cases cd.1.plus <;> simp

lemma parity_iff (n : ℕ) (s : Bool) :
    ((n : ℤ) % 2 = if s then 1 else 0) ↔ decide (Odd n) = s := by
  rcases Nat.even_or_odd n with h | h
  · have h2 : (n : ℤ) % 2 = 0 := by
      obtain ⟨m, rfl⟩ := h; push_cast; omega
    have h3 : ¬ Odd n := Nat.not_odd_iff_even.2 h
    cases s <;> simp [h2, h3]
  · have h2 : (n : ℤ) % 2 = 1 := by
      obtain ⟨m, rfl⟩ := h; push_cast; omega
    cases s <;> simp [h2, h]

/-- The local free counts add up to `Σ_h F_loc(Π_h)` (`F_v = F_loc` at hosts, `0` elsewhere). -/
lemma sum_Fv_hosts (X : Expo.Cand (nV x)) {cp : Fin (nV x) → Comp x C} (g : Fin (nV x) → ℕ)
    (h : ∀ v, ((cp v).Fv : ℕ) = if v ∈ X.hosts then g v else 0) :
    ∑ v, (((cp v).Fv : ℕ) : ℤ) = ∑ v ∈ X.hosts, ((g v : ℕ) : ℤ) := by
  simp only [h]
  push_cast
  rw [Finset.sum_ite_mem, Finset.univ_inter]

/-- **Soundness**: a pair of `TR` gives valid fixed data of the class and case. -/
theorem psi_mem {B F : ℕ} {s : Bool} {E : ℕ}
    {p : Σ X : Expo.Cand (nV x), (Lsys x C X).Term} (hp : p ∈ TR B C x F s E) :
    psi p ∈ TL C x F s E := by
  obtain ⟨X, t⟩ := p
  simp only [TR, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  obtain ⟨hX, hv, -, hK⟩ := hp
  set pr : Fin (nV x) → Prim x C := fun w => (zOf (C := C) t w).1 with hpr
  set cp : Fin (nV x) → Comp x C := fun w => (zOf (C := C) t w).2 with hcp
  have hP : ∀ v, PrimShape v (pr v) := fun v => (t (.inl v)).2.1
  have hC : ∀ v, CompShape v (cp v) := fun v => (t (.inl v)).2.2
  have hV : Pass X pr cp := pass_of_valid hv
  have h12 : ∀ v, VChecks12 x C v (pr v) := v12_of_valid hv
  obtain ⟨hE, hK0, hK1, hK2, hK3⟩ := hK
  obtain ⟨hST, hXeq, hPin, hcodes, -⟩ := part_i hX hE hP hC hV
  have hFv : ∀ v, ((cp v).Fv : ℕ) = if v ∈ X.hosts then Expo.Floc (frame (primData pr).1)
      (gr x (primData pr).2.1) (Be x) (D x C)
      (Expo.pieceOf (frame (primData pr).1) (gr x (primData pr).2.1) (Be x) v) else 0 :=
    fun v => (good_descr hX hE hP hC hV v).2.2.2
  have hsub : ∀ i, subTot (C := C) ⟨X, (Lsys x C X).outer t⟩ i = ∑ δ, add x C δ (t δ) i :=
    fun i => subTot_eq X t i
  simp only [TL, Finset.mem_filter, Finset.mem_univ, true_and, psi]
  change PL F s E (fdOf pr)
  have hfd1 : (fdOf pr).1 = (primData pr).1 := rfl
  have hfd2 : (fdOf pr).2.1 = (primData pr).2.1 := rfl
  refine ⟨allowed_of_v12 h12, dir_of_v12 h12, hST, hPin, ?_, match_fdOf hP, ?_, ?_, ?_, ?_, ?_⟩
  · -- the class
    have h3 := hK3
    rw [hsub] at h3; erw [sum_Fv] at h3; rw [sum_Fv_hosts X _ hFv] at h3
    have hsplit := fcount_split (primData pr).1 hST hPin
    rw [← hXeq] at hsplit
    change Fcount (primData pr).1 (primData pr).2.1 = F
    have : ((Fcount (primData pr).1 (primData pr).2.1 : ℕ) : ℤ) = (F : ℤ) := by
      rw [hsplit]; push_cast; rw [h3]; ring
    exact_mod_cast this
  · -- the cap
    have h0 := hK0
    rw [hsub] at h0; erw [sum_code t 0 (by decide)] at h0;
    have : ((rhoS (fdOf pr).2.2 : ℕ) : ℤ) ≤ (R1 x C : ℤ) := by rw [rhoS_eq]; exact h0
    exact_mod_cast this
  · -- `ϖ = 1`
    unfold varpi
    refine Finset.prod_eq_one fun c _ => ?_
    exact (chk_con_iff X t c).1 (chk_of_valid hv (.inr (.inl c)))
  · -- the evaluation checks
    intro e cd hcd
    simp only [fdOf] at hcd ⊢
    split_ifs at hcd with hT
    exact hcodes e hT cd hcd
  · -- the sign
    have h2 := hK2
    rw [hsub] at h2; erw [sum_code t 2 (by decide)] at h2; rw [← negS_eq] at h2
    exact (parity_iff _ _).1 h2
  · -- the exponent
    have h1 := hK1
    rw [hsub] at h1; erw [sum_code t 1 (by decide)] at h1; rw [← expS_eq] at h1
    exact_mod_cast h1

/-- **Injectivity**: a pair of `TR` is determined by its fixed data. -/
theorem psi_inj {B F : ℕ} {s : Bool} {E : ℕ}
    {p p' : Σ X : Expo.Cand (nV x), (Lsys x C X).Term} (hp : p ∈ TR B C x F s E)
    (hp' : p' ∈ TR B C x F s E) (h : psi p = psi p') : p = p' := by
  obtain ⟨X, t⟩ := p
  obtain ⟨X', t'⟩ := p'
  simp only [TR, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp hp'
  obtain ⟨hX, hv, -, hE, -⟩ := hp
  obtain ⟨hX', hv', -, hE', -⟩ := hp'
  set pr : Fin (nV x) → Prim x C := fun w => (zOf (C := C) t w).1 with hpr
  set cp : Fin (nV x) → Comp x C := fun w => (zOf (C := C) t w).2 with hcp
  set pr' : Fin (nV x) → Prim x C := fun w => (zOf (C := C) t' w).1 with hpr'
  set cp' : Fin (nV x) → Comp x C := fun w => (zOf (C := C) t' w).2 with hcp'
  have hP : ∀ v, PrimShape v (pr v) := fun v => (t (.inl v)).2.1
  have hC : ∀ v, CompShape v (cp v) := fun v => (t (.inl v)).2.2
  have hP' : ∀ v, PrimShape v (pr' v) := fun v => (t' (.inl v)).2.1
  have hC' : ∀ v, CompShape v (cp' v) := fun v => (t' (.inl v)).2.2
  have hV : Pass X pr cp := pass_of_valid hv
  have hV' : Pass X' pr' cp' := pass_of_valid hv'
  have hprr : pr = pr' := by
    rw [← primOf_fdOf hP, ← primOf_fdOf hP']
    exact congrArg primOf h
  have hXX : X = X' := by
    rw [(part_i hX hE hP hC hV).2.1, (part_i hX' hE' hP' hC' hV').2.1, hprr]
  subst hXX
  rw [← hprr] at hV'
  have hcc : cp = cp' := good_unique hX hE hP hC hV hC' hV'
  have htt : t = t' := by
    funext δ
    rcases δ with v | c | u
    · apply Subtype.ext
      show (pr v, cp v) = (pr' v, cp' v)
      rw [hprr, hcc]
    · rfl
    · have h1 := (chk_test_iff X t u).1 (chk_of_valid hv (.inr (.inr u)))
      have h2 := (chk_test_iff X t' u).1 (chk_of_valid hv' (.inr (.inr u)))
      change (t (.inr (.inr u)) : Rel) = (t' (.inr (.inr u)) : Rel)
      rw [h1, h2]
      change oc (primData pr).1 _ = oc (primData pr').1 _
      rw [hprr]
  subst htt
  rfl

/-- The output of a pair of `TR` is `a_U` of its fields. -/
theorem out_psi {B F : ℕ} {s : Bool} {E : ℕ}
    {p : Σ X : Expo.Cand (nV x), (Lsys x C X).Term} (hp : p ∈ TR B C x F s E) :
    (Lsys x C p.1).out p.2 = aU (psi p).1 := by
  obtain ⟨X, t⟩ := p
  simp only [TR, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  funext u
  have h1 := (chk_test_iff X t u).1 (chk_of_valid hp.2.1 (.inr (.inr u)))
  rw [aU_eq]
  change decide ((t (.inr (.inr u)) : Rel) = .lt) = _
  rw [h1]
  simp only [decide_eq_decide]
  exact Iff.rfl

end

end PaperII.Batch7.Proofs.Bij
