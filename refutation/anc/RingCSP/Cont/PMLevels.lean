module

public import RingCSP.Cont.PMPhi
public import RingCSP.Cont.PMGauss
public import RingCSP.Cont.PMLists
public import RingCSP.Cont.PRep

@[expose] public section

namespace RingCSP.Cont.Pack

open Classical in
/-- Greedy is transported along `f` when the vectors factor through an injective-on-`S` linear map. -/
private theorem greedy_fold_transport {K M N α β : Type} [Field K] [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] (f : α → β) (V : α → M) (W : β → N) (c : N →ₗ[K] M)
    (S : Submodule K N) (C0 : List α) (hV : ∀ x ∈ C0, V x = c (W (f x)))
    (hS : ∀ x ∈ C0, W (f x) ∈ S) (hc : ∀ v ∈ S, c v = 0 → v = 0) :
    ∀ (C acc : List α), (∀ x ∈ C, x ∈ C0) → (∀ y ∈ acc, y ∈ C0) →
    (C.foldl (fun kept x =>
      if V x ∈ Submodule.span K {v | ∃ y ∈ kept, V y = v} then kept else kept ++ [x]) acc).map f =
    (C.map f).foldl (fun kept x =>
      if W x ∈ Submodule.span K {v | ∃ y ∈ kept, W y = v} then kept else kept ++ [x]) (acc.map f)
  | [], acc, _, _ => rfl
  | x :: C, acc, hC, hacc => by
    simp only [List.foldl_cons, List.map_cons]
    have hx := hC x (List.mem_cons_self ..)
    have hiff : V x ∈ Submodule.span K {v | ∃ y ∈ acc, V y = v} ↔
        W (f x) ∈ Submodule.span K {v | ∃ y ∈ acc.map f, W y = v} := by
      have hset : {v | ∃ y ∈ acc, V y = v} = c '' {v | ∃ y ∈ acc.map f, W y = v} := by
        ext v
        simp only [Set.mem_ofPred_eq, Set.mem_image, List.mem_map]
        constructor
        · rintro ⟨y, hy, rfl⟩
          exact ⟨W (f y), ⟨f y, ⟨y, hy, rfl⟩, rfl⟩, (hV y (hacc y hy)).symm⟩
        · rintro ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
          exact ⟨y, hy, hV y (hacc y hy)⟩
      have hTS : Submodule.span K {v | ∃ y ∈ acc.map f, W y = v} ≤ S := by
        rw [Submodule.span_le]
        rintro _ ⟨z, hz, rfl⟩
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
        exact hS y (hacc y hy)
      rw [hset, Submodule.span_image, hV x hx]
      constructor
      · rintro ⟨t, ht, he⟩
        have h0 : t - W (f x) = 0 :=
          hc _ (S.sub_mem (hTS ht) (hS x hx)) (by rw [map_sub, he, sub_self])
        rwa [sub_eq_zero.mp h0] at ht
      · intro h; exact ⟨_, h, rfl⟩
    have hC' := fun y hy => hC y (List.mem_cons_of_mem _ hy)
    by_cases h : V x ∈ Submodule.span K {v | ∃ y ∈ acc, V y = v}
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h),
        ite_eq_left_of_eq_true _ _ (eq_true (hiff.mp h))]
      exact greedy_fold_transport f V W c S C0 hV hS hc C acc hC' hacc
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h),
        ite_eq_right_of_eq_false _ _ (eq_false (fun h' => h (hiff.mpr h'))),
        greedy_fold_transport f V W c S C0 hV hS hc C (acc ++ [x]) hC' (fun y hy => by
          rcases List.mem_append.mp hy with hy | hy
          · exact hacc y hy
          · rw [List.mem_singleton.mp hy]; exact hx)]
      simp

private theorem greedy_transport {K M N α β : Type} [Field K] [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] (f : α → β) (V : α → M) (W : β → N) (c : N →ₗ[K] M)
    (S : Submodule K N) (C : List α) (hV : ∀ x ∈ C, V x = c (W (f x)))
    (hS : ∀ x ∈ C, W (f x) ∈ S) (hc : ∀ v ∈ S, c v = 0 → v = 0) :
    (greedy K V C).map f = greedy K W (C.map f) := by
  unfold greedy
  exact greedy_fold_transport f V W c S C hV hS hc C [] (fun x hx => hx) (by simp)

open Finset in
private theorem uni_congr {A B : ℕ → Finset ℕ} {m : ℕ} (h : ∀ a < m, A a = B a) {Q : Finset ℕ}
    (hQ : Q ⊆ range m) : uni A Q = uni B Q :=
  Finset.biUnion_congr rfl (fun a ha => h a (mem_range.mp (hQ ha)))

open Finset in
private theorem extend_congr {A B : ℕ → Finset ℕ} {m : ℕ} (h : ∀ a < m, A a = B a)
    (L : List (Finset ℕ)) (hL : ∀ Q ∈ L, Q ⊆ range m) : extend m A L = extend m B L := by
  unfold extend
  refine List.flatMap_congr fun Q hQ => ?_
  rw [List.filter_congr fun a ha => by
    rw [h a (List.mem_range.mp ha), uni_congr h (hL Q hQ)]]

open Finset in
private theorem fpu_congr {A B : ℕ → Finset ℕ} {m : ℕ} (h : ∀ a < m, A a = B a) :
    ∀ (L kept : List (Finset ℕ)), (∀ Q ∈ L, Q ⊆ range m) → (∀ Q ∈ kept, Q ⊆ range m) →
    L.foldl (fun kept Q => if kept.any (fun R => decide (uni A R = uni A Q)) then kept
      else kept ++ [Q]) kept =
    L.foldl (fun kept Q => if kept.any (fun R => decide (uni B R = uni B Q)) then kept
      else kept ++ [Q]) kept
  | [], _, _, _ => rfl
  | Q :: L, kept, hL, hk => by
    simp only [List.foldl_cons]
    have hQ := hL Q (List.mem_cons_self ..)
    have hany : kept.any (fun R => decide (uni A R = uni A Q)) =
        kept.any (fun R => decide (uni B R = uni B Q)) := by
      rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
      constructor
      · rintro ⟨R, hR, he⟩
        exact ⟨R, hR, by rwa [← uni_congr h (hk R hR), ← uni_congr h hQ]⟩
      · rintro ⟨R, hR, he⟩
        exact ⟨R, hR, by rwa [uni_congr h (hk R hR), uni_congr h hQ]⟩
    rw [hany]
    apply fpu_congr h L _ (fun R hR => hL R (List.mem_cons_of_mem _ hR))
    split_ifs
    · exact hk
    · intro R hR
      rcases List.mem_append.mp hR with hR | hR
      · exact hk R hR
      · rw [List.mem_singleton.mp hR]; exact hQ

private theorem firstPerUnion_congr {A B : ℕ → Finset ℕ} {m : ℕ} (h : ∀ a < m, A a = B a)
    (L : List (Finset ℕ)) (hL : ∀ Q ∈ L, Q ⊆ Finset.range m) :
    firstPerUnion A L = firstPerUnion B L :=
  fpu_congr h L [] hL (by simp)

private theorem sortPref_mem_sub {w : ℕ → ℕ} {L : List (Finset ℕ)} {m : ℕ}
    (hL : ∀ Q ∈ L, Q ⊆ Finset.range m) : ∀ Q ∈ sortPref w L, Q ⊆ Finset.range m :=
  fun Q hQ => hL Q ((List.mergeSort_perm _ _).mem_iff.mp hQ)

private theorem fpuL_mem (PS : List (List ℕ)) :
    ∀ (L kept : List (List ℕ)) (Q : List ℕ),
    Q ∈ L.foldl (fun kept Q => if kept.any (fun R => uniL PS R == uniL PS Q) then kept
      else kept ++ [Q]) kept → Q ∈ kept ∨ Q ∈ L
  | [], kept, Q, h => Or.inl h
  | x :: L, kept, Q, h => by
    rw [List.foldl_cons] at h
    rcases fpuL_mem PS L _ Q h with h' | h'
    · split_ifs at h'
      · exact Or.inl h'
      · rcases List.mem_append.mp h' with h'' | h''
        · exact Or.inl h''
        · right; rw [List.mem_singleton.mp h'']; exact List.mem_cons_self ..
    · exact Or.inr (List.mem_cons_of_mem _ h')

private theorem mem_cand {m : ℕ} {PS : List (List ℕ)} {w : List ℕ} {L : List (List ℕ)} {Q : List ℕ}
    (h : Q ∈ firstPerUnionL PS (sortPrefL w (extendL m PS L))) : Q ∈ extendL m PS L := by
  rcases fpuL_mem PS _ [] Q h with h' | h'
  · simp at h'
  · exact (List.mergeSort_perm _ _).mem_iff.mp h'

private theorem extend_isPack' {m : ℕ} {A : ℕ → Finset ℕ} {i : ℕ} {L : List (Finset ℕ)}
    (hL : ∀ Q ∈ L, IsPack m A i Q) : ∀ R ∈ extend m A L, IsPack m A (i + 1) R := by
  intro R hR
  simp only [extend, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
    decide_eq_true_eq] at hR
  obtain ⟨Q, hQ, a, ⟨ham, haQ, hdis⟩, rfl⟩ := hR
  obtain ⟨h1, h2, h3⟩ := hL Q hQ
  refine ⟨Finset.insert_subset (Finset.mem_range.2 ham) h1, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem haQ, h2]
  · rw [Finset.coe_insert]
    refine h3.insert fun b hb _ => ?_
    exact hdis.mono_right (Finset.subset_biUnion_of_mem A hb)

private theorem card_uni' {m : ℕ} {A : ℕ → Finset ℕ} {d j : ℕ} (hA : ∀ i < m, (A i).card = d)
    {Q : Finset ℕ} (hQ : IsPack m A j Q) : (uni A Q).card = d * j := by
  unfold uni
  rw [Finset.card_biUnion (fun x hx y hy hxy => hQ.2.2 (Finset.mem_coe.2 hx)
    (Finset.mem_coe.2 hy) hxy)]
  rw [Finset.sum_congr rfl fun x hx => hA x (Finset.mem_range.1 (hQ.1 hx))]
  simp [hQ.2.1, mul_comm]

/-- The coefficients on `monos (q+1) p`. -/
private noncomputable def coefMap (P q p : ℕ) :
    MvPolynomial (Fin (q + 1)) (ZMod P) →ₗ[ZMod P] (Fin ((p + q).choose q) → ZMod P) :=
  LinearMap.pi fun i => MvPolynomial.lcoeff (ZMod P) (expF (q + 1) ((monos (q + 1) p).getD i []))

private theorem coefMap_inj (P q p : ℕ) (v : MvPolynomial (Fin (q + 1)) (ZMod P))
    (hv : v ∈ MvPolynomial.homogeneousSubmodule (Fin (q + 1)) (ZMod P) p)
    (h0 : coefMap P q p v = 0) : v = 0 := by
  apply homog_coeffs_eq_zero P q p v hv
  intro μ hμ
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hμ
  have := congrFun h0 ⟨i, by rwa [monos_length] at hi⟩
  simp only [coefMap, LinearMap.pi_apply, MvPolynomial.lcoeff_apply, Pi.zero_apply] at this
  rwa [List.getD_eq_getElem _ _ hi] at this

private theorem vecG_eq (P q p : ℕ) [Fact P.Prime] (lpad : List Unit) (U : List ℕ) (hU : U.Nodup)
    (hp : U.length = p) (h1 : q ≤ lpad.length) (h2 : (p + q).choose q ≤ lpad.length) :
    toVecZ P ((p + q).choose q) (vecG P q lpad U) = coefMap P q p (phi P q U.toFinset) := by
  have hv : vdimOK q lpad U = true := by simp [vdimOK, h1, hp, h2]
  have : NeZero P := ⟨(Nat.Prime.pos Fact.out).ne'⟩
  unfold vecG
  rw [ite_eq_left_of_eq_true _ _ (eq_true hv), phiVec_eq P q U hU, hp]
  funext i
  have hi : (i : ℕ) < (monos (q + 1) p).length := by rw [monos_length]; exact i.isLt
  simp only [toVecZ, coefMap, LinearMap.pi_apply, MvPolynomial.lcoeff_apply]
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map,
    List.getD_eq_getElem _ _ hi, ZMod.natCast_zmod_val]

set_option linter.unusedVariables false in
theorem levelsL_eq (P d j : ℕ) [Fact P.Prime] (S : List (List ℕ)) (w : List ℕ) (lpad : List Unit)
    (hd : 1 ≤ d) (hS : ∀ A ∈ S, A.Pairwise (· < ·)) (hSd : ∀ A ∈ S, A.length ≤ d)
    (hP : pbound d S < P) (r : ℕ) (hr : r ≤ j) (hpad : lpadLen d j r ≤ lpad.length) :
    ∀ i ≤ r, (levelsL P d j S.length (psetsL d S) w lpad i).map List.toFinset =
        levels P d j S.length (padA d S.length (setsF S)) (wtF w) i ∧
      ∀ Q ∈ levelsL P d j S.length (psetsL d S) w lpad i, Q.Pairwise (· < ·) := by
  have hNd : ∀ A ∈ S, A.Nodup := fun A hA => (hS A hA).nodup
  have hAA : ∀ a < S.length, setsF (psetsL d S) a = padA d S.length (setsF S) a := by
    intro a ha
    simp only [setsF]
    rw [psetsL_getD d S a ha, padL_toFinset d S hNd a]
  have hcard : ∀ a < S.length, (padA d S.length (setsF S) a).card = d := by
    intro a ha
    rw [← hAA a ha]
    simp only [setsF]
    rw [psetsL_getD d S a ha, List.toFinset_card_of_nodup (padL_sorted d S hS a).nodup]
    simp only [padL, List.length_append, List.length_map, List.length_range]
    have : (S.getD a []).length ≤ d := by
      rcases getD_mem_or S a with h | h
      · exact hSd _ h
      · rw [h]; simp
    omega
  intro i hi
  induction i with
  | zero => simp [levelsL, levels]
  | succ i ih =>
    obtain ⟨ihe, ihs⟩ := ih (by omega)
    have hLF := levels_isPack P d j S.length (padA d S.length (setsF S)) (wtF w) i
    rw [← ihe] at hLF
    have hLsub : ∀ Q ∈ (levelsL P d j S.length (psetsL d S) w lpad i).map List.toFinset,
        Q ⊆ Finset.range S.length := fun Q hQ => (hLF Q hQ).1
    have hext := extendL_map S.length (psetsL d S) _ ihs
    have hextsorted := extendL_sorted S.length (psetsL d S) _ ihs
    rw [extend_congr hAA _ hLsub] at hext
    have hextpack := extend_isPack' hLF
    have hCpack : ∀ Q ∈ firstPerUnionL (psetsL d S) (sortPrefL w (extendL S.length (psetsL d S)
        (levelsL P d j S.length (psetsL d S) w lpad i))),
        IsPack S.length (padA d S.length (setsF S)) (i + 1) Q.toFinset ∧ Q.Pairwise (· < ·) := by
      intro Q hQ
      have hQe := mem_cand hQ
      refine ⟨hextpack _ ?_, hextsorted Q hQe⟩
      rw [← hext]; exact List.mem_map_of_mem hQe
    have hCmap : (firstPerUnionL (psetsL d S) (sortPrefL w (extendL S.length (psetsL d S)
        (levelsL P d j S.length (psetsL d S) w lpad i)))).map List.toFinset =
        firstPerUnion (padA d S.length (setsF S)) (sortPref (wtF w)
          (extend S.length (padA d S.length (setsF S))
            (levels P d j S.length (padA d S.length (setsF S)) (wtF w) i))) := by
      rw [firstPerUnionL_map, sortPrefL_map w _ hextsorted, hext, ihe]
      apply firstPerUnion_congr hAA
      apply sortPref_mem_sub
      intro Q hQ
      rw [← ihe] at hQ
      exact (hextpack Q hQ).1
    -- the uniL facts
    have hU : ∀ Q ∈ firstPerUnionL (psetsL d S) (sortPrefL w (extendL S.length (psetsL d S)
        (levelsL P d j S.length (psetsL d S) w lpad i))),
        (uniL (psetsL d S) Q).Nodup ∧ (uniL (psetsL d S) Q).length = d * (i + 1) ∧
        (uniL (psetsL d S) Q).toFinset = uni (padA d S.length (setsF S)) Q.toFinset := by
      intro Q hQ
      have hpk := (hCpack Q hQ).1
      have hnd := (uniL_sorted (psetsL d S) Q).nodup
      have hfs : (uniL (psetsL d S) Q).toFinset = uni (padA d S.length (setsF S)) Q.toFinset := by
        rw [uniL_toFinset, uni_congr hAA hpk.1]
      refine ⟨hnd, ?_, hfs⟩
      rw [← List.toFinset_card_of_nodup hnd, hfs, card_uni' hcard hpk]
    -- the pad bounds
    have hpq : d * (i + 1) + d * (j - (i + 1)) = d * j := by
      rw [← Nat.mul_add]; congr 1; omega
    have h1 : d * (j - (i + 1)) ≤ lpad.length := by
      refine le_trans ?_ hpad
      unfold lpadLen
      have : d * (j - (i + 1)) ≤ d * j := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      omega
    have h2 : (d * (i + 1) + d * (j - (i + 1))).choose (d * (j - (i + 1))) ≤ lpad.length := by
      refine le_trans ?_ hpad
      unfold lpadLen
      rw [hpq]
      have hc : (d * j).choose (d * (j - (i + 1))) = (d * j).choose (d * (i + 1)) := by
        rw [Nat.choose_symm_of_eq_add]; omega
      rw [hc]
      have := le_foldr_max (List.mem_map_of_mem (f := fun i => (d * j).choose (d * i))
        (List.mem_range.mpr (show i + 1 < r + 1 by omega)))
      omega
    -- Gaussian elimination is greedy, transported to the polynomials
    show (gaussSel P (fun Q => vecG P (d * (j - (i + 1))) lpad (uniL (psetsL d S) Q)) _).map
      List.toFinset = _ ∧ ∀ Q ∈ gaussSel P _ _, _
    refine ⟨?_, fun Q hQ => (hCpack Q ((gaussSel_sublist _ _ _).subset hQ)).2⟩
    rw [gaussSel_eq_greedy P _ ((d * (i + 1) + d * (j - (i + 1))).choose (d * (j - (i + 1)))) _
      (fun Q hQ => by
        obtain ⟨hnd, hlen, -⟩ := hU Q hQ
        have hv : vdimOK (d * (j - (i + 1))) lpad (uniL (psetsL d S) Q) = true := by
          simp [vdimOK, h1, hlen, h2]
        unfold vecG
        rw [ite_eq_left_of_eq_true _ _ (eq_true hv), phiVec_length, hlen])]
    rw [greedy_transport List.toFinset _
      (fun F => phi P (d * (j - (i + 1))) (uni (padA d S.length (setsF S)) F))
      (coefMap P (d * (j - (i + 1))) (d * (i + 1)))
      (MvPolynomial.homogeneousSubmodule _ (ZMod P) (d * (i + 1))) _ ?_ ?_
      (coefMap_inj P _ _), hCmap]
    · rfl
    · intro Q hQ
      obtain ⟨hnd, hlen, hfs⟩ := hU Q hQ
      rw [vecG_eq P _ _ lpad _ hnd hlen h1 h2, hfs]
    · intro Q hQ
      have := phi_mem_homog P (d * (j - (i + 1))) (uni (padA d S.length (setsF S)) Q.toFinset)
      rwa [card_uni' hcard (hCpack Q hQ).1] at this

end RingCSP.Cont.Pack
