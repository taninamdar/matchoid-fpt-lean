module

public import MatchoidFPT.CandSize
public import MatchoidFPT.SearchCost

@[expose] public section

namespace MatchoidFPT

/-!
# The cost of `Rep` and `Peel` (proof of Lemma 4.1, Section 4.3)

* `Matchoid.condC`: the condition of the loop of `Peel` for one descriptor, with at most
  `|Y| + 2` independence queries (one to test `I`, one for `x ∈ cl_a(I)`, and one for each
  element of `Y`).
* `Matchoid.peelC`, `Matchoid.repC'`: `Peel` and `Rep` as counted computations, with
  `peelC_val`, `repC'_val`: they compute `peel` and `rep'`.
* `Matchoid.repC'_cost`: `Rep(D, w)` uses at most `m · |D| · m · descBound(m) · (m + 2)`
  queries, where `m` bounds the size of the output, and no linear programs.
-/

open Finset Classical

noncomputable section

namespace Matchoid

variable {α : Type*} [Fintype α] {l : ℕ} {N : Matchoid α l} (O : IndOracle N)

namespace Counted

variable {β : Type*}

lemma findC_val (P : β → Counted Bool) :
    ∀ L : List β, (findC P L).val = L.find? fun x => (P x).val
  | [] => rfl
  | x :: L => by
    simp only [findC, MatchoidFPT.Counted.bind_val, List.find?_cons]
    cases (P x).val
    · simp [findC_val P L]
    · simp

lemma findC_cost (P : β → Counted Bool) (B : ℕ)
    (hP : ∀ x, (P x).cost.q ≤ B ∧ (P x).cost.lp = 0 ∧ (P x).cost.sz = 0) :
    ∀ L : List β, (findC P L).cost.q ≤ L.length * B ∧ (findC P L).cost.lp = 0 ∧
      (findC P L).cost.sz = 0
  | [] => by simp [findC]
  | x :: L => by
    obtain ⟨h1, h2, h3⟩ := hP x
    obtain ⟨i1, i2, i3⟩ := findC_cost P B hP L
    simp only [findC, MatchoidFPT.Counted.bind_cost, Tally.add_q, Tally.add_lp, Tally.add_sz,
      List.length_cons]
    split_ifs
    · simp only [MatchoidFPT.Counted.ret_cost, Tally.zero_q, Tally.zero_lp, Tally.zero_sz]
      refine ⟨by nlinarith, by omega, by simp [h3]⟩
    · refine ⟨by nlinarith, by omega, by simp [h3, i3]⟩

end Counted

/-! ### The condition of the loop of `Peel` -/

lemma condC_val (q : ℕ) (x : α) (Y : Finset α) (D : Desc α l) :
    (condC O q x Y D).val = decide (N.cond q x Y D) := by
  rcases D with y | ⟨a, I⟩
  · simp [condC, cond, dvalid, dflat]
  · simp only [condC, Counted.bind_val, O.ind_val]
    by_cases hI : (N.M a).Indep (I : Set α)
    · simp only [hI, decide_true, if_true, Counted.bind_val, blocksQ_val O hI]
      have hZ : (Counted.filter Y (blocksQ O a I)).val = N.dflat (.inr (a, I)) ∩ Y := by
        rw [Counted.filter_val]
        ext z
        simp only [mem_filter, blocksQ_val O hI, decide_eq_true_eq, dflat, clF, mem_inter,
          mem_univ, true_and]
        tauto
      by_cases hx : x ∈ (N.M a).closure (I : Set α)
      · simp [hx, cond, dflat, clF]
      · have hZ' : (Counted.filter Y (blocksQ O a I)).val.card =
            ((univ.filter fun y => y ∈ (N.M a).closure (I : Set α)) ∩ Y).card := by
          rw [hZ]; rfl
        simp [cond, dvalid, hI, dflat, clF, hx, hZ']
    · simp [hI, cond, dvalid]

lemma condC_cost (q : ℕ) (x : α) (Y : Finset α) (D : Desc α l) :
    (condC O q x Y D).cost.q ≤ Y.card + 2 ∧ (condC O q x Y D).cost.lp = 0 ∧
      (condC O q x Y D).cost.sz = 0 := by
  rcases D with y | ⟨a, I⟩
  · simp [condC]
  · obtain ⟨i1, i2, i3⟩ := O.ind_cost a I
    obtain ⟨b1, b2, b3⟩ := blocksQ_cost O a I x
    have f1 : (Counted.filter Y (blocksQ O a I)).cost.q ≤ Y.card := by
      rw [Counted.filter_cost]
      refine (Tally.sum_q_le _ _ 1 fun z _ => (blocksQ_cost O a I z).1).trans ?_
      simp
    have f2 : (Counted.filter Y (blocksQ O a I)).cost.lp = 0 := by
      rw [Counted.filter_cost, Tally.sum_lp]; simp [(blocksQ_cost O a I _).2.1]
    have f3 : (Counted.filter Y (blocksQ O a I)).cost.sz = 0 := by
      rw [Counted.filter_cost]
      exact Tally.sum_sz_le _ _ 0 (fun z _ => (blocksQ_cost O a I z).2.2.le) |>.antisymm
        (Nat.zero_le _)
    simp only [condC, Counted.bind_cost, Tally.add_q, Tally.add_lp, Tally.add_sz]
    split_ifs
    · simp only [Counted.bind_cost, Tally.add_q, Tally.add_lp, Tally.add_sz]
      split_ifs
      · simp only [Counted.ret_cost, Tally.zero_q, Tally.zero_lp, Tally.zero_sz]
        refine ⟨by omega, by omega, by simp [i3, b3]⟩
      · simp only [Counted.bind_cost, Counted.ret_cost, add_zero, Tally.add_q, Tally.add_lp,
          Tally.add_sz]
        refine ⟨by omega, by omega, by simp [i3, b3, f3]⟩
    · simp only [Counted.ret_cost, Tally.zero_q, Tally.zero_lp, Tally.zero_sz]
      refine ⟨by omega, by omega, by simp [i3]⟩

/-! ### The number of descriptors -/

lemma descBound_mono {t k k' c c' : ℕ} (hk : k ≤ k') (hc : c ≤ c') :
    descBound t k c ≤ descBound t k' c' := by
  unfold descBound
  have h1 : (c + 1) ^ k ≤ (c' + 1) ^ k' :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) hk)
  have h2 : t * c ≤ t * c' := Nat.mul_le_mul_left _ hc
  have := Nat.mul_le_mul h2 h1
  omega

lemma descs_length {t : ℕ} (ht : N.FreqLe' t) (k : ℕ) (Y : Finset α) :
    (N.descs k Y).length ≤ descBound t k Y.card := by
  unfold descs descBound
  rw [List.length_append, List.length_map, Finset.length_toList, List.length_flatMap]
  refine Nat.add_le_add_left ?_ _
  set g := fun a : Fin l =>
    ((((Y.filter (· ∈ (N.M a).E)).powerset.filter fun I => I.Nonempty ∧ I.card ≤ k).toList.map
      fun I => (Sum.inr (a, I) : Desc α l)).length)
  have hsum : ((List.finRange l).map g).sum = ∑ a : Fin l, g a := by
    rw [← List.sum_toFinset _ (List.nodup_finRange l)]
    · simp
  rw [hsum]
  set T := univ.filter fun a : Fin l => (Y.filter (· ∈ (N.M a).E)).Nonempty
  have hg0 : ∀ a ∉ T, g a = 0 := by
    intro a ha
    simp only [T, mem_filter, mem_univ, true_and, not_nonempty_iff_eq_empty] at ha
    simp only [g, List.length_map, Finset.length_toList, ha, powerset_empty]
    rw [card_eq_zero, filter_eq_empty_iff]
    intro I hI
    rw [mem_singleton] at hI; subst hI; simp
  have hg : ∀ a, g a ≤ (Y.card + 1) ^ k := by
    intro a
    simp only [g, List.length_map, Finset.length_toList]
    refine le_trans (card_le_card ?_) ((card_powerset_filter_le (Y.filter (· ∈ (N.M a).E)) k).trans
      (Nat.pow_le_pow_left (by have := card_filter_le Y (· ∈ (N.M a).E); omega) _))
    intro I hI
    simp only [mem_filter] at hI ⊢
    exact ⟨hI.1, hI.2.2⟩
  have hT : T.card ≤ t * Y.card := by
    have : T ⊆ Y.biUnion fun y => univ.filter fun a : Fin l => y ∈ (N.M a).E := by
      intro a ha
      obtain ⟨y, hy⟩ := (mem_filter.mp ha).2
      rw [mem_filter] at hy
      exact mem_biUnion.mpr ⟨y, hy.1, mem_filter.mpr ⟨mem_univ _, hy.2⟩⟩
    refine (card_le_card this).trans (card_biUnion_le.trans ?_)
    calc ∑ y ∈ Y, (univ.filter fun a : Fin l => y ∈ (N.M a).E).card ≤ ∑ _y ∈ Y, t :=
          sum_le_sum fun y _ => ht y
      _ = t * Y.card := by rw [sum_const, smul_eq_mul, mul_comm]
  calc ∑ a : Fin l, g a = ∑ a ∈ T, g a := by
        rw [← sum_subset (subset_univ T) (fun a _ ha => hg0 a ha)]
    _ ≤ ∑ _a ∈ T, (Y.card + 1) ^ k := sum_le_sum fun a _ => hg a
    _ = T.card * (Y.card + 1) ^ k := by rw [sum_const, smul_eq_mul]
    _ ≤ t * Y.card * (Y.card + 1) ^ k := Nat.mul_le_mul_right _ hT

/-! ### `Peel` -/

lemma peelFC_val (k q : ℕ) (x : α) :
    ∀ (n : ℕ) (Y : Finset α), (peelFC O k q x n Y).val = N.peelF k q x n Y
  | 0, Y => rfl
  | n + 1, Y => by
    simp only [peelFC, peelF]
    split_ifs
    · rfl
    · simp only [Counted.bind_val, Counted.findC_val]
      have e : (fun D => (condC O q x Y D).val) = fun D => decide (N.cond q x Y D) :=
        funext fun D => condC_val O q x Y D
      rw [e]
      cases (N.descs k Y).find? (fun D => decide (N.cond q x Y D)) with
      | none => rfl
      | some D => exact peelFC_val k q x n _

lemma peelC_val (k q : ℕ) (x : α) (Y : Finset α) :
    (peelC O k q x Y).val = N.peel k q x Y := peelFC_val O k q x _ Y

lemma peelFC_cost {t : ℕ} (ht : N.FreqLe' t) (k q : ℕ) (x : α) :
    ∀ (n : ℕ) (Y : Finset α),
      (peelFC O k q x n Y).cost.q ≤ n * (descBound t k Y.card * (Y.card + 2)) ∧
        (peelFC O k q x n Y).cost.lp = 0 ∧ (peelFC O k q x n Y).cost.sz = 0
  | 0, Y => by simp [peelFC]
  | n + 1, Y => by
    simp only [peelFC]
    split_ifs
    · simp
    · obtain ⟨f1, f2, f3⟩ := Counted.findC_cost (condC O q x Y) (Y.card + 2)
        (condC_cost O q x Y) (N.descs k Y)
      have f1' : (Counted.findC (condC O q x Y) (N.descs k Y)).cost.q ≤
          descBound t k Y.card * (Y.card + 2) :=
        f1.trans (Nat.mul_le_mul_right _ (descs_length ht k Y))
      simp only [Counted.bind_cost, Tally.add_q, Tally.add_lp, Tally.add_sz]
      cases hr : (Counted.findC (condC O q x Y) (N.descs k Y)).val with
      | none =>
        simp only [Counted.ret_cost, Tally.zero_q, Tally.zero_lp, Tally.zero_sz]
        refine ⟨by nlinarith, by omega, by simp [f3]⟩
      | some D =>
        obtain ⟨p1, p2, p3⟩ := peelFC_cost ht k q x n (Y \ N.dflat D)
        have hsub : (Y \ N.dflat D).card ≤ Y.card := card_le_card sdiff_subset
        have hmono : descBound t k (Y \ N.dflat D).card * ((Y \ N.dflat D).card + 2) ≤
            descBound t k Y.card * (Y.card + 2) :=
          Nat.mul_le_mul (descBound_mono le_rfl hsub) (by omega)
        refine ⟨?_, by simp [f2, p2], by simp [f3, p3]⟩
        simp only
        have := Nat.mul_le_mul_left n hmono
        rw [Nat.succ_mul]
        omega

lemma peelBound_mono {t k k' c c' : ℕ} (hk : k ≤ k') (hc : c ≤ c') :
    peelBound t k c ≤ peelBound t k' c' :=
  Nat.mul_le_mul hc (Nat.mul_le_mul (descBound_mono hk hc) (by omega))

lemma peelC_cost {t : ℕ} (ht : N.FreqLe' t) (k q : ℕ) (x : α) (Y : Finset α) :
    (peelC O k q x Y).cost.q ≤ peelBound t k Y.card ∧ (peelC O k q x Y).cost.lp = 0 ∧
      (peelC O k q x Y).cost.sz = 0 :=
  peelFC_cost O ht k q x Y.card Y

/-! ### `Rep` -/

lemma repFC_val (k q : ℕ) (w : α → ℝ) :
    ∀ (n : ℕ) (L : List α) (P : Finset α), (repFC O k q w n L P).val = N.repF k q w n L P
  | 0, L, P => rfl
  | n + 1, L, P => by
    simp only [repFC, repF]
    split_ifs with hP
    · simp only [Counted.bind_val, Counted.filter_val, peelC_val]
      exact repFC_val k q w n _ _
    · rfl

lemma repC'_val (k q : ℕ) (D : Finset α) (w : α → ℝ) :
    (repC' O k q D w).val = N.rep' k q D w := by
  simp only [repC', Counted.bind_val, Counted.ret_val, repFC_val]; rfl

lemma choose_congr {β : Type*} {p p' : β → Prop} (h : ∀ x, p x ↔ p' x) (hp : ∃ x, p x)
    (hp' : ∃ x, p' x) : Classical.choose hp = Classical.choose hp' := by
  have : p = p' := funext fun x => propext (h x)
  subst this; rfl

lemma repF_congr (k q : ℕ) {D : Finset α} {w w' : α → ℝ} (h : ∀ x ∈ D, w x = w' x) :
    ∀ (n : ℕ) (L : List α) (P : Finset α), P ⊆ D → N.repF k q w n L P = N.repF k q w' n L P
  | 0, L, P, _ => rfl
  | n + 1, L, P, hPD => by
    unfold repF
    split_ifs with hP
    · have e : (P.exists_max_image w hP).choose = (P.exists_max_image w' hP).choose := by
        apply choose_congr
        intro x
        constructor
        · rintro ⟨hx, hy⟩
          exact ⟨hx, fun y hyP => by rw [← h y (hPD hyP), ← h x (hPD hx)]; exact hy y hyP⟩
        · rintro ⟨hx, hy⟩
          exact ⟨hx, fun y hyP => by rw [h y (hPD hyP), h x (hPD hx)]; exact hy y hyP⟩
      rw [e]
      exact repF_congr k q h n _ _ ((filter_subset _ _).trans ((erase_subset _ _).trans hPD))
    · rfl

lemma rep'_congr (k q : ℕ) (D : Finset α) {w w' : α → ℝ} (h : ∀ x ∈ D, w x = w' x) :
    N.rep' k q D w = N.rep' k q D w' := by
  unfold rep' repList
  rw [repF_congr k q h D.card [] D (subset_refl _)]

lemma repF_length_ge (k q : ℕ) (w : α → ℝ) :
    ∀ (n : ℕ) (L : List α) (P : Finset α), L.length ≤ (N.repF k q w n L P).length
  | 0, L, P => le_rfl
  | n + 1, L, P => by
    unfold repF
    split_ifs
    · exact le_trans (by simp) (repF_length_ge k q w n _ _)
    · exact le_rfl

lemma repFC_cost {t : ℕ} (ht : N.FreqLe' t) (k q : ℕ) (w : α → ℝ) :
    ∀ (n : ℕ) (L : List α) (P : Finset α),
      (repFC O k q w n L P).cost.q ≤ ((N.repF k q w n L P).length - L.length) *
          (P.card * peelBound t k (N.repF k q w n L P).length) ∧
        (repFC O k q w n L P).cost.lp = 0 ∧ (repFC O k q w n L P).cost.sz = 0
  | 0, L, P => by simp [repFC]
  | n + 1, L, P => by
    unfold repFC repF
    split_ifs with hP
    · set x := (P.exists_max_image w hP).choose
      have hx : x ∈ P := (P.exists_max_image w hP).choose_spec.1
      set Fl := Counted.filter (P.erase x) fun y => peelC O k q y (x :: L).toFinset
      have hP'eq : Fl.val = (P.erase x).filter fun y => N.peel k q y (x :: L).toFinset = true := by
        simp only [Fl, Counted.filter_val, peelC_val]
      have g1' : ∀ c, (x :: L).toFinset.card ≤ c → Fl.cost.q ≤ P.card * peelBound t k c := by
        intro c hc
        simp only [Fl, Counted.filter_cost]
        refine (Tally.sum_q_le _ _ _ fun y _ =>
          (peelC_cost O ht k q y _).1.trans (peelBound_mono le_rfl hc)).trans ?_
        exact Nat.mul_le_mul_right _ (card_le_card (erase_subset _ _))
      have g2 : Fl.cost.lp = 0 := by
        simp only [Fl, Counted.filter_cost, Tally.sum_lp]
        exact sum_eq_zero fun y _ => (peelC_cost O ht k q y _).2.1
      have g3 : Fl.cost.sz = 0 := by
        simp only [Fl, Counted.filter_cost]
        exact Tally.sum_sz_le _ _ 0 (fun y _ => (peelC_cost O ht k q y _).2.2.le) |>.antisymm
          (Nat.zero_le _)
      simp only [Counted.bind_cost, Tally.add_q, Tally.add_lp, Tally.add_sz]
      rw [hP'eq]
      set P' := (P.erase x).filter fun y => N.peel k q y (x :: L).toFinset = true
      set R := N.repF k q w n (x :: L) P'
      have hge : (x :: L).length ≤ R.length := repF_length_ge (N := N) k q w n (x :: L) P'
      have hlen : (x :: L).toFinset.card ≤ R.length := (List.toFinset_card_le _).trans hge
      have hP'card : P'.card ≤ P.card :=
        (card_filter_le _ _).trans (card_le_card (erase_subset _ _))
      obtain ⟨r1, r2, r3⟩ := repFC_cost ht k q w n (x :: L) P'
      refine ⟨?_, by simp [g2, r2], by simp [g3, r3]⟩
      have hr : (R.length - (x :: L).length) * (P'.card * peelBound t k R.length) ≤
          (R.length - (x :: L).length) * (P.card * peelBound t k R.length) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hP'card)
      have hl : (x :: L).length = L.length + 1 := rfl
      have e : R.length - L.length = (R.length - (x :: L).length) + 1 := by
        rw [hl]; have : L.length + 1 ≤ R.length := hl ▸ hge; omega
      rw [e, Nat.succ_mul]
      exact Nat.add_le_add (g1' _ hlen) (r1.trans hr) |>.trans_eq (by ring)
    · simp

/-- **The cost of `Rep(D, w)`**: at most `m · (|D| · peelBound(m))` queries if the output has
at most `m` elements, and no linear programs. -/
theorem repC'_cost {t : ℕ} (ht : N.FreqLe' t) (k q : ℕ) (D : Finset α) (w : α → ℝ) {m : ℕ}
    (hm : (N.rep' k q D w).card ≤ m) :
    (repC' O k q D w).cost.q ≤ m * (D.card * peelBound t k m) ∧ (repC' O k q D w).cost.lp = 0 ∧
      (repC' O k q D w).cost.sz = 0 := by
  obtain ⟨r1, r2, r3⟩ := repFC_cost O ht k q w D.card [] D
  have hlen : (N.repList k q D w).length = (N.rep' k q D w).card :=
    (List.toFinset_card_of_nodup (N.rep_chain k q D w).nodup).symm
  simp only [repC', Counted.bind_cost, Counted.ret_cost, add_zero]
  refine ⟨?_, r2, r3⟩
  have e : N.repF k q w D.card [] D = N.repList k q D w := rfl
  rw [e, hlen, List.length_nil, Nat.sub_zero] at r1
  exact r1.trans (Nat.mul_le_mul hm (Nat.mul_le_mul_left _ (peelBound_mono le_rfl hm)))

end Matchoid

end

end MatchoidFPT
