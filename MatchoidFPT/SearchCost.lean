module

public import MatchoidFPT.Main
public import MatchoidFPT.RepCost

@[expose] public section

namespace MatchoidFPT

/-!
# The running time of the algorithm of Theorem 1.2

* Generic counted combinators: `Counted.seqL`, `sumF`, `table`, `biUnionC`, `allC`.
* Oracle procedures in the matchoid: `feasC` (a feasibility test through the matroids that
  contain an element of the set, at most `t|S|` queries), `addC` and `uC` (the set `U_A`,
  at most `tn` queries for feasible `A`), `resOracle` (one query in `𝕄_{A,s}` costs one
  query in `𝕄`, given `U_A`), and `weightC` (the weight `w(x)` by `2λ^s` value queries).
* `searchAuxC`, `algorithmC`: Algorithm 3 as counted computations, with
  `searchAuxC_val`, `algorithmC_val` (they compute `searchAux` and `algorithm`) and the bounds
  `searchAuxC_cost`, `algorithmC_cost`.
-/

open Finset Classical

noncomputable section

namespace Counted

variable {ι β : Type*}

lemma seqL_val (g : ι → Counted β) : ∀ L : List ι, (seqL g L).val = L.map fun x => (g x).val
  | [] => rfl
  | x :: L => by simp [seqL, seqL_val g L]

lemma seqL_cost (g : ι → Counted β) :
    ∀ L : List ι, (seqL g L).cost = (L.map fun x => (g x).cost).sum
  | [] => rfl
  | x :: L => by simp [seqL, seqL_cost g L]

lemma seqL_cost_toList (g : ι → Counted β) (s : Finset ι) :
    (seqL g s.toList).cost = ∑ x ∈ s, (g x).cost := by
  rw [seqL_cost]; exact Finset.sum_map_toList _ _

lemma sumF_val (s : Finset ι) (g : ι → Counted ℝ) : (sumF s g).val = ∑ x ∈ s, (g x).val := by
  simp only [sumF, bind_val, ret_val, seqL_val]; exact Finset.sum_map_toList _ _

lemma sumF_cost (s : Finset ι) (g : ι → Counted ℝ) : (sumF s g).cost = ∑ x ∈ s, (g x).cost := by
  simp only [sumF, bind_cost, ret_cost, add_zero, seqL_cost_toList]

lemma tableOf_map [DecidableEq ι] (h : ι → ℝ) :
    ∀ (L : List ι) (x : ι), tableOf L (L.map h) x = if x ∈ L then h x else 0
  | [], x => by simp [tableOf]
  | y :: L, x => by
    simp only [List.map_cons, tableOf, Function.update_apply, tableOf_map h L, List.mem_cons]
    by_cases hxy : x = y
    · subst hxy; simp
    · simp [hxy]

lemma table_val [DecidableEq ι] (s : Finset ι) (g : ι → Counted ℝ) {x : ι} (hx : x ∈ s) :
    (table s g).val x = (g x).val := by
  simp only [table, bind_val, ret_val, seqL_val, tableOf_map, mem_toList, hx, if_true]

lemma table_cost [DecidableEq ι] (s : Finset ι) (g : ι → Counted ℝ) :
    (table s g).cost = ∑ x ∈ s, (g x).cost := by
  simp only [table, bind_cost, ret_cost, add_zero, seqL_cost_toList]

lemma foldr_union_map [DecidableEq β] (h : ι → Finset β) :
    ∀ L : List ι, (L.map h).foldr (· ∪ ·) ∅ = L.toFinset.biUnion h
  | [] => by simp
  | x :: L => by
    rw [List.map_cons, List.foldr_cons, foldr_union_map h L, List.toFinset_cons, biUnion_insert]

lemma biUnionC_val [DecidableEq β] (s : Finset ι) (g : ι → Counted (Finset β)) :
    (biUnionC s g).val = s.biUnion fun x => (g x).val := by
  simp only [biUnionC, bind_val, ret_val, seqL_val, foldr_union_map, toList_toFinset]

lemma biUnionC_cost [DecidableEq β] (s : Finset ι) (g : ι → Counted (Finset β)) :
    (biUnionC s g).cost = ∑ x ∈ s, (g x).cost := by
  simp only [biUnionC, bind_cost, ret_cost, add_zero, seqL_cost_toList]

lemma allC_val (s : Finset ι) (P : ι → Counted Bool) :
    (allC s P).val = decide (∀ x ∈ s, (P x).val = true) := by
  simp only [allC, bind_val, ret_val, seqL_val, List.all_map]
  rw [Bool.eq_iff_iff]; simp [List.all_eq_true]

lemma allC_cost (s : Finset ι) (P : ι → Counted Bool) : (allC s P).cost = ∑ x ∈ s, (P x).cost := by
  simp only [allC, bind_cost, ret_cost, add_zero, seqL_cost_toList]

end Counted

namespace Tally

lemma sum_q_le {ι : Type*} (s : Finset ι) (f : ι → Tally) (Q : ℕ) (h : ∀ i ∈ s, (f i).q ≤ Q) :
    (∑ i ∈ s, f i).q ≤ s.card * Q := by
  rw [sum_q]
  calc ∑ i ∈ s, (f i).q ≤ ∑ _i ∈ s, Q := sum_le_sum h
    _ = s.card * Q := by rw [sum_const, smul_eq_mul]

lemma sum_lp_le {ι : Type*} (s : Finset ι) (f : ι → Tally) (P : ℕ) (h : ∀ i ∈ s, (f i).lp ≤ P) :
    (∑ i ∈ s, f i).lp ≤ s.card * P := by
  rw [sum_lp]
  calc ∑ i ∈ s, (f i).lp ≤ ∑ _i ∈ s, P := sum_le_sum h
    _ = s.card * P := by rw [sum_const, smul_eq_mul]

end Tally

namespace Matchoid

variable {α : Type*} {l : ℕ}

/-! ### `OnlineRep` reads the weights only on `D` -/

lemma sortByWeight_congr (D : Finset α) {w w' : α → ℝ} (h : ∀ x ∈ D, w x = w' x) :
    sortByWeight D w = sortByWeight D w' := by
  unfold sortByWeight
  have := List.map_mergeSort (l := D.toList) (r := fun a b => decide (w b ≤ w a))
    (s := fun a b => decide (w' b ≤ w' a)) (f := id)
    (fun a ha b hb => by
      rw [h a (mem_toList.mp ha), h b (mem_toList.mp hb)]; rfl)
  simpa using this

lemma rep_congr (N : Matchoid α l) (d : ℕ) (δ : ℝ) (D : Finset α) {w w' : α → ℝ}
    (h : ∀ x ∈ D, w x = w' x) : N.rep d δ D w = N.rep d δ D w' := by
  unfold rep; rw [sortByWeight_congr D h]

variable [Fintype α] (MM : Matchoid α l)

/-! ### Oracle procedures -/

lemma feasC_val (S : Finset α) : (MM.feasC S).val = decide (MM.Feasible S) := by
  simp only [feasC, Counted.allC_val, Counted.tick_val, decide_eq_true_eq]
  congr 1
  apply propext
  unfold Feasible Matchoid.Indep
  constructor
  · intro h a
    by_cases ha : a ∈ S.biUnion MM.Lset
    · rw [← coe_interE]; exact h a ha
    · have : (S : Set α) ∩ (MM.M a).E = ∅ := by
        ext x
        simp only [Set.mem_inter_iff, mem_coe, Set.mem_empty_iff_false, iff_false, not_and]
        intro hx hxa
        exact ha (mem_biUnion.mpr ⟨x, hx, by simp [Lset, hxa]⟩)
      rw [this]; exact (MM.M a).empty_indep
  · intro h a _
    rw [coe_interE]; exact h a

lemma feasC_cost {t : ℕ} (ht : MM.FreqLe' t) (S : Finset α) :
    (MM.feasC S).cost.q ≤ t * S.card ∧ (MM.feasC S).cost.lp = 0 ∧ (MM.feasC S).cost.sz = 0 := by
  simp only [feasC, Counted.allC_cost, Counted.tick_cost]
  refine ⟨?_, by rw [Tally.sum_lp]; simp, Tally.sum_sz_le _ _ 0 (fun _ _ => le_rfl) |>.antisymm
    (Nat.zero_le _)⟩
  refine (Tally.sum_q_le _ _ 1 (fun _ _ => le_rfl)).trans ?_
  rw [mul_one]
  refine card_biUnion_le.trans ?_
  calc ∑ x ∈ S, (MM.Lset x).card ≤ ∑ _x ∈ S, t := sum_le_sum fun x _ => ht x
    _ = t * S.card := by rw [sum_const, smul_eq_mul, mul_comm]

lemma addC_val {A : Finset α} (hA : MM.Feasible A) (x : α) :
    (MM.addC A x).val = decide (MM.Addable A x) := by
  unfold addC Addable
  by_cases hx : x ∈ A
  · simp [hx]
  · simp only [hx, if_false, Counted.allC_val, Counted.tick_val, decide_eq_true_eq, not_false_eq_true,
      true_and]
    congr 1
    apply propext
    unfold Feasible Matchoid.Indep
    constructor
    · intro h a
      by_cases ha : a ∈ MM.Lset x
      · rw [← coe_interE]; exact h a ha
      · have hxa : x ∉ (MM.M a).E := by simpa [Lset] using ha
        have : ((insert x A : Finset α) : Set α) ∩ (MM.M a).E = (A : Set α) ∩ (MM.M a).E := by
          ext y; simp only [coe_insert, Set.mem_inter_iff, Set.mem_insert_iff, mem_coe]
          constructor
          · rintro ⟨rfl | h, h'⟩; exact absurd h' hxa; exact ⟨h, h'⟩
          · rintro ⟨h, h'⟩; exact ⟨Or.inr h, h'⟩
        rw [this]; exact hA a
    · intro h a _
      rw [coe_interE]; exact h a

lemma addC_cost {t : ℕ} (ht : MM.FreqLe' t) (A : Finset α) (x : α) :
    (MM.addC A x).cost.q ≤ t ∧ (MM.addC A x).cost.lp = 0 ∧ (MM.addC A x).cost.sz = 0 := by
  unfold addC
  split_ifs
  · simp
  · simp only [Counted.allC_cost, Counted.tick_cost]
    refine ⟨?_, by rw [Tally.sum_lp]; simp, Tally.sum_sz_le _ _ 0 (fun _ _ => le_rfl) |>.antisymm
      (Nat.zero_le _)⟩
    exact (Tally.sum_q_le _ _ 1 (fun _ _ => le_rfl)).trans (by rw [mul_one]; exact ht x)

lemma uC_cost {t : ℕ} (ht : MM.FreqLe' t) (A : Finset α) :
    (MM.uC A).cost.q ≤ Fintype.card α * t ∧ (MM.uC A).cost.lp = 0 ∧ (MM.uC A).cost.sz = 0 := by
  simp only [uC, Counted.filter_cost]
  refine ⟨(Tally.sum_q_le _ _ t fun x _ => (MM.addC_cost ht A x).1).trans (by simp),
    by rw [Tally.sum_lp]; simp [(MM.addC_cost ht A _).2.1],
    Tally.sum_sz_le _ _ 0 (fun x _ => (MM.addC_cost ht A x).2.2.le) |>.antisymm (Nat.zero_le _)⟩

variable (f : Finset α → ℝ)

lemma weightC_val {s lam : ℕ} (A : Finset α) (τ : Fin s → Fin lam → Option α) (i : Fin s)
    (x : α) : (weightC f A τ i x).val = weight f A τ i x := by
  simp only [weightC, Counted.sumF_val, Counted.bind_val, Counted.tick_val, Counted.ret_val,
    weight, expect, marginal, Finset.sum_div]

lemma weightC_cost {s lam : ℕ} (A : Finset α) (τ : Fin s → Fin lam → Option α) (i : Fin s)
    (x : α) : (weightC f A τ i x).cost.q = 2 * lam ^ s ∧ (weightC f A τ i x).cost.lp = 0 ∧
      (weightC f A τ i x).cost.sz = 0 := by
  simp only [weightC, Counted.sumF_cost, Counted.bind_cost, Counted.tick_cost, Counted.ret_cost,
    add_zero]
  refine ⟨?_, by rw [Tally.sum_lp]; simp, ?_⟩
  · rw [Tally.sum_q]; simp [Fintype.card_fun, mul_comm]
  · exact Tally.sum_sz_le _ _ 0 (fun _ _ => by simp) |>.antisymm (Nat.zero_le _)

/-! ### Algorithm 3 as a counted computation -/

variable (d : ℕ) (δ : ℝ)

/-- A leaf: the feasibility tests of the `λ^s` outcomes `A ∪ R`. -/
def leafC {s lam : ℕ} (A : Finset α) (τ : Fin s → Fin lam → Option α) :
    Counted (Finset (Finset α)) :=
  Counted.filter (univ.image fun J => A ∪ Rset τ J) MM.feasC

/-- `Fill(τ, i, j)` as a counted computation. At an inner node it computes `U_A` (which gives
the domain `D` and the ground sets of `𝕄_{A,s}`), the weights on `D`, and
`OnlineRep(D, w)` in `𝕄_{A,s}`, and then recurses. -/
def fillC {s lam : ℕ} [NeZero s] [NeZero lam] (recC : Finset α → Counted (Finset (Finset α)))
    (A : Finset α) : ℕ → (Fin s → Fin lam → Option α) → Counted (Finset (Finset α))
  | 0, τ => MM.leafC A τ
  | m + 1, τ =>
    if hA : MM.Feasible A then
      (MM.uC A).bind fun _ =>
      (Counted.table (MM.domain A τ) (weightC f A τ (slotOf (s * lam - (m + 1))))).bind fun w =>
      (repC (MM.resOracle A hA s) d (min d s) δ (MM.domain A τ) w).bind fun C =>
      Counted.biUnionC C fun y =>
        (recC (insert y A)).bind fun X =>
        (fillC recC A m (upd τ (slotOf (s * lam - (m + 1))) (roundOf s (s * lam - (m + 1))) y)).bind
          fun Y => Counted.ret (X ∪ Y)
    else Counted.ret ∅

/-- `Search(A)` (Algorithm 3) as a counted computation. -/
def searchAuxC (lam : ℕ) [NeZero lam] : ℕ → Finset α → Counted (Finset (Finset α))
  | 0, A => Counted.ret {A}
  | s + 1, A => MM.fillC (s := s + 1) (lam := lam) f d δ (searchAuxC lam s) A ((s + 1) * lam)
      (fun _ _ => none)

/-- The output of Algorithm 3 as a counted computation: the feasibility tests of the examined
sets of size `k`, and one value query for each feasible one. -/
def algorithmC (k lam : ℕ) [NeZero lam] : Counted (Option (Finset α)) :=
  (MM.searchAuxC f d δ lam k ∅).bind fun T0 =>
  (Counted.filter T0 fun S => if S.card = k then MM.feasC S else Counted.ret false).bind fun T =>
  (Counted.seqL (fun S => Counted.tick (f S)) T.toList).bind fun _ =>
  Counted.ret (if h : T.Nonempty then some (T.exists_max_image f h).choose else none)

lemma leafC_val {s lam : ℕ} (A : Finset α) (τ : Fin s → Fin lam → Option α) :
    (MM.leafC A τ).val = (univ.image fun J => A ∪ Rset τ J).filter MM.Feasible := by
  simp only [leafC, Counted.filter_val, feasC_val, decide_eq_true_eq]

lemma fillC_val {s lam : ℕ} [NeZero s] [NeZero lam]
    (recC : Finset α → Counted (Finset (Finset α))) (rec : Finset α → Finset (Finset α))
    (hrec : ∀ B, (recC B).val = rec B) (A : Finset α) :
    ∀ (m : ℕ) (τ : Fin s → Fin lam → Option α),
      (MM.fillC f d δ recC A m τ).val = MM.fill f d δ rec A m τ
  | 0, τ => by simp only [fillC, fill, leafC_val]
  | m + 1, τ => by
    unfold fillC fill
    by_cases hA : MM.Feasible A
    · simp only [dif_pos hA, Counted.bind_val, Counted.biUnionC_val, Counted.ret_val, hrec,
        fillC_val recC rec hrec A m]
      have hs : 1 ≤ s := Nat.one_le_iff_ne_zero.mpr (NeZero.ne s)
      rw [repC_val _ (residual_loopless A hA hs) (residual_rankLe A hA s)]
      congr 1
      exact rep_congr _ d δ _ fun x hx => by rw [Counted.table_val _ _ hx, weightC_val]
    · simp [dif_neg hA]

lemma searchAuxC_val (lam : ℕ) [NeZero lam] :
    ∀ (s : ℕ) (A : Finset α), (MM.searchAuxC f d δ lam s A).val = MM.searchAux f (lam := lam) d δ s A
  | 0, A => rfl
  | s + 1, A => by
    simp only [searchAuxC, searchAux]
    exact fillC_val MM f d δ _ _ (searchAuxC_val lam s) A _ _

/-- The counted algorithm computes the output of Algorithm 3. -/
theorem algorithmC_val (k lam : ℕ) [NeZero lam] :
    (MM.algorithmC f d δ k lam).val = MM.algorithm f d δ k lam := by
  have hT : (Counted.filter (MM.searchAuxC f d δ lam k ∅).val
      fun S => if S.card = k then MM.feasC S else Counted.ret false).val =
      (MM.searchAux f (lam := lam) d δ k ∅).filter fun S => MM.Feasible S ∧ S.card = k := by
    rw [Counted.filter_val, searchAuxC_val]
    refine filter_congr fun S _ => ?_
    by_cases h : S.card = k
    · simp [h, feasC_val]
    · simp [h]
  simp only [algorithmC, Counted.bind_val, Counted.ret_val, algorithm]
  rw [hT]

/-! ### Cost bounds -/

lemma candBound_mono (t H : ℕ) {κ κ' : ℕ} (h : κ ≤ κ') : candBound t H κ ≤ candBound t H κ' := by
  unfold candBound
  have : (H + 1) ^ κ ≤ (H + 1) ^ κ' := Nat.pow_le_pow_right (by omega) h
  have := Nat.mul_le_mul_left (t * H) this
  omega

/-- The size of `OnlineRep` in `𝕄_{A,s}` for `s ≤ k`. -/
lemma res_rep_card_le {t k H : ℕ} (ht : MM.FreqLe' t) {d : ℕ} (hd : 0 < d) {δ : ℝ} (hδ : 0 < δ)
    (hH : ((d : ℝ) / δ + 1) ^ (t * k) ≤ H) {A : Finset α} (hA : MM.Feasible A) {s : ℕ}
    (hs1 : 1 ≤ s) (hsk : s ≤ k) (D : Finset α) (w : α → ℝ) :
    ((MM.residual A hA s).rep d δ D w).card ≤ H := by
  have h1 := rep_card_le (residual_loopless A hA hs1) (residual_rankLe A hA s)
    (residual_freqLe A hA s ht) hd hδ D w
  have h2 : ((d : ℝ) / δ + 1) ^ (t * min d s) ≤ ((d : ℝ) / δ + 1) ^ (t * k) :=
    pow_le_pow_right₀ (by have : 0 ≤ (d : ℝ) / δ := by positivity
                          linarith)
      (Nat.mul_le_mul_left t ((min_le_right _ _).trans hsk))
  exact_mod_cast h1.trans (h2.trans hH)

/-- The queries at one node of the search tree, with `n = |E|`, plus those of a leaf. -/
def nodeQ (n t H k lam s : ℕ) : ℕ :=
  n * t + n * (2 * lam ^ s) + n * ((2 + H) * candBound t H k) + lam ^ s * (t * n)

lemma nodeQ_mono (n t H k lam : ℕ) [NeZero lam] (s : ℕ) :
    nodeQ n t H k lam s ≤ nodeQ n t H k lam (s + 1) := by
  unfold nodeQ
  have hl : 1 ≤ lam := Nat.one_le_iff_ne_zero.mpr (NeZero.ne lam)
  have : lam ^ s ≤ lam ^ (s + 1) := Nat.pow_le_pow_right hl (by omega)
  have h1 := Nat.mul_le_mul_left (n * 2) this
  have h2 := Nat.mul_le_mul_right (t * n) this
  nlinarith

lemma fill_arith (H m X P N F : ℕ) (hPN : P + H * N ≤ X) (hF : F ≤ (H + 1) ^ m * X) :
    P + H * (N + F) ≤ (H + 1) ^ (m + 1) * X := by
  have h1 : X ≤ (H + 1) ^ m * X := Nat.le_mul_of_pos_left X (by positivity)
  have h2 : (H + 1) ^ (m + 1) * X = (H + 1) ^ m * X + H * ((H + 1) ^ m * X) := by ring
  have h3 : H * F ≤ H * ((H + 1) ^ m * X) := Nat.mul_le_mul_left H hF
  have h4 : H * (N + F) = H * N + H * F := by ring
  omega

variable {MM f d δ}

lemma leafC_cost {t : ℕ} (ht : MM.FreqLe' t) {s lam : ℕ} (A : Finset α)
    (τ : Fin s → Fin lam → Option α) :
    (MM.leafC A τ).cost.q ≤ lam ^ s * (t * Fintype.card α) ∧ (MM.leafC A τ).cost.lp = 0 ∧
      (MM.leafC A τ).cost.sz = 0 := by
  simp only [leafC, Counted.filter_cost]
  refine ⟨?_, by rw [Tally.sum_lp]; simp [(MM.feasC_cost ht _).2.1],
    Tally.sum_sz_le _ _ 0 (fun S _ => (MM.feasC_cost ht S).2.2.le) |>.antisymm (Nat.zero_le _)⟩
  refine (Tally.sum_q_le _ _ (t * Fintype.card α) fun S _ =>
    (MM.feasC_cost ht S).1.trans (Nat.mul_le_mul_left t (card_le_univ S))).trans ?_
  refine Nat.mul_le_mul_right _ (card_image_le.trans ?_)
  simp [Fintype.card_fun]

/-- The cost of `Fill`: the search tree has at most `(H + 1)^m` nodes per call. -/
lemma fillC_cost {t k H : ℕ} (ht : MM.FreqLe' t) (hd : 0 < d) (hδ : 0 < δ)
    (hH : ((d : ℝ) / δ + 1) ^ (t * k) ≤ H) {s lam : ℕ} [NeZero s] [NeZero lam] (hsk : s ≤ k)
    (recC : Finset α → Counted (Finset (Finset α))) (Nq Nl : ℕ)
    (hrec : ∀ B, (recC B).cost.q ≤ Nq ∧ (recC B).cost.lp ≤ Nl ∧
      (recC B).cost.sz ≤ candBound t H k + H) (A : Finset α) :
    ∀ (m : ℕ) (τ : Fin s → Fin lam → Option α),
      (MM.fillC f d δ recC A m τ).cost.q ≤
          (H + 1) ^ m * (nodeQ (Fintype.card α) t H k lam s + H * Nq) ∧
        (MM.fillC f d δ recC A m τ).cost.lp ≤ (H + 1) ^ m * (Fintype.card α + H * Nl) ∧
        (MM.fillC f d δ recC A m τ).cost.sz ≤ candBound t H k + H
  | 0, τ => by
    obtain ⟨h1, h2, h3⟩ := leafC_cost (MM := MM) ht A τ
    simp only [fillC, pow_zero, one_mul]
    refine ⟨h1.trans (by unfold nodeQ; omega), by omega, by omega⟩
  | m + 1, τ => by
    unfold fillC
    by_cases hA : MM.Feasible A
    · rw [dif_pos hA]
      have hs1 : 1 ≤ s := Nat.one_le_iff_ne_zero.mpr (NeZero.ne s)
      set i := slotOf (s := s) (s * lam - (m + 1))
      set D := MM.domain A τ
      set W := Counted.table D (weightC f A τ i)
      obtain ⟨u1, u2, u3⟩ := MM.uC_cost ht A
      obtain ⟨r1, r2, r3⟩ := repC_cost (MM.resOracle A hA s) (residual_loopless A hA hs1)
        (residual_rankLe A hA s) (residual_freqLe A hA s ht) d δ D W.val H
        (MM.res_rep_card_le ht hd hδ hH hA hs1 hsk _ _)
      have hRc := MM.res_rep_card_le ht hd hδ hH hA hs1 hsk D W.val
      rw [← repC_val (MM.resOracle A hA s) (residual_loopless A hA hs1)
        (residual_rankLe A hA s)] at hRc
      have w1 : W.cost.q ≤ Fintype.card α * (2 * lam ^ s) := by
        simp only [W, Counted.table_cost]
        refine (Tally.sum_q_le _ _ _ fun x _ => (weightC_cost f A τ i x).1.le).trans ?_
        exact Nat.mul_le_mul_right _ (card_le_univ D)
      have w2 : W.cost.lp = 0 := by
        simp only [W, Counted.table_cost, Tally.sum_lp, (weightC_cost f A τ i _).2.1, sum_const_zero]
      have w3 : W.cost.sz = 0 := by
        simp only [W, Counted.table_cost]
        exact Tally.sum_sz_le _ _ 0 (fun x _ => (weightC_cost f A τ i x).2.2.le) |>.antisymm
          (Nat.zero_le _)
      have hcb : candBound t H (min d s) ≤ candBound t H k :=
        candBound_mono t H ((min_le_right _ _).trans hsk)
      have r1' : (repC (MM.resOracle A hA s) d (min d s) δ D W.val).cost.q ≤ Fintype.card α * ((2 + H) * candBound t H k) :=
        r1.trans (Nat.mul_le_mul (card_le_univ D) (Nat.mul_le_mul_left _ hcb))
      have r2' : (repC (MM.resOracle A hA s) d (min d s) δ D W.val).cost.lp ≤ Fintype.card α := r2.trans (card_le_univ D)
      have r3' : (repC (MM.resOracle A hA s) d (min d s) δ D W.val).cost.sz ≤ candBound t H k + H := r3.trans (by omega)
      set G := fun y => (recC (insert y A)).bind fun X =>
        (MM.fillC f d δ recC A m (upd τ i (roundOf s (s * lam - (m + 1))) y)).bind
          fun Y => Counted.ret (X ∪ Y)
      have hG : ∀ y, (G y).cost.q ≤ Nq + (H + 1) ^ m * (nodeQ (Fintype.card α) t H k lam s + H * Nq) ∧
          (G y).cost.lp ≤ Nl + (H + 1) ^ m * (Fintype.card α + H * Nl) ∧
          (G y).cost.sz ≤ candBound t H k + H := by
        intro y
        obtain ⟨a1, a2, a3⟩ := hrec (insert y A)
        obtain ⟨b1, b2, b3⟩ := fillC_cost ht hd hδ hH hsk recC Nq Nl hrec A m
          (upd τ i (roundOf s (s * lam - (m + 1))) y)
        simp only [G, Counted.bind_cost, Counted.ret_cost, add_zero, Tally.add_q, Tally.add_lp,
          Tally.add_sz]
        refine ⟨?_, ?_, max_le a3 b3⟩
        · omega
        · omega
      have hB : (Counted.biUnionC (repC (MM.resOracle A hA s) d (min d s) δ D W.val).val G).cost.q ≤
            H * (Nq + (H + 1) ^ m * (nodeQ (Fintype.card α) t H k lam s + H * Nq)) ∧
          (Counted.biUnionC (repC (MM.resOracle A hA s) d (min d s) δ D W.val).val G).cost.lp ≤ H * (Nl + (H + 1) ^ m * (Fintype.card α + H * Nl)) ∧
          (Counted.biUnionC (repC (MM.resOracle A hA s) d (min d s) δ D W.val).val G).cost.sz ≤ candBound t H k + H := by
        rw [Counted.biUnionC_cost]
        refine ⟨(Tally.sum_q_le _ _ _ fun y _ => (hG y).1).trans (Nat.mul_le_mul_right _ hRc),
          (Tally.sum_lp_le _ _ _ fun y _ => (hG y).2.1).trans (Nat.mul_le_mul_right _ hRc),
          Tally.sum_sz_le _ _ _ fun y _ => (hG y).2.2⟩
      obtain ⟨g1, g2, g3⟩ := hB
      simp only [Counted.bind_cost, Tally.add_q, Tally.add_lp, Tally.add_sz]
      refine ⟨?_, ?_, ?_⟩
      · have := fill_arith H m (nodeQ (Fintype.card α) t H k lam s + H * Nq)
          (Fintype.card α * t + Fintype.card α * (2 * lam ^ s) + Fintype.card α * ((2 + H) * candBound t H k)) Nq
          ((H + 1) ^ m * (nodeQ (Fintype.card α) t H k lam s + H * Nq)) (by unfold nodeQ; omega) le_rfl
        have e : H * (Nq + (H + 1) ^ m * (nodeQ (Fintype.card α) t H k lam s + H * Nq)) =
          H * Nq + H * ((H + 1) ^ m * (nodeQ (Fintype.card α) t H k lam s + H * Nq)) := by ring
        omega
      · have := fill_arith H m (Fintype.card α + H * Nl) (Fintype.card α) Nl ((H + 1) ^ m * (Fintype.card α + H * Nl)) le_rfl le_rfl
        have e : H * (Nl + (H + 1) ^ m * (Fintype.card α + H * Nl)) =
          H * Nl + H * ((H + 1) ^ m * (Fintype.card α + H * Nl)) := by ring
        omega
      · exact max_le (by omega) (max_le (by omega) (max_le r3' g3))
    · rw [dif_neg hA]; simp

/-- The number of nodes of the search tree of `Search` with `s` slots, up to the factor
`B(s)`: `2^s ((H+1)^(λ+1))^(s²)`. -/
def treeBound (H lam s : ℕ) : ℕ := 2 ^ s * ((H + 1) ^ (lam + 1)) ^ (s ^ 2)

lemma closed_step (H lam s Bs Bs1 N : ℕ) (hB : Bs ≤ Bs1) (hN : N ≤ treeBound H lam s * Bs) :
    (H + 1) ^ ((s + 1) * lam) * (Bs1 + H * N) ≤ treeBound H lam (s + 1) * Bs1 := by
  unfold treeBound at *
  set Y := (H + 1) ^ (lam + 1) with hY
  set a := (H + 1) ^ ((s + 1) * lam) with ha
  have hH1 : 1 ≤ H + 1 := by omega
  have hYs : Y ^ (s + 1) = (H + 1) ^ ((lam + 1) * (s + 1)) := by rw [hY, ← pow_mul]
  have ha1 : a ≤ Y ^ (s + 1) := by
    rw [hYs]; exact Nat.pow_le_pow_right hH1 (by nlinarith)
  have ha2 : a * H ≤ Y ^ (s + 1) := by
    calc a * H ≤ a * (H + 1) := Nat.mul_le_mul_left a (by omega)
      _ = (H + 1) ^ ((s + 1) * lam + 1) := by rw [ha, pow_succ]
      _ ≤ Y ^ (s + 1) := by rw [hYs]; exact Nat.pow_le_pow_right hH1 (by nlinarith)
  have hY1 : 1 ≤ Y := Nat.one_le_pow _ _ (by omega)
  have hY2 : Y ^ (s + 1) ≤ Y ^ ((s + 1) ^ 2) := Nat.pow_le_pow_right hY1 (by nlinarith)
  have hY3 : Y ^ (s + 1) * Y ^ (s ^ 2) ≤ Y ^ ((s + 1) ^ 2) := by
    rw [← pow_add]; exact Nat.pow_le_pow_right hY1 (by nlinarith)
  have e1 : a * (Bs1 + H * N) = a * Bs1 + (a * H) * N := by ring
  have s1 : a * Bs1 ≤ Y ^ ((s + 1) ^ 2) * Bs1 := Nat.mul_le_mul_right _ (ha1.trans hY2)
  have s2 : (a * H) * N ≤ 2 ^ s * Y ^ ((s + 1) ^ 2) * Bs1 := by
    calc (a * H) * N ≤ Y ^ (s + 1) * (2 ^ s * Y ^ (s ^ 2) * Bs) := Nat.mul_le_mul ha2 hN
      _ = 2 ^ s * (Y ^ (s + 1) * Y ^ (s ^ 2)) * Bs := by ring
      _ ≤ 2 ^ s * Y ^ ((s + 1) ^ 2) * Bs1 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hY3) hB
  have e2 : 2 ^ (s + 1) * Y ^ ((s + 1) ^ 2) * Bs1 =
      2 ^ s * Y ^ ((s + 1) ^ 2) * Bs1 + 2 ^ s * Y ^ ((s + 1) ^ 2) * Bs1 := by ring
  have s3 : Y ^ ((s + 1) ^ 2) * Bs1 ≤ 2 ^ s * Y ^ ((s + 1) ^ 2) * Bs1 := by
    rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (by positivity)
  rw [e1, e2]; omega

/-- The number of sets examined by `Fill`. -/
lemma fill_card {t k H : ℕ} (ht : MM.FreqLe' t) (hd : 0 < d) (hδ : 0 < δ)
    (hH : ((d : ℝ) / δ + 1) ^ (t * k) ≤ H) {s lam : ℕ} [NeZero s] [NeZero lam] (hsk : s ≤ k)
    (rec : Finset α → Finset (Finset α)) (Nc : ℕ) (hrec : ∀ B, (rec B).card ≤ Nc)
    (A : Finset α) :
    ∀ (m : ℕ) (τ : Fin s → Fin lam → Option α),
      (MM.fill f d δ rec A m τ).card ≤ (H + 1) ^ m * (lam ^ s + H * Nc)
  | 0, τ => by
    simp only [fill, pow_zero, one_mul]
    refine (card_filter_le _ _).trans (card_image_le.trans ?_)
    simp
  | m + 1, τ => by
    unfold fill
    by_cases hA : MM.Feasible A
    · rw [dif_pos hA]
      have hs1 : 1 ≤ s := Nat.one_le_iff_ne_zero.mpr (NeZero.ne s)
      have hC := MM.res_rep_card_le ht hd hδ hH hA hs1 hsk (MM.domain A τ)
        (weight f A τ (slotOf (s * lam - (m + 1))))
      refine card_biUnion_le.trans ?_
      have hF : ∀ y ∈ (MM.residual A hA s).rep d δ (MM.domain A τ)
          (weight f A τ (slotOf (s * lam - (m + 1)))),
          (rec (insert y A) ∪ MM.fill f d δ rec A m
            (upd τ (slotOf (s * lam - (m + 1))) (roundOf s (s * lam - (m + 1))) y)).card ≤
          Nc + (H + 1) ^ m * (lam ^ s + H * Nc) := fun y _ =>
        (card_union_le _ _).trans (Nat.add_le_add (hrec _) (fill_card ht hd hδ hH hsk rec Nc hrec A m _))
      refine (sum_le_sum hF).trans ?_
      rw [sum_const, smul_eq_mul]
      refine (Nat.mul_le_mul_right _ hC).trans ?_
      simpa using fill_arith H m (lam ^ s + H * Nc) 0 Nc ((H + 1) ^ m * (lam ^ s + H * Nc))
        (by omega) le_rfl
    · rw [dif_neg hA]; simp

/-- **The size of the search tree of Theorem 1.2.** `Search(A)` with `s ≤ k` slots makes at
most `treeBound H λ s · nodeQ` queries and solves at most `treeBound H λ s · n` linear programs,
each with at most `candBound t H k + H` variables and constraints. -/
theorem searchAuxC_cost {t k H : ℕ} (ht : MM.FreqLe' t) (hd : 0 < d) (hδ : 0 < δ)
    (hH : ((d : ℝ) / δ + 1) ^ (t * k) ≤ H) (lam : ℕ) [NeZero lam] :
    ∀ s, s ≤ k → ∀ A : Finset α,
      (MM.searchAuxC f d δ lam s A).cost.q ≤
          treeBound H lam s * nodeQ (Fintype.card α) t H k lam s ∧
        (MM.searchAuxC f d δ lam s A).cost.lp ≤ treeBound H lam s * Fintype.card α ∧
        (MM.searchAuxC f d δ lam s A).cost.sz ≤ candBound t H k + H
  | 0, _, A => by simp [searchAuxC]
  | s + 1, hsk, A => by
    have ih := searchAuxC_cost ht hd hδ hH lam s (by omega)
    obtain ⟨h1, h2, h3⟩ := fillC_cost (MM := MM) (f := f) ht hd hδ hH (s := s + 1) (lam := lam)
      hsk (MM.searchAuxC f d δ lam s) _ _ ih A ((s + 1) * lam) (fun _ _ => none)
    simp only [searchAuxC]
    refine ⟨h1.trans (closed_step H lam s _ _ _ (nodeQ_mono _ _ _ _ _ s) le_rfl),
      h2.trans (closed_step H lam s _ _ _ le_rfl le_rfl), h3⟩

/-- The number of sets examined by `Search(A)` with `s ≤ k` slots. -/
theorem searchAux_card {t k H : ℕ} (ht : MM.FreqLe' t) (hd : 0 < d) (hδ : 0 < δ)
    (hH : ((d : ℝ) / δ + 1) ^ (t * k) ≤ H) (lam : ℕ) [NeZero lam] :
    ∀ s, s ≤ k → ∀ A : Finset α,
      (MM.searchAux f (lam := lam) d δ s A).card ≤ treeBound H lam s * lam ^ s
  | 0, _, A => by simp [searchAux, treeBound]
  | s + 1, hsk, A => by
    have ih := searchAux_card ht hd hδ hH lam s (by omega)
    have hl : 1 ≤ lam := Nat.one_le_iff_ne_zero.mpr (NeZero.ne lam)
    have h := fill_card (MM := MM) (f := f) ht hd hδ hH (s := s + 1) (lam := lam) hsk
      (MM.searchAux f d δ s) _ ih A ((s + 1) * lam) (fun _ _ => none)
    simp only [searchAux]
    exact h.trans (closed_step H lam s _ _ _ (Nat.pow_le_pow_right hl (by omega)) le_rfl)

/-- **Running time of Algorithm 3.** -/
theorem algorithmC_cost {t k H : ℕ} (ht : MM.FreqLe' t) (hd : 0 < d) (hδ : 0 < δ)
    (hH : ((d : ℝ) / δ + 1) ^ (t * k) ≤ H) (lam : ℕ) [NeZero lam] :
    (MM.algorithmC f d δ k lam).cost.q ≤
        treeBound H lam k * (nodeQ (Fintype.card α) t H k lam k +
          lam ^ k * (t * Fintype.card α + 1)) ∧
      (MM.algorithmC f d δ k lam).cost.lp ≤ treeBound H lam k * Fintype.card α ∧
      (MM.algorithmC f d δ k lam).cost.sz ≤ candBound t H k + H := by
  obtain ⟨c1, c2, c3⟩ := searchAuxC_cost (MM := MM) (f := f) ht hd hδ hH lam k le_rfl ∅
  have hT := searchAux_card (MM := MM) (f := f) ht hd hδ hH lam k le_rfl ∅
  rw [← searchAuxC_val] at hT
  simp only [algorithmC, Counted.bind_cost, Counted.ret_cost, add_zero, Tally.add_q, Tally.add_lp,
    Tally.add_sz]
  set T0 := (MM.searchAuxC f d δ lam k ∅).val
  set P := fun S : Finset α => if S.card = k then MM.feasC S else Counted.ret false
  have hP : ∀ S, (P S).cost.q ≤ t * Fintype.card α ∧ (P S).cost.lp = 0 ∧ (P S).cost.sz = 0 := by
    intro S
    simp only [P]
    split_ifs
    · obtain ⟨a1, a2, a3⟩ := MM.feasC_cost ht S
      exact ⟨a1.trans (Nat.mul_le_mul_left t (card_le_univ S)), a2, a3⟩
    · simp
  have f1 : (Counted.filter T0 P).cost.q ≤ T0.card * (t * Fintype.card α) := by
    rw [Counted.filter_cost]; exact Tally.sum_q_le _ _ _ fun S _ => (hP S).1
  have f2 : (Counted.filter T0 P).cost.lp = 0 := by
    rw [Counted.filter_cost, Tally.sum_lp]; simp [(hP _).2.1]
  have f3 : (Counted.filter T0 P).cost.sz = 0 := by
    rw [Counted.filter_cost]
    exact Tally.sum_sz_le _ _ 0 (fun S _ => (hP S).2.2.le) |>.antisymm (Nat.zero_le _)
  set T := (Counted.filter T0 P).val
  have hTT : T.card ≤ T0.card := by
    simp only [T, Counted.filter_val]; exact card_filter_le _ _
  have g1 : (Counted.seqL (fun S => Counted.tick (f S)) T.toList).cost.q ≤ T0.card := by
    rw [Counted.seqL_cost_toList, Tally.sum_q]; simpa using hTT
  have g2 : (Counted.seqL (fun S => Counted.tick (f S)) T.toList).cost.lp = 0 := by
    rw [Counted.seqL_cost_toList, Tally.sum_lp]; simp
  have g3 : (Counted.seqL (fun S => Counted.tick (f S)) T.toList).cost.sz = 0 := by
    rw [Counted.seqL_cost_toList]
    exact Tally.sum_sz_le _ _ 0 (fun S _ => by simp) |>.antisymm (Nat.zero_le _)
  refine ⟨?_, by omega, max_le c3 (max_le (by omega) (by omega))⟩
  have e : treeBound H lam k * (nodeQ (Fintype.card α) t H k lam k +
      lam ^ k * (t * Fintype.card α + 1)) = treeBound H lam k * nodeQ (Fintype.card α) t H k lam k +
      (treeBound H lam k * lam ^ k) * (t * Fintype.card α) + treeBound H lam k * lam ^ k := by ring
  have := Nat.mul_le_mul_right (t * Fintype.card α) hT
  omega

/-- The bound `h = (4tk²λ² + 1)^{tk}` on the size of `OnlineRep` for the parameters of
Theorem 1.2. -/
def hBound (t k lam : ℕ) : ℕ := (4 * t * k ^ 2 * lam ^ 2 + 1) ^ (t * k)

/-- **Theorem 1.2 with its running time.** The counted algorithm returns the set of
Theorem 1.2, with at most `treeBound h λ k · (nodeQ + λ^k (tn + 1))` oracle queries
(independence and value queries), at most `treeBound h λ k · n` linear programs, each with at
most `candBound t h k + h` variables and constraints, where `h = (4tk²λ² + 1)^{tk}`. -/
theorem theorem_1_2_time (hf : Submodular f) (hf0 : ∀ S, 0 ≤ f S) {t k : ℕ} (ht : MM.FreqLe' t)
    (ht1 : 1 ≤ t) (hk : 1 ≤ k) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (lam : ℕ)
    (hlam : lam = ⌈2 / ε⌉₊) [NeZero lam] (O : Finset α) (hO : MM.Feasible O) (hOk : O.card = k) :
    ∃ S, (MM.algorithmC f (t * k) (1 / (4 * k * (lam : ℝ) ^ 2)) k lam).val = some S ∧
      MM.Feasible S ∧ S.card = k ∧ (1 - Real.exp (-1) - ε) * f O ≤ f S ∧
      (MM.algorithmC f (t * k) (1 / (4 * k * (lam : ℝ) ^ 2)) k lam).cost.q ≤
        treeBound (hBound t k lam) lam k * (nodeQ (Fintype.card α) t (hBound t k lam) k lam k +
          lam ^ k * (t * Fintype.card α + 1)) ∧
      (MM.algorithmC f (t * k) (1 / (4 * k * (lam : ℝ) ^ 2)) k lam).cost.lp ≤
        treeBound (hBound t k lam) lam k * Fintype.card α ∧
      (MM.algorithmC f (t * k) (1 / (4 * k * (lam : ℝ) ^ 2)) k lam).cost.sz ≤
        candBound t (hBound t k lam) k + hBound t k lam := by
  obtain ⟨S, h1, h2, h3, h4⟩ := MM.theorem_1_2 f hf hf0 ht ht1 hk hε0 hε1 lam hlam O hO hOk
  have hlampos : (0 : ℝ) < lam := by
    have := NeZero.ne lam; positivity
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hd : 0 < t * k := Nat.mul_pos ht1 hk
  have hδ : (0 : ℝ) < 1 / (4 * k * (lam : ℝ) ^ 2) := by positivity
  have hH : (((t * k : ℕ) : ℝ) / (1 / (4 * k * (lam : ℝ) ^ 2)) + 1) ^ (t * k) ≤
      (hBound t k lam : ℝ) := by
    unfold hBound
    push_cast
    apply le_of_eq
    congr 1
    field_simp
  obtain ⟨c1, c2, c3⟩ := algorithmC_cost (MM := MM) (f := f) ht hd hδ hH lam
  refine ⟨S, by rw [algorithmC_val]; exact h1, h2, h3, h4, c1, c2, c3⟩

end Matchoid

end

end MatchoidFPT
