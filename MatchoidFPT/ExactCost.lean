module

public import MatchoidFPT.NoRestartCost
public import MatchoidFPT.ExactMain
public import MatchoidFPT.CandCost

@[expose] public section

namespace MatchoidFPT

/-!
# The running time of the algorithm of Theorem 1.1

* `reserveC`: `U_∅` and `Rep(U_∅, 0)` in `𝕄_{∅,k}` (the reserve set `C₀`).
* `guessesC`: the feasibility tests of the sets `A ⊆ C₀` with `|A| ≤ k`.
* `xsearchC`: `Search(A)` as a counted computation. It computes `U_A`; an update computes the
  weights on `D_i` and `Rep(D_i, w)` in `𝕄_{A,s}`; a leaf tests the feasibility of
  the sets `A ∪ R ∪ Y` with `Y ⊆ C₀ \ A`, `|Y| ≤ s`, over the `λ^s` outcomes of `R`. (The search
  is only run on the guesses, which were tested for feasibility.)
* `xalgorithmC`: all of it, plus one value query for every examined set.
* `xalgorithmC_val`: the counted program computes `xalgorithm`.
* `theorem_1_1_time`: Theorem 1.1 with the number of queries. The algorithm solves no
  linear programs.
-/

open Finset Classical

noncomputable section

namespace Matchoid

variable {α : Type*} [Fintype α] {l : ℕ} (MM : Matchoid α l) (f : Finset α → ℝ) (q : ℕ)

section Programs

variable {s lam : ℕ}

end Programs

/-! ### The counted programs compute the algorithm -/

section Val

variable {MM f q}

lemma xfill_spec {s lam : ℕ} [NeZero s] [NeZero lam] {k : ℕ} {A : Finset α}
    {hA : MM.Feasible A} {C0 : Finset α} :
    ∀ (m : ℕ) (τ : Fin s → Fin lam → Option α) (S : Finset α),
      S ∈ MM.xfill f q k A hA C0 m τ → MM.Feasible S ∧ S.card = k
  | 0, τ, S, h => by simp only [xfill, xleaves, mem_filter] at h; exact h.2
  | m + 1, τ, S, h => by
    simp only [xfill, mem_union, mem_biUnion] at h
    rcases h with ⟨y, -, hy⟩ | h
    · exact xfill_spec m _ S hy
    · exact xfill_spec m τ S h

lemma xexamined_spec {k lam : ℕ} [NeZero lam] {S : Finset α}
    (h : S ∈ MM.xexamined f q k lam) : MM.Feasible S ∧ S.card = k := by
  obtain ⟨A, hA, hS⟩ := mem_biUnion.mp h
  obtain ⟨-, hAf, hAk⟩ := mem_filter.mp hA
  unfold xsearch at hS
  rw [dif_pos hAf] at hS
  by_cases hs : k - A.card = 0
  · rw [dif_pos hs] at hS
    rw [mem_singleton.mp hS]; exact ⟨hAf, by omega⟩
  · rw [dif_neg hs] at hS
    haveI : NeZero (k - A.card) := ⟨hs⟩
    exact xfill_spec _ _ S hS

variable (MM f q)

lemma xcandC_val {s lam : ℕ} [NeZero s] [NeZero lam] (A : Finset α) (hA : MM.Feasible A)
    (C0 : Finset α) (τ : Fin s → Fin lam → Option α) (n : ℕ) :
    (MM.xcandC f q A hA C0 τ n).val = MM.xcand f q A hA C0 τ n := by
  simp only [xcandC, xcand, Counted.bind_val, repC'_val]
  exact rep'_congr _ _ _ fun x hx => by rw [Counted.table_val _ _ hx, weightC_val]

lemma xleafC_val {s lam : ℕ} (k : ℕ) (A C0 : Finset α) (τ : Fin s → Fin lam → Option α) :
    (MM.xleafC k A C0 τ).val = MM.xleaves k A C0 τ := by
  simp only [xleafC, xleaves, Counted.filter_val]
  refine filter_congr fun S _ => ?_
  by_cases h : S.card = k
  · rw [if_pos h, feasC_val]; simp [h]
  · rw [if_neg h]; simp [h]

lemma xfillC_val {s lam : ℕ} [NeZero s] [NeZero lam] (k : ℕ) (A : Finset α)
    (hA : MM.Feasible A) (C0 : Finset α) :
    ∀ (m : ℕ) (τ : Fin s → Fin lam → Option α),
      (MM.xfillC f q k A hA C0 m τ).val = MM.xfill f q k A hA C0 m τ
  | 0, τ => MM.xleafC_val k A C0 τ
  | m + 1, τ => by
    simp only [xfillC, xfill, Counted.bind_val, Counted.ret_val, Counted.biUnionC_val,
      xcandC_val, xfillC_val k A hA C0 m]

lemma xsearchC_val (k lam : ℕ) [NeZero lam] (C0 A : Finset α) :
    (MM.xsearchC f q k lam C0 A).val = MM.xsearch f q k lam C0 A := by
  unfold xsearchC xsearch
  by_cases hA : MM.Feasible A
  · rw [dif_pos hA, dif_pos hA]
    by_cases hs : k - A.card = 0
    · rw [dif_pos hs, dif_pos hs]; rfl
    · rw [dif_neg hs, dif_neg hs]
      simp only [Counted.bind_val, xfillC_val]
  · rw [dif_neg hA, dif_neg hA]; rfl

lemma uC_val (A : Finset α) (hA : MM.Feasible A) :
    (MM.uC A).val = univ.filter fun x => MM.Addable A x := by
  simp only [uC, Counted.filter_val]
  exact filter_congr fun x _ => by rw [addC_val _ hA]; simp

lemma reserveC_val (k : ℕ) :
    (MM.reserveC q k).val = MM.reserve q k := by
  simp only [reserveC, reserve, Counted.bind_val, uC_val MM ∅ MM.feasible_empty, repC'_val]

lemma guessesC_val (k : ℕ) (C0 : Finset α) :
    (MM.guessesC k C0).val = MM.guesses k C0 := by
  simp only [guessesC, guesses, Counted.filter_val, feasC_val, filter_filter]
  exact filter_congr fun A _ => by simp [and_comm]

theorem xalgorithmC_val (k lam : ℕ) [NeZero lam] :
    (MM.xalgorithmC f q k lam).val = MM.xalgorithm f q k lam := by
  simp only [xalgorithmC, xalgorithm, Counted.bind_val, Counted.ret_val, reserveC_val MM q k,
    guessesC_val, Counted.biUnionC_val, xsearchC_val]
  have e : (MM.xexamined f q k lam).filter (fun S => MM.Feasible S ∧ S.card = k) =
      MM.xexamined f q k lam := filter_true_of_mem fun S hS => xexamined_spec hS
  simp only [e]
  rfl

end Val

/-! ### Cost bounds -/

lemma candSize_mono {t s k q : ℕ} (hsk : s ≤ k) : candSize t s q ≤ candSize t k q := by
  unfold candSize
  calc ((t + 1) * s * q + 2) ^ (2 * ((t + 1) * s)) ≤
        ((t + 1) * k * q + 2) ^ (2 * ((t + 1) * s)) := by
        apply Nat.pow_le_pow_left
        have := Nat.mul_le_mul_right q (Nat.mul_le_mul_left (t + 1) hsk)
        omega
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by
        have := Nat.mul_le_mul_left (t + 1) hsk; omega)

/-- The size of `Rep(D, w)` in `𝕄_{A,s}`. -/
lemma res_rep'_card_le {t k : ℕ} (ht : MM.FreqLe' t) (hq1 : 1 ≤ q) {A : Finset α}
    (hA : MM.Feasible A) {s : ℕ} (hs1 : 1 ≤ s) (hsk : s ≤ k) (D : Finset α) (w : α → ℝ) :
    ((MM.residual A hA s).rep' s q D w).card ≤ candSize t k q :=
  (rep'_card_le (residual_loopless A hA hs1) (residual_freqLe A hA s ht)
    (residual_rankLe A hA s) hs1 hq1 D w).trans (candSize_mono hsk)

section Cost

variable {MM f q}

lemma xleafC_cost {t : ℕ} (ht : MM.FreqLe' t) {s lam : ℕ} [NeZero lam] {k c : ℕ} (hsk : s ≤ k)
    (A C0 : Finset α) (hC0 : C0.card ≤ c) (τ : Fin s → Fin lam → Option α) :
    (MM.xleafC k A C0 τ).cost.q ≤ lam ^ k * (c + 1) ^ k * (t * Fintype.card α) ∧
      (MM.xleafC k A C0 τ).cost.lp = 0 ∧ (MM.xleafC k A C0 τ).cost.sz = 0 := by
  set P := fun S : Finset α => if S.card = k then MM.feasC S else Counted.ret false
  have hP : ∀ S, (P S).cost.q ≤ t * Fintype.card α ∧ (P S).cost.lp = 0 ∧ (P S).cost.sz = 0 := by
    intro S
    simp only [P]
    split_ifs
    · obtain ⟨a1, a2, a3⟩ := MM.feasC_cost ht S
      exact ⟨a1.trans (Nat.mul_le_mul_left t (card_le_univ S)), a2, a3⟩
    · simp
  simp only [xleafC, Counted.filter_cost]
  refine ⟨?_, Nat.le_zero.mp ((Tally.sum_lp_le _ _ 0 fun S _ => (hP S).2.1.le).trans (by simp)),
    Tally.sum_sz_le _ _ 0 (fun S _ => (hP S).2.2.le) |>.antisymm (Nat.zero_le _)⟩
  refine (Tally.sum_q_le _ _ _ fun S _ => (hP S).1).trans (Nat.mul_le_mul_right _ ?_)
  have hl : 1 ≤ lam := Nat.one_le_iff_ne_zero.mpr (NeZero.ne lam)
  refine card_biUnion_le.trans ?_
  calc ∑ J : Fin s → Fin lam, (((C0 \ A).powerset.filter fun Y => Y.card ≤ s).image
          fun Y => A ∪ Rset τ J ∪ Y).card
        ≤ ∑ _J : Fin s → Fin lam, (c + 1) ^ k := sum_le_sum fun J _ => by
          refine card_image_le.trans ((card_powerset_filter_le _ s).trans ?_)
          calc ((C0 \ A).card + 1) ^ s ≤ (c + 1) ^ s :=
                Nat.pow_le_pow_left (by have := card_le_card (sdiff_subset (s := C0) (t := A))
                                        omega) _
            _ ≤ (c + 1) ^ k := Nat.pow_le_pow_right (by omega) hsk
    _ = lam ^ s * (c + 1) ^ k := by simp [Fintype.card_fun]
    _ ≤ lam ^ k * (c + 1) ^ k := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hl hsk)

lemma xcandC_cost {t k : ℕ} (ht : MM.FreqLe' t) (hq1 : 1 ≤ q) {s lam : ℕ} [NeZero s]
    [NeZero lam] (hsk : s ≤ k) (A : Finset α) (hA : MM.Feasible A) (C0 : Finset α)
    (τ : Fin s → Fin lam → Option α) (n : ℕ) :
    (MM.xcandC f q A hA C0 τ n).cost.q ≤ Fintype.card α * (2 * lam ^ k) +
        candSize t k q * (Fintype.card α * peelBound t k (candSize t k q)) ∧
      (MM.xcandC f q A hA C0 τ n).cost.lp = 0 ∧ (MM.xcandC f q A hA C0 τ n).cost.sz = 0 := by
  have hs1 : 1 ≤ s := Nat.one_le_iff_ne_zero.mpr (NeZero.ne s)
  have hl : 1 ≤ lam := Nat.one_le_iff_ne_zero.mpr (NeZero.ne lam)
  simp only [xcandC, Counted.bind_cost, Tally.add_q, Tally.add_lp, Tally.add_sz]
  set i := slotOf (s := s) n
  set D := MM.xdomain A C0 τ i
  set W := Counted.table D (weightC f A τ i)
  have w1 : W.cost.q ≤ Fintype.card α * (2 * lam ^ k) := by
    simp only [W, Counted.table_cost]
    refine (Tally.sum_q_le _ _ (2 * lam ^ k) fun x _ => ?_).trans ?_
    · rw [(weightC_cost f A τ i x).1]
      exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right hl hsk)
    · exact Nat.mul_le_mul_right _ (card_le_univ D)
  have w2 : W.cost.lp = 0 := by
    simp only [W, Counted.table_cost, Tally.sum_lp, (weightC_cost f A τ i _).2.1, sum_const_zero]
  have w3 : W.cost.sz = 0 := by
    simp only [W, Counted.table_cost]
    exact Tally.sum_sz_le _ _ 0 (fun x _ => (weightC_cost f A τ i x).2.2.le) |>.antisymm
      (Nat.zero_le _)
  obtain ⟨r1, r2, r3⟩ := repC'_cost (MM.resOracle A hA s) (residual_freqLe A hA s ht) s q D W.val
    (MM.res_rep'_card_le q ht hq1 hA hs1 hsk D W.val)
  have e : candSize t k q * (D.card * peelBound t s (candSize t k q)) ≤
      candSize t k q * (Fintype.card α * peelBound t k (candSize t k q)) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul (card_le_univ D) (peelBound_mono hsk le_rfl))
  exact ⟨by omega, by omega, by simp [w3, r3]⟩

/-- The cost of `Fill` with `m` updates remaining. -/
lemma xfillC_cost {t k c : ℕ} (ht : MM.FreqLe' t) (hq1 : 1 ≤ q) {s lam : ℕ} [NeZero s]
    [NeZero lam] (hsk : s ≤ k) (A : Finset α) (hA : MM.Feasible A) (C0 : Finset α)
    (hC0 : C0.card ≤ c) :
    ∀ (m : ℕ) (τ : Fin s → Fin lam → Option α),
      (MM.xfillC f q k A hA C0 m τ).cost.q ≤
          (candSize t k q + 2) ^ m * nodeQX (Fintype.card α) t k lam q c ∧
        (MM.xfillC f q k A hA C0 m τ).cost.lp = 0 ∧ (MM.xfillC f q k A hA C0 m τ).cost.sz = 0
  | 0, τ => by
    obtain ⟨h1, h2, h3⟩ := xleafC_cost (MM := MM) ht hsk A C0 hC0 τ
    simp only [xfillC, pow_zero, one_mul]
    exact ⟨h1.trans (by unfold nodeQX; omega), h2, h3⟩
  | m + 1, τ => by
    have hs1 : 1 ≤ s := Nat.one_le_iff_ne_zero.mpr (NeZero.ne s)
    obtain ⟨c1, c2, c3⟩ := xcandC_cost (f := f) ht hq1 hsk A hA C0 τ (s * lam - (m + 1))
    have hC : (MM.xcandC f q A hA C0 τ (s * lam - (m + 1))).val.card ≤ candSize t k q := by
      rw [xcandC_val]
      exact MM.res_rep'_card_le q ht hq1 hA hs1 hsk _ _
    obtain ⟨b1, b2, b3⟩ := xfillC_cost ht hq1 hsk A hA C0 hC0 m τ
    have hU : ∀ y, _ := fun y => xfillC_cost ht hq1 hsk A hA C0 hC0 m
      (upd τ (slotOf (s * lam - (m + 1))) (roundOf s (s * lam - (m + 1))) y)
    simp only [xfillC, Counted.bind_cost, Counted.ret_cost, add_zero, Tally.add_q, Tally.add_lp,
      Tally.add_sz]
    set C := (MM.xcandC f q A hA C0 τ (s * lam - (m + 1))).val
    set g := fun y => MM.xfillC f q k A hA C0 m
      (upd τ (slotOf (s * lam - (m + 1))) (roundOf s (s * lam - (m + 1))) y)
    have u1 : (Counted.biUnionC C g).cost.q ≤
        candSize t k q * ((candSize t k q + 2) ^ m * nodeQX (Fintype.card α) t k lam q c) := by
      rw [Counted.biUnionC_cost]
      exact (Tally.sum_q_le _ _ _ fun y _ => (hU y).1).trans (Nat.mul_le_mul_right _ hC)
    have u2 : (Counted.biUnionC C g).cost.lp = 0 := by
      rw [Counted.biUnionC_cost, Tally.sum_lp]
      exact sum_eq_zero fun y _ => (hU y).2.1
    have u3 : (Counted.biUnionC C g).cost.sz = 0 := by
      rw [Counted.biUnionC_cost]
      exact Tally.sum_sz_le _ _ 0 (fun y _ => (hU y).2.2.le) |>.antisymm (Nat.zero_le _)
    refine ⟨?_, by simp [c2, u2, b2], by simp [c3, u3, b3]⟩
    set X := nodeQX (Fintype.card α) t k lam q c
    have hX : X ≤ (candSize t k q + 2) ^ m * X := Nat.le_mul_of_pos_left X (by positivity)
    have e : (candSize t k q + 2) ^ (m + 1) * X =
        candSize t k q * ((candSize t k q + 2) ^ m * X) + 2 * ((candSize t k q + 2) ^ m * X) := by
      ring
    have hc : (MM.xcandC f q A hA C0 τ (s * lam - (m + 1))).cost.q ≤ X := by
      simp only [X]; unfold nodeQX; omega
    omega

/-- The number of sets examined by `Fill`. -/
lemma xfill_card {t k c : ℕ} (ht : MM.FreqLe' t) (hq1 : 1 ≤ q) {s lam : ℕ} [NeZero s]
    [NeZero lam] (hsk : s ≤ k) (A : Finset α) (hA : MM.Feasible A) (C0 : Finset α)
    (hC0 : C0.card ≤ c) :
    ∀ (m : ℕ) (τ : Fin s → Fin lam → Option α),
      (MM.xfill f q k A hA C0 m τ).card ≤ (candSize t k q + 2) ^ m * (lam ^ k * (c + 1) ^ k)
  | 0, τ => by
    simp only [xfill, pow_zero, one_mul, xleaves]
    have hl : 1 ≤ lam := Nat.one_le_iff_ne_zero.mpr (NeZero.ne lam)
    refine (card_filter_le _ _).trans (card_biUnion_le.trans ?_)
    calc ∑ J : Fin s → Fin lam, (((C0 \ A).powerset.filter fun Y => Y.card ≤ s).image
            fun Y => A ∪ Rset τ J ∪ Y).card
          ≤ ∑ _J : Fin s → Fin lam, (c + 1) ^ k := sum_le_sum fun J _ => by
            refine card_image_le.trans ((card_powerset_filter_le _ s).trans ?_)
            calc ((C0 \ A).card + 1) ^ s ≤ (c + 1) ^ s :=
                  Nat.pow_le_pow_left (by have := card_le_card (sdiff_subset (s := C0) (t := A))
                                          omega) _
              _ ≤ (c + 1) ^ k := Nat.pow_le_pow_right (by omega) hsk
      _ = lam ^ s * (c + 1) ^ k := by simp [Fintype.card_fun]
      _ ≤ lam ^ k * (c + 1) ^ k := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hl hsk)
  | m + 1, τ => by
    have hs1 : 1 ≤ s := Nat.one_le_iff_ne_zero.mpr (NeZero.ne s)
    have hC : (MM.xcand f q A hA C0 τ (s * lam - (m + 1))).card ≤ candSize t k q :=
      MM.res_rep'_card_le q ht hq1 hA hs1 hsk _ _
    simp only [xfill]
    refine (card_union_le _ _).trans ?_
    have h2 := xfill_card ht hq1 hsk A hA C0 hC0 m τ
    set B := lam ^ k * (c + 1) ^ k
    have h1 : ((MM.xcand f q A hA C0 τ (s * lam - (m + 1))).biUnion fun y => MM.xfill f q k A
        hA C0 m (upd τ (slotOf (s * lam - (m + 1))) (roundOf s (s * lam - (m + 1))) y)).card ≤
        candSize t k q * ((candSize t k q + 2) ^ m * B) := by
      refine card_biUnion_le.trans ?_
      refine (sum_le_sum fun y _ => xfill_card ht hq1 hsk A hA C0 hC0 m _).trans ?_
      rw [sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right _ hC
    have e : (candSize t k q + 2) ^ (m + 1) * B =
        candSize t k q * ((candSize t k q + 2) ^ m * B) + 2 * ((candSize t k q + 2) ^ m * B) := by
      ring
    omega

/-- **The cost of `Search(A)`.** -/
theorem xsearchC_cost {t k c : ℕ} (ht : MM.FreqLe' t) (hq1 : 1 ≤ q) (lam : ℕ) [NeZero lam]
    (C0 A : Finset α) (hC0 : C0.card ≤ c) :
    (MM.xsearchC f q k lam C0 A).cost.q ≤ Fintype.card α * t +
        (candSize t k q + 2) ^ (k * lam) * nodeQX (Fintype.card α) t k lam q c ∧
      (MM.xsearchC f q k lam C0 A).cost.lp = 0 ∧ (MM.xsearchC f q k lam C0 A).cost.sz = 0 ∧
      (MM.xsearchC f q k lam C0 A).val.card ≤
        (candSize t k q + 2) ^ (k * lam) * (lam ^ k * (c + 1) ^ k) := by
  have hl : 1 ≤ lam := Nat.one_le_iff_ne_zero.mpr (NeZero.ne lam)
  have hP1 : 1 ≤ (candSize t k q + 2) ^ (k * lam) := Nat.one_le_pow _ _ (by omega)
  have hB1 : 1 ≤ lam ^ k * (c + 1) ^ k :=
    Nat.mul_le_mul (Nat.one_le_pow _ _ (by omega)) (Nat.one_le_pow _ _ (by omega))
  unfold xsearchC
  by_cases hA : MM.Feasible A
  · rw [dif_pos hA]
    by_cases hs : k - A.card = 0
    · rw [dif_pos hs]
      simp only [Counted.ret_cost, card_singleton]
      refine ⟨by simp, by simp, by simp, ?_⟩
      exact le_trans hB1 (Nat.le_mul_of_pos_left _ (by omega))
    · rw [dif_neg hs]
      haveI : NeZero (k - A.card) := ⟨hs⟩
      have hsk : k - A.card ≤ k := Nat.sub_le _ _
      obtain ⟨u1, u2, u3⟩ := MM.uC_cost ht A
      obtain ⟨m1, m2, m3⟩ := xfillC_cost (MM := MM) (f := f) (s := k - A.card) (lam := lam) ht hq1
        hsk A hA C0 hC0 ((k - A.card) * lam) (fun _ _ => none)
      have hT := xfill_card (MM := MM) (f := f) (s := k - A.card) (lam := lam) ht hq1 hsk
        A hA C0 hC0 ((k - A.card) * lam) (fun _ _ => none)
      have hpow : (candSize t k q + 2) ^ ((k - A.card) * lam) ≤
          (candSize t k q + 2) ^ (k * lam) :=
        Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ hsk)
      simp only [Counted.bind_cost, Counted.bind_val, Tally.add_q, Tally.add_lp, Tally.add_sz,
        xfillC_val]
      refine ⟨?_, by simp [u2, m2], by simp [u3, m3], hT.trans (Nat.mul_le_mul_right _ hpow)⟩
      have := Nat.mul_le_mul_right (nodeQX (Fintype.card α) t k lam q c) hpow
      omega
  · rw [dif_neg hA]
    simp

lemma reserveC_cost {t k : ℕ} (ht : MM.FreqLe' t) (hq1 : 1 ≤ q) (hk : 1 ≤ k) :
    (MM.reserveC q k).cost.q ≤ Fintype.card α * t +
        candSize t k q * (Fintype.card α * peelBound t k (candSize t k q)) ∧
      (MM.reserveC q k).cost.lp = 0 ∧ (MM.reserveC q k).cost.sz = 0 := by
  obtain ⟨u1, u2, u3⟩ := MM.uC_cost ht ∅
  obtain ⟨r1, r2, r3⟩ := repC'_cost (MM.resOracle ∅ MM.feasible_empty k)
    (residual_freqLe ∅ MM.feasible_empty k ht) k q (MM.uC ∅).val (fun _ => 0)
    (MM.res_rep'_card_le q ht hq1 MM.feasible_empty hk le_rfl _ _)
  have e : candSize t k q * ((MM.uC ∅).val.card * peelBound t k (candSize t k q)) ≤
      candSize t k q * (Fintype.card α * peelBound t k (candSize t k q)) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (card_le_univ _))
  simp only [reserveC, Counted.bind_cost, Tally.add_q, Tally.add_lp, Tally.add_sz]
  exact ⟨by omega, by omega, by simp [u3, r3]⟩

lemma reserve_card_le {t k : ℕ} (ht : MM.FreqLe' t) (hq1 : 1 ≤ q) (hk : 1 ≤ k) :
    (MM.reserve q k).card ≤ candSize t k q :=
  MM.res_rep'_card_le q ht hq1 MM.feasible_empty hk le_rfl _ _

lemma guessesC_cost {t : ℕ} (ht : MM.FreqLe' t) (k c : ℕ) (C0 : Finset α) (hC0 : C0.card ≤ c) :
    (MM.guessesC k C0).cost.q ≤ (c + 1) ^ k * (t * Fintype.card α) ∧
      (MM.guessesC k C0).cost.lp = 0 ∧ (MM.guessesC k C0).cost.sz = 0 ∧
      (MM.guessesC k C0).val.card ≤ (c + 1) ^ k := by
  have hcount : (C0.powerset.filter fun A => A.card ≤ k).card ≤ (c + 1) ^ k :=
    (card_powerset_filter_le C0 k).trans (Nat.pow_le_pow_left (by omega) _)
  simp only [guessesC, Counted.filter_cost]
  refine ⟨?_, by rw [Tally.sum_lp]; simp [(MM.feasC_cost ht _).2.1],
    Tally.sum_sz_le _ _ 0 (fun S _ => (MM.feasC_cost ht S).2.2.le) |>.antisymm (Nat.zero_le _),
    ?_⟩
  · refine (Tally.sum_q_le _ _ (t * Fintype.card α) fun S _ =>
      (MM.feasC_cost ht S).1.trans (Nat.mul_le_mul_left t (card_le_univ S))).trans ?_
    exact Nat.mul_le_mul_right _ hcount
  · rw [Counted.filter_val]; exact (card_filter_le _ _).trans hcount

end Cost

/-! ### Theorem 1.1 with its running time -/

variable {MM f}

/-- **Theorem 1.1 with its running time.** Let `n = |E|`, `q = qParam t k λ`,
`Q = ((t + 1)kq + 2)^{2(t + 1)k}` (a bound on the size of every candidate set and of `C₀`),
`G = (Q + 1)^k` (a bound on the number of guesses) and `P = (Q + 2)^{kλ}` (a bound on the
number of nodes of one search tree). The counted algorithm returns the set of Theorem 1.1
with at most `tn + Q·n·peelBound(Q) + G·tn + G (tn + P · nodeQX) + G P λ^k G` queries, and
it solves no linear program. -/
theorem theorem_1_1_time (hf : Submodular f) (hf0 : ∀ S, 0 ≤ f S) {t k : ℕ}
    (ht : MM.FreqLe' t) (hk : 1 ≤ k) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (lam : ℕ) (hlam : lam = ⌈4 / ε⌉₊) [NeZero lam] (O : Finset α) (hO : MM.Feasible O)
    (hOk : O.card = k) :
    let n := Fintype.card α
    let q := qParam t k lam
    let Q := candSize t k q
    let G := (Q + 1) ^ k
    let P := (Q + 2) ^ (k * lam)
    let alg := MM.xalgorithmC f q k lam
    ∃ S, alg.val = some S ∧ MM.Feasible S ∧ S.card = k ∧
      (1 - Real.exp (-1) - ε) * f O ≤ f S ∧
      alg.cost.q ≤ n * t + Q * (n * peelBound t k Q) + G * (t * n) +
        G * (n * t + P * nodeQX n t k lam q Q) + G * (P * (lam ^ k * G)) ∧
      alg.cost.lp = 0 ∧ alg.cost.sz = 0 := by
  intro n q Q G P alg
  obtain ⟨S, h1, h2, h3, h4⟩ := theorem_1_1 hf hf0 ht hk hε0 hε1 lam hlam O hO hOk
  have hlam5 : 5 ≤ lam := by
    have hlamε : 4 / ε ≤ lam := by rw [hlam]; exact Nat.le_ceil _
    have h4ε : (4 : ℝ) < 4 / ε := by rw [lt_div_iff₀ hε0]; linarith
    have : (4 : ℝ) < lam := lt_of_lt_of_le h4ε hlamε
    have : 4 < lam := by exact_mod_cast this
    omega
  have hq1 : 1 ≤ q := by
    have := (params (t := t) hk hlam5).1
    simp only [q]; omega
  refine ⟨S, by simp only [alg]; rw [xalgorithmC_val MM f _ k lam]; exact h1,
    h2, h3, h4, ?_⟩
  simp only [alg, xalgorithmC, Counted.bind_cost, Counted.ret_cost, add_zero, Tally.add_q,
    Tally.add_lp, Tally.add_sz]
  obtain ⟨r1, r2, r3⟩ := reserveC_cost (MM := MM) ht hq1 hk
  have hC0 : (MM.reserveC q k).val.card ≤ Q := by
    rw [reserveC_val MM q k]; exact reserve_card_le ht hq1 hk
  set C0 := (MM.reserveC q k).val
  obtain ⟨g1, g2, g3, g4⟩ := guessesC_cost (MM := MM) ht k Q C0 hC0
  set Gs := (MM.guessesC k C0).val
  have hone := fun A => xsearchC_cost (MM := MM) (f := f) (q := q) (k := k) ht hq1 lam C0 A hC0
  set B := Counted.biUnionC Gs (MM.xsearchC f q k lam C0)
  have b1 : B.cost.q ≤ G * (n * t + P * nodeQX n t k lam q Q) := by
    simp only [B, Counted.biUnionC_cost]
    refine (Tally.sum_q_le _ _ _ fun A _ => (hone A).1).trans ?_
    exact Nat.mul_le_mul_right _ g4
  have b2 : B.cost.lp = 0 := by
    simp only [B, Counted.biUnionC_cost, Tally.sum_lp]
    exact sum_eq_zero fun A _ => (hone A).2.1
  have b3 : B.cost.sz = 0 := by
    simp only [B, Counted.biUnionC_cost]
    exact Tally.sum_sz_le _ _ 0 (fun A _ => (hone A).2.2.1.le) |>.antisymm (Nat.zero_le _)
  have b4 : B.val.card ≤ G * (P * (lam ^ k * G)) := by
    simp only [B, Counted.biUnionC_val]
    refine card_biUnion_le.trans ?_
    refine (sum_le_sum fun A _ => (hone A).2.2.2).trans ?_
    rw [sum_const, smul_eq_mul]
    exact Nat.mul_le_mul g4 le_rfl
  have s1 : (Counted.seqL (fun S => Counted.tick (f S)) B.val.toList).cost.q = B.val.card := by
    rw [Counted.seqL_cost_toList, Tally.sum_q]; simp
  have s2 : (Counted.seqL (fun S => Counted.tick (f S)) B.val.toList).cost.lp = 0 := by
    rw [Counted.seqL_cost_toList, Tally.sum_lp]; simp
  have s3 : (Counted.seqL (fun S => Counted.tick (f S)) B.val.toList).cost.sz = 0 := by
    rw [Counted.seqL_cost_toList]
    exact Tally.sum_sz_le _ _ 0 (fun S _ => by simp) |>.antisymm (Nat.zero_le _)
  simp only [n, Q, G, P] at r1 r2 r3 g1 g2 g3 b1 b2 b3 b4 s1 s2 s3 ⊢
  refine ⟨?_, ?_, ?_⟩
  · omega
  · omega
  · simp [r3, g3, b3, s3]

end Matchoid

end

end MatchoidFPT
