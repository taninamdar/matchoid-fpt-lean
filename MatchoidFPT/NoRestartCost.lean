module

public import MatchoidFPT.SearchCost
public import MatchoidFPT.NoRestartMono
public import MatchoidFPT.NoRestartAtMostAnalysis

@[expose] public section

namespace MatchoidFPT

/-!
# The running time of the restart-free algorithms of Theorem 1.3

* `msearchC`: `BlankSearch(s)` (Algorithm 4) as a counted computation. It computes `U_∅` once;
  an update computes the weights on `D_i` and `LayeredRep(D_i, w, s + λ)` in `𝕄_{∅,s}`, and a
  leaf tests the feasibility of the subsets of the `λ^s` outcomes of `R`.
* `msearchC_val`, `msearchC_cost`, `msearch_card`.
* `theorem_1_3_mono_time`, `theorem_1_3_atMost_time`: Theorem 1.3 (i), (ii) with the number of
  queries, the number of linear programs and their size.
-/

open Finset Classical

noncomputable section

namespace Matchoid

variable {α : Type*} {l : ℕ}

lemma layered_congr (N : Matchoid α l) (d : ℕ) (δ : ℝ) {w w' : α → ℝ} :
    ∀ (m : ℕ) (D : Finset α), (∀ x ∈ D, w x = w' x) →
      N.layered d δ w m D = N.layered d δ w' m D
  | 0, _, _ => rfl
  | m + 1, D, h => by
    simp only [layered]
    rw [rep_congr N d δ D h]
    rw [layered_congr N d δ m _ fun x hx => h x (mem_sdiff.mp hx).1]

variable [Fintype α] (MM : Matchoid α l) (f : Finset α → ℝ) (d : ℕ) (δ : ℝ)

/-- The candidates of update number `n`: the weights on `D_i` and `LayeredRep(D_i, w, s + λ)`
in `𝕄_{∅,s}`. -/
def mcandC {s lam : ℕ} [NeZero s] [NeZero lam] (τ : Fin s → Fin lam → Option α) (n : ℕ) :
    Counted (Finset α) :=
  (Counted.table (MM.mdomain τ (slotOf n)) (weightC f ∅ τ (slotOf n))).bind fun w =>
    layeredC (MM.resOracle ∅ MM.feasible_empty s) d (min d s) δ w (s + lam)
      (MM.mdomain τ (slotOf n))

/-- A leaf of `BlankSearch`: the feasibility tests of the subsets of the outcomes of `R`. -/
def mleafC {s lam : ℕ} (exact : Prop) (τ : Fin s → Fin lam → Option α) :
    Counted (Finset (Finset α)) :=
  Counted.filter ((univ : Finset (Fin s → Fin lam)).biUnion fun J => (Rset τ J).powerset)
    fun Q => if (exact → Q.card = s) then MM.feasC Q else Counted.ret false

/-- `BlankFill` as a counted computation. -/
def mfillC {s lam : ℕ} [NeZero s] [NeZero lam] (exact : Prop) :
    ℕ → (Fin s → Fin lam → Option α) → Counted (Finset (Finset α))
  | 0, τ => MM.mleafC exact τ
  | m + 1, τ =>
    (MM.mcandC f d δ τ (s * lam - (m + 1))).bind fun C =>
    (Counted.biUnionC C fun y =>
      mfillC exact m (upd τ (slotOf (s * lam - (m + 1))) (roundOf s (s * lam - (m + 1))) y)).bind
      fun X => (mfillC exact m τ).bind fun Y => Counted.ret (X ∪ Y)

/-- `BlankSearch(s)` as a counted computation: `U_∅` (which gives the domains and the ground
sets of `𝕄_{∅,s}`), then `BlankFill`. -/
def msearchC (exact : Prop) (s lam : ℕ) [NeZero s] [NeZero lam] : Counted (Finset (Finset α)) :=
  (MM.uC ∅).bind fun _ => MM.mfillC f d δ (s := s) (lam := lam) exact (s * lam) fun _ _ => none

/-- The algorithm of Theorem 1.3(i) as a counted computation. -/
def algorithmMonoC (k lam : ℕ) [NeZero k] [NeZero lam] : Counted (Option (Finset α)) :=
  (MM.msearchC f d δ True k lam).bind fun T =>
  (Counted.seqL (fun S => Counted.tick (f S)) T.toList).bind fun _ =>
  Counted.ret (if h : T.Nonempty then some (T.exists_max_image f h).choose else none)

/-- The algorithm of Theorem 1.3(ii) as a counted computation. -/
def algorithmAtMostC (k lam : ℕ) [NeZero lam] : Counted (Finset α) :=
  (Counted.biUnionC (range k) fun s' => MM.msearchC f d δ False (s' + 1) lam).bind fun T' =>
  (Counted.seqL (fun S => Counted.tick (f S)) (insert ∅ T').toList).bind fun _ =>
  Counted.ret ((insert ∅ T').exists_max_image f ⟨∅, mem_insert_self _ _⟩).choose

/-! ### The counted programs compute the algorithms -/

lemma mcandC_val {s lam : ℕ} [NeZero s] [NeZero lam] (τ : Fin s → Fin lam → Option α) (n : ℕ) :
    (MM.mcandC f d δ τ n).val = MM.mcand f d δ τ n := by
  have hs : 1 ≤ s := Nat.one_le_iff_ne_zero.mpr (NeZero.ne s)
  simp only [mcandC, mcand, Counted.bind_val]
  rw [layeredC_val _ (residual_loopless ∅ MM.feasible_empty hs)
    (residual_rankLe ∅ MM.feasible_empty s)]
  exact layered_congr _ d δ _ _ fun x hx => by rw [Counted.table_val _ _ hx, weightC_val]

lemma mleafC_val {s lam : ℕ} (exact : Prop) (τ : Fin s → Fin lam → Option α) :
    (MM.mleafC exact τ).val = MM.mleaves exact τ := by
  simp only [mleafC, mleaves, Counted.filter_val]
  refine filter_congr fun Q _ => ?_
  by_cases h : exact → Q.card = s
  · rw [if_pos h, feasC_val]; congr 1; simp only [decide_eq_true_eq]
    exact ⟨fun hF => ⟨hF, h⟩, fun hh => hh.1⟩
  · rw [if_neg h]; simp [h]

lemma mfillC_val {s lam : ℕ} [NeZero s] [NeZero lam] (exact : Prop) :
    ∀ (m : ℕ) (τ : Fin s → Fin lam → Option α),
      (MM.mfillC f d δ exact m τ).val = MM.mfill f d δ exact m τ
  | 0, τ => MM.mleafC_val exact τ
  | m + 1, τ => by
    simp only [mfillC, mfill, Counted.bind_val, Counted.ret_val, Counted.biUnionC_val,
      mcandC_val, mfillC_val exact m]

lemma msearchC_val (exact : Prop) (s lam : ℕ) [NeZero s] [NeZero lam] :
    (MM.msearchC f d δ exact s lam).val = MM.msearch f d δ exact s lam := by
  simp only [msearchC, msearch, Counted.bind_val, mfillC_val]

theorem algorithmMonoC_val (k lam : ℕ) [NeZero k] [NeZero lam] :
    (MM.algorithmMonoC f d δ k lam).val = MM.algorithmMono f d δ k lam := by
  simp only [algorithmMonoC, algorithmMono, Counted.bind_val, Counted.ret_val, msearchC_val]

theorem algorithmAtMostC_val (k lam : ℕ) [NeZero lam] :
    (MM.algorithmAtMostC f d δ k lam).val = MM.algorithmAtMost f d δ k lam := by
  simp only [algorithmAtMostC, algorithmAtMost, Counted.bind_val, Counted.ret_val,
    Counted.biUnionC_val, msearchC_val]

/-! ### Cost bounds -/

/-- The queries of one update of `BlankSearch(s)`, plus those of a leaf. -/
def nodeQM (n t H k lam s : ℕ) : ℕ :=
  n * (2 * lam ^ s) + (s + lam) * (n * ((2 + H) * candBound t H k)) + lam ^ s * 2 ^ s * (t * n)

variable {MM f d δ}

lemma mleafC_cost {t : ℕ} (ht : MM.FreqLe' t) {s lam : ℕ} (exact : Prop)
    (τ : Fin s → Fin lam → Option α) :
    (MM.mleafC exact τ).cost.q ≤ lam ^ s * 2 ^ s * (t * Fintype.card α) ∧
      (MM.mleafC exact τ).cost.lp = 0 ∧ (MM.mleafC exact τ).cost.sz = 0 := by
  set P := fun Q : Finset α => if (exact → Q.card = s) then MM.feasC Q else Counted.ret false
  have hP : ∀ Q, (P Q).cost.q ≤ t * Fintype.card α ∧ (P Q).cost.lp = 0 ∧ (P Q).cost.sz = 0 := by
    intro Q
    simp only [P]
    split_ifs
    · obtain ⟨a1, a2, a3⟩ := MM.feasC_cost ht Q
      exact ⟨a1.trans (Nat.mul_le_mul_left t (card_le_univ Q)), a2, a3⟩
    · simp
  simp only [mleafC, Counted.filter_cost]
  refine ⟨?_, Nat.le_zero.mp ((Tally.sum_lp_le _ _ 0 fun Q _ => (hP Q).2.1.le).trans (by simp)),
    Tally.sum_sz_le _ _ 0 (fun Q _ => (hP Q).2.2.le) |>.antisymm (Nat.zero_le _)⟩
  refine (Tally.sum_q_le _ _ _ fun Q _ => (hP Q).1).trans (Nat.mul_le_mul_right _ ?_)
  refine card_biUnion_le.trans ?_
  calc ∑ J : Fin s → Fin lam, (Rset τ J).powerset.card ≤ ∑ _J : Fin s → Fin lam, 2 ^ s :=
        sum_le_sum fun J _ => by
          rw [card_powerset]; exact Nat.pow_le_pow_right (by norm_num) (Rset_card_le τ J)
    _ = lam ^ s * 2 ^ s := by simp [Fintype.card_fun]

/-- The size of `LayeredRep(D, w, s + λ)` in `𝕄_{∅,s}`. -/
lemma res_layered_card_le {t k H : ℕ} (ht : MM.FreqLe' t) (hd : 0 < d) (hδ : 0 < δ)
    (hH : ((d : ℝ) / δ + 1) ^ (t * k) ≤ H) {s : ℕ} (hs1 : 1 ≤ s) (hsk : s ≤ k) (w : α → ℝ)
    (m : ℕ) (D : Finset α) :
    ((MM.residual ∅ MM.feasible_empty s).layered d δ w m D).card ≤ m * H := by
  have h1 := layered_card_le (residual_loopless ∅ MM.feasible_empty hs1)
    (residual_rankLe ∅ MM.feasible_empty s) (residual_freqLe ∅ MM.feasible_empty s ht) hd hδ w m D
  have h2 : ((d : ℝ) / δ + 1) ^ (t * min d s) ≤ ((d : ℝ) / δ + 1) ^ (t * k) :=
    pow_le_pow_right₀ (by have : 0 ≤ (d : ℝ) / δ := by positivity
                          linarith)
      (Nat.mul_le_mul_left t ((min_le_right _ _).trans hsk))
  have h3 : (m : ℝ) * ((d : ℝ) / δ + 1) ^ (t * min d s) ≤ m * H :=
    mul_le_mul_of_nonneg_left (h2.trans hH) (by positivity)
  exact_mod_cast h1.trans h3

lemma mcandC_cost {t k H : ℕ} (ht : MM.FreqLe' t) (hd : 0 < d) (hδ : 0 < δ)
    (hH : ((d : ℝ) / δ + 1) ^ (t * k) ≤ H) {s lam : ℕ} [NeZero s] [NeZero lam] (hsk : s ≤ k)
    (τ : Fin s → Fin lam → Option α) (n : ℕ) :
    (MM.mcandC f d δ τ n).cost.q ≤ Fintype.card α * (2 * lam ^ s) +
        (s + lam) * (Fintype.card α * ((2 + H) * candBound t H k)) ∧
      (MM.mcandC f d δ τ n).cost.lp ≤ (s + lam) * Fintype.card α ∧
      (MM.mcandC f d δ τ n).cost.sz ≤ candBound t H k + H := by
  have hs1 : 1 ≤ s := Nat.one_le_iff_ne_zero.mpr (NeZero.ne s)
  simp only [mcandC, Counted.bind_cost, Tally.add_q, Tally.add_lp, Tally.add_sz]
  set i := slotOf (s := s) n
  set D := MM.mdomain τ i
  set W := Counted.table D (weightC f ∅ τ i)
  have w1 : W.cost.q ≤ Fintype.card α * (2 * lam ^ s) := by
    simp only [W, Counted.table_cost]
    refine (Tally.sum_q_le _ _ _ fun x _ => (weightC_cost f ∅ τ i x).1.le).trans ?_
    exact Nat.mul_le_mul_right _ (card_le_univ D)
  have w2 : W.cost.lp = 0 := by
    simp only [W, Counted.table_cost, Tally.sum_lp, (weightC_cost f ∅ τ i _).2.1, sum_const_zero]
  have w3 : W.cost.sz = 0 := by
    simp only [W, Counted.table_cost]
    exact Tally.sum_sz_le _ _ 0 (fun x _ => (weightC_cost f ∅ τ i x).2.2.le) |>.antisymm
      (Nat.zero_le _)
  obtain ⟨l1, l2, l3⟩ := layeredC_cost (MM.resOracle ∅ MM.feasible_empty s)
    (residual_loopless ∅ MM.feasible_empty hs1) (residual_rankLe ∅ MM.feasible_empty s)
    (residual_freqLe ∅ MM.feasible_empty s ht) d δ W.val H (Fintype.card α)
    (fun D' => MM.res_rep_card_le ht hd hδ hH MM.feasible_empty hs1 hsk D' W.val) (s + lam) D
    (card_le_univ D)
  have hcb : candBound t H (min d s) ≤ candBound t H k :=
    candBound_mono t H ((min_le_right _ _).trans hsk)
  have e : (s + lam) * (Fintype.card α * ((2 + H) * candBound t H (min d s))) ≤
      (s + lam) * (Fintype.card α * ((2 + H) * candBound t H k)) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hcb))
  exact ⟨by omega, by omega, max_le (by omega) (l3.trans (by omega))⟩

/-- The cost of `BlankFill` with `m` updates remaining. -/
lemma mfillC_cost {t k H : ℕ} (ht : MM.FreqLe' t) (hd : 0 < d) (hδ : 0 < δ)
    (hH : ((d : ℝ) / δ + 1) ^ (t * k) ≤ H) {s lam : ℕ} [NeZero s] [NeZero lam] (hsk : s ≤ k)
    (exact : Prop) :
    ∀ (m : ℕ) (τ : Fin s → Fin lam → Option α),
      (MM.mfillC f d δ exact m τ).cost.q ≤
          ((s + lam) * H + 2) ^ m * nodeQM (Fintype.card α) t H k lam s ∧
        (MM.mfillC f d δ exact m τ).cost.lp ≤ ((s + lam) * H + 2) ^ m * ((s + lam) * Fintype.card α) ∧
        (MM.mfillC f d δ exact m τ).cost.sz ≤ candBound t H k + H
  | 0, τ => by
    obtain ⟨h1, h2, h3⟩ := mleafC_cost (MM := MM) ht exact τ
    simp only [mfillC, pow_zero, one_mul]
    exact ⟨h1.trans (by unfold nodeQM; omega), by omega, by omega⟩
  | m + 1, τ => by
    have hs1 : 1 ≤ s := Nat.one_le_iff_ne_zero.mpr (NeZero.ne s)
    obtain ⟨c1, c2, c3⟩ := mcandC_cost (f := f) ht hd hδ hH hsk τ (s * lam - (m + 1))
    have hC : (MM.mcandC f d δ τ (s * lam - (m + 1))).val.card ≤ (s + lam) * H := by
      rw [mcandC_val]; exact res_layered_card_le ht hd hδ hH hs1 hsk _ _ _
    obtain ⟨b1, b2, b3⟩ := mfillC_cost ht hd hδ hH hsk exact m τ
    have hU : ∀ y, _ := fun y => mfillC_cost ht hd hδ hH hsk exact m
      (upd τ (slotOf (s * lam - (m + 1))) (roundOf s (s * lam - (m + 1))) y)
    simp only [mfillC, Counted.bind_cost, Counted.ret_cost, add_zero, Tally.add_q, Tally.add_lp,
      Tally.add_sz]
    set C := (MM.mcandC f d δ τ (s * lam - (m + 1))).val
    set g := fun y => MM.mfillC f d δ exact m
      (upd τ (slotOf (s * lam - (m + 1))) (roundOf s (s * lam - (m + 1))) y)
    have u1 : (Counted.biUnionC C g).cost.q ≤
        ((s + lam) * H) * (((s + lam) * H + 2) ^ m * nodeQM (Fintype.card α) t H k lam s) := by
      rw [Counted.biUnionC_cost]
      exact (Tally.sum_q_le _ _ _ fun y _ => (hU y).1).trans (Nat.mul_le_mul_right _ hC)
    have u2 : (Counted.biUnionC C g).cost.lp ≤
        ((s + lam) * H) * (((s + lam) * H + 2) ^ m * ((s + lam) * Fintype.card α)) := by
      rw [Counted.biUnionC_cost]
      exact (Tally.sum_lp_le _ _ _ fun y _ => (hU y).2.1).trans (Nat.mul_le_mul_right _ hC)
    have u3 : (Counted.biUnionC C g).cost.sz ≤ candBound t H k + H := by
      rw [Counted.biUnionC_cost]; exact Tally.sum_sz_le _ _ _ fun y _ => (hU y).2.2
    refine ⟨?_, ?_, max_le c3 (max_le u3 b3)⟩
    · set X := nodeQM (Fintype.card α) t H k lam s
      have hX : X ≤ ((s + lam) * H + 2) ^ m * X := Nat.le_mul_of_pos_left X (by positivity)
      have e : ((s + lam) * H + 2) ^ (m + 1) * X =
          ((s + lam) * H) * (((s + lam) * H + 2) ^ m * X) + 2 * (((s + lam) * H + 2) ^ m * X) := by
        ring
      have hc : (MM.mcandC f d δ τ (s * lam - (m + 1))).cost.q ≤ X := by
        simp only [X]; unfold nodeQM; omega
      omega
    · set X := (s + lam) * Fintype.card α
      have hX : X ≤ ((s + lam) * H + 2) ^ m * X := Nat.le_mul_of_pos_left X (by positivity)
      have e : ((s + lam) * H + 2) ^ (m + 1) * X =
          ((s + lam) * H) * (((s + lam) * H + 2) ^ m * X) + 2 * (((s + lam) * H + 2) ^ m * X) := by
        ring
      omega

/-- The number of sets examined by `BlankFill`. -/
lemma mfill_card {t k H : ℕ} (ht : MM.FreqLe' t) (hd : 0 < d) (hδ : 0 < δ)
    (hH : ((d : ℝ) / δ + 1) ^ (t * k) ≤ H) {s lam : ℕ} [NeZero s] [NeZero lam] (hsk : s ≤ k)
    (exact : Prop) :
    ∀ (m : ℕ) (τ : Fin s → Fin lam → Option α),
      (MM.mfill f d δ exact m τ).card ≤ ((s + lam) * H + 2) ^ m * (lam ^ s * 2 ^ s)
  | 0, τ => by
    simp only [mfill, pow_zero, one_mul, mleaves]
    refine (card_filter_le _ _).trans (card_biUnion_le.trans ?_)
    calc ∑ J : Fin s → Fin lam, (Rset τ J).powerset.card ≤ ∑ _J : Fin s → Fin lam, 2 ^ s :=
          sum_le_sum fun J _ => by
            rw [card_powerset]; exact Nat.pow_le_pow_right (by norm_num) (Rset_card_le τ J)
      _ = lam ^ s * 2 ^ s := by simp [Fintype.card_fun]
  | m + 1, τ => by
    have hs1 : 1 ≤ s := Nat.one_le_iff_ne_zero.mpr (NeZero.ne s)
    have hC := res_layered_card_le (MM := MM) ht hd hδ hH hs1 hsk
      (weight f ∅ τ (slotOf (s * lam - (m + 1)))) (s + lam)
      (MM.mdomain τ (slotOf (s * lam - (m + 1))))
    simp only [mfill]
    refine (card_union_le _ _).trans ?_
    have h1 : ((MM.mcand f d δ τ (s * lam - (m + 1))).biUnion fun y => MM.mfill f d δ exact m
        (upd τ (slotOf (s * lam - (m + 1))) (roundOf s (s * lam - (m + 1))) y)).card ≤
        ((s + lam) * H) * (((s + lam) * H + 2) ^ m * (lam ^ s * 2 ^ s)) := by
      refine card_biUnion_le.trans ?_
      refine (sum_le_sum fun y _ => mfill_card ht hd hδ hH hsk exact m _).trans ?_
      rw [sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right _ hC
    have h2 := mfill_card ht hd hδ hH hsk exact m τ
    have e : ((s + lam) * H + 2) ^ (m + 1) * (lam ^ s * 2 ^ s) =
        ((s + lam) * H + 2) * (((s + lam) * H + 2) ^ m * (lam ^ s * 2 ^ s)) := by ring
    have e2 : ((s + lam) * H + 2) * (((s + lam) * H + 2) ^ m * (lam ^ s * 2 ^ s)) =
        ((s + lam) * H) * (((s + lam) * H + 2) ^ m * (lam ^ s * 2 ^ s)) +
        2 * (((s + lam) * H + 2) ^ m * (lam ^ s * 2 ^ s)) := by ring
    omega

/-- **The cost of `BlankSearch(s)`** for `s ≤ k`. -/
theorem msearchC_cost {t k H : ℕ} (ht : MM.FreqLe' t) (hd : 0 < d) (hδ : 0 < δ)
    (hH : ((d : ℝ) / δ + 1) ^ (t * k) ≤ H) {s lam : ℕ} [NeZero s] [NeZero lam] (hsk : s ≤ k)
    (exact : Prop) :
    (MM.msearchC f d δ exact s lam).cost.q ≤ Fintype.card α * t +
        ((s + lam) * H + 2) ^ (s * lam) * nodeQM (Fintype.card α) t H k lam s ∧
      (MM.msearchC f d δ exact s lam).cost.lp ≤
        ((s + lam) * H + 2) ^ (s * lam) * ((s + lam) * Fintype.card α) ∧
      (MM.msearchC f d δ exact s lam).cost.sz ≤ candBound t H k + H := by
  obtain ⟨u1, u2, u3⟩ := MM.uC_cost ht ∅
  obtain ⟨m1, m2, m3⟩ := mfillC_cost (MM := MM) (f := f) (s := s) (lam := lam) ht hd hδ hH hsk exact (s * lam)
    (fun _ _ => none)
  simp only [msearchC, Counted.bind_cost, Tally.add_q, Tally.add_lp, Tally.add_sz]
  exact ⟨by omega, by omega, max_le (by omega) m3⟩

/-- **Theorem 1.3(i) with its running time.** With `h = (4tk²λ² + 1)^{tk}`, the counted
algorithm returns the set of Theorem 1.3(i) with at most
`tn + ((k + λ)h + 2)^{kλ} · nodeQM + ((k + λ)h + 2)^{kλ} λ^k 2^k` queries and at most
`((k + λ)h + 2)^{kλ} (k + λ) n` linear programs, each with at most `candBound t h k + h`
variables and constraints. -/
theorem theorem_1_3_mono_time (hf : Submodular f) (hmono : Monotone f) (hf0 : 0 ≤ f ∅)
    {t k : ℕ} [NeZero k] (ht : MM.FreqLe' t) (ht1 : 1 ≤ t) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (lam : ℕ) (hlam : lam = ⌈2 / ε⌉₊) [NeZero lam] (O : Finset α) (hO : MM.Feasible O)
    (hOk : O.card = k) :
    ∃ S, (MM.algorithmMonoC f (t * k) (1 / (4 * k * (lam : ℝ) ^ 2)) k lam).val = some S ∧
      MM.Feasible S ∧ S.card = k ∧ (1 - Real.exp (-1) - ε) * f O ≤ f S ∧
      (MM.algorithmMonoC f (t * k) (1 / (4 * k * (lam : ℝ) ^ 2)) k lam).cost.q ≤
        Fintype.card α * t + ((k + lam) * hBound t k lam + 2) ^ (k * lam) *
          (nodeQM (Fintype.card α) t (hBound t k lam) k lam k + lam ^ k * 2 ^ k) ∧
      (MM.algorithmMonoC f (t * k) (1 / (4 * k * (lam : ℝ) ^ 2)) k lam).cost.lp ≤
        ((k + lam) * hBound t k lam + 2) ^ (k * lam) * ((k + lam) * Fintype.card α) ∧
      (MM.algorithmMonoC f (t * k) (1 / (4 * k * (lam : ℝ) ^ 2)) k lam).cost.sz ≤
        candBound t (hBound t k lam) k + hBound t k lam := by
  have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (NeZero.ne k)
  obtain ⟨S, h1, h2, h3, h4⟩ :=
    MM.theorem_1_3_mono f hf hmono hf0 ht ht1 hε0 hε1 lam hlam O hO hOk
  have hlampos : (0 : ℝ) < lam := by
    have := NeZero.ne lam; positivity
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hd : 0 < t * k := Nat.mul_pos ht1 hk
  have hδ : (0 : ℝ) < 1 / (4 * k * (lam : ℝ) ^ 2) := by positivity
  have hH : (((t * k : ℕ) : ℝ) / (1 / (4 * k * (lam : ℝ) ^ 2)) + 1) ^ (t * k) ≤
      (hBound t k lam : ℝ) := by
    unfold hBound; push_cast; apply le_of_eq; congr 1; field_simp
  set H := hBound t k lam
  obtain ⟨c1, c2, c3⟩ := msearchC_cost (MM := MM) (f := f) ht hd hδ hH (s := k) (lam := lam)
    le_rfl True
  have hT := mfill_card (MM := MM) (f := f) ht hd hδ hH (s := k) (lam := lam) le_rfl True
    (k * lam) (fun _ _ => none)
  rw [← mfillC_val] at hT
  refine ⟨S, by rw [algorithmMonoC_val]; exact h1, h2, h3, h4, ?_⟩
  have hTv : (MM.msearchC f (t * k) (1 / (4 * k * (lam : ℝ) ^ 2)) True k lam).val.card ≤
      ((k + lam) * H + 2) ^ (k * lam) * (lam ^ k * 2 ^ k) := by
    simp only [msearchC, Counted.bind_val]; exact hT
  simp only [algorithmMonoC, Counted.bind_cost, Counted.ret_cost, add_zero, Tally.add_q,
    Tally.add_lp, Tally.add_sz]
  set T := (MM.msearchC f (t * k) (1 / (4 * k * (lam : ℝ) ^ 2)) True k lam).val
  have g1 : (Counted.seqL (fun S => Counted.tick (f S)) T.toList).cost.q = T.card := by
    rw [Counted.seqL_cost_toList, Tally.sum_q]; simp
  have g2 : (Counted.seqL (fun S => Counted.tick (f S)) T.toList).cost.lp = 0 := by
    rw [Counted.seqL_cost_toList, Tally.sum_lp]; simp
  have g3 : (Counted.seqL (fun S => Counted.tick (f S)) T.toList).cost.sz = 0 := by
    rw [Counted.seqL_cost_toList]
    exact Tally.sum_sz_le _ _ 0 (fun S _ => by simp) |>.antisymm (Nat.zero_le _)
  refine ⟨?_, by omega, max_le c3 (by omega)⟩
  have e : ((k + lam) * H + 2) ^ (k * lam) * (nodeQM (Fintype.card α) t H k lam k + lam ^ k * 2 ^ k)
      = ((k + lam) * H + 2) ^ (k * lam) * nodeQM (Fintype.card α) t H k lam k +
        ((k + lam) * H + 2) ^ (k * lam) * (lam ^ k * 2 ^ k) := by ring
  omega

lemma nodeQM_mono (n t H k lam : ℕ) [NeZero lam] {s s' : ℕ} (h : s ≤ s') :
    nodeQM n t H k lam s ≤ nodeQM n t H k lam s' := by
  unfold nodeQM
  have hl : 1 ≤ lam := Nat.one_le_iff_ne_zero.mpr (NeZero.ne lam)
  have a1 : lam ^ s ≤ lam ^ s' := Nat.pow_le_pow_right hl h
  have a2 : 2 ^ s ≤ 2 ^ s' := Nat.pow_le_pow_right (by norm_num) h
  have a3 : lam ^ s * 2 ^ s ≤ lam ^ s' * 2 ^ s' := Nat.mul_le_mul a1 a2
  have b1 := Nat.mul_le_mul_left (n * 2) a1
  have b2 := Nat.mul_le_mul_right (n * ((2 + H) * candBound t H k)) (show s + lam ≤ s' + lam by omega)
  have b3 := Nat.mul_le_mul_right (t * n) a3
  nlinarith

lemma pow_bound_mono (H lam : ℕ) {s s' : ℕ} (h : s ≤ s') :
    ((s + lam) * H + 2) ^ (s * lam) ≤ ((s' + lam) * H + 2) ^ (s' * lam) :=
  (Nat.pow_le_pow_left (by nlinarith) _).trans
    (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ h))

/-- **Theorem 1.3(ii) with its running time.** With `h = (4tk²λ² + 1)^{tk}`, the counted
algorithm returns the set of Theorem 1.3(ii) with at most
`k (tn + ((k + λ)h + 2)^{kλ} (nodeQM + λ^k 2^k)) + 1` queries and at most
`k ((k + λ)h + 2)^{kλ} (k + λ) n` linear programs, each with at most `candBound t h k + h`
variables and constraints. -/
theorem theorem_1_3_atMost_time (hf : Submodular f) (hf0 : ∀ S, 0 ≤ f S) {t k : ℕ}
    (ht : MM.FreqLe' t) (ht1 : 1 ≤ t) (hk : 1 ≤ k) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (lam : ℕ) (hlam : lam = ⌈2 / ε⌉₊) [NeZero lam] (O : Finset α) (hO : MM.Feasible O)
    (hOk : O.card ≤ k) (hopt : ∀ S, MM.Feasible S → S.card ≤ k → f S ≤ f O) :
    ∃ S, (MM.algorithmAtMostC f (t * k) (1 / (4 * k * (lam : ℝ) ^ 2)) k lam).val = S ∧
      MM.Feasible S ∧ S.card ≤ k ∧ (1 - Real.exp (-1) - ε) * f O ≤ f S ∧
      (MM.algorithmAtMostC f (t * k) (1 / (4 * k * (lam : ℝ) ^ 2)) k lam).cost.q ≤
        k * (Fintype.card α * t + ((k + lam) * hBound t k lam + 2) ^ (k * lam) *
          (nodeQM (Fintype.card α) t (hBound t k lam) k lam k + lam ^ k * 2 ^ k)) + 1 ∧
      (MM.algorithmAtMostC f (t * k) (1 / (4 * k * (lam : ℝ) ^ 2)) k lam).cost.lp ≤
        k * (((k + lam) * hBound t k lam + 2) ^ (k * lam) * ((k + lam) * Fintype.card α)) ∧
      (MM.algorithmAtMostC f (t * k) (1 / (4 * k * (lam : ℝ) ^ 2)) k lam).cost.sz ≤
        candBound t (hBound t k lam) k + hBound t k lam := by
  obtain ⟨S, h1, h2, h3, h4⟩ :=
    MM.theorem_1_3_atMost f hf hf0 ht ht1 hk hε0 hε1 lam hlam O hO hOk hopt
  have hlampos : (0 : ℝ) < lam := by
    have := NeZero.ne lam; positivity
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hd : 0 < t * k := Nat.mul_pos ht1 hk
  have hδ : (0 : ℝ) < 1 / (4 * k * (lam : ℝ) ^ 2) := by positivity
  have hH : (((t * k : ℕ) : ℝ) / (1 / (4 * k * (lam : ℝ) ^ 2)) + 1) ^ (t * k) ≤
      (hBound t k lam : ℝ) := by
    unfold hBound; push_cast; apply le_of_eq; congr 1; field_simp
  set H := hBound t k lam
  set d' := t * k
  set δ' := 1 / (4 * k * (lam : ℝ) ^ 2)
  set P := ((k + lam) * H + 2) ^ (k * lam)
  -- bounds for one `BlankSearch(s' + 1)` with `s' < k`
  have hone : ∀ s' ∈ range k,
      (MM.msearchC f d' δ' False (s' + 1) lam).cost.q ≤
          Fintype.card α * t + P * nodeQM (Fintype.card α) t H k lam k ∧
        (MM.msearchC f d' δ' False (s' + 1) lam).cost.lp ≤ P * ((k + lam) * Fintype.card α) ∧
        (MM.msearchC f d' δ' False (s' + 1) lam).cost.sz ≤ candBound t H k + H ∧
        (MM.msearchC f d' δ' False (s' + 1) lam).val.card ≤ P * (lam ^ k * 2 ^ k) := by
    intro s' hs'
    have hsk : s' + 1 ≤ k := by simpa using hs'
    obtain ⟨c1, c2, c3⟩ := msearchC_cost (MM := MM) (f := f) ht hd hδ hH (s := s' + 1)
      (lam := lam) hsk False
    have hT := mfill_card (MM := MM) (f := f) ht hd hδ hH (s := s' + 1) (lam := lam) hsk False
      ((s' + 1) * lam) (fun _ _ => none)
    have hP : ((s' + 1 + lam) * H + 2) ^ ((s' + 1) * lam) ≤ P := pow_bound_mono H lam hsk
    have hN := nodeQM_mono (Fintype.card α) t H k lam hsk
    have hl : 1 ≤ lam := Nat.one_le_iff_ne_zero.mpr (NeZero.ne lam)
    have hL : lam ^ (s' + 1) * 2 ^ (s' + 1) ≤ lam ^ k * 2 ^ k :=
      Nat.mul_le_mul (Nat.pow_le_pow_right hl hsk) (Nat.pow_le_pow_right (by norm_num) hsk)
    refine ⟨c1.trans (Nat.add_le_add_left (Nat.mul_le_mul hP hN) _),
      c2.trans (Nat.mul_le_mul hP (Nat.mul_le_mul_right _ (by omega))), c3, ?_⟩
    simp only [msearchC, Counted.bind_val, mfillC_val]
    exact hT.trans (Nat.mul_le_mul hP hL)
  refine ⟨S, by rw [algorithmAtMostC_val]; exact h1, h2, h3, h4, ?_⟩
  simp only [algorithmAtMostC, Counted.bind_cost, Counted.ret_cost, add_zero, Tally.add_q,
    Tally.add_lp, Tally.add_sz]
  set B := Counted.biUnionC (range k) fun s' => MM.msearchC f d' δ' False (s' + 1) lam
  have b1 : B.cost.q ≤ k * (Fintype.card α * t + P * nodeQM (Fintype.card α) t H k lam k) := by
    simp only [B, Counted.biUnionC_cost]
    exact (Tally.sum_q_le _ _ _ fun s' hs' => (hone s' hs').1).trans (by simp)
  have b2 : B.cost.lp ≤ k * (P * ((k + lam) * Fintype.card α)) := by
    simp only [B, Counted.biUnionC_cost]
    exact (Tally.sum_lp_le _ _ _ fun s' hs' => (hone s' hs').2.1).trans (by simp)
  have b3 : B.cost.sz ≤ candBound t H k + H := by
    simp only [B, Counted.biUnionC_cost]; exact Tally.sum_sz_le _ _ _ fun s' hs' => (hone s' hs').2.2.1
  have b4 : B.val.card ≤ k * (P * (lam ^ k * 2 ^ k)) := by
    simp only [B, Counted.biUnionC_val]
    refine card_biUnion_le.trans ?_
    exact (sum_le_sum fun s' hs' => (hone s' hs').2.2.2).trans (by simp)
  have g1 : (Counted.seqL (fun S => Counted.tick (f S)) (insert ∅ B.val).toList).cost.q ≤
      B.val.card + 1 := by
    rw [Counted.seqL_cost_toList, Tally.sum_q]; simpa using card_insert_le _ _
  have g2 : (Counted.seqL (fun S => Counted.tick (f S)) (insert ∅ B.val).toList).cost.lp = 0 := by
    rw [Counted.seqL_cost_toList, Tally.sum_lp]; simp
  have g3 : (Counted.seqL (fun S => Counted.tick (f S)) (insert ∅ B.val).toList).cost.sz = 0 := by
    rw [Counted.seqL_cost_toList]
    exact Tally.sum_sz_le _ _ 0 (fun S _ => by simp) |>.antisymm (Nat.zero_le _)
  refine ⟨?_, by omega, max_le b3 (by omega)⟩
  have e : k * (Fintype.card α * t + P * (nodeQM (Fintype.card α) t H k lam k + lam ^ k * 2 ^ k)) =
      k * (Fintype.card α * t + P * nodeQM (Fintype.card α) t H k lam k) +
        k * (P * (lam ^ k * 2 ^ k)) := by ring
  omega

end Matchoid

end

end MatchoidFPT
